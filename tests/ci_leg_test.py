"""Regression tests for the ci_leg.py driver invariants the CI layout
depends on:

1. per-member durations measure the member's own runtime - not the time
   spent waiting for an earlier-launched sibling (regression: sequential
   wait() charged the first member's runtime to every fast sibling);
2. harness output reaches the log file while the harness is still
   running, so a killed or timed-out member does not lose its buffered
   tail (regression: the log file stayed empty until clean process exit).
"""
import json
import sys
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ci_leg


def member(script):
    return [sys.executable, "-u", "-c", script]


def test_durations_are_per_process():
    slow = member("import time; time.sleep(1.0); print('slow done')")
    fast = member("print('fast done')")
    assert ci_leg.run_leg("timingtest", [slow, fast]) == 0
    summary = json.loads((ci_leg.LOGS / "timingtest-summary.json").read_text(encoding="utf-8"))
    slow_seconds = summary["members"][0]["seconds"]
    fast_seconds = summary["members"][1]["seconds"]
    # the fast member exits in well under half the slow member's runtime;
    # the old sequential wait() recorded ~1.0s for both.
    assert fast_seconds < slow_seconds / 2, (fast_seconds, slow_seconds)
    assert slow_seconds >= 0.9, slow_seconds
    print(f"per-process durations: slow={slow_seconds}s fast={fast_seconds}s")


def test_log_file_flushed_while_running():
    child = member(
        "import time; print('early line', flush=True); time.sleep(2.5); print('late line')"
    )
    outcome = {}

    def drive():
        outcome["code"] = ci_leg.run_leg("flushtest", [child])

    t = threading.Thread(target=drive, daemon=True)
    start = time.monotonic()
    t.start()
    # poll while the child is definitely still running: the first line
    # must already be in the log file.
    deadline = start + 1.8
    content = ""
    while time.monotonic() < deadline:
        log = ci_leg.LOGS / "flushtest-0.log"
        if log.exists():
            content = log.read_text(encoding="utf-8", errors="replace")
            if "early line" in content:
                break
        time.sleep(0.05)
    assert "early line" in content, f"log file not flushed while child running: {content!r}"
    t.join(timeout=10)
    assert outcome["code"] == 0
    final = (ci_leg.LOGS / "flushtest-0.log").read_text(encoding="utf-8", errors="replace")
    assert "late line" in final
    print("log file is flushed while the harness is still running")


def main():
    test_durations_are_per_process()
    test_log_file_flushed_while_running()
    print("ci_leg driver invariants: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
