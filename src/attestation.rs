use crate::common::{Answer, digest, hex, parse_json, require};
use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;

pub const SECRET_SCHEMA: &str = "amber-machine-signing-key-v1";
pub const PUBLIC_SCHEMA: &str = "amber-machine-verification-key-v1";
pub const TRUST_SCHEMA: &str = "amber-machine-trust-v1";
pub const ALGORITHM: &str = "ed25519";
const DOMAIN: &[u8] = b"amber-machine-attestation-v1\n";

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Attestation {
    pub algorithm: String,
    pub key_id: String,
    pub signature: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SecretKeyFile {
    pub schema: String,
    pub algorithm: String,
    pub secret_key: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationKeyFile {
    pub schema: String,
    pub algorithm: String,
    pub key_id: String,
    pub public_key: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrustStore {
    pub schema: String,
    pub keys: Vec<VerificationKeyFile>,
}

fn unhex(text: &str, bytes: usize, what: &str) -> Answer<Vec<u8>> {
    require(
        text.len() == bytes * 2 && text.bytes().all(|b| b.is_ascii_hexdigit()),
        format!("invalid {what}"),
    )?;
    (0..bytes)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

fn public_key(key: &VerificationKeyFile) -> Answer<VerifyingKey> {
    require(
        key.schema == PUBLIC_SCHEMA && key.algorithm == ALGORITHM,
        "unsupported verification key",
    )?;
    let bytes = unhex(&key.public_key, 32, "Ed25519 public key")?;
    require(
        key.key_id == digest(&bytes),
        "verification key id does not match the public key",
    )?;
    VerifyingKey::from_bytes(&bytes.try_into().expect("32 bytes"))
        .map_err(|e| format!("invalid Ed25519 public key: {e}"))
}

fn signing_key(secret: &SecretKeyFile) -> Answer<SigningKey> {
    require(
        secret.schema == SECRET_SCHEMA && secret.algorithm == ALGORITHM,
        "unsupported signing key",
    )?;
    let bytes = unhex(&secret.secret_key, 32, "Ed25519 secret key")?;
    Ok(SigningKey::from_bytes(&bytes.try_into().expect("32 bytes")))
}

pub fn validate_trust(store: &TrustStore) -> Answer<()> {
    require(
        store.schema == TRUST_SCHEMA && !store.keys.is_empty(),
        "invalid attestation trust store",
    )?;
    let mut ids = BTreeSet::new();
    for key in &store.keys {
        public_key(key)?;
        require(ids.insert(key.key_id.clone()), "duplicate trusted key")?;
    }
    Ok(())
}

pub fn parse_trust(bytes: &[u8]) -> Answer<TrustStore> {
    let store: TrustStore = parse_json(bytes)?;
    validate_trust(&store)?;
    Ok(store)
}

#[cfg(unix)]
fn system_random(bytes: &mut [u8]) -> Answer<()> {
    use std::io::Read;
    std::fs::File::open("/dev/urandom")
        .and_then(|mut file| file.read_exact(bytes))
        .map_err(|e| format!("operating system randomness is unavailable: {e}"))
}

#[cfg(windows)]
fn system_random(bytes: &mut [u8]) -> Answer<()> {
    use std::ffi::c_void;

    type BCryptGenRandom = unsafe extern "system" fn(*mut c_void, *mut u8, u32, u32) -> i32;
    unsafe extern "system" {
        fn LoadLibraryW(name: *const u16) -> *mut c_void;
        fn GetProcAddress(module: *mut c_void, name: *const i8) -> *mut c_void;
    }

    require(
        bytes.len() <= u32::MAX as usize,
        "random request is too large",
    )?;
    let library: Vec<u16> = "bcrypt.dll\0".encode_utf16().collect();
    unsafe {
        let module = LoadLibraryW(library.as_ptr());
        require(!module.is_null(), "bcrypt.dll is unavailable")?;
        let address = GetProcAddress(module, c"BCryptGenRandom".as_ptr());
        require(!address.is_null(), "BCryptGenRandom is unavailable")?;
        let random: BCryptGenRandom = std::mem::transmute(address);
        require(
            random(
                std::ptr::null_mut(),
                bytes.as_mut_ptr(),
                bytes.len() as u32,
                0x0000_0002,
            ) == 0,
            "operating system randomness failed",
        )
    }
}

pub fn generate() -> Answer<(SecretKeyFile, VerificationKeyFile)> {
    let mut seed = [0u8; 32];
    system_random(&mut seed)?;
    let signing = SigningKey::from_bytes(&seed);
    let verifying = signing.verifying_key();
    let public_key = verifying.to_bytes();
    Ok((
        SecretKeyFile {
            schema: SECRET_SCHEMA.into(),
            algorithm: ALGORITHM.into(),
            secret_key: hex(&signing.to_bytes()),
        },
        VerificationKeyFile {
            schema: PUBLIC_SCHEMA.into(),
            algorithm: ALGORITHM.into(),
            key_id: digest(&public_key),
            public_key: hex(&public_key),
        },
    ))
}

fn canonical(value: &Value, output: &mut Vec<u8>) {
    match value {
        Value::Null => output.extend_from_slice(b"null"),
        Value::Bool(value) => output.extend_from_slice(if *value { b"true" } else { b"false" }),
        Value::Number(value) => output.extend_from_slice(value.to_string().as_bytes()),
        Value::String(value) => output.extend_from_slice(
            serde_json::to_string(value)
                .expect("JSON string serialization")
                .as_bytes(),
        ),
        Value::Array(values) => {
            output.push(b'[');
            for (index, item) in values.iter().enumerate() {
                if index != 0 {
                    output.push(b',');
                }
                canonical(item, output);
            }
            output.push(b']');
        }
        Value::Object(values) => {
            output.push(b'{');
            let mut entries: Vec<_> = values.iter().collect();
            entries.sort_by(|(a, _), (b, _)| a.cmp(b));
            for (index, (key, item)) in entries.iter().enumerate() {
                if index != 0 {
                    output.push(b',');
                }
                output.extend_from_slice(
                    serde_json::to_string(key)
                        .expect("JSON key serialization")
                        .as_bytes(),
                );
                output.push(b':');
                canonical(item, output);
            }
            output.push(b'}');
        }
    }
}

fn preimage(value: &Value) -> Vec<u8> {
    let mut bytes = DOMAIN.to_vec();
    canonical(value, &mut bytes);
    bytes
}

fn document(bytes: &[u8]) -> Answer<(Value, Option<Attestation>)> {
    let mut value: Value = parse_json(bytes)?;
    let object = value
        .as_object_mut()
        .ok_or("attested document must be a JSON object")?;
    let attestation = object
        .remove("attestation")
        .map(serde_json::from_value)
        .transpose()
        .map_err(|e| format!("invalid attestation: {e}"))?;
    Ok((value, attestation))
}

pub fn sign_document(bytes: &[u8], secret: &SecretKeyFile) -> Answer<Vec<u8>> {
    let signing = signing_key(secret)?;
    let (mut value, _) = document(bytes)?;
    let signature = signing.sign(&preimage(&value));
    let verifying = signing.verifying_key();
    let attestation = Attestation {
        algorithm: ALGORITHM.into(),
        key_id: digest(verifying.as_bytes()),
        signature: hex(&signature.to_bytes()),
    };
    value.as_object_mut().expect("document object").insert(
        "attestation".into(),
        serde_json::to_value(attestation).map_err(|e| e.to_string())?,
    );
    let mut output = serde_json::to_vec_pretty(&value).map_err(|e| e.to_string())?;
    output.push(b'\n');
    Ok(output)
}

pub fn verify_document(bytes: &[u8], trust: &TrustStore) -> Answer<Attestation> {
    validate_trust(trust)?;
    let (value, attestation) = document(bytes)?;
    let attestation = attestation.ok_or("missing attestation")?;
    require(
        attestation.algorithm == ALGORITHM,
        "unsupported attestation algorithm",
    )?;
    let key = trust
        .keys
        .iter()
        .find(|key| key.key_id == attestation.key_id)
        .ok_or("attestation key is not trusted")?;
    let verifying = public_key(key)?;
    let signature = unhex(&attestation.signature, 64, "Ed25519 signature")?;
    let signature = Signature::from_bytes(&signature.try_into().expect("64 bytes"));
    verifying
        .verify(&preimage(&value), &signature)
        .map_err(|_| "invalid attestation signature".to_string())?;
    Ok(attestation)
}
