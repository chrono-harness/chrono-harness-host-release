#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
#[path = "../../host-release/src/registrations.rs"]
mod registrations;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn a_failed_child_must_never_release_a_receipt(code:i32, frame:Vec<u8>, errors:Vec<u8>)
    requires code != 0,
{
    use super::policy::registrations::{registration_reply,Reply};
    let r = registration_reply(code,frame,errors);
    assert(!(r is Decode));
}
}

#[cfg(not(verus_keep_ghost))]
use registrations::{Method, query};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, path::Path};

#[cfg(not(verus_keep_ghost))]
fn receiver(view: &str, env: &mut BTreeMap<String, String>) -> chrono_bulk::Receiver {
    let offer = env
        .remove(chrono_bulk::ENV)
        .expect("offer scoped to registration");
    chrono_bulk::Receiver::parse(view, &offer, 67_108_864, chrono_bulk::MAX_BYTES).unwrap()
}

#[test]
fn recipe_uses_stdin_and_preserves_action_evidence() {
    let projects = json!({"projects":[],"scripts":[]});
    let method = json!({"owner":"script:s","operation":"pack","tool":"packer","argv":["a b"],
                        "output_contract":{"schema":"output"}});
    let result: BTreeMap<String, Vec<Method>> = query(
        "execution-methods",
        &projects,
        Path::new("/installed runner/bin"),
        |bin, arg, mut env, input| {
            let rx = receiver(arg, &mut env);
            assert_eq!(
                env,
                BTreeMap::from([("PATH".into(), "/installed runner/bin".into())])
            );
            assert_eq!(
                (bin, arg),
                ("chrono-judge-registration", "execution-methods")
            );
            assert_eq!(serde_json::from_slice::<Value>(input).unwrap(), projects);
            assert_eq!(rx.read(input).unwrap(), input);
            Ok((
                0,
                serde_json::to_vec(&json!({"pack":[method]})).unwrap(),
                vec![],
            ))
        },
    )
    .unwrap();
    assert_eq!(serde_json::to_value(&result["pack"][0]).unwrap(), method);
}

#[test]
fn preview_reports_rejected_invalid_and_unavailable_registration() {
    let projects = json!({});
    for (reply, expected) in [
        (
            Ok((2, vec![], b"invalid binding\n".to_vec())),
            "invalid binding",
        ),
        (
            Ok((7, vec![], vec![])),
            "chrono-judge-registration test-owners exited 7",
        ),
        (
            Ok((0, b"bad".to_vec(), vec![])),
            "invalid test-owners response",
        ),
        (Err("timeout".into()), "timeout"),
    ] {
        let result = query::<BTreeMap<String, Vec<String>>>(
            "test-owners",
            &projects,
            Path::new("/another/bin"),
            |bin, arg, mut env, input| {
                let rx = receiver(arg, &mut env);
                assert_eq!(rx.read(input).unwrap(), input);
                assert_eq!(
                    env,
                    BTreeMap::from([("PATH".into(), "/another/bin".into())])
                );
                assert_eq!((bin, arg), ("chrono-judge-registration", "test-owners"));
                reply
            },
        );
        assert!(result.unwrap_err().starts_with(expected));
    }
}

#[test]
fn observed_registration_checks_request_limit_and_independently_spills_a_larger_reply() {
    const T: usize = 1 << 26;
    for n in [T - 1, T, T + 1] {
        let input = Value::String("x".repeat(n - 2));
        let mut called = 0;
        let start = std::time::Instant::now();
        let result = query::<String>(
            "test-owners",
            &input,
            Path::new("/tools"),
            |_, view, mut env, wire| {
                called += 1;
                let rx = receiver(view, &mut env);
                assert_eq!(wire.len(), if n == T { 80 } else { n });
                let bytes = rx.read(wire).unwrap();
                assert_eq!(bytes.len(), n);
                assert_eq!(bytes[0], b'"');
                assert!(bytes[1..n - 1].iter().all(|&b| b == b'x'));
                assert_eq!(bytes[n - 1], b'"');
                drop(bytes);
                let mut stdout = Vec::new();
                let mut response = vec![b'y'; T + 1];
                response[0] = b'"';
                response[T] = b'"';
                rx.write(&mut stdout, &response).unwrap();
                assert_eq!(stdout.len(), 80);
                Ok((0, stdout, vec![]))
            },
        );
        eprintln!("test-owners {n} request bytes in {:?}", start.elapsed());
        if n > T {
            assert_eq!(called, 0);
            assert!(result.unwrap_err().contains("exceeds negotiated limit"));
        } else {
            assert_eq!(called, 1);
            let response = result.unwrap();
            assert_eq!(response.len(), T - 1);
            assert!(response.bytes().all(|b| b == b'y'));
        }
    }
}

#[test]
fn unbound_receipts_cannot_replace_the_original_registration_failure() {
    for code in [0, 1] {
        let result = query::<Value>(
            "execution-methods",
            &json!({}),
            Path::new("/tools"),
            |_, arg, mut env, input| {
                let rx = receiver(arg, &mut env);
                assert_eq!(rx.read(input).unwrap(), input);
                Ok((
                    code,
                    b"chrono-bulk-v1 unbound\n".to_vec(),
                    b"rejected by registration\n".to_vec(),
                ))
            },
        );
        let reason = result.unwrap_err();
        if code == 0 {
            assert!(reason.contains("bulk channel or receipt mismatch"));
        } else {
            assert_eq!(reason, "rejected by registration");
        }
    }
}
