# Account organism acceptance · polymath-stckg-core

## Role in the shared mechanism

This repository supplies the machine-checked ST-CKG bridge contract. Its Lean proofs constrain what is preserved or lost by the specified mappings. They do not, by themselves, prove that a live translation or P2P session preserves meaning.

## Existing executable gate

The authoritative local/CI entry point is `.github/workflows/verify.yml` (GATE 7R):

- static specification gate;
- Lean elaboration with warnings treated as failures;
- compiled-kernel axiom audit;
- bridge-theorem axiom policy;
- integrity and theorem-existence parity checks.

## Evidence boundary

Only theorem obligations covered by GATE 7R may be labelled machine-proved. Runtime integration, semantic adequacy of a particular translation, and human interpretation remain separate evidence obligations.

## Cross-organism acceptance still required

A runtime fixture must serialize a proposition/evidence object, map it through the documented bridge, independently verify the resulting proof/evidence bundle, and preserve explicit UNKNOWN where the bridge cannot justify a result.
