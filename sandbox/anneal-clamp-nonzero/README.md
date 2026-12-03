Example only, not Labyrinth code. `lib.rs`, `Spec.lean` and `Proof.lean` are copied unchanged from
Anneal's test corpus at tag `anneal-v0.2.0-alpha.15`
([tests/corpora/scalar_specs/safe_fn_with_requires](https://github.com/google/anneal/tree/73de4b1f89799fd4c6666948485c6cdbbb5d1a5c/tests/corpora/scalar_specs/safe_fn_with_requires)).
`request.json` is ours. `just anneal-verify` checks it after the starter proof: for every `usize`
input, `clamp_nonzero` runs without undefined behaviour, and returns `x` when `x` is not 0.
