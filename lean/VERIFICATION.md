# Verification on 17 December 2026

Lean 4.31.0 elaborated the 9 proof modules in `CompletePositivityRealizations/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`CompletePositivityRealizations.lean`](CompletePositivityRealizations.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 66 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
c82164e61c8ed391bba276ae79bc97b102301fa418204d09aa56635fc508cca2  CheckAxioms.lean
f3dfba3eeb1f5eda8ca4bf80d69ad5869fced552ccb42f2aa5a59ee6dae92e6c  CompletePositivityRealizations.lean
5d971385bf99b698a12fdfd54b3b04c17c98e5cdfd3216366381238f07634b72  CompletePositivityRealizations/AffinityAndContraction.lean
5e8a5c18dd57ae2ab330857eee40dfd75ff64246125948bd12ea8f0349519b3c  CompletePositivityRealizations/Basic.lean
ce3486a9f5fb1c51fe550884894495b66000ff8faa052e2c8539da8519da2d22  CompletePositivityRealizations/BinaryCompression.lean
954e8581a9f3088bb8a51cb841ad2643895bd11f725e4b0be06dfc4728b0c25c  CompletePositivityRealizations/BinaryRank32.lean
fc08ef42de1d1222de76e83624b2e2eaef9eb3fe117bba62589acf290c31408c  CompletePositivityRealizations/CounterexampleModel.lean
1d019ddde0ac3401ff7e765a187ab54103ae803b1e713e98cc08224b737f5b73  CompletePositivityRealizations/HornAndBenchmarks.lean
8d8535300471d703d4406d62c47ccf64e5149d6ae35896377d84bd1d24d0215f  CompletePositivityRealizations/LowRankRealization.lean
335f3e83f56e44b9fa6fb51d837ab7a4b211e8531984e27d2ab1be88ef167de1  CompletePositivityRealizations/SeparationCertificate.lean
3e4836012b2ff510004da6095d524ada732a8f6f178c1ba448d05eef264540e6  CompletePositivityRealizations/SeparationGeometry.lean
22fcd873bce783211ad99967f9a33dfb7258c1d37c0a91ef22949f27afb3429a  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
