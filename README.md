# Compact functional encryption from LWE in Lean 4

**Jeffrey Champion, Valerio Cini, and Giulio Malavolta**

This project formalizes the compact functional encryption theorem in
[Functional Encryption for all Circuits and More from Learning with Errors](https://hexagonmath.org/2612.06763).
The theorem gives a uniform family of schemes for each of the selective and
adaptive security games under a subexponential decisional LWE assumption.
The public key, ciphertext and encryption circuit have size bounds that
depend on the security parameter and message length. The encryptor needs
no advance bound on the size or number of circuits for which users will
request keys.

## Palomar preparation

This revision targets the Lean 4.36.0 release candidate 1. The proof uses the revised Mathlib set API and compatibility settings for elaboration. The Challenge and Solution use the same theorem as the 4.30 archive. For a sandboxed comparison on Linux with bubblewrap available, run `lake comparator --config comparator.json` from the repository root. See PALOMAR-CHECKS.txt for local testing conditions.

Giulio Malavolta maintains this repository. See [License](#license) for reuse terms.

[FE/Statement.lean](FE/Statement.lean) centralizes the definitions previously spread across 21 modules. Its source matches the independent Challenge up to the final theorem. Keep the two copies synchronized when revising the statement. The statement to compare is PalomarFE.theorem41. Challenge.lean contains the definitions of the experiment, computational models and games, followed by the theorem with its single proof hole. Its imports are all from Mathlib. Solution.lean supplies the proof via CompactFE.theorem41. Do not import both modules together.

The assumption quantifies over dimensions that are powers of four and uses the Gaussian and quantitative bounds defined in Assumption21. The result asserts the existence of efficient families for both games. It does not assert unconditional security or give concrete running times. The source definitions of the games are the reference for this formal result. An independent mathematical review against the preprint remains pending.

AI agents assisted with the Lean proof, adapted reused code, extracted the Challenge from the declarations in the statement, and ported files to the Lean module system. The maintainer specified the target. The checks reported here were run locally. The original CHECKS.txt predates this port. See [PALOMAR-CHECKS.txt](PALOMAR-CHECKS.txt) for this version.

## The formal result

The declaration `PalomarFE.theorem41` in [Solution.lean](Solution.lean) proves the statement in [Challenge.lean](Challenge.lean). The Lean declaration [`CompactFE.theorem41`](FE/Theorem41.lean) proves [`CompactFE.Target.Theorem41`](FE/Statement.lean) under the [quantitative decisional LWE assumption](FE/Statement.lean).

```lean
import FE.Theorem41
#check (CompactFE.theorem41 : CompactFE.Target.Theorem41)
#print axioms CompactFE.theorem41
```

For every real ρ strictly between 0 and 1 satisfying the quantitative decisional LWE assumption, there is a rational u > 1/ρ that works for both security games. For each game a single family satisfies uniformity, compactness, correctness and security. The reduction assumes LWE hardness at the stated scale. This is a formal existence proof of uniform algorithms. No concrete instantiation of their polynomial exponents is required.

## Proof map

1. [Theorem41.lean](FE/Theorem41.lean) proves `Dynamic.Construction.compiler_exists` and applies [`theorem41_of_compiler`](FE/SourceAlgorithms.lean). The final result has no compiler hypothesis.
2. [Chosen.lean](FE/Chosen.lean) constructs the family. The theorems `UniformChoice.compiler` and [`UniformChoice.costed`](FE/ChoiceCost.lean) give the uniform compiler and the quantitative bounds for that same family.
3. [SourcePrinting.lean](FE/SourcePrinting.lean) and [SourceAlgorithms.lean](FE/SourceAlgorithms.lean) derive the four printers and both evaluators. [AllControllers.lean](FE/AllControllers.lean) proves the controller bounds and combines them with correctness, compactness and the security reductions.
4. [Audit.lean](Audit.lean) checks the type of the final proof and prints its transitive axiom dependencies. [CHECKS.txt](CHECKS.txt) from the original archive records the results.

## The construction and the security statement

- [Statement.lean](FE/Statement.lean) defines the sole computational hardness premise, quantitative decisional LWE for powers of four, with uniform matrices and secrets. The integer Gaussian uses weights exp(−πz²/d²). The residue distribution sums the mass of each integer fibre.
- For an exponent 0 < ρ < 1 the construction chooses a natural number u with uρ > 2. The target allows a rational u with uρ > 1. The stronger lower bound on the freely chosen u simplifies the estimates.
- [Scheme.lean](FE/Scheme.lean), [Dynamic.lean](FE/Dynamic.lean) and [Construction.lean](FE/Construction.lean) define one family across gate counts and output lengths. Setup has no parameter for the request count, maximum circuit size or observer. A request contains the output length and a gate list. The ciphertext has b + n(1 + k) bits. [AnyInput.lean](FE/AnyInput.lean) adds two zero inputs internally and includes their active labels in the garbling, so n = 0 and n = 1 are covered.
- [Statement.lean](FE/Statement.lean) specifies a polynomially clocked interactive controller with padded binary descriptions. It permits key requests both before and after the single challenge. An accepted run checks equality of the entire circuit output on the two messages for every request. In the selective version the pair is fixed independently of the public key. Correctness is simultaneous over all messages and encryption tapes for the issued keys.
- [Seed.lean](FE/Seed.lean) obfuscates the validity flag and leaf seed. Public expansion then supplies the rows. [Encrypt.lean](FE/Encrypt.lean) and [Compact.lean](FE/Compact.lean) prove the encryption circuit bounds given a bound on seed evaluation. [Length.lean](FE/Length.lean), [Widths.lean](FE/Widths.lean) and [PriceCap.lean](FE/PriceCap.lean) prove public program length bounds using the actual size of each item and the number of items. [ChoiceCost.lean](FE/ChoiceCost.lean) derives the public width and evaluation bounds by simulating the uniform evaluator with the appropriate public index. The selective bound is linear in max(1,n) times a polynomial in the security parameter.

## What has been checked

| Result | Main declarations and files |
| --- | --- |
| Fixed-length Gaussian sampling | [Intervals](FE/Intervals.lean), [Decoder](FE/Decoder.lean), [Residue](FE/Residue.lean) and [Support](FE/Support.lean) analyze an integer interval decoder with a single residue table. The sampling loss is at most 4m·2^(−d²) + 2^(−2d). [SampleCost](FE/SampleCost.lean) and [RawCost](FE/RawCost.lean) prove nonuniform polynomial circuit bounds for this same sampler and raw generator. |
| Generators and correlated pads | [Generator](FE/Generator.lean), [UniversalGenerator](FE/UniversalGenerator.lean), [ListFromLWE](FE/ListFromLWE.lean). `Binary.list_from_lwe` handles the common binary secret and the full list of rows. |
| Modular lookup | [Retire](FE/Retire.lean), [Lifting](FE/Lifting.lean), [Referee](FE/Referee.lean), [Tower](FE/Tower.lean), [Iterate](FE/Iterate.lean), [Lookup](FE/Lookup.lean). `Modular.identity` proves the one-bit lookup identity needed here, including carry lifting, the exposing maps, repeated merges and referee bounds. |
| Obfuscator hypotheses | [HintFromLWE](FE/HintFromLWE.lean), [Shallow](FE/Shallow.lean), [SharedPads](FE/SharedPads.lean), [Arithmetic](FE/Arithmetic.lean), [BothScales](FE/BothScales.lean) and [Choice](FE/Choice.lean). The hint, shallow weak PRF and shared-array pad guarantees hold at both scales. |
| Obfuscation of small programs | [SmallPrograms](FE/SmallPrograms.lean). `Arrays.small_programs` derives a provider, its size schedule, simultaneous correctness and indistinguishability from the quantitative decisional LWE assumption. It uses the full proof of `ThreeXors.Paper.general_construction`. Its machine statements include the obfuscator parameters as inputs. |
| Large public circuits | [Threshold](FE/Threshold.lean), [Indexed](FE/Indexed.lean), [Extension](FE/Extension.lean), [RowCost](FE/RowCost.lean), [ItemCircuit](FE/ItemCircuit.lean), [ItemCompiler](FE/ItemCompiler.lean). A GGM root is shared for each garbling tape bit. Inner pads are addressed by paths to individual bits. This gives local circuits whose size depends on the address length. `Topology.compile` gives a common shape and selected parameters for the individual jobs. [ItemTests](FE/ItemTests.lean) derives randomized tests given costs of printing the jobs. |
| Item printing | [ObfCost](FE/ObfCost.lean) applies the machine-to-circuit simulation to both provider algorithms. [Specialize](FE/Specialize.lean), [SharedPrint](FE/SharedPrint.lean), [JointItem](FE/JointItem.lean), [PrinterBudget](FE/PrinterBudget.lean) and [JointCompiler](FE/JointCompiler.lean) specialize fixed gate lists to variable punctures. One gate suffices per description bit. `Construction.with_printers` proves existence including the printer and seed evaluator bounds. |
| Shared program topologies | [Sibling](FE/Sibling.lean), [SharedCircuit](FE/SharedCircuit.lean), [SenderCircuit](FE/SenderCircuit.lean), [ReaderCircuit](FE/ReaderCircuit.lean), [ProgramPrice](FE/ProgramPrice.lean), [ProgramFits](FE/ProgramFits.lean). Both ordinary and punctured versions use one topology. The two sizes eventually fit the selected schedule on every polynomial range. |
| Simultaneous correctness and both security reductions | [Interaction](FE/Interaction.lean), [LocalTests](FE/LocalTests.lean), [Unbounded](FE/Unbounded.lean), [DynamicSecurity](FE/DynamicSecurity.lean), [Security](FE/Security.lean) and [Assembly](FE/Assembly.lean). The proof sums unconditional accepting masses by challenge pair and charges the identifier collision loss once. `Construction.finite` gives explicit losses. `Construction.security_from_costs` derives asymptotic security given the printer and controller costs. The printer bound is now proved for the constructed family. |

The older [Reduction.lean](FE/Reduction.lean) and [Mixed.lean](FE/Mixed.lean) give auxiliary common-size reductions. The main construction uses the variable-size reduction and separate budgets for the short-input obfuscator and the public generator.

## Uniform algorithms

[Residue.lean](FE/Residue.lean) uses integer quotas computed entirely by rational arithmetic. The exact Gaussian in the LWE assumption, the number of random bits and the statistical loss bound are unchanged. [RationalPi](FE/RationalPi.lean), [RationalWeight](FE/RationalWeight.lean), [RationalFibre](FE/RationalFibre.lean) and [RationalMass](FE/RationalMass.lean) bound the error from the series, the two tails of each integer fibre and normalization. One extra bit in the denominator covers the quota error. [SamplerTime](FE/SamplerTime.lean) proves `sampler_uniform` for the actual sampler, including computation of the table.

[OrderedWires](FE/OrderedWires.lean), [StateWires](FE/StateWires.lean), [StreamTime](FE/StreamTime.lean), [OrderedStorage](FE/OrderedStorage.lean) and [OrderedPadding](FE/OrderedPadding.lean) give the wire orders used in the algorithms. [ConcreteNet](FE/ConcreteNet.lean) supplies a computable circuit normalization. [GarbleTime](FE/GarbleTime.lean), [DecodeAlgorithm](FE/DecodeAlgorithm.lean) and [UniformFamilies](FE/UniformFamilies.lean) prove the garbling and decoding runtimes and connect the public map and the two evaluators to the FE algorithms. [RequestTime](FE/RequestTime.lean) handles the controller's actual parser, including truncated and malformed messages.

## Controller bounds

The theorem `all_controllers` uses `Narrow` and `Printing` at the selected scale. It derives every field of `ControllerCost`. All tests run at the original short-dimension hardness bound. The cost of the transition circuit, the complete state, query length and remaining fuel are included.

| Test | Main proofs |
| --- | --- |
| Public tag and ordinary sender | [TagBudget](FE/TagBudget.lean), [SendBudget](FE/SendBudget.lean) |
| Ordinary reader | [ReadBudget](FE/ReadBudget.lean), [ReadFits](FE/ReadFits.lean) |
| Shared seed | [SharedLaw](FE/SharedLaw.lean), [SharedBudget](FE/SharedBudget.lean) |
| Garbling tape | [TapeBudget](FE/TapeBudget.lean), [TapeFits](FE/TapeFits.lean) |
| Mask and selected table | [MaskTest](FE/MaskTest.lean), [LiteralBudget](FE/LiteralBudget.lean), [LiteralFits](FE/LiteralFits.lean) |

[MonitorMachine](FE/MonitorMachine.lean) tracks earlier queries until the pair is known. [PairMachine](FE/PairMachine.lean) implements the fixed-pair experiment. Continuation proofs include all replies, even those with probability zero. [RandomTests](FE/RandomTests.lean) and [StepAdvice](FE/StepAdvice.lean) convert sampled bit experiments and arbitrary bounded observer circuits to the tests used by the security proof.

## Uniform compilation

[MethodTime](FE/MethodTime.lean) specifies a deterministic choice between direct and expanded printing. [SourcePrinting](FE/SourcePrinting.lean) defines `CompilerTime` for both sender and reader. It covers the actual input data, including the punctured variants, and the input and output wire maps. [JobTime](FE/JobTime.lean) proves that the provider runs in polynomial time given the public parameters, output length and circuit description. [LayoutTime](FE/LayoutTime.lean), [LayoutEval](FE/LayoutEval.lean) and [ExtensionTime](FE/ExtensionTime.lean) implement publication and evaluation with shared roots, independent per-job coins, indexed pads and table decoding. [ShapeTime](FE/ShapeTime.lean) derives the expanded numerical parameters from the arity and gate list for a realized program.

[UniformTopology](FE/UniformTopology.lean), [SenderTopology](FE/SenderTopology.lean) and [ReaderTopology](FE/ReaderTopology.lean) generate the outer gate lists. [FillingTime](FE/FillingTime.lean) computes the input vectors. [LocalWire](FE/LocalWire.lean) finds the source of each projected wire by testing the zero and singleton vectors.

An outer gate list can be exponentially large in the short input length. [LocalExtract](FE/LocalExtract.lean) computes the data needed for one bit. For an encrypted row these are the two predecessors, the output gate, the local table, selection bits and pad addresses. [LocalCorrect](FE/LocalCorrect.lean) proves exact agreement with the original item on ordinary inputs, including the output masks and both kinds of active labels. [LocalPrint](FE/LocalPrint.lean) proves the time bound for extracting these data. [LocalEval](FE/LocalEval.lean) and [LocalBudget](FE/LocalBudget.lean) compile the small computation on these data and bound its gate count by a polynomial in the short parameter.

[ItemSize](FE/ItemSize.lean) adds this polynomial to the gate allowance. Its exponent is fixed once u is fixed. [OrderedJob](FE/OrderedJob.lean) and [Generated](FE/Generated.lean) combine these descriptions with [OrdinaryDescription](FE/OrdinaryDescription.lean), retaining the joint circuit bound on punctured states used in the reduction. [GeneratedTime](FE/GeneratedTime.lean) and [GeneratedWires](FE/GeneratedWires.lean) prove the description and adapter time bounds.

[FallbackTime](FE/FallbackTime.lean) supplies direct jobs for both sides. [Combined](FE/Combined.lean) and [CombinedTime](FE/CombinedTime.lean) make the choice using a fixed cutoff and the ceiling logarithm of the outer size. The upper bound on the observer clock enters only in the proof that every polynomial range eventually uses expansion. In selective mode [Chosen](FE/Chosen.lean) sets the message-length coordinate of the public seed compiler to zero. The public seed evaluator then has cost polynomial in the security parameter alone. The linear factor in the number of input bits comes from the subsequent row generation.

## Verification

The project uses Lean 4.36.0-rc1 and Mathlib commit `2cabef97b63d3275776b8b060d802de6a6fa1055`. [CHECKS.txt](CHECKS.txt) from the original archive records the Lean version, kernel replay and dependency reports. Source files were compiled incrementally against an existing mathlib cache. [Replay.lean](Replay.lean) starts a separate environment with the external imports and replays the project declarations into the kernel. [Audit.lean](Audit.lean) prints axiom dependencies and the definition of the proved proposition. Only the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound` are allowed in the audited results.

For an independent source rebuild, use a built mathlib package tree with Lean 4.36.0-rc1 on PATH. The following command compiles all project modules into a new temporary directory and then runs the kernel replay.

```sh
python3 verify.py /path/to/compatible/.lake/packages --jobs 4 --replay
```

With a fresh checkout and network access, use the Lake dependency configuration.

```sh
lake exe cache get
lake build Challenge Solution
python3 verify.py --jobs 4 --replay
```

Use `python3 verify.py --files` to print the source import closure. The archive includes only the source import closure, verification tools, documentation and licenses. To check the integrity of the extracted files from the project root, run `shasum -a 256 -c SHA256SUMS`.

## License

The original contributions to this formalization are licensed under the [MIT License](LICENSE). Reused material remains subject to its original terms. See [Reused sources](#reused-sources) and the [third-party notices](licenses/).

## Reused sources

The project uses the local archive of [Anthropic crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9). It includes the shared foundations, the ThreeXors construction and garbling, and the LearningDnf array, mask and pad proofs. The initial port adapted the sources to Lean 4.30.0, with narrower mathlib imports and compatibility edits. The restricted referee proof in [Retire.lean](FE/Retire.lean) adapts the binary normal-form argument. License texts are in [LICENSE-MIT](licenses/LICENSE-MIT) and [LICENSE-CC0](licenses/LICENSE-CC0).

[Vendor/Garbled.lean](Vendor/Garbled.lean) adapts the one-round garbling file from the local PIR project. No separate PIR checkout is required.
