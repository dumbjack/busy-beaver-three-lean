# Busy Beaver BB(3) = 21 (Lean 4 Formalization)

## 1. Overview & Original Problem
The Busy Beaver function $\operatorname{BB}(n)$ (introduced by Tibor Radó in 1962) denotes the maximum number of steps executed by a halting $n$-state, $2$-symbol deterministic Turing machine started on an all-blank tape before halting. In 1965, Shen Lin and Tibor Radó proved that $\operatorname{BB}(3) = 21$. This repository provides a self-contained, zero-`sorry`, zero-`native_decide` Lean 4 proof that $\operatorname{BB}(3) = 21$, matching `BusyBeaver.BB_3` in `google-deepmind/formal-conjectures`.

## 2. Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/70bcefc5d66da04b5579a9aa53a90ee1829532c8/FormalConjectures/Wikipedia/BusyBeaver.lean) (commit `70bcefc5d66da04b5579a9aa53a90ee1829532c8`):
- `BusyBeaver.BB_3 : BB 3 = 21`

Supporting definitions from `FormalConjecturesForMathlib/Computability/TuringMachine/PostTuringMachine.lean` and `BusyBeavers.lean` are vendored verbatim under Apache-2.0 so that `Challenge.lean` and `Solution.lean` build independently against Mathlib.

- **Scope**: Complete proof of `BusyBeaver.BB_3` (`0` `sorry`, `0` `admit`, `0` `native_decide` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification).
- **Conditionality**: Unconditional.

## 3. Mathematical Sources & Existing Formalizations
- **Original Paper**: Shen Lin and Tibor Radó, *Computer Studies of Turing Machine Problems*, Journal of the ACM 12(2), pp. 196–212 (1965), `https://doi.org/10.1145/321264.321270`.
- **Foundational Paper**: Tibor Radó, *On Non-Computable Functions*, Bell System Technical Journal 41(3), pp. 877–884 (1962), `https://doi.org/10.1002/j.1538-7305.1962.tb00480.x`.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/BusyBeaver.lean` (commit `70bcefc5d66da04b5579a9aa53a90ee1829532c8`).
- **Related Formalizations**:
  - Prior standalone formalization of `BusyBeaver.BB_2 = 6`: [`dumbjack/busy-beaver-two-lean`](https://github.com/dumbjack/busy-beaver-two-lean/tree/2a23b147e69c8710c4634986bc2a84acaff94a80).
  - An open upstream PR (`google-deepmind/formal-conjectures#8641`) covers `BusyBeaver.sanity_check` and `BusyBeaver.BB_1`; those declarations are excluded from this repository. No overlapping formalization of `BusyBeaver.BB_3` was found at commit `70bcefc5d66da04b5579a9aa53a90ee1829532c8`.

## 4. Proof Strategy
The proof combines an explicit 21-step halting witness for the lower bound with a pure-Lean, kernel-verified Tree Normal Form (TNF) proof-tree certificate for the upper bound:

1. **Lower bound (`21 ≤ BB 3`)**: The classic 3-state Lin–Radó champion `bb3Champ` (`0F -> 1R1`, `0T -> 1RH`, `1F -> 0R2`, `1T -> 1R1`, `2F -> 1L2`, `2T -> 1L0`) is simulated for 21 steps via a zipper-tape semantics (`ZCfg`, `zstep`, `zmultiStep`) proved equivalent to `Turing.BusyBeaver.Machine.step`, yielding `haltingNumber = 21` (`bb3_lower_bound`).
2. **State/symbol normalization & reflection symmetry**: Every 3-state, 2-symbol `Candidate 3` is transported via pointed equivalences (`bb3_mapMachine`, `bb3_exists_pointed_equiv_bool`, `bb3_exists_pointed_equiv_fin3`) to a canonical machine on `(Bool, Fin 3)`. Left-right reflection (`flipMachine`) normalizes the first transition `(0, false)` to move right, and swapping states `1` and `2` (`Equiv.swap 1 2`) reduces non-trivial machines to `M 0 false = some (some 1, Stmt.write w0 .right)`.
3. **Zipper-tape semantics & verified non-halting deciders**: We formalize a fast computable zipper-tape operational semantics (`zstep`, `zmultiStep`, `zstepNoL`, `zstepNoR`) and prove soundness of five certificate leaf deciders (`checkTree_sound`):
   - `halt5`: verifies that a machine with 5 defined transitions halts in $\le 21$ steps regardless of the 6th transition.
   - `cycler`: detects an exact configuration recurrence `zmultiStep m cfg0 (s + p) = some cfg_s` (proving non-halting).
   - `tcyclerR` / `tcyclerL`: detects a translated cycler advancing monotonically into an infinite all-blank half-tape without crossing the shifted boundary (`zstepNoL` / `zstepNoR`).
   - `ctl`: verifies a Closed Tape Language invariant over 13 fixed 2-to-6-state DFAs (`dfaStep`) and 77 deduplicated closure tables (`CTLInv`, `checkCTL_sound`), certifying that the reachable set of zipper configurations is closed under `zstep` and never hits a halting transition.
4. **Kernel-checked TNF certificate (`BB 3 ≤ 21`)**: The 24 normalized 2-transition roots (`cert_0_0` through `cert_1_11`) are verified purely by Lean 4 kernel reduction (`by rfl`, zero `native_decide`), covering 451 branch nodes, 1,320 `halt5` leaves, 526 `cycler` leaves, 1,468 `tcyclerR` leaves, 1,557 `tcyclerL` leaves, and 92 `ctl` leaves. Combining the upper and lower bounds via `le_antisymm` proves `BB 3 = 21`.

## 5. Repository Structure
- `Challenge.lean` — Vendored definitions and the target theorem statement `BusyBeaver.BB_3` with `sorry`.
- `Solution.lean` — Complete pure-Lean proof of `BusyBeaver.BB_3` (`0` `sorry`, `0` `admit`, `0` `native_decide`).
- `comparator.json` — Comparator configuration (6-key whitelist, `definition_names: []`).
- `formalization.yaml` — Machine-readable metadata and provenance.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Build configuration pinned to Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- `LICENSE` — Apache-2.0 license.

## 6. Verification & Axiom Audit
`BusyBeaver.BB_3` depends strictly on the three standard Lean axioms:
```
'BusyBeaver.BB_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` declarations appear in `Solution.lean`.

## 7. Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 8. Comparator Configuration
`comparator.json` checks `BusyBeaver.BB_3` between `Challenge` and `Solution` with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `definition_names = []`, and `enable_nanoda = false`.

## 9. Limitations & Notes
- Only `BusyBeaver.BB_3` is exported and proved here; `BB_4` and higher values are outside scope.
- Vendored Turing machine definitions are kept verbatim from `google-deepmind/formal-conjectures` under Apache-2.0.

## 10. Attribution & AI Disclosure
- Vendored definitions (`PostTuringMachine`, `BusyBeavers`, and the `BusyBeaver.BB_3` statement) are copyright **The Formal Conjectures Authors** under the Apache-2.0 license.
- Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License
Apache-2.0 (see `LICENSE`).
