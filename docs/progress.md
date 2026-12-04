# Verification journal

## Integration

The project uses Lean 4.35.0. The [specification](../lean/FourLeaf/Spec.lean) was compiled independently before the main proof. Its normalized source digest was recorded before final integration. The definitions import the earlier critical model and real arithmetic. No proof of the principle occurs upstream of its statement.

1. Attainment, monotonicity, restriction to actual pruned trees and the unit-weight identity compiled. The first integration theorem exposed protection, pair selection and exchange as explicit hypotheses.
2. Kernel-checked selection was reduced to a noncrossing implication on six positions. The actual clade geometry discharges the separation condition. Coefficient exchange and both directions of the layout bridge then discharged the entire interaction hypothesis.
3. Independent-block addition and the signed ladder induction gave attainment at every threshold and hole budget. The threshold induction handles arbitrary natural costs outside the free list.
4. The final missing hypothesis was locality of protection. The two stages of hierarchy gluing, frame realization, pairwise compatibility and assembly into real orientations supply it for every input.
5. The public declarations now have no outstanding geometric or computational assumptions. The [statement review](statement-review.md) checks their interpretation. The [proof map](theorems.md) links the manuscript to the corresponding formal arguments.

## Execution

The working Lake build including Verify passed. The nineteen transitive axiom queries each returned exactly `propext`, `Classical.choice`, `Quot.sound`. The independent finite check found protected minima 1, 0, 0, 0, in the order full, delete 2, delete 4, delete both. The stronger negative statement is checked in Lean as well.

A second build started from a copy with no project build directory. All 72 Lean files were built from source, comprising 46 FourLeaf modules, 18 Critical modules, seven Tanglegrams modules and Verify. The 25 imported project modules match their originals byte for byte. The clean build repeated the [19 axiom queries](axioms.txt) and all expanded type checks. There were eleven warnings about legacy imports from module-system libraries, all in unmodified upstream files. No newly written module produced a warning.

The final check ran the bundled `leanchecker --fresh -v Verify` under Lake. It succeeded. The driver first checked that every local module belongs to the transitive imports of Verify (including Verify itself). Fresh replay takes the imported constants and submits them to an initially empty Lean kernel environment. Thus this run covers the mathematical proofs, their imports and the seven-label negative control. The Python control ran again after replay and returned the same four minima. The complete offline verification command exited successfully.

The run used the local Lean 4.35.0 toolchain and cached dependency binaries. The offline source check covered 10,268 files in nine dependencies. Both earlier manifests have the same dependency entries. Rebuilding the dependency toolchain itself and testing a network installation were outside this run.

Lean Comparator was unavailable locally. The alternative checks use the retained specification digest, explicit expanded statements in Verify, hashes of the original model modules, an internal review of the mathematical meaning of the statements and the built-in Lean kernel. They do not provide the independent two-environment comparison performed by that tool. The original projects and their release artifacts are unchanged.
