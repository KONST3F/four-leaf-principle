# The Four-Leaf Principle for Tanglegrams

The specification is [Spec.lean](../lean/FourLeaf/Spec.lean). The mathematical reference is the local research note *Четыре листа на единицу порога* (PROOF.md). The proof obligations below are independent of the number of old optimal layouts.

| Step | Mathematical statement | Lean interface | Responsibility |
|---|---|---|---|
| Model | Restrict both trees, suppress unary vertices, retain inherited pair weights | price_eq_of_prune, unit_price | Integration |
| Minimality | Every proper deletion admits a cheap layout protecting the remaining additions | protects_of_cost_le, principle_of_geometry | Integration |
| Lemma 1 | If every set of at most four additions is protectable with all old labels retained, so is the full set | ProtectionLocality | Protection |
| Lemma 3 | Five ordered marks yield a separated pair in the protected reference | PairSelection, GoodPair | Projection |
| Lemma 2 | Exchange layouts on single deletions to obtain layouts on the full and double deletion with the same total pair multiplicities | PairInteraction, PerPairExchange | Interaction and projection |
| Assembly | The double deletion already pays the old minimum. The full layout cannot pay more | FourLeafPrinciple | Integration |
| Ordinary thresholds | Derive every HasFourLeafExtension, linear witnesses and exact maximum using the original RCritical | ExactMaximum | Integration |
| Fixed free pairs | Start with all endpoints. Integer prices increase by at least one. Combine the ladder with independent quartets | ExactMaximumWithHoles | Integration and construction |

## Proof obligations

The exchange route proves pairwise conservation under the stronger input hypotheses available in the minimality argument. Both inputs protect all surviving additions. The output needs only valid layouts and equality of paired crossing counts coordinate by coordinate. The exchange has now been proved on precisely these inputs. Selection works on traces of actual clades. Noncrossing on six boundary points suffices even for incomplete families. No external solver is part of the logical assumptions.

A layout always belongs to the full tree pair. Restriction filters its two frontiers. Critical.pruned_layouts proves that every genuinely pruned layout arises in this manner. Critical.pruned_crossings identifies the resulting pair set. The empty restriction uses zero cost directly. Weights are functions on finite sets, read only on unordered pairs. The strict positivity condition applies exactly to new pairs in the union.

All rows have been discharged in the public proof chain. See [progress](../docs/progress.md) for build status. Definitions of propositions and implications with open premises do not count as proofs of the public goals.

## Dependency graph

```text
original trees, layouts, pruning, Critical.RCritical
    ├── Spec → Weights → Reduction → principle_of_geometry
    ├── ProtectionTrace + ProtectionRealize + ProtectionPair
    │       + ProtectionCollect + ProtectionPanels + ProtectionGroups → protection_local
    ├── Hexagon → Projection → ProjectionGeometry → separated_of_goodPair
    └── CladeBridge + InteractionExchange + separation → ExchangeBridge → pairInteraction

principle_of_geometry + protection_local + exists_goodPair + pairInteraction
    → fourLeafPrinciple → weighted_extension
                        → hasFourLeafExtension → linear_witness → pruned_witness
                        → exactMaximum (also uses Critical.exists_rCritical_four_mul)
                        → integer_witness → integer_critical_bound
LadderBase + Join + Blocks → exists_withHoles
integer upper bound + ladder and blocks → exactMaximumWithHoles
```

The graph highlights mathematical dependencies. The exact module imports are in the sources. The seven-label regression is a separate branch imported only by Verify. The public statements with explicit binders are in [FourLeaf](../lean/FourLeaf.lean) and [Verify](../lean/Verify.lean). See the [declaration map](../docs/theorems.md) for the role of each result.
