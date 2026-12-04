# Statement and proof map

Lemma numbers refer to the [manuscript](../paper/main.pdf). Lean names below are relative to `FourLeaf` except for those beginning with `Tanglegrams` or `Critical`. [Spec](../lean/FourLeaf/Spec.lean) fixes the definitions independently of the proof modules. [Public theorems](../lean/FourLeaf.lean) closes the intermediate hypotheses. See also the [internal review of the statements](statement-review.md).

| Mathematical claim | Checked declaration | Source |
|---|---|---|
| A legal layout is a pair of frontiers of full binary trees on the same distinct labels | `Tanglegrams.Tanglegram`, `Tanglegrams.Tanglegram.layouts`, `Tanglegrams.Tanglegram.crossings` | [Model](../lean/Tanglegrams/Model.lean) |
| Restricting layouts gives exactly the pruned frontiers and crossings | `Critical.pruned_layouts`, `Critical.pruned_crossings` | [CriticalBound](../lean/Critical/CriticalBound.lean) |
| The weighted minimum is attained and agrees with pruning. Unit cost recovers the ordinary minimum | `exists_price_layout`, `price_eq_of_prune`, `unit_price` | [Weights](../lean/FourLeaf/Weights.lean) |
| An old optimum leaves no budget for a positive new crossing | `protects_of_cost_le` | [Weights](../lean/FourLeaf/Weights.lean) |
| Lemma 2.2, protection with all old labels retained | `protection_local` | [Protection](../lean/FourLeaf/Protection.lean), [proof guide](protection.md) |
| Lemma 3.1, selection from five marks, including incomplete chord families | `Hexagon.exists_good`, `exists_goodPair`, `Interaction.separated_of_goodPair` | [finite proof](../lean/FourLeaf/Hexagon.lean), [projection](hexagon.md) |
| Clade coordinates describe exactly the changes possible from a genuine layout | `Interaction.clade_bridge` | [CladeBridge](../lean/FourLeaf/CladeBridge.lean) |
| Lemma 4.1, exchange for two protected inputs | `Interaction.exchange_coefficients`, `Interaction.pairInteraction` | [algebra](interaction.md), [return to layouts](../lean/FourLeaf/ExchangeBridge.lean) |
| Minimality contradiction and weighted growth | `principle_of_geometry`, `fourLeafPrinciple`, `weighted_extension` | [Reduction](../lean/FourLeaf/Reduction.lean), [public theorems](../lean/FourLeaf.lean) |
| Ordinary threshold witness and exact maximum, using the original criticality predicate | `hasFourLeafExtension`, `linear_witness`, `pruned_witness`, `unit_critical_iff`, `exactMaximum` | [public theorems](../lean/FourLeaf.lean), [old induction](../lean/Critical/ExtensionBounds.lean), [old lower bound](../lean/Critical/LowerBound.lean) |
| Natural-valued costs with positive costs outside at most t fixed pairs | `integer_witness`, `integer_critical_bound` | [Threshold](../lean/FourLeaf/Threshold.lean), [public theorems](../lean/FourLeaf.lean) |
| Price-one ladder and drop on every strict restriction | `exists_ladder` | [construction guide](ladder.md), [LadderBase](../lean/FourLeaf/LadderBase.lean) |
| Independent blocks add on every restriction, including partial blocks | `join_price`, `weighted_join_critical` | [Join](../lean/FourLeaf/Join.lean), [Blocks](../lean/FourLeaf/Blocks.lean) |
| Attainment and exact maximum with inherited holes | `exists_withHoles`, `exactMaximumWithHoles` | [Ladder](../lean/FourLeaf/Ladder.lean), [public theorems](../lean/FourLeaf.lean) |

## Why the exchange suffices

Take a smallest raising addition K of size at least five. Every proper subset admits a layout costing at most the old optimum. Strict positivity implies protection of every retained new label. Locality gives a reference protecting K, with no cost guarantee. Select y and z using that reference. The two cheap layouts on single deletions each protect every surviving new label. The exchange supplies a full layout and a double-deletion layout with the same total crossing multiplicity for each pair. Thus their combined weighted cost is unchanged, even for unequal real weights. The double deletion contains the old labels, so already costs at least the old optimum. The full layout would therefore cost at most that optimum, a contradiction.

Lemma 4.1 requires each input to protect every mark surviving its own deletion. Protection of only the marks common to both deletions would be a weaker hypothesis and is outside the claim. The proof of Theorem 1.1 supplies the required protection by minimality. It needs no uniqueness of the optima or cost bound on the reference layout.

## Threshold interpretation

A fixed zero list is inherited by retaining only comparisons whose endpoints survive. To prove the integer bound, start with its endpoint set and use integrality at each strict increase. Real-valued weights need no discreteness in the growth theorem itself. The empty restriction has zero cost. The upper bound assumes cost at least the threshold. The lower examples attain the threshold exactly. The theorem concerns the size of minimal restrictions, independently of the number of nonplanar quartets.
