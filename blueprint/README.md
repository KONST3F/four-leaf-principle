# Proof of the four-leaf principle

The [manuscript](../paper/main.pdf) proves that whenever adding labels strictly raises the minimum crossing cost, at most four of those labels already raise it. Weights may be nonnegative reals. Every pair involving an added label in the restriction must have strictly positive weight.

The [specification](../lean/FourLeaf/Spec.lean) gives the precise hypotheses. The [paper-to-Lean correspondence](../paper/LEAN-CORRESPONDENCE.md) follows the numbering in the manuscript. The [declaration map](../docs/theorems.md) links to the proof modules.

## Why four labels suffice

Fix the retained set `W` and take a smallest set `K` of additions that raises its optimum `q`. Suppose `K` has at least five labels.

| Step in the manuscript | Argument | Lean declaration |
|---|---|---|
| Minimality in Theorem 1.1 | Keeping all of `W` and any proper subset of `K` gives optimum `q`. A layout attaining it has no crossing involving a retained addition, by strict positivity. We call these additions protected. | [protects_of_cost_le](../lean/FourLeaf/Weights.lean) and [principle_of_geometry](../lean/FourLeaf/Reduction.lean) |
| Lemma 2.2, protection | Every test on at most four additions succeeds. By locality, a single reference layout protects all of `K`. Its cost may exceed `q`. | [protection_local](../lean/FourLeaf/Protection.lean) |
| Lemma 3.1, selection | Five ordered marks in the reference give two marks whose deletions satisfy the separation conditions for exchange. | [exists_goodPair](../lean/FourLeaf/Projection.lean) and [Interaction.separated_of_goodPair](../lean/FourLeaf/ProjectionGeometry.lean) |
| Lemma 4.1, exchange | Take an optimum on each of the two single deletions. Exchange gives layouts on the full set and the double deletion, preserving the total crossing multiplicity of each pair. | [Interaction.pairInteraction](../lean/FourLeaf/ExchangeBridge.lean) |
| Conclusion of Theorem 1.1 | The two outputs cost `2q` in total. The double deletion retains `W` and costs at least `q`. The full layout costs at most `q`, contradicting the choice of `K`. | [fourLeafPrinciple](../lean/FourLeaf.lean) |

The layouts on restrictions can be represented by full layouts with only surviving pairs charged. The equalities `Critical.pruned_layouts` and `Critical.pruned_crossings` in [CriticalBound](../lean/Critical/CriticalBound.lean) justify this representation. The empty restriction costs zero.

## From growth to the exact maxima

For a positive integer threshold `r`, each strict increase at unit cost gains at least one. Starting with the empty set therefore gives a witness on at most `4r` labels. Independent nonplanar quartets attain the bound.

With at most `t` fixed free pairs, start with all their endpoints. There are at most `2t` such labels. Every later addition has positive weight on its new pairs. The same argument gives at most `4r + 2t` labels, even for nonnegative integer weights positive outside the list. A [ladder](../docs/ladder.md) and independent quartets attain this size with unit weights outside the free list.

## Main proof dependencies

The diagram groups the main implications by conclusion and omits intermediate arguments. Names are relative to `FourLeaf` unless they begin with `Critical`. The [public declarations](../lean/FourLeaf.lean) give the full statements.

```text
principle_of_geometry + exists_goodPair + Interaction.pairInteraction
    → Interaction.principle_of_protection
Interaction.principle_of_protection + protection_local
    → fourLeafPrinciple

fourLeafPrinciple
    ├── weighted_extension
    ├── extensions_of_principle → hasFourLeafExtension → linear_witness → pruned_witness
    ├── exactMaximum_of_principle → exactMaximum
    ├── integral_witness → integer_witness
    └── integral_critical_bound → integer_critical_bound

exists_ladder + blocks_of_ladder → exists_withHoles
fourLeafPrinciple + exists_ladder
    → exactHoles_of_principle_ladder → exactMaximumWithHoles
```

The ordinary maximum uses the earlier lower bound `Critical.exists_rCritical_four_mul`. The free-pair maximum combines `holes_upper` with `blocks_of_ladder` in [Blocks](../lean/FourLeaf/Blocks.lean). The [seven-label example](../lean/FourLeaf/Seven.lean) explains why the selection step matters. It is checked separately in [Verify](../lean/Verify.lean).

See the [verification instructions](../docs/verification.md) and the [record of checks](../docs/progress.md).
