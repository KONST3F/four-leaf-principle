# Locality of protection

The target is [FourLeaf.protection_local](../lean/FourLeaf/Protection.lean).
Here `W` is the fixed set of ordinary labels and `J` the set to protect.
For each subset `I` of at most four marks we assume a layout whose crossings
inside `W ∪ I` have both endpoints in `W`. The conclusion makes the same
assertion with all of `J`. The layouts for different tests may be unrelated.

Lean proves [Lemma 2.2 of the manuscript](../paper/main.pdf) by an alternative route.
Both the single-component step and the simultaneous step are obtained by
gluing orders on the rooted hierarchy of marked labels. This avoids any
assumption that marks are absent from nonplanar quartets.

## 1. The common gluing argument

[ProtectionGlue](../lean/FourLeaf/ProtectionGlue.lean) proves
`Glue.exists_agreement`. Its inputs are independently feasible constraints
with observable Boolean coordinates. At any coordinate a constraint can
either be locked or allow a reflection that changes that coordinate while
preserving every other coordinate of at least its size. Two locked constraints
must agree if they agree at all larger coordinates. Processing a largest
remaining coordinate preserves all preceding agreements. Each step removes
one coordinate, so this gives a simultaneous solution.

[ProtectionIntervals](../lean/FourLeaf/ProtectionIntervals.lean),
[ProtectionForks](../lean/FourLeaf/ProtectionForks.lean), and
[ProtectionMerge](../lean/FourLeaf/ProtectionMerge.lean) apply this argument
to a full binary hierarchy A. An order is stored as bits on ordered pairs of
distinct labels. A bit assignment fits a hierarchy if it is skew and every
cluster is an interval in the following sense. Two labels in that cluster
compare identically with any fixed label outside it. The bits across the
children of a fork are then fixed by one comparison. There is no independent
transitivity assumption. Realizability is proved separately on actual trees.

The coordinates are the nonsingleton clusters of A, ranked by cardinality.
A reflection of V complements comparisons internal to V. It preserves all
interval requirements for clusters nested with or disjoint from V. It cannot
change any other fork reading of at least the same size.

## 2. A family of trees on the same labels

[ProtectionColours](../lean/FourLeaf/ProtectionColours.lean) proves a
simultaneous separation lemma. Given three nonconstant binary splits of V,
take a pair separated by the first two. If the third fails, choose a point of
the opposite third colour. Either it forms a suitable pair with one of the
original points, or the three splits isolate three different singletons on
this triple. The latter would require three adjacencies in a linear order.

[ProtectionWitness](../lean/FourLeaf/ProtectionWitness.lean) and
[ProtectionFamily](../lean/FourLeaf/ProtectionFamily.lean) prove
`family_merge`. Fix a base tree A. Each partner B has a common order with A
by the ordinary two-tree quartet criterion. At V, B is locked exactly when
it lacks V. Otherwise both orders can be reflected within V.

For partners B and C locked at V, choose two marks separated simultaneously
by the split at V in A and by the spanning splits in B and C. In each partner
choose an additional label under its spanning fork but outside V, preferably
in the sibling S of V in A. Together with a sibling representative this
determines the parity between V and its parent, by interval identities on at
most four labels (`witness_formula`). Both witnesses can be tested at once
if one lies in S or if the partners share an outside witness. If neither
holds, a mark in V, a mark in S and the two outside witnesses would require
three neighbours of the first mark. This is impossible by local agreement.
Consequently the parity is compatible, which discharges the locked case.

The pairwise base is proved by [ProtectionPair](../lean/FourLeaf/ProtectionPair.lean).
The two finite hierarchies are realized as ordinary trees. The previously
proved threshold-one witness for actual tanglegrams supplies the base case.

## 3. Lifting marks by one extra label

[ProtectionLift](../lean/FourLeaf/ProtectionLift.lean) studies a hierarchy
on the marks enlarged by a single label g. Each marked cluster V lifts to V
or to V together with g, possibly both. If V itself is missing, g must enter
one child of V. If the enlarged V is missing, g joins the sibling or lies
outside the parent. These alternatives follow by splitting a parent with
three disjoint pieces into exactly two children.

[ProtectionDelta](../lean/FourLeaf/ProtectionDelta.lean) and
[ProtectionShared](../lean/FourLeaf/ProtectionShared.lean) compare two
admissible orders by their bitwise difference. This difference is symmetric,
and it inherits the interval equalities. Suppose V is common to the two
marked trees A and B. A group of single-leaf extensions is locked at V only
if one extension lacks V and another lacks its enlarged version. Either
extension may come from either tree.

Choose a,b below V separated in both trees. Choose sibling representatives
c,d in the two trees, using the same representative if possible. Write Δ for
the difference of the two orders. The extension missing V and the one missing
its enlargement together force

$$\Delta(a,b)=\Delta(a,g)=\Delta(a,c).$$

For the first equality use the enlarged child and the interval V in the
other extension. For the second use the sibling or parent alternative and
the enlarged V. If that argument uses d, the equality transfers to c since
disjoint siblings lie on opposite sides of V in both orders.

[ProtectionPackages](../lean/FourLeaf/ProtectionPackages.lean) applies
this identity to each of two locked groups. Compare each group's full order
with its order in the local test on a,b,c,d. The local test agrees between
groups on the marks. The full orders agree at the parent by the descending
induction. The identity therefore forces their full orders to agree at V.
A noncommon V uses the preceding family argument. If V is unlocked, a
common lift can be reflected within that group. This proves `Package.merge`.

## 4. Returning to layouts

[ProtectionInterfaces](../lean/FourLeaf/ProtectionInterfaces.lean) defines
frames (injective names for selected leaves in an actual tree) and panels
(the common comparisons within one group).
[ProtectionTrace](../lean/FourLeaf/ProtectionTrace.lean) and
[ProtectionRealize](../lean/FourLeaf/ProtectionRealize.lean) connect frame
hierarchies to actual orders by proving the lift and realization properties.

[ProtectionGroups](../lean/FourLeaf/ProtectionGroups.lean) identifies two
ordinary labels if they compare identically against every retained mark in
every successful test, over all subsets of J with W retained. This grouping
is formed once for the entire set J. In particular it identifies any two
ordinary labels sharing a branch with no marked descendants on either side.
The equivalence may be coarser than the grouping by connected components
used in the geometric proof. Conversely, on the full marked set the
single-label orders may be assembled one fork at a time. A fork separating
two marks has its bit determined by the common marked order. For a fork
separating marks from an ordinary-only branch, all relevant leaves in that
branch belong to the same group. Hence its comparisons specify just one
consistent bit. The reverse implication is needed only on the full set J.

[ProtectionCollect](../lean/FourLeaf/ProtectionCollect.lean) uses the family
argument inside each group and the second gluing argument between groups.
[ProtectionPanels](../lean/FourLeaf/ProtectionPanels.lean) instantiates the
frames by keeping the marked labels and renaming g to the particular ordinary
leaf under consideration. All requirements of the intermediate `Traces`
interface are supplied by proofs at the entry point. If W is empty, use the
two-frame criterion directly. Otherwise even a member of W can serve as the
auxiliary name, because g need only be outside J.

