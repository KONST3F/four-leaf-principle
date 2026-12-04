# Choosing two deletions

The Lean proof of [Lemma 3.1 in the manuscript](../paper/main.pdf) uses clades before pruning. It works directly with the sets of possible lifts of a reduced clade. This avoids constructing an embedded polygon, completing partial triangulations, or assigning coordinates to attachment points.

## The finite implication

[Hexagon.lean](../lean/FourLeaf/Hexagon.lean) proves `FourLeaf.Hexagon.exists_good`. Number the five marks in increasing reference order from 0 through 4. A chord with endpoints a and b represents a half-open interval of indices from a through b−1. Either family may omit any chords. In each family, the only hypotheses exclude interleaving endpoint pairs.

Take two nonadjacent sides i and j. The four possible connecting chords use one endpoint of each side. Call the pair good if some endpoint is unused in the union of the two families, or no endpoint is used by both families. The second alternative includes an empty family of connectors on either side.

For a bad pair every endpoint is used and at least one is shared. The proof instantiates this condition at **only four pairs**, with starting indices (0,2), (0,3), (1,4), (2,4). Their conjunction contradicts the fifteen noncrossing clauses in each family. Lean's propositional reasoning produces a proof checked by the kernel. There are no external tables. The implication applies directly to incomplete families, so no completion argument is needed.

## Actual trees

[ProjectionSpec.lean](../lean/FourLeaf/ProjectionSpec.lean) defines the interface. After forgetting y and z, let B consist of the remaining marks strictly between them. A lift is an actual clade whose intersection with the remaining marks is B. In [Projection.lean](../lean/FourLeaf/Projection.lean), choose five marks in reference order. Record each clade whose trace on those five marks is an interval. Laminarity excludes interleaved endpoints. Every lift has exactly the strict intermediate samples, plus whichever of y and z belong to it. Consequently every lift is recorded, even when the original reference order is arbitrary. This proves `exists_goodPair_of_subset` and its protected-layout specialization `exists_goodPair`.

An unused endpoint fixes membership of one label across all lifts. If no endpoint is shared, each left lift disagrees with each right lift on membership of both labels. This says exactly what is needed about which sides of the reduced split can contain the selected labels.

## The bridge to exchange

[ProjectionIntervals.lean](../lean/FourLeaf/ProjectionIntervals.lean) transfers interval convexity to the reference order whenever both comparisons involve marks. [ProjectionGeometry.lean](../lean/FourLeaf/ProjectionGeometry.lean) proves `Interaction.separated_of_goodPair`.

* For an empty trace, any intervening mark separates y and z. A clade missing this mark cannot contain retained labels on both sides of it.
* Suppose that a nonempty common trace admits both membership values for each selected label among its lifts. A trace label outside the intervening interval would force an intervening mark into the trace, then force one selected label into every lift. Conversely every intervening mark must be in the trace by convexity, using a lift containing y or one containing z. Thus the trace equals B.
* The fixed-membership alternatives are now excluded. Each selected label is uniformly inside on one side and uniformly outside on the other. Every retained label x is uniform on at least one side. For example, fix d in B. If x precedes y, all lifts excluding y must exclude x. If x is between y and d, all lifts containing y also contain x. The other two positions use z.

This last result supplies the entire geometric condition required by the exchange proof for genuine clades.
