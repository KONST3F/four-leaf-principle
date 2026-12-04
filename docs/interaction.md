# Exchange by traces of clades

This guide follows the clade argument in [Lemma 4.1 of the manuscript](../paper/main.pdf). The two input layouts must each protect all marks surviving their respective deletion. The exchange preserves the sum of crossing indicators for each pair as an integer.

## Coordinates

Fix a reference layout protecting all new labels. Write $W$ for the old labels, $y,z$ for the two chosen leaves and $D$ for the remaining marks. Write $\mathcal C$ for the union of the families of clades. By [CladeBridge](../lean/FourLeaf/CladeBridge.lean) a change of crossing indicators relative to the reference has the form

$$m_f(a,b)=\sum_{C\in\mathcal C,\ a,b\in C}f(C)\quad\text{in }\mathbb F_2.$$

Every assignment of coefficients can be realized. Reversing a whole clade toggles all pairs inside it. Reversals generate individual fork flips by cancelling the reversals on both children.

Write $m_{f,B}(K)$ for the part of the sum from clades containing $K$ whose trace $C\cap D$ equals $B$. Such clades are called lifts of $B$. Here $K$ may also be empty or a singleton.

## Separation

Consider the first input, which protects $D\cup\lbrace{}y\rbrace{}$. The other input protects $D\cup\lbrace{}z\rbrace{}$.

1. For $B\subseteq D$ of size at least two, $m_{f,B}(\varnothing)=0$. Choose a pair in $B$ separated by both top splits of the restrictions to $B$. Two nonconstant bipartitions always separate some pair simultaneously. Every clade containing both marks contains $B$. The total change is zero by protection. Descending induction removes the terms of larger traces.
2. For $x\in W\cup\lbrace{}y\rbrace{}$ and nonempty $B$, $m_{f,B}(\lbrace{}x\rbrace{})=0$. If all lifts contain $x$, step 1 applies. A singleton trace cannot have this property since the singleton itself is a clade. Otherwise choose a lift missing $x$. On that side every clade containing $x$ and meeting $B$ contains $B$ by nesting. On the other side the clades containing $x$ but missing some part of $B$ form a chain. Choose $b\in B$ outside the largest such clade, or any $b$ if there is none. Every clade containing $x,b$ contains $B$. Repeat descending induction using protection of $b$.
3. For $a,b\in W\cup\lbrace{}y\rbrace{}$ a nonzero contribution to the pair at nonempty trace $B$ requires a lift containing $a$ but missing $b$, and another with the opposite pattern. Otherwise the sum equals a singleton sum. These lifts lie in opposite trees since lifts of a nonempty trace in one tree are nested. On each side every clade containing both $a,b$ contains that side's lift. Thus $B$ is contained in the trace of every clade carrying this pair.

At most one trace can therefore contribute to a pair. It is determined by the trees and endpoints alone, even across different coefficient vectors. The empty trace is included since it is contained in all traces. Protection of pairs involving $y$ holds separately at every trace. Pairs with a mark in $D$ have this property directly by steps 1 and 2.

See [InteractionTrace](../lean/FourLeaf/InteractionTrace.lean), [InteractionSupport](../lean/FourLeaf/InteractionSupport.lean) and [InteractionExchange](../lean/FourLeaf/InteractionExchange.lean).

## Restoring both leaves

Write $g$ for the second input coefficients. Construct coefficients $c$ for the full layout.

* If $z$ has constant membership in all lifts of a nonempty trace, take $f$ there. Restoring $z$ changes no comparisons involving it at that trace. If outside, it is absent from the sum. If inside, the sums reduce to singleton sums or the total coefficient, and the trace has at least two marks. Exchange roles for uniform $y$.
* If neither is uniform, set coefficients to zero there. If one tree lacks lifts, step 3 shows no old pair changes. Otherwise the geometric condition in [InteractionSpec](../lean/FourLeaf/InteractionSpec.lean) says that $y$ is inside all lifts of one tree and outside all lifts of the other, and the same holds for $z$. Also each old label has constant membership on at least one side. The trace has at least two marks. By steps 1 and 2 for $y$, the total coefficient of $f$ vanishes on each side separately. The singleton sum for each old leaf vanishes first on its constant side and then on the other by step 2. Nestedness gives zero on every pair separately on each side. For $g$ use $z$.
* For the empty trace, a mark between $y,z$ places the retained contents of each such clade entirely to one side of it in the reference order. Take $f$ on the side of $y$ and $g$ on the other.

Every trace now preserves protection, and each old pair receives a contribution from one input. Step 3 shows that the **total** change on each old pair agrees with one input. This proves `FourLeaf.Interaction.exchange_coefficients`. The complementary coefficients $f+g-c$ on the double deletion give the other input change on every old pair. Both vectors give actual layouts. Protected pairs vanish wherever retained. Therefore the integer sum of the two crossing indicators is conserved for every pair. Multiplying by weights and summing yields the cost comparison.

[ProjectionGeometry](../lean/FourLeaf/ProjectionGeometry.lean) supplies the geometric condition for the chosen pair. [ExchangeBridge](../lean/FourLeaf/ExchangeBridge.lean) connects the coefficient statement to layouts. No unrestricted claim for an arbitrary nonadjacent pair follows.
