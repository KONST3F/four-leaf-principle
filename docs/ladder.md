# Sharpness with free comparisons

The construction is the ladder in the mathematical proof. Lean verifies it by an induction on terminal comparisons. This avoids enumerating the cycles of a multigraph and proves the required deletion statements at the same time.

## Growing the pair of trees

[LadderFrame.lean](../lean/FourLeaf/LadderFrame.lean) uses labels from 0 through n+1. Write a = n and b = n+1. A frame consists of the trees (U,a) and (V,b). Their root exchange bits p and q agree exactly when the terminal pair ab crosses.

Add fresh labels c = n+2 and d = n+3, make ab free and take

* the left tree ((U,(a,d)),c),
* the right tree (((V,c),b),d).

Every orientation extends an old one with four independent bits. Write f and g for the new root bits, h for the cherry (a,d), and i for the fork (V,c). All old comparison outcomes persist. For an old label x, the comparison xc agrees exactly when f equals i if x differs from b, and exactly when f differs from q if x equals b. The comparison xd agrees exactly when g equals p if x differs from a, and exactly when g equals h if x equals a.

## Induction invariant

[LadderSignal.lean](../lean/FourLeaf/LadderSignal.lean) imposes agreement on all paid pairs except the terminal pair. This is attainable, and it forces a bit s on the terminal pair. For each label other than b, ignoring pairs touching that label allows the opposite terminal bit.

At the next stage, agreement on bc and bd forces f to differ from q and g to equal p. Thus the forced terminal bit toggles. Choosing i = f and h = g realizes the extension and propagates every old repair. For a repair at b or c, extend the original witness with f = i = q and g = h = p. The sole additional nonterminal violation is then bc, which disappears with either deletion. No repair at d is required by the invariant.

[LadderSeed.lean](../lean/FourLeaf/LadderSeed.lean) verifies both possible initial signs on four labels by kernel computation. The initial left tree is (((0,3),1),2). The right tree is (((2,0),1),3) for sign one and (((1,2),0),3) for sign zero.

## Returning to actual costs

[LadderBase.lean](../lean/FourLeaf/LadderBase.lean) converts the orientation invariant to the original layout and real-weight definitions. Choose the initial sign so the final sign is one. Every layout has a paid crossing and one layout pays only for the terminal pair. Any strict restriction omits a label. If it omits b, the terminal violation disappears directly. Otherwise use a repair at a missing label. This proves `FourLeaf.exists_ladder`, including the exact label range, cost, hole budget and strict minimality.
