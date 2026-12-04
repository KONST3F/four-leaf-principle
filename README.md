# The Four-Leaf Principle for Tanglegrams and Exact Bounds on Crossing-Critical Obstructions

[Read the paper](paper/main.pdf) · [Main Lean theorems](lean/FourLeaf.lean) · [Paper-to-Lean correspondence](paper/LEAN-CORRESPONDENCE.md)

A binary tanglegram pairs the leaves of two rooted full binary trees by their labels. A layout chooses the order of the children at every fork. A pair of labels crosses when their relative orders disagree. Let $c_w(S)$ be the minimum total crossing weight on the restriction to $S$.

If the price strictly increases after adding a disjoint set $J$ to a retained set $W$, it already increases after adding at most four labels of $J$. This holds for nonnegative real weights with strictly positive weight on pairs involving any new label.

$$
c_w(W\cup J)>c_w(W)
\quad\Longrightarrow\quad
\exists I\subseteq J,\quad |I|\le 4,\quad c_w(W\cup I)>c_w(W).
$$

For integers $r\ge 1$ and $t\ge 0$, let $M(r,t)$ be the largest size of a tanglegram with unit crossing costs and at most $t$ fixed free comparisons, whose price is at least $r$ but falls below $r$ on every proper restriction. The free list is inherited. Write $M(r)=M(r,0)$.

$$
M(r)=4r,\qquad M(r,t)=4r+2t.
$$

The result gives the sharp maximum size in the forbidden induced characterization of tanglegrams with crossing number at most $k$, using $r=k+1$. The question is Problem 1(i) of [Czabarka, Smith and Székely](https://arxiv.org/abs/2007.06091). It sharpens the exponential size bound in [Finite Induced Obstructions for the Tanglegram Crossing Number](https://github.com/KONST3F/critical-tanglegram-finiteness/releases/tag/v1.0.1). The companion result [Bounding the Tangle Crossing Number by Nonplanar Induced Quartets](https://github.com/KONST3F/tanglegram-crossing-bound/releases/tag/v1.0.0) studies a different parameter, the number of nonplanar induced quartets.

## Proof and verification

Let $K$ be a smallest subset of the proposed additions that raises the optimum above $q=c_w(W)$. Suppose $K$ has at least five labels. Deleting any one of them gives a layout of cost $q$ that protects all remaining additions from crossings. Locality gives a reference layout protecting all of $K$. Its cost may exceed $q$.

Noncrossing chords on six boundary points select two deletions. We exchange the two optimal layouts, each of cost $q$, to obtain a full layout and a layout on the double deletion. Their total cost is still $2q$. The double deletion retains $W$ and costs at least $q$, so the full layout costs at most $q$. This contradicts strict growth on $W\cup K$.

Independent quartets attain $4r$. With $t$ fixed free comparisons, replacing one quartet by a ladder gives the additional $2t$ leaves.

- [Weighted model and public statements](lean/FourLeaf/Spec.lean)
- [Proof dependency map](blueprint/README.md)
- [Lean statement and axiom checks](lean/Verify.lean)
- [Build instructions](docs/verification.md) and [verification record](docs/progress.md)
- [LaTeX source](paper/main.tex) and [PDF build instructions](paper/README.md)

Use Lean 4.35.0 with the pinned Mathlib dependencies and Python 3.10 or later. With the dependencies available, run

```sh
cd lean
python verify.py
```

For offline checking, pass an existing pinned package directory to `--packages`. The verifier checks the statements and all 19 requested transitive axiom reports, then runs the built-in fresh kernel replay. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The main results, including the upper bounds and attaining examples, were checked in Lean 4.

## Use of AI and citation

The mathematical proof, its formalization in Lean 4, and the accompanying manuscript were developed using a multi-agent AI system in a human-directed investigation. Independent external peer review is welcome.

Please cite this work by its title and repository URL.

*The Four-Leaf Principle for Tanglegrams and Exact Bounds on Crossing-Critical Obstructions* (2026).  
[github.com/KONST3F/four-leaf-principle](https://github.com/KONST3F/four-leaf-principle)

## License

The original manuscript, figures and documentation are available under CC BY 4.0. The Lean formalization and supporting code are available under Apache 2.0. Upstream material retains its applicable licensing and attribution. [License details and source notices](NOTICE.md)

