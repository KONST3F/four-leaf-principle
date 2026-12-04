import FourLeaf.Reduction

/-! # Why the geometric condition on the exchanged pair matters

The two chosen leaves have a mark strictly between them in a layout protecting
all five marks. Each single deletion admits a crossing-free order. The full
input already has a nonplanar quartet. All finite tests below reduce in Lean.
-/

namespace FourLeaf.Seven

open Tanglegrams Tanglegrams.PlaneTree Critical Critical.TreeBridge

def exampleTree : Tanglegram where
  left := fork (fork (leaf 0) (fork (leaf 1) (fork (fork (leaf 2)
    (fork (leaf 3) (leaf 5))) (leaf 6)))) (leaf 4)
  right := fork (fork (fork (leaf 0) (leaf 1)) (leaf 2))
    (fork (fork (leaf 3) (leaf 6)) (fork (leaf 5) (leaf 4)))
  leftNodup := by decide
  rightNodup := by decide
  sameLabels := by decide

def old : Finset Nat := {5,6}

def marks : Finset Nat := {0,1,2,3,4}

def reference : Tanglegram.Layout := ([0,1,2,3,5,6,4],[0,1,2,3,6,5,4])

private def withoutTwo : Tanglegram.Layout := ([0,1,6,2,3,5,4],[0,1,2,6,3,5,4])

private def withoutFour : Tanglegram.Layout := ([0,1,2,5,3,6,4],[0,1,2,5,4,3,6])

private def quartet : Tanglegram where
  left := fork (fork (fork (leaf 2) (leaf 5)) (leaf 6)) (leaf 4)
  right := fork (leaf 2) (fork (leaf 6) (fork (leaf 5) (leaf 4)))
  leftNodup := by decide
  rightNodup := by decide
  sameLabels := by decide

private theorem positive : 0 < crossingNumberOn exampleTree (old ∪ marks) := by
  have low : 0 < quartet.crossingNumber := by decide +kernel
  have h := crossingNumberOn_eq_of_prune exampleTree quartet {2,4,5,6}
    (by decide +kernel) (by decide +kernel)
  exact lt_of_lt_of_le (h.symm ▸ low)
    (crossingNumberOn_mono exampleTree (show ({2,4,5,6} : Finset Nat) ⊆ old ∪ marks by decide))

private theorem layout (T : Tanglegram) (u : Tanglegram.Layout)
    (l : Orientation T.left) (r : Orientation T.right) (e : u = layoutOf T l r) :
    u ∈ T.layouts := e.symm ▸ layoutOf_mem T l r

private def lbits (s t : Bool) : Orientation exampleTree.left :=
  (false,(false,(),(false,(),(s,(false,(),(t,(),())),()))),())

private def rbits (s t : Bool) : Orientation exampleTree.right :=
  (false,(false,(false,(),()),()),(s,(t,(),()),(false,(),())))

-- Elaboration of membership in the concrete product of frontier sets is deep.
set_option maxRecDepth 8192 in
private theorem not_exchange : ¬ Exchange exampleTree (fun _ => 1) old marks 2 4 := by
  have ha : withoutTwo ∈ exampleTree.layouts :=
    layout exampleTree withoutTwo (lbits true false) (rbits false true) rfl
  have hb : withoutFour ∈ exampleTree.layouts :=
    layout exampleTree withoutFour (lbits false true) (rbits true false) rfl
  have za : crossingsOn exampleTree (old ∪ marks.erase 2) withoutTwo = ∅ := by decide +kernel
  have zb : crossingsOn exampleTree (old ∪ marks.erase 4) withoutFour = ∅ := by decide +kernel
  intro ex
  obtain ⟨c,hc,d,_,h⟩ := ex withoutTwo ha (by intro p hp; simp [za] at hp)
    withoutFour hb (by intro p hp; simp [zb] at hp)
  have pos := positive.trans_le (crossingNumberOn_le exampleTree (old ∪ marks) hc)
  simp only [cost,za,zb,Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_empty,
    Nat.cast_zero, add_zero] at h
  have hp : (0 : ℝ) < (crossingsOn exampleTree (old ∪ marks) c).card :=
    Nat.cast_pos.mpr pos
  exact (not_lt_of_ge h) (add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
/-- Merely requiring two nonconsecutive marks does not suffice, even with
unit weights and a reference protecting all five marks. -/
theorem seven_leaf_regression :
    exampleTree.labels.card = 7 ∧ old ⊆ exampleTree.labels ∧ marks ⊆ exampleTree.labels ∧
    Disjoint old marks ∧ marks.card = 5 ∧ reference ∈ exampleTree.layouts ∧
    Protects exampleTree old marks reference ∧ 2 ∈ marks ∧ 4 ∈ marks ∧
    reference.1.idxOf 2 < reference.1.idxOf 4 ∧ (betweenMarks marks reference 2 4).Nonempty ∧
    ¬ Exchange exampleTree (fun _ => 1) old marks 2 4 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,
    layout exampleTree Seven.reference (lbits false false) (rbits false false) rfl,?_,
    by decide,by decide,by decide,by decide,not_exchange⟩
  have e : crossingsOn exampleTree (old ∪ marks) reference = {old} := by decide +kernel
  intro p hp
  rw [e,Finset.mem_singleton] at hp
  exact hp.symm ▸ Finset.Subset.refl old

end FourLeaf.Seven
