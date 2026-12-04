import Tanglegrams.SplitTree

/-! # The geometric condition on two deletions, expressed using actual clades -/

namespace FourLeaf

open Tanglegrams

/-- Marks strictly between two candidate labels, in reference order. -/
def betweenMarks (J : Finset Nat) (l : Tanglegram.Layout) (y z : Nat) : Finset Nat :=
  J.filter fun a => l.1.idxOf y < l.1.idxOf a ∧ l.1.idxOf a < l.1.idxOf z

/-- A clade inducing the interval between y and z when these two marks are forgotten. -/
def IsLift (t : PlaneTree) (J : Finset Nat) (l : Tanglegram.Layout)
    (y z : Nat) (C : Finset Nat) : Prop :=
  C ∈ t.clades ∧ C ∩ (J \ {y, z}) = betweenMarks J l y z

/-- All lifts in the union of the two trees put x on one fixed side. -/
def FixedSide (T : Tanglegram) (J : Finset Nat) (l : Tanglegram.Layout)
    (y z x : Nat) : Prop :=
  ∃ b : Prop, ∀ C, IsLift T.left J l y z C ∨ IsLift T.right J l y z C → (x ∈ C ↔ b)

/-- Every left lift disagrees with every right lift on both labels.
This includes the case in which at least one side has no lift. -/
def OppositeSides (T : Tanglegram) (J : Finset Nat) (l : Tanglegram.Layout)
    (y z : Nat) : Prop :=
  ∀ C E, IsLift T.left J l y z C → IsLift T.right J l y z E →
    (y ∈ C ↔ y ∉ E) ∧ (z ∈ C ↔ z ∉ E)

/-- Distinct reference gaps with controlled behaviour on a possible shared edge. -/
def GoodPair (T : Tanglegram) (J : Finset Nat) (l : Tanglegram.Layout)
    (y z : Nat) : Prop :=
  l.1.idxOf y < l.1.idxOf z ∧ (betweenMarks J l y z).Nonempty ∧
    (FixedSide T J l y z y ∨ FixedSide T J l y z z ∨ OppositeSides T J l y z)

end FourLeaf
