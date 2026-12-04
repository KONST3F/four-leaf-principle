import FourLeaf.Spec
import FourLeaf.ProjectionSpec

/-! # Interface for exchanging two protected layouts -/

namespace FourLeaf

open Tanglegrams Critical

/-- Exchange preserves the sum of the two incidence vectors over the integers. -/
def PerPairExchange (T : Tanglegram) (W J : Finset Nat) (y z : Nat) : Prop :=
  ∀ a ∈ T.layouts, Protects T W (J.erase y) a →
    ∀ b ∈ T.layouts, Protects T W (J.erase z) b →
      ∃ c ∈ T.layouts, ∃ d ∈ T.layouts, ∀ p : Finset Nat,
        (if p ∈ crossingsOn T (W ∪ J) c then 1 else 0 : Nat) +
          (if p ∈ crossingsOn T (W ∪ (J.erase y).erase z) d then 1 else 0) =
        (if p ∈ crossingsOn T (W ∪ J.erase y) a then 1 else 0) +
          (if p ∈ crossingsOn T (W ∪ J.erase z) b then 1 else 0)

namespace Interaction

/-- A class of clades with the same nonempty trace. -/
def lifts (t : PlaneTree) (D B : Finset Nat) : Finset (Finset Nat) :=
  t.clades.filter fun C => C ∩ D = B

def Uniform (S : Finset (Finset Nat)) (x : Nat) : Prop :=
  (∀ C ∈ S, x ∈ C) ∨ (∀ C ∈ S, x ∉ C)

def Straddles (L R : Finset (Finset Nat)) (x : Nat) : Prop :=
  ((∀ C ∈ L, x ∈ C) ∧ (∀ C ∈ R, x ∉ C)) ∨
  ((∀ C ∈ R, x ∈ C) ∧ (∀ C ∈ L, x ∉ C))

/-- The only geometric information needed by the exchange argument. -/
structure Separated (T : Tanglegram) (W D : Finset Nat) (y z : Nat) : Prop where
  empty : ∃ g : Nat → Bool, g y ≠ g z ∧
    ∀ C ∈ T.left.clades ∪ T.right.clades, C ∩ D = ∅ →
      ∀ a ∈ C, a ∈ insert y (insert z (W ∪ D)) →
        ∀ b ∈ C, b ∈ insert y (insert z (W ∪ D)) → g a = g b
  common : ∀ B : Finset Nat, B.Nonempty →
    let L := lifts T.left D B
    let R := lifts T.right D B
    L.Nonempty → R.Nonempty →
      Uniform (L ∪ R) y ∨ Uniform (L ∪ R) z ∨
        (Straddles L R y ∧ Straddles L R z ∧
          ∀ x ∈ W ∪ D, Uniform L x ∨ Uniform R x)

end Interaction
end FourLeaf
