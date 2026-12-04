import FourLeaf.Spec
import FourLeaf.ProtectionLift

/-! Interfaces between ordinary tree layouts and gluing on restricted hierarchies. -/

namespace FourLeaf.Protection
open Tanglegrams Critical.TreeBridge

structure Frame (X : Finset ℕ) where
  tree : PlaneTree
  nodup : tree.leafOrder.Nodup
  lab : ℕ → ℕ
  inj : Set.InjOn lab (↑X : Set ℕ)
  inside : ∀ x ∈ X, lab x ∈ tree.leafLabels

def Realizes (tree : PlaneTree) (lab : ℕ → ℕ) (S : Finset ℕ) (p : OrderBits) : Prop :=
  ∃ o : Orientation tree, ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    p a b = pairBefore tree o (lab a) (lab b)

def atLeaf (g x a : ℕ) : ℕ := if a = g then x else a

/-- The auxiliary leaf stands for any member of its component. -/
def Panels (T : Tanglegram) (W I : Finset ℕ) (g : ℕ) (r : Setoid ↥W) : Prop :=
  ∃ p : Quotient r → OrderBits,
    (∀ i j a, a ∈ I → ∀ b, b ∈ I → a ≠ b → p i a b = p j a b) ∧
    (∀ x : ↥W, Skew (insert g I) (p (Quotient.mk r x)) ∧
      Realizes T.left (atLeaf g x.val) (insert g I) (p (Quotient.mk r x)) ∧
      Realizes T.right (atLeaf g x.val) (insert g I) (p (Quotient.mk r x)))

end FourLeaf.Protection
