import Critical.ExtensionBounds
import FourLeaf.RealImports

/-! # Statements on the original layout model -/

namespace FourLeaf

open Tanglegrams Critical

noncomputable section

/-- Only values on two-element subsets of the label set are read. -/
abbrev Weight := Finset Nat → ℝ

def cost (T : Tanglegram) (w : Weight) (S : Finset Nat) (l : Tanglegram.Layout) : ℝ :=
  ∑ p ∈ crossingsOn T S l, w p

def price (T : Tanglegram) (w : Weight) (S : Finset Nat) : ℝ :=
  (T.layouts.image (cost T w S)).min' (T.layouts_nonempty.image _)

/-- Within the restriction, no crossing involves any added label (when W and J are disjoint). -/
def Protects (T : Tanglegram) (W J : Finset Nat) (l : Tanglegram.Layout) : Prop :=
  ∀ p ∈ crossingsOn T (W ∪ J) l, p ⊆ W

def Protectable (T : Tanglegram) (W J : Finset Nat) : Prop :=
  ∃ l ∈ T.layouts, Protects T W J l

def Admissible (w : Weight) (W J : Finset Nat) : Prop :=
  ∀ p ∈ (W ∪ J).powersetCard 2, 0 ≤ w p ∧ (¬ p ⊆ W → 0 < w p)

def FourLeafPrinciple : Prop :=
  ∀ (T : Tanglegram) (w : Weight) (W J : Finset Nat),
    W ⊆ T.labels → J ⊆ T.labels → Disjoint W J → Admissible w W J →
    price T w W < price T w (W ∪ J) →
    ∃ I ⊆ J, I.card ≤ 4 ∧ price T w W < price T w (W ∪ I)

def Exchange (T : Tanglegram) (w : Weight) (W J : Finset Nat) (y z : Nat) : Prop :=
  ∀ a ∈ T.layouts, Protects T W (J.erase y) a →
    ∀ b ∈ T.layouts, Protects T W (J.erase z) b →
      ∃ c ∈ T.layouts, ∃ d ∈ T.layouts,
        cost T w (W ∪ J) c + cost T w (W ∪ (J.erase y).erase z) d ≤
          cost T w (W ∪ J.erase y) a + cost T w (W ∪ J.erase z) b

def ExactMaximum : Prop :=
  ∀ r : Nat, 0 < r →
    (∀ T, RCritical r T → T.labels.card ≤ 4 * r) ∧
    ∃ T, RCritical r T ∧ T.labels.card = 4 * r

def WithHoles (H : Finset (Finset Nat)) : Weight := fun p => if p ∈ H then 0 else 1

def WeightedCritical (T : Tanglegram) (w : Weight) (r : Nat) : Prop :=
  0 < r ∧ (r : ℝ) ≤ price T w T.labels ∧
    ∀ S ⊂ T.labels, price T w S < r

def AllowedHoles (T : Tanglegram) (H : Finset (Finset Nat)) (t : Nat) : Prop :=
  H ⊆ T.labels.powersetCard 2 ∧ H.card ≤ t

def ExactMaximumWithHoles : Prop :=
  ∀ r t : Nat, 0 < r →
    (∀ T H, AllowedHoles T H t → WeightedCritical T (WithHoles H) r →
      T.labels.card ≤ 4 * r + 2 * t) ∧
    ∃ T H, AllowedHoles T H t ∧ WeightedCritical T (WithHoles H) r ∧
      T.labels.card = 4 * r + 2 * t

end

end FourLeaf
