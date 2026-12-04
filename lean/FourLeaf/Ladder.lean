import FourLeaf.Blocks
import FourLeaf.LadderBase

/-! # Attainment for arbitrary thresholds and fixed holes -/

namespace FourLeaf

theorem exists_withHoles (r t : Nat) (hr : 0 < r) :
    ∃ T H, AllowedHoles T H t ∧ WeightedCritical T (WithHoles H) r ∧
      T.labels.card = 4 * r + 2 * t := by
  obtain ⟨T, H, a, b, _, e⟩ := blocks_of_ladder exists_ladder r t hr
  exact ⟨T, H, a, b, by rw [e, Finset.card_range]⟩

end FourLeaf
