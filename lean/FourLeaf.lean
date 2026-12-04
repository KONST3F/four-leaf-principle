import FourLeaf.Protection
import FourLeaf.ExchangeBridge
import FourLeaf.Ladder

/-! # The four-leaf principle and the exact critical maxima -/

namespace FourLeaf
open Tanglegrams Critical

/-- Strict growth has a witness of at most four new labels. -/
theorem fourLeafPrinciple : FourLeafPrinciple :=
  Interaction.principle_of_protection protection_local

theorem weighted_extension (T : Tanglegram) (w : Weight) (W J : Finset Nat)
    (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (hw : Admissible w W J) (h : price T w W < price T w (W ∪ J)) :
    ∃ I ⊆ J, I.card ≤ 4 ∧ price T w W < price T w (W ∪ I) :=
  fourLeafPrinciple T w W J hW hJ hd hw h

theorem hasFourLeafExtension (T : Tanglegram) (q : Nat) : HasFourLeafExtension T q :=
  extensions_of_principle fourLeafPrinciple T q

theorem linear_witness (T : Tanglegram) (r : Nat) (h : r ≤ T.crossingNumber) :
    ∃ W ⊆ T.labels, W.card ≤ 4 * r ∧ r ≤ crossingNumberOn T W :=
  exists_linear_threshold_restriction_of_extensions T r h (fun q _ => hasFourLeafExtension T q)

theorem exactMaximum : ExactMaximum :=
  exactMaximum_of_principle fourLeafPrinciple

/-- A positive threshold is witnessed by actual nonempty pruned trees. -/
theorem pruned_witness (T : Tanglegram) (r : Nat) (hr : 0 < r)
    (h : r ≤ T.crossingNumber) :
    ∃ S ⊆ T.labels, S.Nonempty ∧ S.card ≤ 4 * r ∧
      ∃ U : Tanglegram, T.left.prune S = some U.left ∧ T.right.prune S = some U.right ∧
        U.labels = S ∧ r ≤ U.crossingNumber := by
  obtain ⟨S, hs, size, high⟩ := linear_witness T r h
  have ne : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, crossingNumberOn_empty_eq_zero] at high
    omega
  have eq := Finset.inter_eq_right.mpr hs
  obtain ⟨U, hl, hu⟩ := exists_pruned_tanglegram T S (eq.symm ▸ ne)
  rw [crossingNumberOn_eq_of_prune T U S hl hu] at high
  exact ⟨S, hs, ne, size, U, hl, hu, (pruned_labels T U S hl).trans eq, high⟩

theorem unit_critical_iff (T : Tanglegram) (r : Nat) :
    WeightedCritical T (fun _ => 1) r ↔ RCritical r T := by
  simp only [WeightedCritical, unit_price, crossingNumberOn_labels, Nat.cast_le, Nat.cast_lt]
  constructor
  · exact fun h => ⟨h.1, h.2.1, fun S hs _ => h.2.2 S hs⟩
  · exact fun h => ⟨h.1, h.2.1, fun _ hs => h.crossingNumberOn_lt_of_missing hs.2⟩

theorem integer_witness (T : Tanglegram) (v : Finset Nat → Nat)
    (H : Finset (Finset Nat)) (t : Nat) (holes : AllowedHoles T H t)
    (pos : ∀ p ∈ T.labels.powersetCard 2, p ∉ H → 0 < v p)
    (r : Nat) (hr : (r : ℝ) ≤ price T (integralWeight v) T.labels) :
    ∃ S ⊆ T.labels, S.card ≤ 4 * r + 2 * t ∧ (r : ℝ) ≤ price T (integralWeight v) S :=
  integral_witness fourLeafPrinciple T v H t holes pos r hr

theorem integer_critical_bound {T : Tanglegram} (v : Finset Nat → Nat)
    {H : Finset (Finset Nat)} {t r : Nat} (holes : AllowedHoles T H t)
    (pos : ∀ p ∈ T.labels.powersetCard 2, p ∉ H → 0 < v p)
    (hc : WeightedCritical T (integralWeight v) r) : T.labels.card ≤ 4 * r + 2 * t :=
  integral_critical_bound fourLeafPrinciple v holes pos hc

theorem exactMaximumWithHoles : ExactMaximumWithHoles :=
  exactHoles_of_principle_ladder fourLeafPrinciple exists_ladder

end FourLeaf
