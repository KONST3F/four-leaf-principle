import FourLeaf.Weights

/-! # Integer thresholds with a fixed set of free comparisons -/

namespace FourLeaf
open Tanglegrams Critical

noncomputable section

def integralWeight (v : Finset Nat → Nat) : Weight := fun p => v p

theorem price_integral (T : Tanglegram) (v : Finset Nat → Nat) (S : Finset Nat) :
    ∃ n : Nat, price T (integralWeight v) S = n := by
  obtain ⟨l, _, he⟩ := exists_price_layout T (integralWeight v) S
  exact ⟨∑ p ∈ crossingsOn T S l, v p, by rw [← he]; simp [cost, integralWeight]⟩

theorem integral_witness (h : FourLeafPrinciple) (T : Tanglegram)
    (v : Finset Nat → Nat) (H : Finset (Finset Nat)) (t : Nat)
    (holes : AllowedHoles T H t)
    (pos : ∀ p ∈ T.labels.powersetCard 2, p ∉ H → 0 < v p)
    (r : Nat) (hr : (r : ℝ) ≤ price T (integralWeight v) T.labels) :
    ∃ S ⊆ T.labels, S.card ≤ 4 * r + 2 * t ∧
      (r : ℝ) ≤ price T (integralWeight v) S := by
  let B := H.biUnion id
  have hb : B ⊆ T.labels := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_powersetCard.mp (holes.1 hp)).1 hxp
  have hsize : B.card ≤ 2 * t := calc
    B.card ≤ ∑ p ∈ H, (id p).card := Finset.card_biUnion_le
    _ = ∑ _p ∈ H, 2 := Finset.sum_congr rfl
      (fun _ hp => (Finset.mem_powersetCard.mp (holes.1 hp)).2)
    _ ≤ 2 * t := by simp only [Finset.sum_const, smul_eq_mul]; have := holes.2; omega
  suffices ∃ S ⊆ T.labels, B ⊆ S ∧ S.card ≤ 4 * r + 2 * t ∧
      (r : ℝ) ≤ price T (integralWeight v) S by
    obtain ⟨S, hS, _, hs⟩ := this
    exact ⟨S, hS, hs⟩
  induction r with
  | zero =>
    obtain ⟨n, hn⟩ := price_integral T v B
    exact ⟨B, hb, Finset.Subset.refl _, by simpa using hsize, by simp [hn]⟩
  | succ r ih =>
    obtain ⟨W, hw, base, size, old⟩ := ih ((Nat.cast_le.mpr (Nat.le_succ r)).trans hr)
    by_cases done : (↑(r + 1 : Nat) : ℝ) ≤ price T (integralWeight v) W
    · exact ⟨W, hw, base, by omega, done⟩
    have hu : W ∪ (T.labels \ W) = T.labels := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have hx : x ∈ W → x ∈ T.labels := fun hh => hw hh
      tauto
    have adm : Admissible (integralWeight v) W (T.labels \ W) := by
      intro p hp
      rw [hu] at hp
      refine ⟨Nat.cast_nonneg _, fun hn => Nat.cast_pos.mpr (pos p hp ?_)⟩
      intro hmem
      exact hn (fun x hx => base (Finset.mem_biUnion.mpr ⟨p, hmem, hx⟩))
    obtain ⟨I, hi, hs, inc⟩ := h T _ W _ hw Finset.sdiff_subset
      (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx) adm (by rw [hu]; exact (lt_of_not_ge done).trans_le hr)
    refine ⟨W ∪ I, Finset.union_subset hw (hi.trans Finset.sdiff_subset),
      base.trans Finset.subset_union_left, ?_, ?_⟩
    · have := Finset.card_union_le W I
      omega
    · obtain ⟨a, ha⟩ := price_integral T v W
      obtain ⟨b, hb'⟩ := price_integral T v (W ∪ I)
      rw [ha] at old
      rw [ha, hb'] at inc
      rw [hb']
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt ((Nat.cast_le.mp old).trans_lt
        (Nat.cast_lt.mp inc)))

theorem integral_critical_bound (h : FourLeafPrinciple) {T : Tanglegram}
    (v : Finset Nat → Nat) {H : Finset (Finset Nat)} {t r : Nat}
    (holes : AllowedHoles T H t)
    (pos : ∀ p ∈ T.labels.powersetCard 2, p ∉ H → 0 < v p)
    (hc : WeightedCritical T (integralWeight v) r) : T.labels.card ≤ 4 * r + 2 * t := by
  obtain ⟨S, hs, size, hr⟩ := integral_witness h T v H t holes pos r hc.2.1
  by_cases sub : T.labels ⊆ S
  · exact (Finset.card_le_card sub).trans size
  exact False.elim ((not_lt_of_ge hr) (hc.2.2 S ⟨hs, sub⟩))

theorem holes_upper (h : FourLeafPrinciple) {T : Tanglegram}
    {H : Finset (Finset Nat)} {t r : Nat} (holes : AllowedHoles T H t)
    (hc : WeightedCritical T (WithHoles H) r) : T.labels.card ≤ 4 * r + 2 * t := by
  let v : Finset Nat → Nat := fun p => if p ∈ H then 0 else 1
  have eq : WithHoles H = integralWeight v := by
    funext p
    by_cases hp : p ∈ H <;> simp [WithHoles, integralWeight, v, hp]
  rw [eq] at hc
  exact integral_critical_bound h v holes (by intro p _ hp; simp [v, hp]) hc

end

end FourLeaf
