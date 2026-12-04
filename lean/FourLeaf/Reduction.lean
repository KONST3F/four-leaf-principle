import FourLeaf.Weights
import FourLeaf.InteractionSpec
import Critical.LowerBound

/-! # Reduction to protection and a single exchange on a suitable pair -/

namespace FourLeaf
open Tanglegrams Critical

private theorem sum_exchange (w : Weight) (A B C D : Finset (Finset Nat))
    (h : ∀ p, (if p ∈ A then 1 else 0 : Nat) + (if p ∈ B then 1 else 0) =
      (if p ∈ C then 1 else 0) + (if p ∈ D then 1 else 0)) :
    (∑ p ∈ A, w p) + (∑ p ∈ B, w p) = (∑ p ∈ C, w p) + (∑ p ∈ D, w p) := by
  let U := (A ∪ B) ∪ (C ∪ D)
  have eq (X : Finset (Finset Nat)) (hx : X ⊆ U) :
      (∑ p ∈ X, w p) = ∑ p ∈ U, if p ∈ X then w p else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hx]
  rw [eq A (Finset.subset_union_left.trans Finset.subset_union_left),
    eq B (Finset.subset_union_right.trans Finset.subset_union_left),
    eq C (Finset.subset_union_left.trans Finset.subset_union_right),
    eq D (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  specialize h p
  split_ifs at * <;> simp_all

theorem PerPairExchange.weighted {T W J y z} (h : PerPairExchange T W J y z) (w : Weight) :
    Exchange T w W J y z := by
  intro a ha pa b hb pb
  obtain ⟨c, hc, d, hd, he⟩ := h a ha pa b hb pb
  exact ⟨c, hc, d, hd, (sum_exchange w _ _ _ _ he).le⟩

def ProtectionLocality : Prop :=
  ∀ (T : Tanglegram) (W J : Finset Nat), W ⊆ T.labels → J ⊆ T.labels → Disjoint W J →
    (∀ I ⊆ J, I.card ≤ 4 → Protectable T W I) → Protectable T W J

def PairSelection : Prop :=
  ∀ (T : Tanglegram) (W J : Finset Nat), J ⊆ T.labels → 5 ≤ J.card → Disjoint W J →
    ∀ l ∈ T.layouts, Protects T W J l → ∃ y ∈ J, ∃ z ∈ J, y ≠ z ∧ GoodPair T J l y z

def PairInteraction : Prop :=
  ∀ (T : Tanglegram) (W J : Finset Nat), W ⊆ T.labels → J ⊆ T.labels → Disjoint W J →
    ∀ l ∈ T.layouts, Protects T W J l →
      ∀ y ∈ J, ∀ z ∈ J, y ≠ z → GoodPair T J l y z → PerPairExchange T W J y z

theorem principle_of_geometry (locality : ProtectionLocality) (choosePair : PairSelection)
    (interact : PairInteraction) : FourLeafPrinciple := by
  intro T w W J hW hJ hd hw hraise
  classical
  let F := J.powerset.filter fun I => price T w W < price T w (W ∪ I)
  have hj : J ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hraise⟩
  obtain ⟨K, hk, hmin⟩ := Finset.exists_min_image F Finset.card ⟨J, hj⟩
  obtain ⟨hkJ, hgt⟩ := Finset.mem_filter.mp hk
  have hsub := Finset.mem_powerset.mp hkJ
  by_cases small : K.card ≤ 4
  · exact ⟨K, hsub, small, hgt⟩
  have hK := hsub.trans hJ
  have hdK := hd.mono_right hsub
  have hwK := hw.restrict hsub
  have cheap (I : Finset Nat) (hi : I ⊆ K) (hs : I.card < K.card) :
      ∃ l ∈ T.layouts, Protects T W I l ∧ cost T w (W ∪ I) l ≤ price T w W := by
    obtain ⟨l, hl, he⟩ := exists_price_layout T w (W ∪ I)
    have hc : cost T w (W ∪ I) l ≤ price T w W := by
      rw [he]
      by_contra! h
      exact (not_le_of_gt hs) (hmin I (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hi.trans hsub), h⟩))
    exact ⟨l, hl, protects_of_cost_le (hwK.restrict hi) hl hc, hc⟩
  obtain ⟨l, hl, hp⟩ := locality T W K hW hK hdK (by
    intro I hi hs
    obtain ⟨a, ha, pa, _⟩ := cheap I hi (by omega)
    exact ⟨a, ha, pa⟩)
  obtain ⟨y, hy, z, hz, hne, hg⟩ := choosePair T W K hK (by omega) hdK l hl hp
  obtain ⟨a, ha, pa, ca⟩ := cheap _ (Finset.erase_subset y K) (Finset.card_erase_lt_of_mem hy)
  obtain ⟨b, hb, pb, cb⟩ := cheap _ (Finset.erase_subset z K) (Finset.card_erase_lt_of_mem hz)
  obtain ⟨c, hc, d, hd', he⟩ :=
    (interact T W K hW hK hdK l hl hp y hy z hz hne hg).weighted w a ha pa b hb pb
  have hi := hwK.restrict ((Finset.erase_subset z (K.erase y)).trans (Finset.erase_subset y K))
  have low : price T w W ≤ cost T w (W ∪ (K.erase y).erase z) d :=
    (price_mono Finset.subset_union_left (fun p h => (hi p h).1)).trans (price_le _ hd')
  exfalso
  exact (not_lt_of_ge (he.trans (add_le_add ca cb)))
    (add_lt_add_of_lt_of_le (hgt.trans_le (price_le _ hc)) low)

theorem extensions_of_principle (h : FourLeafPrinciple) (T : Tanglegram) (q : Nat) :
    HasFourLeafExtension T q := by
  intro W hW he hq
  subst q
  have hu : W ∪ (T.labels \ W) = T.labels := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hx : x ∈ W → x ∈ T.labels := fun hh => hW hh
    tauto
  have hr : price T (fun _ => 1) W < price T (fun _ => 1) (W ∪ (T.labels \ W)) := by
    rw [hu, unit_price, unit_price, crossingNumberOn_labels]
    exact Nat.cast_lt.mpr hq
  obtain ⟨I, hi, hs, hp⟩ := h T _ W _ hW Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx) (by intro p _; simp) hr
  rw [unit_price, unit_price] at hp
  refine ⟨W ∪ I, Finset.subset_union_left, Finset.union_subset hW (hi.trans Finset.sdiff_subset),
    ?_, Nat.cast_lt.mp hp⟩
  rw [Finset.union_comm, Finset.union_sdiff_self]
  exact (Finset.card_le_card Finset.sdiff_subset).trans hs

theorem exactMaximum_of_principle (h : FourLeafPrinciple) : ExactMaximum := by
  intro r hr
  obtain ⟨T, hc, _, hs⟩ := exists_rCritical_four_mul r hr
  exact ⟨fun U hu => rCritical_card_le_four_mul_of_extensions hu
    (fun q _ => extensions_of_principle h U q), T, hc, hs⟩

end FourLeaf
