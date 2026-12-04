import FourLeaf.Join
import FourLeaf.Threshold

/-! # Extending a weighted critical example by independent quartets -/

namespace FourLeaf
open Tanglegrams Critical

theorem price_inter_labels (T : Tanglegram) (w : Weight) (S : Finset Nat) :
    price T w (S ∩ T.labels) = price T w S := by
  have eq : cost T w (S ∩ T.labels) = cost T w S := by
    funext l
    have hc : crossingsOn T (S ∩ T.labels) l = crossingsOn T S l := by
      apply Finset.Subset.antisymm (crossings_mono _ _ Finset.inter_subset_left)
      intro p hp
      obtain ⟨h, hs⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h, Finset.subset_inter hs
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).1⟩
    simp only [cost, hc]
  unfold price
  simp only [eq]

theorem price_of_all {T : Tanglegram} {w : Weight} {S : Finset Nat} (h : T.labels ⊆ S) :
    price T w S = price T w T.labels := by
  rw [← price_inter_labels, Finset.inter_eq_right.mpr h]

theorem WeightedCritical.lt_of_missing {T : Tanglegram} {w : Weight} {r : Nat}
    (hc : WeightedCritical T w r) {S : Finset Nat} (h : ¬ T.labels ⊆ S) :
    price T w S < r := by
  rw [← price_inter_labels]
  exact hc.2.2 _ ⟨Finset.inter_subset_right, fun hs => h (hs.trans Finset.inter_subset_left)⟩

theorem weighted_join_critical {A B : Tanglegram} {w : Weight} {r s : Nat}
    (hw : ∀ p, 0 ≤ w p) (hd : Disjoint A.labels B.labels)
    (ha : WeightedCritical A w r) (hb : WeightedCritical B w s)
    (ea : price A w A.labels = r) (eb : price B w B.labels = s) :
    WeightedCritical (join A B hd) w (r+s) ∧
      price (join A B hd) w (join A B hd).labels = ↑(r+s : Nat) := by
  have eq : price (join A B hd) w (join A B hd).labels = ↑(r+s : Nat) := by
    rw [join_price _ _ _ _ hw, join_labels, price_of_all Finset.subset_union_left,
      price_of_all Finset.subset_union_right, ea, eb, Nat.cast_add]
  refine ⟨⟨Nat.add_pos_left ha.1 _, eq.ge, ?_⟩, eq⟩
  intro S hs
  rw [join_price _ _ _ _ hw, Nat.cast_add]
  by_cases h : A.labels ⊆ S
  · have miss : ¬ B.labels ⊆ S := fun h' => hs.2 (by rw [join_labels]; exact Finset.union_subset h h')
    rw [price_of_all h, ea]
    exact add_lt_add_right (hb.lt_of_missing miss) _
  · apply add_lt_add_of_lt_of_le (ha.lt_of_missing h)
    by_cases h' : B.labels ⊆ S
    · exact (price_of_all h').le.trans eb.le
    · exact (hb.lt_of_missing h').le

private theorem unaffected {A B : Tanglegram} {H : Finset (Finset Nat)} {t : Nat}
    (holes : AllowedHoles A H t) (hd : Disjoint A.labels B.labels) (S : Finset Nat) :
    price B (WithHoles H) S = crossingNumberOn B S := by
  have eq : cost B (WithHoles H) S = cost B (fun _ => 1) S := by
    funext l
    apply Finset.sum_congr rfl
    intro p hp
    have h : p ∉ H := by
      intro hh
      obtain ⟨ha, hc⟩ := Finset.mem_powersetCard.mp (holes.1 hh)
      have hb := (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
      exact Finset.disjoint_left.mp hd (ha hx) (hb hx)
    simp [WithHoles, h]
  rw [← unit_price]
  unfold price
  simp only [eq]

def LadderFamily : Prop :=
  ∀ t : Nat, ∃ T H, AllowedHoles T H t ∧ WeightedCritical T (WithHoles H) 1 ∧
    price T (WithHoles H) T.labels = 1 ∧ T.labels = Finset.range (4+2*t)

private theorem quartet_interval (a x : Nat) :
    x ∈ (quartet a).labels ↔ a ≤ x ∧ x < a + 4 := by
  rw [quartet_labels]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem blocks_of_ladder (base : LadderFamily) (r t : Nat) (hr : 0 < r) :
    ∃ T H, AllowedHoles T H t ∧ WeightedCritical T (WithHoles H) r ∧
      price T (WithHoles H) T.labels = r ∧ T.labels = Finset.range (4*r+2*t) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      simpa using base t
    obtain ⟨A, H, holes, ha, ea, la⟩ := ih (by omega)
    let n := 4*r+2*t
    let B := quartet n
    have hd : Disjoint A.labels B.labels := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rw [la, Finset.mem_range] at hx
      exact (Nat.not_le_of_lt hx) ((quartet_interval n x).mp hy).1
    have eb : price B (WithHoles H) B.labels = (↑(1 : Nat) : ℝ) := by
      rw [unaffected holes hd, crossingNumberOn_labels, quartet_crossingNumber]
    have hb : WeightedCritical B (WithHoles H) 1 := by
      refine ⟨Nat.one_pos, eb.ge, fun S hs => ?_⟩
      rw [unaffected holes hd]
      exact Nat.cast_lt.mpr ((quartet_oneCritical n).crossingNumberOn_lt_of_missing hs.2)
    obtain ⟨hc, he⟩ := weighted_join_critical
      (fun p => by unfold WithHoles; split <;> simp) hd ha hb ea eb
    refine ⟨join A B hd, H, ⟨?_, holes.2⟩, hc, he, ?_⟩
    · intro p hp
      obtain ⟨hs, hc'⟩ := Finset.mem_powersetCard.mp (holes.1 hp)
      rw [join_labels]
      exact Finset.mem_powersetCard.mpr ⟨hs.trans Finset.subset_union_left, hc'⟩
    · rw [join_labels, la]
      ext x
      simp only [Finset.mem_union, Finset.mem_range, B, quartet_interval, n]
      omega

theorem exactHoles_of_principle_ladder (h : FourLeafPrinciple) (base : LadderFamily) :
    ExactMaximumWithHoles := by
  intro r t hr
  obtain ⟨T, H, holes, hc, _, he⟩ := blocks_of_ladder base r t hr
  exact ⟨fun _ _ a b => holes_upper h a b, T, H, holes, hc, by rw [he, Finset.card_range]⟩

end FourLeaf
