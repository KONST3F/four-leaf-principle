import FourLeaf.LadderSeed

/-! # Sharpness at threshold one with a prescribed number of free comparisons -/

namespace FourLeaf

open Tanglegrams Critical Critical.TreeBridge

namespace Ladder.Frame

variable {n : Nat} {F : Frame n} {H : Finset (Finset Nat)}

private def layout (o : F.Bits) := layoutOf F.tree o.ol o.orr

private theorem surj (l : Tanglegram.Layout) (hl : l ∈ F.tree.layouts) :
    ∃ o : F.Bits, layout o = l := by
  obtain ⟨u, v, rfl⟩ := (mem_layouts_iff_exists_orientation _ _).mp hl
  change Bool × Orientation F.u × PUnit at u
  change Bool × Orientation F.v × PUnit at v
  rcases u with ⟨p, u, ⟨⟩⟩
  rcases v with ⟨q, v, ⟨⟩⟩
  exact ⟨⟨p, q, u, v⟩, rfl⟩

private theorem crosses_iff (o : F.Bits) {x y : Nat} (xy : x < y) (hy : y < n+2) :
    Tanglegram.Crosses (layout o) {x, y} ↔ ¬ o.agrees x y := by
  have hx' : x ∈ F.tree.labels := by rw [F.labels, Finset.mem_range]; omega
  have hy' : y ∈ F.tree.labels := by rw [F.labels, Finset.mem_range]; omega
  rw [layout, crosses_pair_iff F.tree _ _ hx' hy' xy.ne]
  unfold crossingParity Bits.agrees
  cases pairBefore F.tree.left o.ol x y <;> cases pairBefore F.tree.right o.orr x y <;> decide

private theorem paid_terminal {D S p : Finset Nat} {o : F.Bits}
    (safe : o.Safe H D) (away : ∀ x ∈ S, x ∉ D)
    (cross : p ∈ crossingsOn F.tree S (layout o)) (paid : p ∉ H) :
    p = {n, n+1} := by
  obtain ⟨hp, hs⟩ := Finset.mem_filter.mp cross
  obtain ⟨labels, inv⟩ := Finset.mem_filter.mp hp
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp labels
  obtain ⟨x, y, xy, rfl⟩ : ∃ x y, x < y ∧ p = {x, y} := by
    obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp card
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨a, b, lt, rfl⟩
    · exact ⟨b, a, gt, by ext; simp [or_comm]⟩
  have hy : y < n+2 := Finset.mem_range.mp (F.labels ▸ sub (by simp))
  have bad := (crosses_iff o xy hy).mp inv
  have term : ¬ (x ≠ n ∨ y ≠ n+1) := fun hn =>
    bad (safe x y xy hy paid hn (away x (hs (by simp))) (away y (hs (by simp))))
  simp only [not_or, not_not] at term
  rw [term.1, term.2]

private theorem lower (sig : F.Signal H true) (last : ({n, n+1} : Finset Nat) ∉ H) :
    1 ≤ price F.tree (WithHoles H) F.tree.labels := by
  obtain ⟨l, hl, eq⟩ := exists_price_layout F.tree (WithHoles H) F.tree.labels
  obtain ⟨o, rfl⟩ := surj l hl
  rw [← eq]
  by_contra! low
  have agree (x y : Nat) (xy : x < y) (hy : y < n+2) (paid : ({x, y} : Finset Nat) ∉ H) :
      o.agrees x y := by
    by_contra bad
    have sub : ({x, y} : Finset Nat) ⊆ F.tree.labels := by
      rw [F.labels]
      exact Finset.insert_subset (Finset.mem_range.mpr (by omega))
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hy))
    have cross : ({x, y} : Finset Nat) ∈ crossingsOn F.tree F.tree.labels (layout o) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨sub, Finset.card_eq_two.mpr ⟨x, y, xy.ne, rfl⟩⟩,
          (crosses_iff o xy hy).mpr bad⟩, sub⟩
    have nonneg (p : Finset Nat) (_ : p ∈ crossingsOn F.tree F.tree.labels (layout o)) :
        0 ≤ WithHoles H p := by unfold WithHoles; split <;> simp
    have bound := Finset.single_le_sum nonneg cross
    rw [WithHoles, ite_eq_right paid] at bound
    exact (not_le_of_gt low) bound
  have forced := sig.forced o (fun x y xy hy paid _ _ _ => agree x y xy hy paid)
  have ne := o.terminal.mp (agree n (n+1) (by omega) (by omega) last)
  exact ne (by simpa using forced)

private theorem upper (sig : F.Signal H true) :
    price F.tree (WithHoles H) F.tree.labels ≤ 1 := by
  obtain ⟨o, safe⟩ := sig.realizes
  apply le_trans (price_le _ (layoutOf_mem F.tree o.ol o.orr))
  change cost _ _ _ (layout o) ≤ 1
  unfold cost
  have zero (p) (hp : p ∈ crossingsOn F.tree F.tree.labels (layout o))
      (ne : p ≠ {n, n+1}) : WithHoles H p = 0 := by
    have hole : p ∈ H := Classical.byContradiction fun h =>
      ne (paid_terminal safe (by simp) hp h)
    simp [WithHoles, hole]
  by_cases term : ({n, n+1} : Finset Nat) ∈ crossingsOn F.tree F.tree.labels (layout o)
  · rw [Finset.sum_eq_single_of_mem _ term zero]
    unfold WithHoles
    split <;> simp
  · rw [Finset.sum_eq_zero (fun p hp => zero p hp (fun e => term (e ▸ hp)))]
    exact zero_le_one

private theorem drops (sig : F.Signal H true) {S : Finset Nat} (miss : S ⊂ F.tree.labels) :
    price F.tree (WithHoles H) S < 1 := by
  obtain ⟨x, hx, out⟩ := Finset.exists_of_ssubset miss
  rw [F.labels, Finset.mem_range] at hx
  have witness : ∃ o : F.Bits, ∀ p ∈ crossingsOn F.tree S (layout o), p ∈ H := by
    by_cases last : x = n+1
    · subst x
      obtain ⟨o, safe⟩ := sig.realizes
      refine ⟨o, fun p hp => Classical.byContradiction fun paid => ?_⟩
      have eq := paid_terminal safe (by simp) hp paid
      exact out ((Finset.mem_filter.mp hp).2 (by rw [eq]; simp))
    · obtain ⟨o, safe, sign⟩ := sig.repair x (by omega)
      refine ⟨o, fun p hp => Classical.byContradiction fun paid => ?_⟩
      have away (a) (ha : a ∈ S) : a ∉ ({x} : Finset Nat) := by
        simp only [Finset.mem_singleton]
        exact fun e => out (e ▸ ha)
      have eq := paid_terminal safe away hp paid
      subst p
      have inv := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have bad := (crosses_iff o (show n < n+1 by omega) (by omega)).mp inv
      exact bad (o.terminal.mpr (by simpa using sign))
  obtain ⟨o, ok⟩ := witness
  apply lt_of_le_of_lt (price_le _ (layoutOf_mem F.tree o.ol o.orr))
  change cost _ _ _ (layout o) < 1
  unfold cost
  rw [Finset.sum_eq_zero (fun p hp => by simp [WithHoles, ok p hp])]
  exact zero_lt_one

theorem Signal.critical (sig : F.Signal H true) (last : ({n, n+1} : Finset Nat) ∉ H) :
    WeightedCritical F.tree (WithHoles H) 1 ∧ price F.tree (WithHoles H) F.tree.labels = 1 := by
  have lo := lower sig last
  exact ⟨⟨Nat.one_pos, by simpa using lo, fun _ miss => by simpa using drops sig miss⟩,
    le_antisymm (upper sig) lo⟩

end Ladder.Frame

/-- A critical ladder on exactly 4 + 2t leaves, with at most t holes. -/
theorem exists_ladder (t : Nat) :
    ∃ T H, AllowedHoles T H t ∧ WeightedCritical T (WithHoles H) 1 ∧
      price T (WithHoles H) T.labels = 1 ∧ T.labels = Finset.range (4+2*t) := by
  obtain ⟨n, F, H, hn, hc, last, sig⟩ := Ladder.Frame.exists_signal t true
  obtain ⟨crit, eq⟩ := sig.critical last
  exact ⟨F.tree, H, ⟨sig.holes, hc⟩, crit, eq, by rw [F.labels, show n+2 = 4+2*t by omega]⟩

end FourLeaf
