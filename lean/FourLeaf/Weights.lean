import FourLeaf.Spec

/-! # Weighted restrictions, attainment, pruning and protection -/

namespace FourLeaf
open Tanglegrams Critical

variable {T : Tanglegram} {w : Weight} {W J I : Finset Nat} {l : Tanglegram.Layout}

theorem exists_price_layout (T : Tanglegram) (w : Weight) (S : Finset Nat) :
    ∃ l ∈ T.layouts, cost T w S l = price T w S :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem price_le (S : Finset Nat) (hl : l ∈ T.layouts) :
    price T w S ≤ cost T w S l :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)

theorem price_eq_of_prune (T U : Tanglegram) (w : Weight) (S : Finset Nat)
    (hl : T.left.prune S = some U.left) (hr : T.right.prune S = some U.right) :
    price T w S = price U w U.labels := by
  have eq (a) (ha : a ∈ T.layouts) :
      cost U w U.labels (TreeBridge.filterLayout S a) = cost T w S a := by
    have all (b) : crossingsOn U U.labels b = U.crossings b := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
    simp only [cost, all, pruned_crossings T U S hl ha]
  apply le_antisymm
  · obtain ⟨b, hb, he⟩ := exists_price_layout U w U.labels
    rw [pruned_layouts T U S hl hr] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [← he, eq a ha]
    exact price_le S ha
  · obtain ⟨a, ha, he⟩ := exists_price_layout T w S
    rw [← he, ← eq a ha]
    exact price_le _ ((pruned_layouts T U S hl hr).symm ▸ Finset.mem_image_of_mem _ ha)

theorem unit_price (T : Tanglegram) (S : Finset Nat) :
    price T (fun _ => 1) S = (crossingNumberOn T S : ℝ) := by
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := exists_crossingNumberOn_layout T S
    simpa [cost, he] using (price_le (w := fun _ => 1) S ha)
  · obtain ⟨a, ha, he⟩ := exists_price_layout T (fun _ => 1) S
    rw [← he]
    simpa [cost] using (Nat.cast_le (α := ℝ)).mpr (crossingNumberOn_le T S ha)

theorem crossings_mono (T : Tanglegram) (l : Tanglegram.Layout) (h : W ⊆ J) :
    crossingsOn T W l ⊆ crossingsOn T J l := by
  intro p hp
  obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hc, hs.trans h⟩

theorem crossing_pair {p : Finset Nat} (hp : p ∈ crossingsOn T W l) :
    p ∈ W.powersetCard 2 :=
  Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hp).2,
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2⟩

theorem price_mono (h : W ⊆ J) (hw : ∀ p ∈ J.powersetCard 2, 0 ≤ w p) :
    price T w W ≤ price T w J := by
  obtain ⟨a, ha, he⟩ := exists_price_layout T w J
  rw [← he]
  exact (price_le W ha).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (crossings_mono T a h) fun p hp _ => hw p (crossing_pair hp))

theorem Admissible.restrict (hw : Admissible w W J) (h : I ⊆ J) : Admissible w W I := by
  intro p hp
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
  exact hw p (Finset.mem_powersetCard.mpr
    ⟨hs.trans (Finset.union_subset_union (Finset.Subset.refl _) h), hc⟩)

/-- A layout that pays no more than the old optimum cannot spend anything on new pairs. -/
theorem protects_of_cost_le (hw : Admissible w W J) (hl : l ∈ T.layouts)
    (hc : cost T w (W ∪ J) l ≤ price T w W) : Protects T W J l := by
  intro p hp
  by_contra hn
  have hpos := (hw p (crossing_pair hp)).2 hn
  have hnot : p ∉ crossingsOn T W l := fun h => hn (Finset.mem_filter.mp h).2
  have hsub : insert p (crossingsOn T W l) ⊆ crossingsOn T (W ∪ J) l :=
    Finset.insert_subset hp (crossings_mono T l Finset.subset_union_left)
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun q hq _ => (hw q (crossing_pair hq)).1)
  rw [Finset.sum_insert hnot] at he
  exact (not_lt_of_ge (he.trans (hc.trans (price_le W hl)))) (lt_add_of_pos_left _ hpos)

end FourLeaf
