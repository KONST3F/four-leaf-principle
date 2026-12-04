import FourLeaf.Weights
import Critical.LowerBound

/-! # Weighted joins

Adapted under Apache 2.0 from Critical/LowerBound.lean in
Finite Induced Obstructions for the Tanglegram Crossing Number.
The private pruning and concatenation arguments are reproduced here.
The two inequalities now sum arbitrary nonnegative pair weights.
-/

namespace FourLeaf
open Tanglegrams Tanglegrams.PlaneTree Critical Critical.TreeBridge

private theorem prune_all {t : PlaneTree} {W : Finset Nat} (h : t.leafLabels ⊆ W) :
    t.prune W = some t := by
  induction t with
  | leaf a =>
      have ha : a ∈ W := h (by simp [leafLabels, leafOrder])
      simp [prune, ha]
  | fork l r hl hr =>
      rw [leafLabels_fork] at h
      simp [prune, hl (Finset.subset_union_left.trans h), hr (Finset.subset_union_right.trans h)]

private theorem prune_disjoint {t : PlaneTree} {W : Finset Nat} (h : Disjoint t.leafLabels W) :
    t.prune W = none := by
  induction t with
  | leaf a =>
      have ha : a ∉ W := fun hw =>
        Finset.disjoint_left.mp h (by simp [leafLabels, leafOrder]) hw
      simp [prune, ha]
  | fork l r hl hr =>
      rw [leafLabels_fork, Finset.disjoint_union_left] at h
      simp [prune, hl h.1, hr h.2]

private theorem prune_join_left (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).left.prune A.labels = some A.left ∧
      (join A B h).right.prune A.labels = some A.right := by
  have hl : A.left.leafLabels = A.labels := rfl
  have hr : B.left.leafLabels = B.labels := rfl
  simp [join, prune, prune_all (W := A.labels) (t := A.left) hl.le,
    prune_all (W := A.labels) (t := A.right) (right_labels_eq A).le,
    prune_disjoint (t := B.left) (hr.symm ▸ h.symm),
    prune_disjoint (t := B.right) ((right_labels_eq B).symm ▸ h.symm)]

private theorem prune_join_right (A B : Tanglegram) (h : Disjoint A.labels B.labels) :
    (join A B h).left.prune B.labels = some B.left ∧
      (join A B h).right.prune B.labels = some B.right := by
  have hl : A.left.leafLabels = A.labels := rfl
  have hr : B.left.leafLabels = B.labels := rfl
  simp [join, prune, prune_all (W := B.labels) (t := B.left) hr.le,
    prune_all (W := B.labels) (t := B.right) (right_labels_eq B).le,
    prune_disjoint (t := A.left) (hl.symm ▸ h),
    prune_disjoint (t := A.right) ((right_labels_eq A).symm ▸ h)]

private theorem crosses_in_child (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    {l : Tanglegram.Layout} (hl : l ∈ (join A B h).layouts) (W : Finset Nat) :
    (crossingsOn A W (filterLayout A.labels l) =
      crossingsOn (join A B h) (A.labels ∩ W) l) ∧
    (crossingsOn B W (filterLayout B.labels l) =
      crossingsOn (join A B h) (B.labels ∩ W) l) := by
  have eq {U : Tanglegram} (hp : (join A B h).left.prune U.labels = some U.left) :
      crossingsOn U W (filterLayout U.labels l) =
        crossingsOn (join A B h) (U.labels ∩ W) l := by
    ext pair
    unfold crossingsOn
    rw [Finset.mem_filter, Finset.mem_filter, pruned_crossings _ _ _ hp hl]
    simp only [crossingsOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hc, hU⟩, hW⟩
      exact ⟨hc, fun a ha => Finset.mem_inter.mpr ⟨hU ha, hW ha⟩⟩
    · rintro ⟨hc, hp'⟩
      exact ⟨⟨hc, fun a ha => (Finset.mem_inter.mp (hp' ha)).1⟩,
        fun a ha => (Finset.mem_inter.mp (hp' ha)).2⟩
  exact ⟨eq (prune_join_left A B h).1, eq (prune_join_right A B h).1⟩

private theorem child_crossings_disjoint (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    (l : Tanglegram.Layout) (W : Finset Nat) :
    Disjoint (crossingsOn (join A B h) (A.labels ∩ W) l)
      (crossingsOn (join A B h) (B.labels ∩ W) l) := by
  apply Finset.disjoint_left.mpr
  intro pair hA hB
  obtain ⟨he, hAW⟩ := Finset.mem_filter.mp hA
  have hBW := (Finset.mem_filter.mp hB).2
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hn : pair.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hn
  exact Finset.disjoint_left.mp h
    (Finset.mem_inter.mp (hAW ha)).1 (Finset.mem_inter.mp (hBW ha)).1

private theorem mem_layout_labels_left {A : Tanglegram} {l : Tanglegram.Layout}
    (hl : l ∈ A.layouts) (a : Nat) : a ∈ l.1 ↔ a ∈ A.labels :=
  (mem_frontiers_perm (Finset.mem_product.mp hl).1).mem_iff.trans List.mem_toFinset.symm

private theorem mem_layout_labels_right {A : Tanglegram} {l : Tanglegram.Layout}
    (hl : l ∈ A.layouts) (a : Nat) : a ∈ l.2 ↔ a ∈ A.labels := by
  rw [← right_labels_eq A]
  exact (mem_frontiers_perm (Finset.mem_product.mp hl).2).mem_iff.trans List.mem_toFinset.symm

private def joinLayout (l r : Tanglegram.Layout) : Tanglegram.Layout :=
  (l.1 ++ r.1, l.2 ++ r.2)

private theorem joinLayout_mem {A B : Tanglegram} (h : Disjoint A.labels B.labels)
    {l r : Tanglegram.Layout} (hl : l ∈ A.layouts) (hr : r ∈ B.layouts) :
    joinLayout l r ∈ (join A B h).layouts := by
  apply Finset.mem_product.mpr
  constructor <;> apply Finset.mem_union.mpr
  · exact Or.inl (Finset.mem_image.mpr ⟨(l.1, r.1),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hl).1, (Finset.mem_product.mp hr).1⟩, rfl⟩)
  · exact Or.inl (Finset.mem_image.mpr ⟨(l.2, r.2),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hl).2, (Finset.mem_product.mp hr).2⟩, rfl⟩)

private theorem filter_join_left {A B : Finset Nat} {l r : List Nat} (h : Disjoint A B)
    (hl : ∀ a, a ∈ l ↔ a ∈ A) (hr : ∀ a, a ∈ r ↔ a ∈ B) :
    (l ++ r).filter (fun a => decide (a ∈ A)) = l := by
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro a ha
    simpa only [decide_eq_true_eq] using
      (fun hA => Finset.disjoint_left.mp h hA ((hr a).mp ha) : a ∉ A)
  · intro a ha
    exact decide_eq_true ((hl a).mp ha)

private theorem filter_join_right {A B : Finset Nat} {l r : List Nat} (h : Disjoint A B)
    (hl : ∀ a, a ∈ l ↔ a ∈ A) (hr : ∀ a, a ∈ r ↔ a ∈ B) :
    (l ++ r).filter (fun a => decide (a ∈ B)) = r := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
  · intro a ha
    exact decide_eq_true ((hr a).mp ha)
  · intro a ha
    simpa only [decide_eq_true_eq] using
      (fun hB => Finset.disjoint_left.mp h ((hl a).mp ha) hB : a ∉ B)

private theorem idxOf_join_lt {l r : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∉ l) :
    (l ++ r).idxOf a < (l ++ r).idxOf b := by
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb]
  have h := List.idxOf_lt_length_of_mem ha
  omega

private theorem no_crossing_between_blocks {A B : Tanglegram} (h : Disjoint A.labels B.labels)
    {l r : Tanglegram.Layout} (hl : l ∈ A.layouts) {a b : Nat}
    (ha : a ∈ A.labels) (hb : b ∈ B.labels) :
    ¬ Tanglegram.Crosses (joinLayout l r) {a, b} := by
  have hn := fun hA => Finset.disjoint_left.mp h hA hb
  have left_order := idxOf_join_lt (r := r.1) ((mem_layout_labels_left hl a).mpr ha)
    (fun hb => hn ((mem_layout_labels_left hl b).mp hb))
  have right_order := idxOf_join_lt (r := r.2) ((mem_layout_labels_right hl a).mpr ha)
    (fun hb => hn ((mem_layout_labels_right hl b).mp hb))
  rintro ⟨x, hx, y, hy, hxy, hyx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (Nat.lt_irrefl _ hxy)
  · exact (Nat.not_lt_of_ge right_order.le) hyx
  · exact (Nat.not_lt_of_ge left_order.le) hxy
  · exact (Nat.lt_irrefl _ hxy)


theorem join_price (A B : Tanglegram) (h : Disjoint A.labels B.labels)
    (w : Weight) (hw : ∀ p, 0 ≤ w p) (W : Finset Nat) :
    price (join A B h) w W = price A w W + price B w W := by
  apply le_antisymm
  · obtain ⟨l, hl, hcl⟩ := exists_price_layout A w W
    obtain ⟨r, hr, hcr⟩ := exists_price_layout B w W
    let j := joinLayout l r
    have hj : j ∈ (join A B h).layouts := joinLayout_mem h hl hr
    have hfilterA : filterLayout A.labels j = l := by
      apply Prod.ext
      · exact filter_join_left h (mem_layout_labels_left hl) (mem_layout_labels_left hr)
      · exact filter_join_left h (mem_layout_labels_right hl) (mem_layout_labels_right hr)
    have hfilterB : filterLayout B.labels j = r := by
      apply Prod.ext
      · exact filter_join_right h (mem_layout_labels_left hl) (mem_layout_labels_left hr)
      · exact filter_join_right h (mem_layout_labels_right hl) (mem_layout_labels_right hr)
    have hcontainer :
        crossingsOn (join A B h) W j ⊆
          crossingsOn (join A B h) (A.labels ∩ W) j ∪
          crossingsOn (join A B h) (B.labels ∩ W) j := by
      intro p hp
      obtain ⟨hc, hW⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpair, hcross⟩ := Finset.mem_filter.mp hc
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair
      rw [join_labels] at hsub
      apply Finset.mem_union.mpr
      by_cases hA : p ⊆ A.labels
      · exact Or.inl (Finset.mem_filter.mpr ⟨hc, Finset.subset_inter hA hW⟩)
      by_cases hB : p ⊆ B.labels
      · exact Or.inr (Finset.mem_filter.mpr ⟨hc, Finset.subset_inter hB hW⟩)
      obtain ⟨a, ha, haB⟩ := Finset.not_subset.mp hB
      obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hA
      have haA := (Finset.mem_union.mp (hsub ha)).resolve_right haB
      have hbB := (Finset.mem_union.mp (hsub hb)).resolve_left hbA
      have hn : a ≠ b := fun heq => hbA (heq ▸ haA)
      have hset : ({a, b} : Finset Nat) = p := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        · rw [hcard, Finset.card_eq_two.mpr ⟨a, b, hn, rfl⟩]
      exact (no_crossing_between_blocks h hl haA hbB (hset.symm ▸ hcross)).elim
    have hc := crosses_in_child A B h hj W
    rw [hfilterA, hfilterB] at hc
    rw [← hcl, ← hcr]
    unfold cost
    rw [hc.1, hc.2, ← Finset.sum_union (child_crossings_disjoint A B h j W)]
    exact (price_le W hj).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hcontainer fun p _ _ => hw p)
  · obtain ⟨l, hl, he⟩ := exists_price_layout (join A B h) w W
    have hA := (prune_join_left A B h)
    have hB := (prune_join_right A B h)
    have hlA : filterLayout A.labels l ∈ A.layouts :=
      (pruned_layouts _ _ _ hA.1 hA.2).symm ▸ Finset.mem_image_of_mem (filterLayout A.labels) hl
    have hlB : filterLayout B.labels l ∈ B.layouts :=
      (pruned_layouts _ _ _ hB.1 hB.2).symm ▸ Finset.mem_image_of_mem (filterLayout B.labels) hl
    have hc := crosses_in_child A B h hl W
    rw [← he]
    apply (add_le_add (price_le W hlA) (price_le W hlB)).trans
    unfold cost
    rw [hc.1, hc.2, ← Finset.sum_union (child_crossings_disjoint A B h l W)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (crossings_mono _ _ Finset.inter_subset_right)
        (crossings_mono _ _ Finset.inter_subset_right)) fun p _ _ => hw p

end FourLeaf
