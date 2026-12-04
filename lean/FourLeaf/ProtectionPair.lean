import FourLeaf.ProtectionRealize

/-! # Local compatibility for two panel hierarchies -/

namespace FourLeaf.Protection.Frame

open Tanglegrams Tanglegrams.PlaneTree Critical Critical.TreeBridge

variable {X : Finset Nat}

/-- Realize a nonempty cell and all its nonempty subcells as a binary tree. -/
private theorem model (H : Hierarchy X) (V : Finset Nat) (hv : H.cell V) (ne : V.Nonempty) :
    ∃ t : PlaneTree, t.leafOrder.Nodup ∧ t.leafOrder.toFinset = V ∧
      ∀ C, C ∈ t.clades ↔ H.cell C ∧ C.Nonempty ∧ C ⊆ V := by
  by_cases big : 1 < V.card
  · let s := H.split V hv big
    have kids : H.cell s.left ∧ H.cell s.right := H.kids V hv big
    have dl := Finset.card_lt_card s.lproper
    have dr := Finset.card_lt_card s.rproper
    obtain ⟨l, nl, el, cl⟩ := model H s.left kids.1 s.left_nonempty
    obtain ⟨r, nr, er, cr⟩ := model H s.right kids.2 s.right_nonempty
    have eq : (fork l r).leafOrder.toFinset = V := by
      simp [leafOrder, el, er, s.union_eq]
    refine ⟨fork l r, List.nodup_append.mpr ⟨nl, nr, ?_⟩, eq, fun C => ?_⟩
    · rintro a ha b hb rfl
      exact Finset.disjoint_left.mp s.disjoint
        (el ▸ List.mem_toFinset.mpr ha) (er ▸ List.mem_toFinset.mpr hb)
    · rw [clades, eq, Finset.mem_insert, Finset.mem_union, cl, cr]
      constructor
      · rintro (rfl | ⟨cell, pos, sub⟩ | ⟨cell, pos, sub⟩)
        · exact ⟨hv, ne, Finset.Subset.rfl⟩
        · exact ⟨cell, pos, sub.trans s.left_sub⟩
        · exact ⟨cell, pos, sub.trans s.right_sub⟩
      · rintro ⟨cell, pos, sub⟩
        by_cases e : C = V
        · exact Or.inl e
        exact Or.inr ((s.cut_of_proper (sub.ssubset_of_ne e)
          (H.lam cell kids.1) (H.lam cell kids.2)).imp
          (fun h => ⟨cell, pos, h⟩) (fun h => ⟨cell, pos, h⟩))
  · have := Finset.card_pos.mpr ne
    obtain ⟨a, eq⟩ := Finset.card_eq_one.mp (show V.card = 1 by omega)
    subst V
    refine ⟨leaf a, by simp [leafOrder], by simp [leafOrder], fun C => ?_⟩
    simp only [clades, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hv, ne, Finset.Subset.rfl⟩
    · rintro ⟨_, ⟨b, hb⟩, sub⟩
      have e := Finset.mem_singleton.mp (sub hb)
      subst b
      exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hb)
termination_by V.card

private theorem realize_hierarchy (H : Hierarchy X) (ne : X.Nonempty) :
    ∃ t : PlaneTree, t.leafOrder.Nodup ∧ t.leafOrder.toFinset = X ∧
      ∀ S ⊆ X, ∀ p, H.Fits S p ↔ Skew S p ∧ Realizes t id S p := by
  obtain ⟨t, nd, eq, cells⟩ := model H X H.root ne
  let F : Frame X := ⟨t, nd, id, fun _ _ _ _ h => h, fun _ hx => eq.symm.subset hx⟩
  have pull_eq {C : Finset Nat} (hc : C ∈ t.clades) : pull X id C = C := by
    have sub := ((cells C).mp hc).2.2
    ext a
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨sub h, h⟩⟩
  refine ⟨t, nd, eq, fun S hs p => ?_⟩
  change H.Fits S p ↔ Skew S p ∧ Realizes F.tree F.lab S p
  rw [← F.fits_iff hs]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro _ ⟨C, hc, rfl⟩
    change Interval S (pull X id C) p
    rw [pull_eq hc]
    exact h.2 C ((cells C).mp hc).1
  · intro h
    refine ⟨h.1, fun C hc a ha ca => ?_⟩
    have mem := (cells C).mpr ⟨hc, ⟨a, ca⟩, H.sub hc⟩
    exact h.2 C ⟨C, mem, pull_eq mem⟩ ha ca

private theorem zero_iff (T : Tanglegram) (S : Finset Nat) (hs : S ⊆ T.labels) :
    crossingNumberOn T S = 0 ↔
      ∃ p, (Skew S p ∧ Realizes T.left id S p) ∧ (Skew S p ∧ Realizes T.right id S p) := by
  have agree (u : Orientation T.left) (v : Orientation T.right) {a b : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
      Tanglegram.Crosses (layoutOf T u v) {a, b} ↔ pairBefore T.left u a b ≠ pairBefore T.right v a b := by
    rw [crosses_pair_iff T u v (hs ha) (hs hb) ne, crossingParity]
    cases pairBefore T.left u a b <;> cases pairBefore T.right v a b <;> decide
  constructor
  · intro zero
    obtain ⟨l, hl, card⟩ := exists_crossingNumberOn_layout T S
    obtain ⟨u, v, rfl⟩ := (mem_layouts_iff_exists_orientation T l).mp hl
    have empty := Finset.card_eq_zero.mp (card.trans zero)
    have sk : Skew S (pairBefore T.left u) := fun a ha b hb ne =>
      pairBefore_swap u T.leftNodup (List.mem_toFinset.mp (hs hb))
        (List.mem_toFinset.mp (hs ha)) ne.symm
    refine ⟨_, ⟨sk, u, fun _ _ _ _ _ => rfl⟩, sk, v, ?_⟩
    intro a ha b hb ne
    by_contra diff
    have sub : ({a, b} : Finset Nat) ⊆ S :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    have mem : ({a, b} : Finset Nat) ∈ crossingsOn T S (layoutOf T u v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨sub.trans hs, Finset.card_eq_two.mpr ⟨a, b, ne, rfl⟩⟩,
          (agree u v ha hb ne).mpr diff⟩, sub⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  · rintro ⟨p, ⟨_, u, hu⟩, _, v, hv⟩
    have empty : crossingsOn T S (layoutOf T u v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hc, sub⟩ := Finset.mem_filter.mp he
      obtain ⟨pair, inv⟩ := Finset.mem_filter.mp hc
      obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp pair).2
      have ha := sub (show a ∈ ({a, b} : Finset Nat) by simp)
      have hb := sub (show b ∈ ({a, b} : Finset Nat) by simp)
      exact ((agree u v ha hb ne).mp inv) ((hu a ha b hb ne).symm.trans (hv a ha b hb ne))
    have bound := crossingNumberOn_le T S (layoutOf_mem T u v)
    rw [empty, Finset.card_empty] at bound
    omega

/-- Two panel hierarchies admit a common order if every four-label test passes. -/
theorem pair (A B : Frame X)
    (h : ∀ S ⊆ X, S.card ≤ 4 → ∃ p, A.hierarchy.Fits S p ∧ B.hierarchy.Fits S p) :
    ∃ p, A.hierarchy.Fits X p ∧ B.hierarchy.Fits X p := by
  rcases X.eq_empty_or_nonempty with empty | ne
  · exact h X Finset.Subset.rfl (by simp [empty])
  obtain ⟨l, nl, el, hl⟩ := realize_hierarchy A.hierarchy ne
  obtain ⟨r, nr, er, hr⟩ := realize_hierarchy B.hierarchy ne
  let T : Tanglegram := ⟨l, r, nl, nr, el.trans er.symm⟩
  have labels : T.labels = X := el
  have zero : T.crossingNumber = 0 := by
    by_contra hn
    obtain ⟨S, sub, _, small, pos⟩ :=
      exists_small_restriction_crossing_threshold T 1 Nat.one_pos (by omega)
    have sx : S ⊆ X := labels ▸ sub
    obtain ⟨p, a, b⟩ := h S sx (by omega)
    have := (zero_iff T S sub).mpr ⟨p, (hl S sx p).mp a, (hr S sx p).mp b⟩
    omega
  rw [← crossingNumberOn_labels, labels] at zero
  obtain ⟨p, a, b⟩ := (zero_iff T X labels.symm.subset).mp zero
  exact ⟨p, (hl X Finset.Subset.rfl p).mpr a, (hr X Finset.Subset.rfl p).mpr b⟩

end FourLeaf.Protection.Frame
