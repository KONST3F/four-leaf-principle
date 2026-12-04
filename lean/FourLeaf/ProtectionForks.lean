import FourLeaf.ProtectionIntervals

/-! Spanning forks, parent witnesses, and Boolean readings of an orientation. -/

namespace FourLeaf.Protection

variable {X V S U : Finset ℕ}

namespace Split

theorem lproper (s : Split V) : s.left ⊂ V := by
  obtain ⟨b, hb⟩ := s.right_nonempty
  exact ⟨s.left_sub, fun h => Finset.disjoint_left.mp s.disjoint (h (s.right_sub hb)) hb⟩

theorem rproper (s : Split V) : s.right ⊂ V := by
  obtain ⟨a, ha⟩ := s.left_nonempty
  exact ⟨s.right_sub, fun h => Finset.disjoint_left.mp s.disjoint ha (h (s.left_sub ha))⟩

theorem cut_of_proper (s : Split V) (h : U ⊂ V)
    (hl : Lam U s.left) (hr : Lam U s.right) : U ⊆ s.left ∨ U ⊆ s.right := by
  rcases hl with l | l | l
  · exact Or.inl l
  · rcases hr with r | r | r
    · exact Or.inr r
    · exact (h.2 (fun a ha => (s.mem_iff.mp ha).elim (fun t => l t) (fun t => r t))).elim
    · exact Or.inl (fun _ ha => (s.mem_iff.mp (h.1 ha)).resolve_right
        (Finset.disjoint_left.mp r ha))
  · exact Or.inr (fun _ ha => (s.mem_iff.mp (h.1 ha)).resolve_left
      (Finset.disjoint_left.mp l ha))

end Split

namespace Hierarchy

variable (H : Hierarchy X)

def active (v : ↥H.forks) : Split v.val :=
  H.split v.val (H.mem_forks.mp v.2).1 (H.mem_forks.mp v.2).2

theorem active_kids (v : ↥H.forks) :
    H.cell (H.active v).left ∧ H.cell (H.active v).right :=
  H.kids _ _ _

theorem active_sub (v : ↥H.forks) : v.val ⊆ X := H.sub (H.mem_forks.mp v.2).1

theorem splits_subset (v : ↥H.forks) (hu : H.cell U) (hs : U ⊂ v.val) :
    U ⊆ (H.active v).left ∨ U ⊆ (H.active v).right :=
  (H.active v).cut_of_proper hs (H.lam hu (H.active_kids v).1) (H.lam hu (H.active_kids v).2)

/-- The smallest cluster containing a set of at least two leaves has a witness
in each child. -/
theorem exists_span (hs : S ⊆ X) (hn : 1 < S.card) :
    ∃ v : ↥H.forks, S ⊆ v.val ∧ (S ∩ (H.active v).left).Nonempty ∧
      (S ∩ (H.active v).right).Nonempty ∧
      ∀ C, H.cell C → S ⊆ C → v.val ⊆ C := by
  classical
  let options := H.forks.filter fun C => S ⊆ C
  have nonempty : options.Nonempty :=
    ⟨X, Finset.mem_filter.mpr
      ⟨H.mem_forks.mpr ⟨H.root, hn.trans_le (Finset.card_le_card hs)⟩, hs⟩⟩
  obtain ⟨V, hv, hm⟩ := Finset.exists_min_image options Finset.card nonempty
  obtain ⟨hf, sub⟩ := Finset.mem_filter.mp hv
  let v : ↥H.forks := ⟨V, hf⟩
  have least (C) (hc : H.cell C) (hsc : S ⊆ C) : V ⊆ C := by
    rcases H.lam (H.mem_forks.mp hf).1 hc with h | h | h
    · exact h
    · have hc' := H.mem_forks.mpr ⟨hc, hn.trans_le (Finset.card_le_card hsc)⟩
      exact (Finset.eq_of_subset_of_card_le h (hm C (Finset.mem_filter.mpr ⟨hc', hsc⟩))).symm.subset
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact (Finset.disjoint_left.mp h (sub ha) (hsc ha)).elim
  have nl : ¬ S ⊆ (H.active v).left :=
    fun h => (H.active v).lproper.2 (least _ (H.active_kids v).1 h)
  have nr : ¬ S ⊆ (H.active v).right :=
    fun h => (H.active v).rproper.2 (least _ (H.active_kids v).2 h)
  obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp nr
  obtain ⟨b, hb, hnb⟩ := Finset.not_subset.mp nl
  exact ⟨v, sub,
    ⟨a, Finset.mem_inter.mpr ⟨ha, ((H.active v).mem_iff.mp (sub ha)).resolve_right hna⟩⟩,
    ⟨b, Finset.mem_inter.mpr ⟨hb, ((H.active v).mem_iff.mp (sub hb)).resolve_left hnb⟩⟩, least⟩

theorem exists_parent (v : ↥H.forks) (hn : v.val ≠ X) :
    ∃ u : ↥H.forks, v.val ⊂ u.val ∧
      (v.val = (H.active u).left ∨ v.val = (H.active u).right) := by
  classical
  let options := H.forks.filter fun C => v.val ⊂ C
  have nonempty : options.Nonempty :=
    ⟨X, Finset.mem_filter.mpr ⟨H.mem_forks.mpr ⟨H.root,
      (H.mem_forks.mp v.2).2.trans_le (Finset.card_le_card (H.active_sub v))⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨H.active_sub v, hn⟩⟩⟩
  obtain ⟨U, hu, hm⟩ := Finset.exists_min_image options Finset.card nonempty
  obtain ⟨hf, sub⟩ := Finset.mem_filter.mp hu
  let u : ↥H.forks := ⟨U, hf⟩
  have eq (C) (hc : H.cell C) (hs : C ⊂ u.val) (hv : v.val ⊆ C) : v.val = C := by
    by_contra h
    have hc' := H.mem_forks.mpr ⟨hc, (H.mem_forks.mp v.2).2.trans_le (Finset.card_le_card hv)⟩
    exact Nat.not_le_of_gt (Finset.card_lt_card hs)
      (hm C (Finset.mem_filter.mpr ⟨hc', Finset.ssubset_iff_subset_ne.mpr ⟨hv, h⟩⟩))
  exact ⟨u, sub, (H.splits_subset u (H.mem_forks.mp v.2).1 sub).imp
    (eq _ (H.active_kids u).1 (H.active u).lproper)
    (eq _ (H.active_kids u).2 (H.active u).rproper)⟩

noncomputable def read (p : OrderBits) (v : ↥H.forks) : Bool :=
  p (H.active v).left_nonempty.choose (H.active v).right_nonempty.choose

theorem read_eq {p : OrderBits} (h : H.Fits X p) (v : ↥H.forks) {a b : ℕ}
    (ha : a ∈ (H.active v).left) (hb : b ∈ (H.active v).right) : H.read p v = p a b := by
  have l := (H.active v).left_sub.trans (H.active_sub v)
  have r := (H.active v).right_sub.trans (H.active_sub v)
  have i := (H.active v).left_nonempty.choose_spec
  have j := (H.active v).right_nonempty.choose_spec
  exact (H.active v).constant h.1 (h.2 _ (H.active_kids v).1)
    (h.2 _ (H.active_kids v).2) (l i) i (r j) j (l ha) ha (r hb) hb

theorem read_agree {p q : OrderBits} (hp : H.Fits X p) (hq : H.Fits X q)
    (v : ↥H.forks) (he : H.read p v = H.read q v) {a b : ℕ}
    (ha : a ∈ v.val) (hb : b ∈ v.val)
    (hd : decide (a ∈ (H.active v).left) ≠ decide (b ∈ (H.active v).left)) :
    p a b = q a b := by
  rcases (H.active v).opposite ha hb hd with ⟨l, r⟩ | ⟨l, r⟩
  · exact (H.read_eq hp v l r).symm.trans (he.trans (H.read_eq hq v l r))
  · have hne : a ≠ b := by rintro rfl; exact hd rfl
    rw [hp.1 (H.active_sub v ha) (H.active_sub v hb) hne,
      hq.1 (H.active_sub v ha) (H.active_sub v hb) hne,
      ← H.read_eq hp v l r, ← H.read_eq hq v l r, he]

theorem agree_read {p q : OrderBits} (hp : H.Fits X p) (hq : H.Fits X q)
    (v : ↥H.forks) {a b : ℕ} (ha : a ∈ v.val) (hb : b ∈ v.val)
    (hd : decide (a ∈ (H.active v).left) ≠ decide (b ∈ (H.active v).left))
    (he : p a b = q a b) : H.read p v = H.read q v := by
  rcases (H.active v).opposite ha hb hd with ⟨l, r⟩ | ⟨l, r⟩
  · rw [H.read_eq hp v l r, H.read_eq hq v l r, he]
  · have hne : a ≠ b := by rintro rfl; exact hd rfl
    rw [hp.1 (H.active_sub v ha) (H.active_sub v hb) hne,
      hq.1 (H.active_sub v ha) (H.active_sub v hb) hne] at he
    rw [H.read_eq hp v l r, H.read_eq hq v l r]
    simpa using he

end Hierarchy
end FourLeaf.Protection
