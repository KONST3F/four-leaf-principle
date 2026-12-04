import FourLeaf.ProtectionFamily

/-! How a common edge can be lost after adjoining a single extra label. -/

namespace FourLeaf.Protection

variable {X L R V S : Finset ℕ} {g : ℕ}

/-- Every old clade survives, possibly enlarged by the added leaf. -/
def Lifts (A : Hierarchy X) (F : Hierarchy (insert g X)) : Prop :=
  ∀ V, A.cell V → F.cell V ∨ F.cell (insert g V)

private theorem side_eq {D : Finset ℕ} (sub : D ⊆ insert g (L ∪ R))
    (ld : L ⊆ D) (gd : g ∈ D) (dr : Disjoint D R) : D = insert g L := by
  ext x
  constructor
  · intro xd
    rcases Finset.mem_insert.mp (sub xd) with e | xr
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem ((Finset.mem_union.mp xr).resolve_right
        (Finset.disjoint_left.mp dr xd))
  · intro hx
    exact (Finset.mem_insert.mp hx).elim (fun e => e.symm ▸ gd) (fun h => ld h)

private theorem same_side {D : Finset ℕ} (sub : D ⊂ insert g (L ∪ R))
    (ld : L ⊆ D) (rd : R ⊆ D) : D = L ∪ R := by
  have both := Finset.union_subset ld rd
  have ng : g ∉ D := fun h => sub.2 (Finset.insert_subset h both)
  exact Finset.Subset.antisymm
    (fun _ h => (Finset.mem_insert.mp (sub.1 h)).resolve_left (by rintro rfl; contradiction)) both

theorem enlarged_child (H : Hierarchy X)
    (hl : H.cell L) (hr : H.cell R) (ll : L.Nonempty) (_rr : R.Nonempty)
    (gl : g ∉ L) (gr : g ∉ R)
    (hi : H.cell (insert g (L ∪ R))) (no : ¬ H.cell (L ∪ R)) :
    H.cell (insert g L) ∨ H.cell (insert g R) := by
  have gs : g ∈ insert g (L ∪ R) := Finset.mem_insert_self ..
  have lp := (show L ⊂ insert g (L ∪ R) from
    ⟨Finset.subset_union_left.trans (Finset.subset_insert ..), fun h => gl (h gs)⟩)
  have rp := (show R ⊂ insert g (L ∪ R) from
    ⟨Finset.subset_union_right.trans (Finset.subset_insert ..), fun h => gr (h gs)⟩)
  have n : 1 < (insert g (L ∪ R)).card :=
    lt_of_le_of_lt (Finset.card_pos.mpr ll) (Finset.card_lt_card lp)
  let v : ↥H.forks := ⟨_, H.mem_forks.mpr ⟨hi, n⟩⟩
  have d := (H.active v).disjoint
  obtain ⟨a, b⟩ := H.active_kids v
  have subL : _ ⊆ insert g (L ∪ R) := (H.active v).left_sub
  have subR : _ ⊆ insert g (L ∪ R) := (H.active v).right_sub
  have pos := (H.active v).mem_iff.mp gs
  rcases H.splits_subset v hl lp with l | l <;> rcases H.splits_subset v hr rp with r | r
  · exact (no ((same_side (H.active v).lproper l r) ▸ a)).elim
  · rcases pos with h | h
    · exact Or.inl ((side_eq subL l h (d.mono_right r)) ▸ a)
    · rw [Finset.union_comm] at subR
      exact Or.inr ((side_eq subR r h (d.symm.mono_right l)) ▸ b)
  · rcases pos with h | h
    · rw [Finset.union_comm] at subL
      exact Or.inr ((side_eq subL r h (d.mono_right l)) ▸ a)
    · exact Or.inl ((side_eq subR l h (d.symm.mono_right r)) ▸ b)
  · exact (no ((same_side (H.active v).rproper l r) ▸ b)).elim

/-- If a lift omits the old clade, the new leaf enters one of the children. -/
theorem Lifts.inside {A : Hierarchy X} {F : Hierarchy (insert g X)} (h : Lifts A F)
    (ng : g ∉ X) (v : ↥A.forks) (no : ¬ F.cell v.val) :
    F.cell (insert g v.val) ∧
      (F.cell (insert g (A.active v).left) ∨ F.cell (insert g (A.active v).right)) := by
  have hv := (h _ (A.mem_forks.mp v.2).1).resolve_left no
  refine ⟨hv, ?_⟩
  obtain ⟨l, r⟩ := A.active_kids v
  rcases h _ l with hl | hl
  · rcases h _ r with hr | hr
    · exact enlarged_child F hl hr (A.active v).left_nonempty (A.active v).right_nonempty
        (fun m => ng (A.sub l m)) (fun m => ng (A.sub r m))
        (by rwa [(A.active v).union_eq]) (by rwa [(A.active v).union_eq])
    · exact Or.inr hr
  · exact Or.inl hl

/-- If the larger lift is absent, the leaf joins the sibling or lies outside
the parent clade. Both alternatives are visible on the selected representatives. -/
theorem Lifts.outside {A : Hierarchy X} {F : Hierarchy (insert g X)} (h : Lifts A F)
    (ng : g ∉ X) {v : ↥A.forks} (s : Sibling A v S) (no : ¬ F.cell (insert g v.val)) :
    F.cell v.val ∧ (F.cell (insert g S) ∨ F.cell (v.val ∪ S)) := by
  have hv := (h _ (A.mem_forks.mp v.2).1).resolve_right no
  refine ⟨hv, ?_⟩
  rcases h _ s.parent with hp | hp
  · exact Or.inr hp
  by_cases old : F.cell (v.val ∪ S)
  · exact Or.inr old
  rcases h _ s.cell with hs | hs
  · obtain ⟨a, ha, _⟩ := A.varies_self v
    exact Or.inl ((enlarged_child F hv hs ⟨a, ha⟩ s.nonempty
      (fun m => ng (A.active_sub v m)) (fun m => ng (s.sub m)) hp old).resolve_left no)
  · exact Or.inl hs

end FourLeaf.Protection
