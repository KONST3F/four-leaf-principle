import FourLeaf.ProtectionCollect

/-! On each side, use the identity on marks and map the auxiliary leaf
to one chosen member of its component. The auxiliary name may itself
be one of the old labels, since only injectivity on the panel matters. -/

namespace FourLeaf.Protection

open Tanglegrams

variable {W J I : Finset ℕ} {g : ℕ}

structure Side (W J : Finset ℕ) where
  t : PlaneTree
  nd : t.leafOrder.Nodup
  old : W ⊆ t.leafLabels
  marked : J ⊆ t.leafLabels
  dis : Disjoint W J

namespace Side

variable (D : Side W J)

def base : Frame J where
  tree := D.t
  nodup := D.nd
  lab := id
  inj := fun _ _ _ _ h => h
  inside := fun _ h => D.marked h

private theorem atLeaf_inj (ng : g ∉ J) (x : ℕ) (nx : x ∉ J) :
    Set.InjOn (atLeaf g x) (↑(insert g J) : Set ℕ) := by
  intro a ha b hb e
  rcases Finset.mem_insert.mp ha with rfl | aj <;> rcases Finset.mem_insert.mp hb with rfl | bj
  · rfl
  · have ne : b ≠ a := fun h => ng (h ▸ bj)
    simp [atLeaf, ne] at e
    exact (nx (e.symm ▸ bj)).elim
  · have ne : a ≠ b := fun h => ng (h ▸ aj)
    simp [atLeaf, ne] at e
    exact (nx (e ▸ aj)).elim
  · have an : a ≠ g := fun h => ng (h ▸ aj)
    have bn : b ≠ g := fun h => ng (h ▸ bj)
    simpa [atLeaf, an, bn] using e

def extra (ng : g ∉ J) (x : ↥W) : Frame (insert g J) where
  tree := D.t
  nodup := D.nd
  lab := atLeaf g x.val
  inj := atLeaf_inj ng x.val (Finset.disjoint_left.mp D.dis x.2)
  inside := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | m
    · subst a
      simpa [atLeaf] using D.old x.2
    · have n : a ≠ g := fun e => ng (e ▸ m)
      simpa [atLeaf, n] using D.marked m

theorem lifts (R : Traces) (ng : g ∉ J) (x : ↥W) :
    Lifts (R.view D.base) (R.view (D.extra ng x)) := by
  refine R.lifts _ _ rfl ?_
  intro a ha
  have n : a ≠ g := fun e => ng (e ▸ ha)
  simp [base, extra, atLeaf, n]

end Side

namespace Traces

variable (R : Traces) (L M : Side W J) (ng : g ∉ J) (r : Setoid ↥W)

def groups : R.Groups (R.view L.base) (R.view M.base) g (Quotient r) where
  member i F := ∃ x, Quotient.mk r x = i ∧ (F = L.extra ng x ∨ F = M.extra ng x)
  lift := by
    rintro _ _ ⟨x, _, rfl | rfl⟩
    · exact Or.inl (L.lifts R ng x)
    · exact Or.inr (M.lifts R ng x)
  left := by
    intro i
    obtain ⟨x, rfl⟩ := Quotient.exists_rep i
    exact ⟨L.extra ng x, ⟨x, rfl, Or.inl rfl⟩, L.lifts R ng x⟩
  right := by
    intro i
    obtain ⟨x, rfl⟩ := Quotient.exists_rep i
    exact ⟨M.extra ng x, ⟨x, rfl, Or.inr rfl⟩, M.lifts R ng x⟩

theorem groups_iff {T : Tanglegram} (l : L.t = T.left) (m : M.t = T.right) (sub : I ⊆ J) :
    (R.groups L M ng r).Compatible I ↔ Panels T W I g r := by
  have s := Finset.insert_subset_insert g sub
  constructor
  · rintro ⟨p, e, h⟩
    refine ⟨p, e, fun x => ?_⟩
    have hl := (R.fits (L.extra ng x) s _).mp (h _ _ ⟨x, rfl, Or.inl rfl⟩)
    have hr := (R.fits (M.extra ng x) s _).mp (h _ _ ⟨x, rfl, Or.inr rfl⟩)
    rw [← l, ← m]
    exact ⟨hl.1, hl.2, hr.2⟩
  · rintro ⟨p, e, h⟩
    rw [← l, ← m] at h
    refine ⟨p, e, ?_⟩
    rintro _ _ ⟨x, rfl, rfl | rfl⟩
    · exact (R.fits _ s _).mpr ⟨(h x).1, (h x).2.1⟩
    · exact (R.fits _ s _).mpr ⟨(h x).1, (h x).2.2⟩

variable {T : Tanglegram}

def sideL (hw : W ⊆ T.labels) (hj : J ⊆ T.labels) (hd : Disjoint W J) : Side W J :=
  ⟨T.left, T.leftNodup, hw, hj, hd⟩

def sideR (hw : W ⊆ T.labels) (hj : J ⊆ T.labels) (hd : Disjoint W J) : Side W J :=
  ⟨T.right, T.rightNodup, hw.trans (Critical.right_labels_eq T).symm.subset,
    hj.trans (Critical.right_labels_eq T).symm.subset, hd⟩

include R ng in
theorem panels_local (hw : W ⊆ T.labels) (hj : J ⊆ T.labels) (hd : Disjoint W J)
    (loc : ∀ I ⊆ J, I.card ≤ 4 → Panels T W I g r) :
    Panels T W J g r := by
  let L := sideL hw hj hd
  let M := sideR hw hj hd
  apply (R.groups_iff L M ng r (T := T) rfl rfl Finset.Subset.rfl).mp
  apply Groups.merge _ ng
  intro I sub n
  exact (R.groups_iff L M ng r (T := T) rfl rfl sub).mpr (loc I sub n)

include R in
/-- The empty ordinary set has no component to represent the marked order.
It is precisely the two-frame base case. -/
theorem marks_only (hj : J ⊆ T.labels)
    (equiv : ∀ I ⊆ J, Protectable T ∅ I ↔
      ∃ p, Skew I p ∧ Realizes T.left id I p ∧ Realizes T.right id I p)
    (loc : ∀ I ⊆ J, I.card ≤ 4 → Protectable T ∅ I) :
    Protectable T ∅ J := by
  let L := (sideL (Finset.empty_subset _) hj (by simp)).base
  let M := (sideR (Finset.empty_subset _) hj (by simp)).base
  obtain ⟨p, l, m⟩ := R.pair L M (by
    intro I sub n
    obtain ⟨p, h, x, y⟩ := (equiv I sub).mp (loc I sub n)
    exact ⟨p, (R.fits L sub _).mpr ⟨h, x⟩, (R.fits M sub _).mpr ⟨h, y⟩⟩)
  have hl := (R.fits L Finset.Subset.rfl _).mp l
  have hm := (R.fits M Finset.Subset.rfl _).mp m
  exact (equiv J Finset.Subset.rfl).mpr ⟨p, hl.1, hl.2, hm.2⟩

end Traces
end FourLeaf.Protection
