import FourLeaf.InteractionTrace
import FourLeaf.InteractionSpec

/-! # Support of changes on unmarked pairs

A nonzero contribution at a nonempty trace requires two opposite lifts, one
in each tree. Every clade carrying the pair therefore contains this trace.
-/

namespace FourLeaf.Interaction

open Tanglegrams

variable {T : Tanglegram} {S L R : Family} {D B K : Labels} {x y z : Nat} {f : Coeff}

theorem mass_comm (S : Family) (f : Coeff) (x y : Nat) :
    mass S f {x, y} = mass S f {y, x} := by rw [Finset.pair_comm]

theorem mass_add_union (h : Disjoint L R) (f : Coeff) (K : Labels) :
    mass (L ∪ R) f K = mass L f K + mass R f K :=
  Finset.sum_union h

theorem fiber_union (T : Tanglegram) (D B : Labels) :
    fiber (forest T) D B = lifts T.left D B ∪ lifts T.right D B := by
  simp [forest, fiber, lifts, Finset.filter_union]

theorem common_lift (t : PlaneTree) {C : Labels} (hc : C ∈ lifts t D B) :
    C ∈ t.clades ∧ B ⊆ C :=
  ⟨(Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2 ▸ Finset.inter_subset_left⟩

theorem lifts_nested {t : PlaneTree} (ht : t.leafOrder.Nodup) (hb : B.Nonempty)
    {C E : Labels} (hc : C ∈ lifts t D B) (he : E ∈ lifts t D B) :
    C ⊆ E ∨ E ⊆ C := by
  obtain ⟨h₁, h₂⟩ := common_lift t hc
  obtain ⟨h₃, h₄⟩ := common_lift t he
  obtain ⟨b, hb⟩ := hb
  rcases PlaneTree.clades_laminar ht h₁ h₃ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Finset.disjoint_left.mp h (h₂ hb) (h₄ hb)).elim

theorem mass_of_all (h : ∀ C ∈ S, x ∈ C) :
    mass S f {x} = mass S f ∅ := by
  apply mass_congr
  intro C hc
  simp [h C hc]

theorem mass_of_uniform (hx : Uniform S x) (hz : mass S f ∅ = 0) :
    mass S f {x} = 0 := by
  rcases hx with h | h
  · exact (mass_of_all h).trans hz
  · exact mass_zero_of_no_clade fun C hc hs => h C hc (Finset.singleton_subset_iff.mp hs)

theorem pair_of_uniform (hx : Uniform S x) (hy : mass S f {y} = 0) :
    mass S f {x, y} = 0 := by
  rcases hx with h | h
  · rw [← hy]
    apply mass_congr
    intro C hc
    simp [Finset.insert_subset_iff, h C hc]
  · exact mass_zero_of_no_clade fun C hc hs => h C hc (Finset.insert_subset_iff.mp hs).1

theorem exclusive (hx : mass S f {x} = 0) (hne : mass S f {x, y} ≠ 0) :
    ∃ C ∈ S, x ∈ C ∧ y ∉ C := by
  by_contra! h
  apply hne
  rw [← hx]
  apply mass_congr
  intro C hc
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact and_iff_left_of_imp (h C hc)

theorem opposite_lifts (hb : B.Nonempty)
    (hx : mass (fiber (forest T) D B) f {x} = 0)
    (hy : mass (fiber (forest T) D B) f {y} = 0)
    (hne : mass (fiber (forest T) D B) f {x, y} ≠ 0) :
    ∃ C ∈ lifts T.left D B, ∃ E ∈ lifts T.right D B,
      (x ∈ C ∧ y ∉ C ∧ y ∈ E ∧ x ∉ E) ∨ (y ∈ C ∧ x ∉ C ∧ x ∈ E ∧ y ∉ E) := by
  obtain ⟨C, hc, hxc, hyc⟩ := exclusive hx hne
  rw [mass_comm] at hne
  obtain ⟨E, he, hye, hxe⟩ := exclusive hy hne
  rw [fiber_union] at hc he
  have hn : ¬ (C ⊆ E ∨ E ⊆ C) :=
    fun h => h.elim (fun he' => hxe (he' hxc)) (fun hc' => hyc (hc' hye))
  rcases Finset.mem_union.mp hc with hl | hr <;>
    rcases Finset.mem_union.mp he with hl' | hr'
  · exact (hn (lifts_nested T.leftNodup hb hl hl')).elim
  · exact ⟨C, hl, E, hr', Or.inl ⟨hxc, hyc, hye, hxe⟩⟩
  · exact ⟨E, hl', C, hr, Or.inr ⟨hye, hxe, hxc, hyc⟩⟩
  · exact (hn (lifts_nested T.rightNodup hb hr hr')).elim

private theorem contains_trace {t : PlaneTree} (ht : t.leafOrder.Nodup)
    {C E : Labels} (hc : C ∈ t.clades) (he : E ∈ lifts t D B)
    (hx : x ∈ C) (hy : y ∈ C)
    (hex : (x ∈ E ∧ y ∉ E) ∨ (y ∈ E ∧ x ∉ E)) :
    B ⊆ C := by
  obtain ⟨hm, hs⟩ := common_lift t he
  rcases PlaneTree.clades_laminar ht hc hm with h | h | h
  · exact (hex.elim (fun he' => he'.2 (h hy)) (fun he' => he'.2 (h hx))).elim
  · exact hs.trans h
  · exact (hex.elim (fun he' => Finset.disjoint_left.mp h hx he'.1)
      (fun he' => Finset.disjoint_left.mp h hy he'.1)).elim

/-- A nonzero contribution to an unmarked pair can only live at the least
trace of a clade containing the pair. -/
theorem least_trace (hB : B ⊆ D)
    (hx : B.Nonempty → mass (fiber (forest T) D B) f {x} = 0)
    (hy : B.Nonempty → mass (fiber (forest T) D B) f {y} = 0)
    (hne : mass (fiber (forest T) D B) f {x, y} ≠ 0) :
    ∀ C ∈ forest T, x ∈ C → y ∈ C → B ⊆ C ∩ D := by
  intro C hc hxc hyc
  rcases B.eq_empty_or_nonempty with rfl | hb
  · exact Finset.empty_subset _
  obtain ⟨L, hl, R, hr, ho⟩ := opposite_lifts hb (hx hb) (hy hb) hne
  apply Finset.subset_inter _ hB
  rcases Finset.mem_union.mp hc with hm | hm
  · apply contains_trace T.leftNodup hm hl hxc hyc
    exact ho.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  · apply contains_trace T.rightNodup hm hr hxc hyc
    exact ho.symm.imp (fun h => h.2.2) (fun h => h.2.2)

/-- The only possible trace does not depend on the two coefficient vectors. -/
theorem same_trace {g : Coeff} {E : Labels} (hB : B ⊆ D) (hE : E ⊆ D)
    (hx : B.Nonempty → mass (fiber (forest T) D B) f {x} = 0)
    (hy : B.Nonempty → mass (fiber (forest T) D B) f {y} = 0)
    (hx' : E.Nonempty → mass (fiber (forest T) D E) g {x} = 0)
    (hy' : E.Nonempty → mass (fiber (forest T) D E) g {y} = 0)
    (hb : mass (fiber (forest T) D B) f {x, y} ≠ 0)
    (he : mass (fiber (forest T) D E) g {x, y} ≠ 0) : B = E := by
  have find : ∀ (M : Labels) (v : Coeff), mass (fiber (forest T) D M) v {x, y} ≠ 0 →
      ∃ C ∈ forest T, x ∈ C ∧ y ∈ C ∧ C ∩ D = M := by
    intro M v hm
    by_contra! hn
    apply hm
    apply mass_zero_of_no_clade
    intro C hc hs
    obtain ⟨h₁, h₂⟩ := mem_fiber.mp hc
    obtain ⟨h₃, h₄⟩ := Finset.insert_subset_iff.mp hs
    exact hn C h₁ h₃ (Finset.singleton_subset_iff.mp h₄) h₂
  obtain ⟨C, hc, hxc, hyc, rfl⟩ := find B f hb
  obtain ⟨A, ha, hxa, hya, rfl⟩ := find E g he
  exact Finset.Subset.antisymm (least_trace hB hx hy hb A ha hxa hya)
    (least_trace hE hx' hy' he C hc hxc hyc)


theorem zero_of_chain {t : PlaneTree} (ht : t.leafOrder.Nodup) (hb : B.Nonempty)
    (hx : mass (lifts t D B) f {x} = 0) (hy : mass (lifts t D B) f {y} = 0) :
    mass (lifts t D B) f {x, y} = 0 := by
  by_contra hn
  obtain ⟨C, hc, hxc, hyc⟩ := exclusive hx hn
  rw [mass_comm] at hn
  obtain ⟨E, he, hye, hxe⟩ := exclusive hy hn
  exact (lifts_nested ht hb hc he).elim (fun h => hxe (h hxc)) (fun h => hyc (h hye))

theorem mass_of_none (h : ∀ C ∈ S, x ∉ C) : mass S f {x} = 0 :=
  mass_zero_of_no_clade fun C hc hs => h C hc (Finset.singleton_subset_iff.mp hs)

private theorem separate_totals
    (hl : ∀ C ∈ L, z ∈ C) (hr : ∀ C ∈ R, z ∉ C)
    (ht : mass (L ∪ R) f ∅ = 0) (hz : mass (L ∪ R) f {z} = 0) :
    Disjoint L R ∧ mass L f ∅ = 0 ∧ mass R f ∅ = 0 := by
  have hd : Disjoint L R := Finset.disjoint_left.mpr fun C hc he => hr C he (hl C hc)
  rw [mass_add_union hd, mass_of_all hl, mass_of_none hr, add_zero] at hz
  rw [mass_add_union hd, hz, zero_add] at ht
  exact ⟨hd, hz, ht⟩

theorem straddling_totals (hs : Straddles L R z)
    (ht : mass (L ∪ R) f ∅ = 0) (hz : mass (L ∪ R) f {z} = 0) :
    Disjoint L R ∧ mass L f ∅ = 0 ∧ mass R f ∅ = 0 := by
  rcases hs with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact separate_totals hl hr ht hz
  · rw [Finset.union_comm] at ht hz
    obtain ⟨hd, h₁, h₂⟩ := separate_totals hr hl ht hz
    exact ⟨hd.symm, h₂, h₁⟩

theorem separate_rows (hd : Disjoint L R) (hl : mass L f ∅ = 0) (hr : mass R f ∅ = 0)
    (hu : Uniform L x ∨ Uniform R x) (hx : mass (L ∪ R) f {x} = 0) :
    mass L f {x} = 0 ∧ mass R f {x} = 0 := by
  rw [mass_add_union hd] at hx
  rcases hu with h | h
  · have h₁ := mass_of_uniform h hl
    rw [h₁, zero_add] at hx
    exact ⟨h₁, hx⟩
  · have h₂ := mass_of_uniform h hr
    rw [h₂, add_zero] at hx
    exact ⟨hx, h₂⟩

theorem straddling_zero (hb : B.Nonempty)
    (hs : Straddles (lifts T.left D B) (lifts T.right D B) z)
    (ux : Uniform (lifts T.left D B) x ∨ Uniform (lifts T.right D B) x)
    (uy : Uniform (lifts T.left D B) y ∨ Uniform (lifts T.right D B) y)
    (ht : mass (fiber (forest T) D B) f ∅ = 0)
    (hz : mass (fiber (forest T) D B) f {z} = 0)
    (hx : mass (fiber (forest T) D B) f {x} = 0)
    (hy : mass (fiber (forest T) D B) f {y} = 0) :
    mass (fiber (forest T) D B) f {x, y} = 0 := by
  rw [fiber_union] at ht hz hx hy ⊢
  obtain ⟨hd, hl, hr⟩ := straddling_totals hs ht hz
  obtain ⟨hx₁, hx₂⟩ := separate_rows hd hl hr ux hx
  obtain ⟨hy₁, hy₂⟩ := separate_rows hd hl hr uy hy
  rw [mass_add_union hd, zero_of_chain T.leftNodup hb hx₁ hy₁,
    zero_of_chain T.rightNodup hb hx₂ hy₂, add_zero]

/-- If a lift contains an unmarked leaf on every occasion, the trace cannot
be a singleton. Every marked singleton is itself a clade. -/
theorem card_of_all (hD : D ⊆ T.labels) (hx : x ∉ D) (hB : B ⊆ D) (hb : B.Nonempty)
    (h : ∀ C ∈ lifts T.left D B, x ∈ C) : 2 ≤ B.card := by
  by_contra! hn
  obtain ⟨a, ha⟩ := hb
  have he : B = {a} := Eq.symm (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr ha) (by simp; omega))
  have hm : {a} ∈ T.left.clades :=
    PlaneTree.singleton_mem_clades (List.mem_toFinset.mp (hD (hB ha)))
  have hp := h {a} (Finset.mem_filter.mpr ⟨hm,
    (Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hB ha))).trans he.symm⟩)
  exact hx (hB (Finset.mem_singleton.mp hp ▸ ha))

theorem card_of_straddles (hD : D ⊆ T.labels) (hx : x ∉ D) (hB : B ⊆ D)
    (hb : B.Nonempty) (hs : Straddles (lifts T.left D B) (lifts T.right D B) x) :
    2 ≤ B.card := by
  rcases hs with ⟨hl, _⟩ | ⟨hr, _⟩
  · exact card_of_all hD hx hB hb hl
  · by_contra! hn
    obtain ⟨a, ha⟩ := hb
    have he : B = {a} := Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ha) (by simp; omega))
    have hm : {a} ∈ T.right.clades :=
      PlaneTree.singleton_mem_clades (List.mem_toFinset.mp (T.sameLabels ▸ hD (hB ha)))
    have hp := hr {a} (Finset.mem_filter.mpr ⟨hm,
      (Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hB ha))).trans he.symm⟩)
    exact hx (hB (Finset.mem_singleton.mp hp ▸ ha))

/-- For fixed endpoints, every nonzero trace agrees even across changes.
This makes it possible to swap coefficients trace by trace. -/
def Rows (T : Tanglegram) (D : Labels) (f : Coeff) (x : Nat) : Prop :=
  ∀ B ⊆ D, B.Nonempty → mass (fiber (forest T) D B) f {x} = 0

theorem total_eq_at_nonzero {g : Coeff}
    (hx : Rows T D f x) (hy : Rows T D f y)
    (hx' : Rows T D g x) (hy' : Rows T D g y)
    (hB : B ⊆ D) (hb : mass (fiber (forest T) D B) f {x, y} ≠ 0) :
    mass (forest T) g {x, y} = mass (fiber (forest T) D B) g {x, y} := by
  rw [mass_split _ D, Finset.sum_eq_single B]
  · intro E he hne
    by_contra hn
    have hE := Finset.mem_powerset.mp he
    exact hne (same_trace hE hB (hx' E hE) (hy' E hE) (hx B hB) (hy B hB) hn hb)
  · exact fun h => (h (Finset.mem_powerset.mpr hB)).elim

end FourLeaf.Interaction
