import FourLeaf.InteractionSupport

/-! # Exchanging clade coefficients while preserving every protected comparison -/

namespace FourLeaf.Interaction

open Tanglegrams

/-- No change on pairs incident with P, within the restriction to W and P. -/
def Safe (S : Family) (W P : Labels) (f : Coeff) : Prop :=
  ∀ x ∈ W ∪ P, ∀ d ∈ P, x ≠ d → mass S f {x, d} = 0

variable {T : Tanglegram} {S : Family} {W P D B : Labels} {x y z : Nat} {f g : Coeff}

theorem Safe.mono (h : Safe S W P f) {Q : Labels} (hs : Q ⊆ P) :
    Safe S W Q f :=
  fun x hx d hd => h x (Finset.union_subset_union (Finset.Subset.refl W) hs hx) d (hs hd)

theorem Safe.totals (h : Safe (forest T) W P f) (hD : D ⊆ T.labels)
    (hs : D ⊆ P) (hB : B ⊆ D) (hb : 2 ≤ B.card) :
    mass (fiber (forest T) D B) f ∅ = 0 :=
  mass_empty_of_pairs hD
    (fun a ha b hb' => h a (Finset.mem_union_right _ (hs ha)) b (hs hb')) hB hb

theorem Safe.rows (h : Safe (forest T) W P f) (hD : D ⊆ T.labels)
    (hs : D ⊆ P) (hx : x ∈ W ∪ P) (hn : x ∉ D) : Rows T D f x := by
  intro B hB hb
  exact mass_single_of_pairs hD
    (fun a ha b hb' => h a (Finset.mem_union_right _ (hs ha)) b (hs hb'))
    hn (fun b hb' => h x hx b (hs hb') (fun e => hn (e.symm ▸ hb'))) hB hb

theorem mass_mark (h : Safe (forest T) W P f) (hD : D ⊆ T.labels)
    (hs : D ⊆ P) (hB : B ⊆ D) (hx : x ∈ W ∪ P) (hy : y ∈ D) (hne : x ≠ y) :
    mass (fiber (forest T) D B) f {x, y} = 0 := by
  have test : ∀ C ∈ fiber (forest T) D B, ∀ a ∈ D, a ∈ C ↔ a ∈ B := by
    intro C hc a ha
    rw [← (mem_fiber.mp hc).2]
    simp [ha]
  by_cases hyb : y ∈ B
  · have he : mass (fiber (forest T) D B) f {x, y} = mass (fiber (forest T) D B) f {x} := by
      apply mass_congr
      intro C hc
      simp [Finset.insert_subset_iff, (test C hc y hy).mpr hyb]
    rw [he]
    by_cases hxd : x ∈ D
    · by_cases hxb : x ∈ B
      · rw [mass_of_all (fun C hc => (test C hc x hxd).mpr hxb)]
        apply h.totals hD hs hB
        have hh : ({x, y} : Labels) ⊆ B := by simp [Finset.insert_subset_iff, hxb, hyb]
        simpa [hne] using Finset.card_le_card hh
      · exact mass_of_none fun C hc hxc => hxb ((test C hc x hxd).mp hxc)
    · exact h.rows hD hs hx hxd B hB ⟨y, hyb⟩
  · apply mass_zero_of_no_clade
    intro C hc hp
    exact hyb ((test C hc y hy).mp (hp (by simp)))

/-- Every trace separately preserves all protected comparisons, including
those with an extra protected leaf outside the trace universe D. -/
theorem Safe.trace (h : Safe (forest T) W P f) (hD : D ⊆ T.labels)
    (hs : D ⊆ P) (hB : B ⊆ D) : Safe (fiber (forest T) D B) W P f := by
  intro x hx y hy hne
  by_cases hyd : y ∈ D
  · exact mass_mark h hD hs hB hx hyd hne
  by_cases hxd : x ∈ D
  · rw [mass_comm]
    exact mass_mark h hD hs hB (Finset.mem_union_right _ hy) hxd hne.symm
  have hr := h.rows hD hs hx hxd
  have hr' := h.rows hD hs (Finset.mem_union_right _ hy) hyd
  by_contra hn
  exact hn ((total_eq_at_nonzero hr hr' hr hr' hB hn).symm.trans (h x hx y hy hne))

/-- A leaf lying on a fixed side of every lift may be restored at this trace. -/
theorem Safe.insert_uniform (h : Safe (forest T) W P f) (hD : D ⊆ T.labels)
    (hs : D ⊆ P) (hB : B ⊆ D) (hb : B.Nonempty) (hy : y ∉ D)
    (hu : Uniform (fiber (forest T) D B) y) :
    Safe (fiber (forest T) D B) W (insert y P) f := by
  have restore : ∀ x ∈ W ∪ P, mass (fiber (forest T) D B) f {y, x} = 0 := by
    intro x hx
    by_cases hxd : x ∈ D
    · rcases hu with hall | hnone
      · have ht := h.totals hD hs hB (card_of_all hD hy hB hb (fun C hc => hall C
          (by rw [fiber_union]; exact Finset.mem_union_left _ hc)))
        apply pair_of_uniform (Or.inl hall)
        by_cases hxb : x ∈ B
        · rw [mass_of_all, ht]
          intro C hc
          exact (Finset.mem_inter.mp (show x ∈ C ∩ D by rw [(mem_fiber.mp hc).2]; exact hxb)).1
        · apply mass_of_none
          intro C hc he
          apply hxb
          rw [← (mem_fiber.mp hc).2]
          exact Finset.mem_inter.mpr ⟨he, hxd⟩
      · exact mass_zero_of_no_clade fun C hc hp => hnone C hc (hp (by simp))
    · exact pair_of_uniform hu (h.rows hD hs hx hxd B hB hb)
  intro x hx d hd hne
  rw [Finset.union_insert] at hx
  rcases Finset.mem_insert.mp hx with rfl | hxP
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · contradiction
    · exact restore d (Finset.mem_union_right _ hd)
  rcases Finset.mem_insert.mp hd with rfl | hd
  · rw [mass_comm]
    exact restore x hxP
  · exact h.trace hD hs hB x hxP d hd hne

/-- At a trace where neither deleted leaf is uniform, all old pair changes vanish. -/
theorem inactive (sep : Separated T W D y z) (hD : D ⊆ T.labels)
    (hwd : Disjoint W D) (hB : B ⊆ D) (hb : B.Nonempty)
    (hy : ¬ Uniform (fiber (forest T) D B) y)
    (hz : ¬ Uniform (fiber (forest T) D B) z)
    (h : Safe (forest T) W P f) (hs : D ⊆ P)
    (hp : (y ∈ P ∧ y ∉ D) ∨ (z ∈ P ∧ z ∉ D)) :
    ∀ a ∈ W, ∀ b ∈ W, mass (fiber (forest T) D B) f {a, b} = 0 := by
  intro a ha b hb'
  have row : ∀ x ∈ W, mass (fiber (forest T) D B) f {x} = 0 :=
    fun x hx => h.rows hD hs (Finset.mem_union_left _ hx)
      (Finset.disjoint_left.mp hwd hx) B hB hb
  by_contra hn
  obtain ⟨C, hc, E, he, _⟩ := opposite_lifts hb (row a ha) (row b hb') hn
  rw [fiber_union] at hy hz
  obtain ⟨sy, sz, u⟩ := ((sep.common B hb ⟨C, hc⟩ ⟨E, he⟩).resolve_left hy).resolve_left hz
  have key : ∀ k ∈ P, k ∉ D → Straddles (lifts T.left D B) (lifts T.right D B) k → False := by
    intro k hk hkd sk
    exact hn (straddling_zero hb sk (u a (Finset.mem_union_left _ ha))
      (u b (Finset.mem_union_left _ hb')) (h.totals hD hs hB (card_of_straddles hD hkd hB hb sk))
      (h.rows hD hs (Finset.mem_union_right _ hk) hkd B hB hb) (row a ha) (row b hb'))
  exact hp.elim (fun p => key y p.1 p.2 sy) (fun p => key z p.1 p.2 sz)


def Copies (S : Family) (W : Labels) (f g c : Coeff) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W,
    mass S c {a, b} = mass S f {a, b} ∨ mass S c {a, b} = mass S g {a, b}

private theorem empty_patch (sep : Separated T W D y z)
    (hf : Safe (fiber (forest T) D ∅) W (insert y D) f)
    (hg : Safe (fiber (forest T) D ∅) W (insert z D) g) :
    ∃ c : Coeff, Safe (fiber (forest T) D ∅) W (insert y (insert z D)) c ∧
      Copies (fiber (forest T) D ∅) W f g c := by
  classical
  obtain ⟨k, hne, hk⟩ := sep.empty
  let U := insert y (insert z (W ∪ D))
  let c : Coeff := fun C =>
    if ∃ a ∈ C, a ∈ U ∧ k a = k y then f C else g C
  have hy : y ∈ U := by simp [U]
  have hz : z ∈ U := by simp [U]
  have eq : ∀ a ∈ U, ∀ b,
      mass (fiber (forest T) D ∅) c {b, a} =
        mass (fiber (forest T) D ∅) (if k a = k y then f else g) {b, a} := by
    intro a ha b
    apply Finset.sum_congr rfl
    intro C hc
    split
    next h =>
      have hac : a ∈ C := h (by simp)
      obtain ⟨hm, he⟩ := mem_fiber.mp hc
      have iff : (∃ u ∈ C, u ∈ U ∧ k u = k y) ↔ k a = k y := by
        constructor
        · rintro ⟨u, hu, hU, h⟩
          exact (hk C hm he a hac ha u hu hU).trans h
        · exact fun h => ⟨a, hac, ha, h⟩
      simp only [c, iff]
      split <;> rfl
    next => rfl
  have yz : mass (fiber (forest T) D ∅) c {y, z} = 0 := by
    apply mass_zero_of_no_clade
    intro C hc hp
    obtain ⟨hm, he⟩ := mem_fiber.mp hc
    exact hne (hk C hm he y (hp (by simp)) hy z (hp (by simp)) hz)
  refine ⟨c, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.union_insert] at ha
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases h : a = z
      · rw [h, mass_comm]; exact yz
      rw [eq _ hy, ite_eq_left rfl]
      apply hf _ _ _ (by simp) hab
      simp only [Finset.union_insert, Finset.mem_insert] at ha ⊢
      tauto
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases h : a = y
      · rw [h]; exact yz
      rw [eq _ hz, ite_eq_right hne.symm]
      apply hg _ _ _ (by simp) hab
      simp only [Finset.union_insert, Finset.mem_insert] at ha ⊢
      tauto
    · apply mass_zero_of_no_clade
      intro C hc hp
      have h : b ∈ C ∩ D := Finset.mem_inter.mpr ⟨hp (by simp), hb⟩
      rw [(mem_fiber.mp hc).2] at h
      simp at h
  · intro a _ b hb
    have h : b ∈ U := by simp [U, hb]
    rw [eq b h]
    split <;> simp

private theorem local_patch (sep : Separated T W D y z) (hD : D ⊆ T.labels)
    (hwd : Disjoint W D) (hy : y ∉ D) (hz : z ∉ D)
    (hf : Safe (forest T) W (insert y D) f)
    (hg : Safe (forest T) W (insert z D) g)
    (hB : B ⊆ D) :
    ∃ c : Coeff, Safe (fiber (forest T) D B) W (insert y (insert z D)) c ∧
      Copies (fiber (forest T) D B) W f g c := by
  have hs : ∀ x, D ⊆ insert x D := fun x => Finset.subset_insert _ _
  rcases B.eq_empty_or_nonempty with rfl | hb
  · exact empty_patch sep (hf.trace hD (hs y) hB) (hg.trace hD (hs z) hB)
  by_cases uy : Uniform (fiber (forest T) D B) y
  · exact ⟨g, hg.insert_uniform hD (hs z) hB hb hy uy, fun _ _ _ _ => Or.inr rfl⟩
  by_cases uz : Uniform (fiber (forest T) D B) z
  · rw [Finset.insert_comm]
    exact ⟨f, hf.insert_uniform hD (hs y) hB hb hz uz, fun _ _ _ _ => Or.inl rfl⟩
  have zero : ∀ K, mass (fiber (forest T) D B) (fun _ => 0) K = 0 := by simp [mass]
  refine ⟨fun _ => 0, fun _ _ _ _ _ => zero _, ?_⟩
  intro a ha b hb'
  exact Or.inl ((zero _).trans
    (inactive sep hD hwd hB hb uy uz hf (hs y) (Or.inl ⟨by simp, hy⟩) a ha b hb').symm)


private theorem copy_total {c : Coeff} {a b : Nat}
    (hf : Rows T D f a) (hf' : Rows T D f b)
    (hg : Rows T D g a) (hg' : Rows T D g b)
    (hc : Rows T D c a) (hc' : Rows T D c b)
    (pick : ∀ B ⊆ D,
      mass (fiber (forest T) D B) c {a, b} = mass (fiber (forest T) D B) f {a, b} ∨
      mass (fiber (forest T) D B) c {a, b} = mass (fiber (forest T) D B) g {a, b}) :
    mass (forest T) c {a, b} = mass (forest T) f {a, b} ∨
      mass (forest T) c {a, b} = mass (forest T) g {a, b} := by
  by_cases h : ∃ B ⊆ D, mass (fiber (forest T) D B) f {a, b} ≠ 0
  · obtain ⟨B, hB, hb⟩ := h
    rw [total_eq_at_nonzero hf hf' hc hc' hB hb,
      total_eq_at_nonzero hf hf' hf hf' hB hb,
      total_eq_at_nonzero hf hf' hg hg' hB hb]
    exact pick B hB
  by_cases h' : ∃ B ⊆ D, mass (fiber (forest T) D B) g {a, b} ≠ 0
  · obtain ⟨B, hB, hb⟩ := h'
    rw [total_eq_at_nonzero hg hg' hc hc' hB hb,
      total_eq_at_nonzero hg hg' hf hf' hB hb,
      total_eq_at_nonzero hg hg' hg hg' hB hb]
    exact pick B hB
  push Not at h h'
  left
  rw [mass_split _ D, mass_split (forest T) D f]
  apply Finset.sum_congr rfl
  intro B hm
  have hB := Finset.mem_powerset.mp hm
  simpa [h B hB, h' B hB] using pick B hB

/-- Given changes relative to a common protected reference on the two single
deletions, restore both leaves simultaneously. Every old pair inherits its
change from one input. Subtracting the new coefficients from the sum of
the inputs recovers the complementary choice on the double deletion. -/
theorem exchange_coefficients (sep : Separated T W D y z) (hD : D ⊆ T.labels)
    (hwd : Disjoint W D) (hy : y ∉ D) (hz : z ∉ D)
    (hf : Safe (forest T) W (insert y D) f)
    (hg : Safe (forest T) W (insert z D) g) :
    ∃ c : Coeff, Safe (forest T) W (insert y (insert z D)) c ∧
      ∀ a ∈ W, ∀ b ∈ W,
        mass (forest T) c {a, b} = mass (forest T) f {a, b} ∨
        mass (forest T) c {a, b} = mass (forest T) g {a, b} := by
  classical
  have per : ∀ B : Labels, ∃ k : Coeff, B ⊆ D →
      Safe (fiber (forest T) D B) W (insert y (insert z D)) k ∧
      Copies (fiber (forest T) D B) W f g k := by
    intro B
    by_cases h : B ⊆ D
    · obtain ⟨k, hk⟩ := local_patch sep hD hwd hy hz hf hg h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨f, fun he => (h he).elim⟩
  choose k hk using per
  let c : Coeff := fun C => k (C ∩ D) C
  have eq : ∀ B K : Labels, mass (fiber (forest T) D B) c K =
      mass (fiber (forest T) D B) (k B) K := by
    intro B K
    apply Finset.sum_congr rfl
    intro C hc
    simp only [c, (mem_fiber.mp hc).2]
  have safe : Safe (forest T) W (insert y (insert z D)) c := by
    intro x hx d hd hne
    rw [mass_split _ D]
    apply Finset.sum_eq_zero
    intro B hm
    rw [eq]
    exact (hk B (Finset.mem_powerset.mp hm)).1 x hx d hd hne
  refine ⟨c, safe, ?_⟩
  have row : ∀ {P : Labels} {v : Coeff}, Safe (forest T) W P v → D ⊆ P →
      ∀ x ∈ W, Rows T D v x := fun h hs _ hx =>
    h.rows hD hs (Finset.mem_union_left _ hx) (Finset.disjoint_left.mp hwd hx)
  have rf := row hf (Finset.subset_insert _ _)
  have rg := row hg (Finset.subset_insert _ _)
  have rc := row safe ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  intro a ha b hb
  apply copy_total (rf a ha) (rf b hb) (rg a ha) (rg b hb) (rc a ha) (rc b hb)
  intro B hB
  rw [eq]
  exact (hk B hB).2 a ha b hb

end FourLeaf.Interaction
