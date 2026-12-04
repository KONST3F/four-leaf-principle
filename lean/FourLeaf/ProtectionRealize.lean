import FourLeaf.ProtectionTrace

/-! # Realizing panel orders by genuine rotations -/

namespace FourLeaf.Protection.Frame
open Tanglegrams Tanglegrams.PlaneTree Critical.TreeBridge

variable {X S : Finset ℕ} {p : OrderBits}

private def Convex (t : PlaneTree) (f : ℕ → ℕ) (S : Finset ℕ) (p : OrderBits) : Prop :=
  ∀ C ∈ t.clades, ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S,
    f a ∈ C → f b ∈ C → f z ∉ C → p a z = p b z

private theorem realize (t : PlaneTree) (hn : t.leafOrder.Nodup) (f : ℕ → ℕ)
    (inj : Set.InjOn f (↑S : Set ℕ)) (inside : ∀ x ∈ S, f x ∈ t.leafOrder)
    (sk : Skew S p) (cv : Convex t f S p) : Realizes t f S p := by
  induction t generalizing S with
  | leaf a =>
    refine ⟨reference _, fun x hx y hy ne => ?_⟩
    exact (ne (inj hx hy ((List.mem_singleton.mp (inside x hx)).trans
      (List.mem_singleton.mp (inside y hy)).symm))).elim
  | fork l r il ir =>
    have nd := List.nodup_append.mp hn
    let L := S.filter fun x => f x ∈ l.leafOrder
    let R := S.filter fun x => f x ∈ r.leafOrder
    have ls : L ⊆ S := Finset.filter_subset _ _
    have rs : R ⊆ S := Finset.filter_subset _ _
    obtain ⟨ol, hl⟩ := il nd.1 (fun _ hx _ hy => inj (ls hx) (ls hy))
      (fun _ hx => (Finset.mem_filter.mp hx).2) (sk.mono ls)
      (fun C hc a ha b hb z hz => cv C
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)) a (ls ha) b (ls hb) z (ls hz))
    obtain ⟨orr, hr⟩ := ir nd.2.1 (fun _ hx _ hy => inj (rs hx) (rs hy))
      (fun _ hx => (Finset.mem_filter.mp hx).2) (sk.mono rs)
      (fun C hc a ha b hb z hz => cv C
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc)) a (rs ha) b (rs hb) z (rs hz))
    have ln {x} (hx : x ∈ L) := (Finset.mem_filter.mp hx).2
    have rn {x} (hx : x ∈ R) := (Finset.mem_filter.mp hx).2
    have nr {x} (hx : x ∈ L) : f x ∉ r.leafOrder :=
      fun h => nd.2.2 _ (ln hx) _ h rfl
    have nl {x} (hx : x ∈ R) : f x ∉ l.leafOrder :=
      fun h => nd.2.2 _ h _ (rn hx) rfl
    have ne {x y} (hx : x ∈ L) (hy : y ∈ R) : x ≠ y := by
      rintro rfl
      exact nr hx (rn hy)
    have same {a b x y} (ha : a ∈ L) (hb : b ∈ R) (hx : x ∈ L) (hy : y ∈ R) :
        p a b = p x y := by
      have e := cv _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ l.leafOrder_mem_clades))
        a (ls ha) x (ls hx) b (rs hb) (List.mem_toFinset.mpr (ln ha))
        (List.mem_toFinset.mpr (ln hx)) (fun h => nl hb (List.mem_toFinset.mp h))
      have d := cv _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.leafOrder_mem_clades))
        b (rs hb) y (rs hy) x (ls hx) (List.mem_toFinset.mpr (rn hb))
        (List.mem_toFinset.mpr (rn hy)) (fun h => nr hx (List.mem_toFinset.mp h))
      rw [e, sk (ls hx) (rs hb) (ne hx hb), sk (ls hx) (rs hy) (ne hx hy), d]
    obtain ⟨v, hv⟩ : ∃ v : Bool, ∀ a ∈ L, ∀ b ∈ R, p a b = v := by
      by_cases h : ∃ a ∈ L, ∃ b ∈ R, True
      · obtain ⟨a, ha, b, hb, _⟩ := h
        exact ⟨p a b, fun _ hx _ hy => same hx hy ha hb⟩
      · exact ⟨false, fun a ha b hb => (h ⟨a, ha, b, hb, trivial⟩).elim⟩
    have side (x) (hx : x ∈ S) : x ∈ L ∨ x ∈ R := by
      rcases List.mem_append.mp (inside x hx) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩)
    refine ⟨(!v, ol, orr), fun a ha b hb hab => ?_⟩
    rcases side a ha with x | x <;> rcases side b hb with y | y
    · simp [pairBefore, ln x, ln y, hl a x b y hab]
    · simp [pairBefore, ln x, nl y, nr x, hv a x b y]
    · rw [sk ha hb hab, hv b y a x]
      simp [pairBefore, nl x, nr y]
    · simp [pairBefore, nl x, rn x, rn y, hr a x b y hab]

theorem fits_iff (F : Frame X) (hs : S ⊆ X) (p : OrderBits) :
    F.hierarchy.Fits S p ↔ Skew S p ∧ Realizes F.tree F.lab S p := by
  constructor
  · intro h
    refine ⟨h.1, realize _ F.nodup _ (fun _ hx _ hy => F.inj (hs hx) (hs hy))
      (fun x hx => List.mem_toFinset.mp (F.inside x (hs hx))) h.1 ?_⟩
    intro C hc a ha b hb z hz ca cb nz
    exact h.2 (pull X F.lab C) ⟨C, hc, rfl⟩ ha (Finset.mem_filter.mpr ⟨hs ha, ca⟩)
      hb (Finset.mem_filter.mpr ⟨hs hb, cb⟩) hz (fun h => nz (Finset.mem_filter.mp h).2)
  · rintro ⟨sk, o, ho⟩
    refine ⟨sk, ?_⟩
    rintro _ ⟨C, hc, rfl⟩ a ha ca b hb cb z hz nz
    have aa := (Finset.mem_filter.mp ca).2
    have bb := (Finset.mem_filter.mp cb).2
    have zz : F.lab z ∉ C := fun h => nz (Finset.mem_filter.mpr ⟨hs hz, h⟩)
    have az : a ≠ z := by rintro rfl; contradiction
    have bz : b ≠ z := by rintro rfl; contradiction
    have mem (x) (hx : x ∈ S) := List.mem_toFinset.mp (F.inside x (hs hx))
    rw [ho a ha z hz az, ho b hb z hz bz]
    apply Bool.eq_iff_iff.mpr
    rw [pairBefore_iff_index o F.nodup (mem a ha) (mem z hz) (fun e => zz (e ▸ aa)),
      pairBefore_iff_index o F.nodup (mem b hb) (mem z hz) (fun e => zz (e ▸ bb))]
    constructor
    · exact fun h => lt_of_not_ge fun he => zz
        (Interaction.clade_between F.nodup (orientedFrontier_mem _ o) hc aa bb h.le he)
    · exact fun h => lt_of_not_ge fun he => zz
        (Interaction.clade_between F.nodup (orientedFrontier_mem _ o) hc bb aa h.le he)

end FourLeaf.Protection.Frame
