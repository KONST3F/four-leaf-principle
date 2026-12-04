import FourLeaf.InteractionSpec
import FourLeaf.Projection
import FourLeaf.ProjectionIntervals

/-!
# Separation for the exchange argument

Lift families with a nonempty trace can vary on both selected labels
only if the trace is precisely the intervening interval. For an empty
trace, any intervening mark separates the labels.
-/

namespace FourLeaf.Interaction

open Tanglegrams

private theorem in_some {S : Finset (Finset Nat)} {x : Nat} (h : ¬ Uniform S x) :
    ∃ C ∈ S, x ∈ C := by
  by_contra! hn
  exact h (Or.inr hn)

private theorem lift_data {T : Tanglegram} {D B C : Finset Nat}
    (h : C ∈ lifts T.left D B ∪ lifts T.right D B) :
    C ∈ T.left.clades ∪ T.right.clades ∧ C ∩ D = B := by
  rcases Finset.mem_union.mp h with h | h
  · exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
  · exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

/-- When both indicators vary, the trace cannot lie to one side of the selected pair. -/
private theorem trace_eq {T : Tanglegram} {W J B : Finset Nat} {l : Tanglegram.Layout}
    {y z : Nat} (hy : y ∈ J) (hz : z ∈ J) (hb : B.Nonempty)
    (hmid : (betweenMarks J l y z).Nonempty)
    (conv : MarkedConvex T W J (fun a => l.1.idxOf a))
    (uy : ¬ Uniform (lifts T.left (J \ {y, z}) B ∪ lifts T.right (J \ {y, z}) B) y)
    (uz : ¬ Uniform (lifts T.left (J \ {y, z}) B ∪ lifts T.right (J \ {y, z}) B) z) :
    B = betweenMarks J l y z := by
  let D := J \ {y, z}
  let S := lifts T.left D B ∪ lifts T.right D B
  obtain ⟨Y, hY, yY⟩ := in_some uy
  obtain ⟨Z, hZ, zZ⟩ := in_some uz
  obtain ⟨d, hd⟩ := hmid
  obtain ⟨jd, yd, dz⟩ := Finset.mem_filter.mp hd
  have markD (a : Nat) (ha : a ∈ J) (ya : l.1.idxOf y < l.1.idxOf a)
      (az : l.1.idxOf a < l.1.idxOf z) : a ∈ D := by
    have ny : a ≠ y := fun e => by subst a; omega
    have nz : a ≠ z := fun e => by subst a; omega
    simp [D, ha, ny, nz]
  have dd := markD d jd yd dz
  have inD {a : Nat} (ha : a ∈ B) : a ∈ D :=
    (Finset.mem_inter.mp ((lift_data hY).2.symm ▸ ha)).2
  have inJ {a : Nat} (ha : a ∈ B) : a ∈ J := (Finset.mem_sdiff.mp (inD ha)).1
  have inside {a : Nat} {C : Finset Nat} (hc : C ∈ S) (ha : a ∈ B) : a ∈ C :=
    (Finset.mem_inter.mp ((lift_data hc).2.symm ▸ ha)).1
  have back {a : Nat} {C : Finset Nat} (hc : C ∈ S) (ha : a ∈ C) (hd' : a ∈ D) :
      a ∈ B := (lift_data hc).2 ▸ Finset.mem_inter.mpr ⟨ha, hd'⟩
  have btw {a b x : Nat} {C : Finset Nat} (hc : C ∈ S) (ja : a ∈ J) (jb : b ∈ J)
      (jx : x ∈ J) (ac : a ∈ C) (bc : b ∈ C)
      (ax : l.1.idxOf a ≤ l.1.idxOf x) (xb : l.1.idxOf x ≤ l.1.idxOf b) : x ∈ C :=
    conv C (lift_data hc).1 a (Finset.mem_union_right _ ja)
      b (Finset.mem_union_right _ jb) x (Finset.mem_union_right _ jx)
      (Or.inr jx) (Or.inl jx) ac bc ax xb
  apply Finset.Subset.antisymm
  · intro a ha
    refine Finset.mem_filter.mpr ⟨inJ ha, ?_, ?_⟩
    · by_contra! ay
      have db := back hZ (btw hZ (inJ ha) hz jd (inside hZ ha) zZ (by omega) dz.le) dd
      exact uy (Or.inl fun _ hc =>
        btw hc (inJ ha) jd hy (inside hc ha) (inside hc db) ay yd.le)
    · by_contra! za
      have db := back hY (btw hY hy (inJ ha) jd yY (inside hY ha) yd.le (by omega)) dd
      exact uz (Or.inl fun _ hc =>
        btw hc jd (inJ ha) hz (inside hc db) (inside hc ha) dz.le za)
  · intro a ha
    obtain ⟨ja, ya, az⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb'⟩ := hb
    rcases le_total (l.1.idxOf a) (l.1.idxOf b) with ab | ba
    · exact back hY (btw hY hy (inJ hb') ja yY (inside hY hb') ya.le ab) (markD a ja ya az)
    · exact back hZ (btw hZ (inJ hb') hz ja (inside hZ hb') zZ ba az.le) (markD a ja ya az)

private theorem straddles_of_opposite {L R : Finset (Finset Nat)} {x : Nat}
    (hl : L.Nonempty) (hr : R.Nonempty)
    (opp : ∀ C ∈ L, ∀ E ∈ R, x ∈ C ↔ x ∉ E) : Straddles L R x := by
  obtain ⟨A, ha⟩ := hl
  obtain ⟨B, hb⟩ := hr
  by_cases h : x ∈ A
  · exact Or.inl ⟨fun C hc => (opp C hc B hb).mpr ((opp A ha B hb).mp h),
      fun E he => (opp A ha E he).mp h⟩
  · have allR : ∀ E ∈ R, x ∈ E :=
      fun E he => Classical.byContradiction fun k => h ((opp A ha E he).mpr k)
    exact Or.inr ⟨allR, fun C hc k => (opp C hc B hb).mp k (allR B hb)⟩

private theorem uniform_of_straddles {T : Tanglegram} {W J D B : Finset Nat}
    {p : Nat → Nat} {y z b x : Nat} (conv : MarkedConvex T W J p)
    (hy : y ∈ J) (hz : z ∈ J) (jb : b ∈ J) (bb : b ∈ B)
    (yb : p y ≤ p b) (bz : p b ≤ p z) (hx : x ∈ W ∪ J)
    (sy : Straddles (lifts T.left D B) (lifts T.right D B) y)
    (sz : Straddles (lifts T.left D B) (lifts T.right D B) z) :
    Uniform (lifts T.left D B) x ∨ Uniform (lifts T.right D B) x := by
  let S := lifts T.left D B ∪ lifts T.right D B
  have ib {C : Finset Nat} (hc : C ∈ S) : b ∈ C :=
    (Finset.mem_inter.mp ((lift_data hc).2.symm ▸ bb)).1
  have yIn {C : Finset Nat} (hc : C ∈ S) (yx : p y ≤ p x) (xb : p x ≤ p b)
      (yc : y ∈ C) : x ∈ C :=
    conv C (lift_data hc).1 y (Finset.mem_union_right _ hy) b (Finset.mem_union_right _ jb)
      x hx (Or.inl hy) (Or.inr jb) yc (ib hc) yx xb
  have yOut {C : Finset Nat} (hc : C ∈ S) (xy : p x ≤ p y) (yc : y ∉ C) : x ∉ C :=
    fun xc => yc (conv C (lift_data hc).1 x hx b (Finset.mem_union_right _ jb)
      y (Finset.mem_union_right _ hy) (Or.inr hy) (Or.inl hy) xc (ib hc) xy yb)
  have zIn {C : Finset Nat} (hc : C ∈ S) (bx : p b ≤ p x) (xz : p x ≤ p z)
      (zc : z ∈ C) : x ∈ C :=
    conv C (lift_data hc).1 b (Finset.mem_union_right _ jb) z (Finset.mem_union_right _ hz)
      x hx (Or.inl jb) (Or.inr hz) (ib hc) zc bx xz
  have zOut {C : Finset Nat} (hc : C ∈ S) (zx : p z ≤ p x) (zc : z ∉ C) : x ∉ C :=
    fun xc => zc (conv C (lift_data hc).1 b (Finset.mem_union_right _ jb) x hx
      z (Finset.mem_union_right _ hz) (Or.inr hz) (Or.inl hz) (ib hc) xc bz zx)
  rcases le_total (p x) (p b) with xb | bx
  · rcases le_total (p x) (p y) with xy | yx
    · rcases sy with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr (Or.inr fun C hc => yOut (Finset.mem_union_right _ hc) xy (h C hc))
      · exact Or.inl (Or.inr fun C hc => yOut (Finset.mem_union_left _ hc) xy (h C hc))
    · rcases sy with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (Or.inl fun C hc => yIn (Finset.mem_union_left _ hc) yx xb (h C hc))
      · exact Or.inr (Or.inl fun C hc => yIn (Finset.mem_union_right _ hc) yx xb (h C hc))
  · rcases le_total (p z) (p x) with zx | xz
    · rcases sz with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr (Or.inr fun C hc => zOut (Finset.mem_union_right _ hc) zx (h C hc))
      · exact Or.inl (Or.inr fun C hc => zOut (Finset.mem_union_left _ hc) zx (h C hc))
    · rcases sz with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (Or.inl fun C hc => zIn (Finset.mem_union_left _ hc) bx xz (h C hc))
      · exact Or.inr (Or.inl fun C hc => zIn (Finset.mem_union_right _ hc) bx xz (h C hc))

/-- A good pair in the reference layout gives both separation conditions on actual clades. -/
theorem separated_of_goodPair {T : Tanglegram} {W J : Finset Nat} {l : Tanglegram.Layout}
    {y z : Nat} (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (hl : l ∈ T.layouts) (hp : Protects T W J l) (hy : y ∈ J) (hz : z ∈ J)
    (hg : GoodPair T J l y z) : Separated T W (J \ {y, z}) y z := by
  have conv := markedConvex_of_protects hW hJ hd hl hp
  let D := J \ {y, z}
  have sub : W ∪ D ⊆ W ∪ J :=
    Finset.union_subset Finset.subset_union_left
      ((Finset.sdiff_subset : D ⊆ J).trans Finset.subset_union_right)
  obtain ⟨d, hd'⟩ := hg.2.1
  obtain ⟨jd, yd, dz⟩ := Finset.mem_filter.mp hd'
  have dd : d ∈ D := by
    have ny : d ≠ y := fun e => by subst d; omega
    have nz : d ≠ z := fun e => by subst d; omega
    simp [D, jd, ny, nz]
  constructor
  · let g := fun a => decide (l.1.idxOf a < l.1.idxOf d)
    refine ⟨g, by simp [g, yd, not_lt_of_ge dz.le], ?_⟩
    intro C hc he a ac ha b bc hb
    have sub' : insert y (insert z (W ∪ D)) ⊆ W ∪ J :=
      Finset.insert_subset (Finset.mem_union_right _ hy)
        (Finset.insert_subset (Finset.mem_union_right _ hz) sub)
    have nd : d ∉ C := fun dc =>
      Finset.notMem_empty d (he ▸ Finset.mem_inter.mpr ⟨dc, dd⟩)
    have same : l.1.idxOf a < l.1.idxOf d ↔ l.1.idxOf b < l.1.idxOf d := by
      constructor
      · intro ad
        by_contra! db
        exact nd (conv C hc a (sub' ha) b (sub' hb) d (Finset.mem_union_right _ jd)
          (Or.inr jd) (Or.inl jd) ac bc ad.le db)
      · intro bd
        by_contra! da
        exact nd (conv C hc b (sub' hb) a (sub' ha) d (Finset.mem_union_right _ jd)
          (Or.inr jd) (Or.inl jd) bc ac bd.le da)
    simp [g, same]
  · intro B hb L R left right
    by_cases uy : Uniform (L ∪ R) y
    · exact Or.inl uy
    by_cases uz : Uniform (L ∪ R) z
    · exact Or.inr (Or.inl uz)
    have eq := trace_eq hy hz hb hg.2.1 conv uy uz
    have isc {t : PlaneTree} {C : Finset Nat} (hc : C ∈ lifts t D B) :
        IsLift t J l y z C :=
      ⟨(Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2.trans eq⟩
    have uni {x : Nat} (h : FixedSide T J l y z x) : Uniform (L ∪ R) x := by
      obtain ⟨b, fix⟩ := h
      have aux (C) (hc : C ∈ L ∪ R) : x ∈ C ↔ b :=
        fix C ((Finset.mem_union.mp hc).imp isc isc)
      by_cases q : b
      · exact Or.inl fun C hc => (aux C hc).mpr q
      · exact Or.inr fun C hc h' => q ((aux C hc).mp h')
    rcases hg.2.2 with h | h | h
    · exact (uy (uni h)).elim
    · exact (uz (uni h)).elim
    have sy : Straddles L R y := straddles_of_opposite left right
      fun C hc E he => (h C E (isc hc) (isc he)).1
    have sz : Straddles L R z := straddles_of_opposite left right
      fun C hc E he => (h C E (isc hc) (isc he)).2
    have db : d ∈ B := eq.symm ▸ hd'
    exact Or.inr (Or.inr ⟨sy, sz, fun _ hx =>
      uniform_of_straddles conv hy hz jd db yd.le dz.le (sub hx) sy sz⟩)

end FourLeaf.Interaction
