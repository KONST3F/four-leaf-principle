import FourLeaf.CladeBridge
import FourLeaf.InteractionExchange
import FourLeaf.Reduction
import FourLeaf.ProjectionGeometry

/-! # Transport coefficient exchange back to two actual layouts -/

namespace FourLeaf.Interaction
open Tanglegrams Critical

variable {T : Tanglegram} {W J P : Labels} {l a : Tanglegram.Layout} {f : Coeff}

private def Moves (T : Tanglegram) (l a : Tanglegram.Layout) (f : Coeff) : Prop :=
  ∀ x ∈ T.labels, ∀ y ∈ T.labels, x ≠ y →
    crossBit a x y = crossBit l x y + mass (forest T) f {x, y}

private theorem protected_iff (hW : W ⊆ T.labels) (hp : P ⊆ T.labels)
    (hd : Disjoint W P) :
    Protects T W P a ↔
      ∀ x ∈ W ∪ P, ∀ y ∈ P, x ≠ y → crossBit a x y = 0 := by
  constructor
  · intro h x hx y hy hn
    unfold crossBit
    split
    next hc =>
      have hs : ({x, y} : Labels) ⊆ W ∪ P :=
        Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hy))
      have hm : ({x, y} : Labels) ∈ T.labels.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.union_subset hW hp),
          Finset.card_eq_two.mpr ⟨x, y, hn, rfl⟩⟩
      have sub := h _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, hc⟩, hs⟩)
      exact (Finset.disjoint_left.mp hd (sub (by simp)) hy).elim
    · rfl
  · intro h p hm
    obtain ⟨_, hs⟩ := Finset.mem_filter.mp hm
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    obtain ⟨x, y, hn, rfl⟩ := Finset.card_eq_two.mp
      (Finset.mem_powersetCard.mp (crossing_pair hm)).2
    have hx := hs (show x ∈ ({x, y} : Labels) by simp)
    have hy := hs (show y ∈ ({x, y} : Labels) by simp)
    apply Finset.insert_subset
    · exact (Finset.mem_union.mp hx).resolve_right fun hp => by
        have ht := h y hy x hp hn.symm
        simp [crossBit, Finset.pair_comm y x, hc] at ht
    · apply Finset.singleton_subset_iff.mpr
      exact (Finset.mem_union.mp hy).resolve_right fun hp => by
        have ht := h x hx y hp hn
        simp [crossBit, hc] at ht

private theorem safe_iff (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels)
    (hd : Disjoint W J) (hl : Protects T W J l) (hs : P ⊆ J) (hm : Moves T l a f) :
    Safe (forest T) W P f ↔ Protects T W P a := by
  rw [protected_iff hW (hs.trans hJ) (hd.mono_right hs)]
  have hz := (protected_iff hW hJ hd).mp hl
  have eq (x) (hx : x ∈ W ∪ P) (y) (hy : y ∈ P) (hn : x ≠ y) :
      crossBit a x y = mass (forest T) f {x, y} := by
    have h := Finset.union_subset_union (Finset.Subset.refl W) hs hx
    rw [hm x (Finset.union_subset hW hJ h) y (hJ (hs hy)) hn, hz x h y (hs hy) hn, zero_add]
  exact ⟨fun h x hx y hy hn => (eq x hx y hy hn).trans (h x hx y hy hn),
    fun h x hx y hy hn => (eq x hx y hy hn).symm.trans (h x hx y hy hn)⟩

private theorem old_only (h : Protects T W P a) :
    crossingsOn T (W ∪ P) a = crossingsOn T W a :=
  Finset.Subset.antisymm
    (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h p hp⟩)
    (crossings_mono _ _ Finset.subset_union_left)

private def hit (T : Tanglegram) (W : Labels) (a : Tanglegram.Layout) (p : Labels) : Nat :=
  if p ∈ crossingsOn T W a then 1 else 0

private theorem hit_eq {b : Tanglegram.Layout} {x y : Nat}
    (h : crossBit a x y = crossBit b x y) :
    hit T W a {x, y} = hit T W b {x, y} := by
  have he : Tanglegram.Crosses a {x, y} ↔ Tanglegram.Crosses b {x, y} := by
    unfold crossBit at h
    split_ifs at h <;> simp_all
  simp [hit, crossingsOn, Tanglegram.crossings, he]

private theorem conserve {a b c d : Tanglegram.Layout} (_hW : W ⊆ T.labels)
    (h : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (crossBit c x y = crossBit a x y ∧ crossBit d x y = crossBit b x y) ∨
      (crossBit c x y = crossBit b x y ∧ crossBit d x y = crossBit a x y))
    (p : Labels) :
    hit T W c p + hit T W d p = hit T W a p + hit T W b p := by
  by_cases hp : p ∈ W.powersetCard 2
  · obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨x, y, hn, rfl⟩ := Finset.card_eq_two.mp hc
    rcases h x (hs (by simp)) y (hs (by simp)) hn with h' | h'
    · rw [hit_eq h'.1, hit_eq h'.2]
    · rw [hit_eq h'.1, hit_eq h'.2, Nat.add_comm]
  · have hn (u) : p ∉ crossingsOn T W u := fun he => hp (crossing_pair he)
    simp [hit, hn]

/-- Only the old pairs need to be exchanged. Their complementary values are
recovered by subtraction in the coefficient space. -/
def CoefficientExchange : Prop :=
  ∀ {T : Tanglegram} {W D : Labels} {y z : Nat} {f g : Coeff},
    Separated T W D y z → D ⊆ T.labels → Disjoint W D → y ∉ D → z ∉ D →
    Safe (forest T) W (insert y D) f → Safe (forest T) W (insert z D) g →
    ∃ c : Coeff, Safe (forest T) W (insert y (insert z D)) c ∧
      ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
        mass (forest T) c {a, b} = mass (forest T) f {a, b} ∨
        mass (forest T) c {a, b} = mass (forest T) g {a, b}

theorem interaction_of_coefficients (ex : CoefficientExchange) : PairInteraction := by
  intro T W J hW hJ hd l hl hp y hy z hz hn hg a ha pa b hb pb
  have sep := separated_of_goodPair hW hJ hd hl hp hy hz hg
  let D := J \ {y, z}
  have ds : D ⊆ J := Finset.sdiff_subset
  have ey : insert y D = J.erase z := by
    ext x
    simp only [D, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    grind
  have ez : insert z D = J.erase y := by
    ext x
    simp only [D, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
    grind
  have ej : insert y (insert z D) = J := by rw [ez, Finset.insert_erase hy]
  have ed : (J.erase y).erase z = D := by
    ext x
    simp [D]
    tauto
  obtain ⟨encode, decode⟩ := clade_bridge T l hl
  obtain ⟨g, mg⟩ := encode a ha
  obtain ⟨f, mf⟩ := encode b hb
  have sf : Safe (forest T) W (insert y D) f := by
    rw [ey]
    exact (safe_iff hW hJ hd hp (Finset.erase_subset _ _) mf).mpr pb
  have sg : Safe (forest T) W (insert z D) g := by
    rw [ez]
    exact (safe_iff hW hJ hd hp (Finset.erase_subset _ _) mg).mpr pa
  obtain ⟨u, su, hu⟩ := ex sep (ds.trans hJ) (hd.mono_right ds)
    (by simp) (by simp) sf sg
  rw [ej] at su
  let v := fun C => (f C + g C) - u C
  have mv (K) : mass (forest T) v K =
      mass (forest T) f K + mass (forest T) g K - mass (forest T) u K := by
    unfold v
    rw [mass_minus _ (fun C => f C + g C) u, mass_plus]
  have sv : Safe (forest T) W D v := by
    intro x hx d hd' hne
    rw [mv, sf.mono (Finset.subset_insert _ _) x hx d hd' hne,
      sg.mono (Finset.subset_insert _ _) x hx d hd' hne, su.mono ds x hx d hd' hne]
    simp
  obtain ⟨c, hc, mc⟩ := decode u
  obtain ⟨d, hd', md⟩ := decode v
  have pc := (safe_iff hW hJ hd hp (Finset.Subset.refl _) mc).mp su
  have pd := (safe_iff hW hJ hd hp ds md).mp sv
  refine ⟨c, hc, d, hd', fun p => ?_⟩
  rw [ed, old_only pc, old_only pd, old_only pa, old_only pb]
  apply conserve hW _ p
  intro x hx q hq hne
  rw [mc x (hW hx) q (hW hq) hne, md x (hW hx) q (hW hq) hne,
    mf x (hW hx) q (hW hq) hne, mg x (hW hx) q (hW hq) hne, mv]
  rcases hu x hx q hq hne with h | h
  · exact Or.inr ⟨by rw [h], by rw [h, add_sub_cancel_left]⟩
  · exact Or.inl ⟨by rw [h], by rw [h, add_sub_cancel_right]⟩

theorem pairInteraction : PairInteraction := by
  apply interaction_of_coefficients
  intro T W D y z f g sep hd hwd hy hz hf hg
  obtain ⟨u, hu, eq⟩ := exchange_coefficients sep hd hwd hy hz hf hg
  exact ⟨u, hu, fun a ha b hb _ => eq a ha b hb⟩

theorem principle_of_protection (h : ProtectionLocality) : FourLeafPrinciple :=
  principle_of_geometry h exists_goodPair pairInteraction

end FourLeaf.Interaction
