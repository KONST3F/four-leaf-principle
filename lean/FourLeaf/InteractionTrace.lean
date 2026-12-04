import Tanglegrams.SplitTree
import Critical.ParitySupport

/-! # Separation by traces of clades

A coefficient on a clade changes every comparison internal to that clade. Grouping
coefficients by intersection with the protected labels separates these changes.
-/

namespace FourLeaf.Interaction

open Tanglegrams

abbrev Labels := Finset Nat
abbrev Family := Finset Labels
abbrev Coeff := Labels → ZMod 2

def forest (T : Tanglegram) : Family := T.left.clades ∪ T.right.clades

def fiber (S : Family) (D B : Labels) : Family := S.filter fun C => C ∩ D = B

def mass (S : Family) (f : Coeff) (K : Labels) : ZMod 2 :=
  ∑ C ∈ S, if K ⊆ C then f C else 0

variable {S : Family} {D B K : Labels} {f : Coeff}

theorem mass_congr {K' : Labels} (h : ∀ C ∈ S, K ⊆ C ↔ K' ⊆ C) :
    mass S f K = mass S f K' := by
  exact Finset.sum_congr rfl fun C hC => by simp only [h C hC]

theorem mem_fiber {C : Labels} : C ∈ fiber S D B ↔ C ∈ S ∧ C ∩ D = B :=
  Finset.mem_filter

theorem mass_zero_of_no_clade (h : ∀ C ∈ S, ¬ K ⊆ C) : mass S f K = 0 :=
  Finset.sum_eq_zero fun C hc => ite_eq_right (h C hc)

theorem mass_split (S : Family) (D : Labels) (f : Coeff) (K : Labels) :
    mass S f K = ∑ B ∈ D.powerset, mass (fiber S D B) f K := by
  unfold mass fiber
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun C _ => by simp [Finset.inter_subset_right]

theorem mass_find {P : Labels → Prop} (hB : B ⊆ D) (hp : P B)
    (hne : mass (fiber S D B) f K ≠ 0) :
    ∃ M ⊆ D, P M ∧ mass (fiber S D M) f K ≠ 0 ∧
      ∀ N ⊆ D, P N → M ⊂ N → mass (fiber S D N) f K = 0 := by
  classical
  let A := D.powerset.filter fun N => P N ∧ mass (fiber S D N) f K ≠ 0
  have hb : B ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hp, hne⟩
  obtain ⟨M, hm, hmax⟩ := Finset.exists_max_image A Finset.card ⟨_, hb⟩
  obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.mp hm
  refine ⟨M, Finset.mem_powerset.mp h₁, h₂, h₃, ?_⟩
  intro N hN hpN hlt
  by_contra hn
  exact (Finset.card_lt_card hlt).not_ge
    (hmax N (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN, hpN, hn⟩))

theorem mass_isolate (hB : B ⊆ D)
    (hmax : ∀ N ⊆ D, B ⊂ N → mass (fiber S D N) f K = 0) :
    mass S f (B ∪ K) = mass (fiber S D B) f K := by
  rw [mass_split S D, Finset.sum_eq_single B]
  · apply mass_congr
    intro C hc
    have h : B ⊆ C := (mem_fiber.mp hc).2 ▸ Finset.inter_subset_left
    simp [Finset.union_subset_iff, h]
  · intro N hN hn
    by_cases h : B ⊆ N
    · rw [← hmax N (Finset.mem_powerset.mp hN) (h.ssubset_of_ne (Ne.symm hn))]
      apply mass_congr
      intro C hc
      have he : N ⊆ C := (mem_fiber.mp hc).2 ▸ Finset.inter_subset_left
      simp [Finset.union_subset_iff, h.trans he]
    · apply mass_zero_of_no_clade
      intro C hc hu
      apply h
      rw [← (mem_fiber.mp hc).2]
      exact Finset.subset_inter (Finset.subset_union_left.trans hu) hB
  · exact fun hn => (hn (Finset.mem_powerset.mpr hB)).elim

/-- At a fixed leaf, clades omitting some element of B form a chain. One
witness in B simultaneously avoids every such clade. -/
theorem outside_chain {t : PlaneTree} (ht : t.leafOrder.Nodup) (x : Nat)
    (hb : B.Nonempty) :
    ∃ b ∈ B, ∀ C ∈ t.clades, x ∈ C → b ∈ C → B ⊆ C := by
  let A := t.clades.filter fun C => x ∈ C ∧ ¬ B ⊆ C
  by_cases ha : A.Nonempty
  · obtain ⟨M, hm, hmax⟩ := Finset.exists_max_image A Finset.card ha
    obtain ⟨hm', hx, hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨b, hb', hbm⟩ := Finset.not_subset.mp hn
    refine ⟨b, hb', ?_⟩
    intro C hc hxc hbc
    by_contra h
    have hle := hmax C (Finset.mem_filter.mpr ⟨hc, hxc, h⟩)
    rcases PlaneTree.clades_laminar ht hc hm' with hcm | hmc | hd
    · exact hbm (hcm hbc)
    · exact (Finset.card_lt_card (hmc.ssubset_of_ne (by rintro rfl; contradiction))).not_ge hle
    · exact Finset.disjoint_left.mp hd hxc hx
  · obtain ⟨b, h⟩ := hb
    refine ⟨b, h, ?_⟩
    intro C hc hx _
    by_contra hn
    exact ha ⟨C, Finset.mem_filter.mpr ⟨hc, hx, hn⟩⟩


private theorem change_anchor {t : PlaneTree} (ht : t.leafOrder.Nodup) {a b c : Nat}
    (h : ∀ C ∈ t.clades, a ∈ C → b ∈ C → B ⊆ C)
    (hn : ¬ ∀ C ∈ t.clades, a ∈ C → c ∈ C → B ⊆ C) :
    ∀ C ∈ t.clades, b ∈ C → c ∈ C → B ⊆ C := by
  push Not at hn
  obtain ⟨E, he, ha, hc, hne⟩ := hn
  intro C hm hb hc'
  rcases PlaneTree.clades_laminar ht hm he with hce | hec | hd
  · exact (hne (h E he ha (hce hb))).elim
  · exact h C hm (hec ha) hb
  · exact (Finset.disjoint_left.mp hd hc' hc).elim

variable {T : Tanglegram}

theorem simultaneous_pair (hB : B ⊆ T.labels) (hb : 2 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧
      ∀ C ∈ forest T, x ∈ C → y ∈ C → B ⊆ C := by
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hne : B.Nonempty := ⟨a, ha⟩
  obtain ⟨b, hb', hl⟩ := outside_chain T.leftNodup a hne
  obtain ⟨c, hc, hr⟩ := outside_chain T.rightNodup a hne
  suffices ∃ x ∈ B, ∃ y ∈ B, ∀ C ∈ forest T, x ∈ C → y ∈ C → B ⊆ C by
    obtain ⟨x, hx, y, hy, h⟩ := this
    refine ⟨x, hx, y, hy, ?_, h⟩
    rintro rfl
    have hs : {x} ∈ forest T := Finset.mem_union_left _
      (PlaneTree.singleton_mem_clades (List.mem_toFinset.mp (hB hx)))
    have hsmall := Finset.card_le_card (h {x} hs (by simp) (by simp))
    simp only [Finset.card_singleton] at hsmall
    omega
  by_cases h : ∀ C ∈ T.right.clades, a ∈ C → b ∈ C → B ⊆ C
  · exact ⟨a, ha, b, hb', fun C hm => (Finset.mem_union.mp hm).elim (hl C) (h C)⟩
  by_cases h' : ∀ C ∈ T.left.clades, a ∈ C → c ∈ C → B ⊆ C
  · exact ⟨a, ha, c, hc, fun C hm => (Finset.mem_union.mp hm).elim (h' C) (hr C)⟩
  refine ⟨b, hb', c, hc, ?_⟩
  intro C hm hbc hcc
  rcases Finset.mem_union.mp hm with hm | hm
  · exact change_anchor T.leftNodup hl h' C hm hbc hcc
  · exact change_anchor T.rightNodup hr h C hm hcc hbc

/-- A zero change on every marked pair gives zero total coefficient at each
trace containing two or more marks. -/
theorem mass_empty_of_pairs (hD : D ⊆ T.labels)
    (hpair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → mass (forest T) f {x, y} = 0)
    (hB : B ⊆ D) (hb : 2 ≤ B.card) :
    mass (fiber (forest T) D B) f ∅ = 0 := by
  by_contra hn
  obtain ⟨M, hm, hsize, hne, hmax⟩ :=
    mass_find (P := fun M => 2 ≤ M.card) hB hb hn
  obtain ⟨x, hx, y, hy, hxy, h⟩ := simultaneous_pair (hm.trans hD) hsize
  apply hne
  rw [← mass_isolate hm (fun N hN hlt =>
    hmax N hN (hsize.trans (Finset.card_le_card hlt.1)) hlt)]
  rw [Finset.union_empty, ← hpair x (hm hx) y (hm hy) hxy]
  apply mass_congr
  intro C hc
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨fun hs => ⟨hs hx, hs hy⟩, fun hp => h C hc hp.1 hp.2⟩

private theorem force_mark {t : PlaneTree} (ht : t.leafOrder.Nodup)
    {x b : Nat} {E : Labels} (he : E ∈ t.clades) (hbe : B ⊆ E) (hx : x ∉ E)
    (hb : b ∈ B) : ∀ C ∈ t.clades, x ∈ C → b ∈ C → B ⊆ C := by
  intro C hc hxc hbc
  rcases PlaneTree.clades_laminar ht hc he with h | h | h
  · exact (hx (h hxc)).elim
  · exact hbe.trans h
  · exact (Finset.disjoint_left.mp h hbc (hbe hb)).elim

/-- If some lift misses x, the two chains of clades through x can be
tested using one mark. -/
theorem single_test {x : Nat} (hb : B.Nonempty)
    (hn : ¬ ∀ C ∈ fiber (forest T) D B, x ∈ C) :
    ∃ b ∈ B, ∀ C ∈ forest T, x ∈ C → b ∈ C → B ⊆ C := by
  push Not at hn
  obtain ⟨E, he, hx⟩ := hn
  obtain ⟨hm, htr⟩ := mem_fiber.mp he
  have hbe : B ⊆ E := htr ▸ Finset.inter_subset_left
  rcases Finset.mem_union.mp hm with hl | hr
  · obtain ⟨b, hb', h⟩ := outside_chain T.rightNodup x hb
    exact ⟨b, hb', fun C hc => (Finset.mem_union.mp hc).elim
      (force_mark T.leftNodup hl hbe hx hb' C) (h C)⟩
  · obtain ⟨b, hb', h⟩ := outside_chain T.leftNodup x hb
    exact ⟨b, hb', fun C hc => (Finset.mem_union.mp hc).elim
      (h C) (force_mark T.rightNodup hr hbe hx hb' C)⟩

/-- An unmarked leaf whose comparisons with all marks are unchanged has
zero total coefficient among the lifts containing it, separately at every trace. -/
theorem mass_single_of_pairs (hD : D ⊆ T.labels)
    (hpair : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → mass (forest T) f {a, b} = 0)
    {x : Nat} (hx : x ∉ D) (hrow : ∀ b ∈ D, mass (forest T) f {x, b} = 0)
    (hB : B ⊆ D) (hb : B.Nonempty) :
    mass (fiber (forest T) D B) f {x} = 0 := by
  by_contra hn
  obtain ⟨M, hm, hne, hbad, hmax⟩ :=
    mass_find (P := Finset.Nonempty) hB hb hn
  apply hbad
  by_cases hall : ∀ C ∈ fiber (forest T) D M, x ∈ C
  · have hsize : 2 ≤ M.card := by
      by_contra! hsmall
      obtain ⟨a, ha⟩ := hne
      have heq : M = {a} := Eq.symm (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr ha) (by simp; omega))
      have hs : {a} ∈ forest T := Finset.mem_union_left _
        (PlaneTree.singleton_mem_clades (List.mem_toFinset.mp (hD (hm ha))))
      have hs' := hall {a} (mem_fiber.mpr ⟨hs,
        (Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hm ha))).trans heq.symm⟩)
      exact hx (hm (Finset.mem_singleton.mp hs' ▸ ha))
    rw [← mass_empty_of_pairs hD hpair hm hsize]
    apply mass_congr
    intro C hc
    simp [hall C hc]
  obtain ⟨b, hb', h⟩ := single_test hne hall
  rw [← mass_isolate hm (fun N hN hlt => hmax N hN (hne.mono hlt.1) hlt)]
  rw [← hrow b (hm hb')]
  apply mass_congr
  intro C hc
  simp only [Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨fun hs => ⟨hs.2, hs.1 hb'⟩, fun hp => ⟨h C hc hp.1 hp.2, hp.1⟩⟩

end FourLeaf.Interaction
