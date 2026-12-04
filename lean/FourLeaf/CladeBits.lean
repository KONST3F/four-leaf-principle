import FourLeaf.InteractionTrace
import Critical.CriticalBound

/-! # Change of coordinates between fork bits and clade coefficients -/

namespace FourLeaf.Interaction

open Tanglegrams Tanglegrams.PlaneTree Critical

def crossBit (l : Tanglegram.Layout) (x y : Nat) : ZMod 2 :=
  if Tanglegram.Crosses l {x, y} then 1 else 0

theorem children_clades {t : PlaneTree} {c : ForkCut} (hc : c ∈ t.forkCuts) :
    c.1 ∈ t.clades ∧ c.2 ∈ t.clades ∧ cutClade c ∈ t.clades := by
  induction t with
  | leaf => simp [forkCuts] at hc
  | fork l r il ir =>
    rcases mem_forkCuts_fork.mp hc with rfl | h | h
    · refine ⟨?_, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ l.leafOrder_mem_clades)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ r.leafOrder_mem_clades)
      · change l.leafLabels ∪ r.leafLabels ∈ (fork l r).clades
        rw [← leafLabels_fork]
        exact (fork l r).leafOrder_mem_clades
    · obtain ⟨a, b, d⟩ := il h
      simp [clades, a, b, d]
    · obtain ⟨a, b, d⟩ := ir h
      simp [clades, a, b, d]

theorem pair_least {T : Tanglegram} (e : PairEdge T) {t : PlaneTree}
    (hn : t.leafOrder.Nodup) {c : ↥t.forkCuts}
    (hs : CutSeparates c.val (pairLabels e).1 (pairLabels e).2)
    {C : Labels} (hc : C ∈ t.clades) :
    e.val ⊆ C ↔ cutClade c.val ⊆ C := by
  obtain ⟨ha, hb⟩ := pairLabels_mem e
  obtain ⟨hl, hr, _⟩ := children_clades c.property
  have hd := Finset.disjoint_left.mp (forkCut_children_disjoint hn c.property)
  have aux {x y : Nat} (hx : x ∈ c.val.1) (hy : y ∈ c.val.2)
      (hxc : x ∈ C) (hyc : y ∈ C) : cutClade c.val ⊆ C := by
    apply Finset.union_subset
    · rcases clades_laminar hn hl hc with h | h | h
      · exact h
      · exact (hd (h hyc) hy).elim
      · exact (Finset.disjoint_left.mp h hx hxc).elim
    · rcases clades_laminar hn hr hc with h | h | h
      · exact h
      · exact (hd hx (h hxc)).elim
      · exact (Finset.disjoint_left.mp h hy hyc).elim
  constructor
  · intro h
    rcases hs with h' | h'
    · exact aux h'.1 h'.2 (h ha) (h hb)
    · exact aux h'.2 h'.1 (h hb) (h ha)
  · intro h
    rw [(pairLabels_spec e).2]
    exact Finset.insert_subset (h hs.mem.1) (Finset.singleton_subset_iff.mpr (h hs.mem.2))

private def spike (C : Labels) (v : ZMod 2) : Coeff := fun D => if D = C then v else 0

private theorem spike_mass {S : Family} {C : Labels} (hc : C ∈ S) (v : ZMod 2) (K : Labels) :
    mass S (spike C v) K = if K ⊆ C then v else 0 := by
  unfold mass
  rw [Finset.sum_eq_single_of_mem C hc]
  · simp [spike]
  · intro D _ h
    simp [spike, h]

theorem mass_plus (S : Family) (a b : Coeff) (K : Labels) :
    mass S (fun C => a C + b C) K = mass S a K + mass S b K := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ => by split <;> simp

theorem mass_minus (S : Family) (a b : Coeff) (K : Labels) :
    mass S (fun C => a C - b C) K = mass S a K - mass S b K := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun C _ => by split <;> simp

private theorem single_cut {T : Tanglegram} {t : PlaneTree} (hn : t.leafOrder.Nodup)
    (sub : t.clades ⊆ forest T) (k : PairEdge T → ↥t.forkCuts)
    (sep : ∀ e, CutSeparates (k e).val (pairLabels e).1 (pairLabels e).2)
    (c : ↥t.forkCuts) (v : ZMod 2) :
    ∃ f : Coeff, ∀ e, mass (forest T) f e.val = if k e = c then v else 0 := by
  obtain ⟨hl, hr, hp⟩ := children_clades c.property
  let a := spike (cutClade c.val) v
  let b := spike c.val.1 v
  let d := spike c.val.2 v
  refine ⟨fun C => (a C - b C) - d C, fun e => ?_⟩
  rw [mass_minus _ (fun C => a C - b C) d, mass_minus _ a b]
  unfold a b d
  rw [spike_mass (sub hp), spike_mass (sub hl), spike_mass (sub hr)]
  have hd := Finset.disjoint_left.mp (forkCut_children_disjoint hn c.property)
  have ha := @hd (pairLabels e).1
  have hb := @hd (pairLabels e).2
  have iff : k e = c ↔ CutSeparates c.val (pairLabels e).1 (pairLabels e).2 :=
    ⟨fun h => h ▸ sep e, fun h => Subtype.ext
      (forkCut_separating_unique hn (k e).property c.property (sep e) h)⟩
  simp only [iff, (pairLabels_spec e).2, cutClade, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_union, CutSeparates]
  split_ifs <;> simp_all <;> tauto

theorem encode_cuts {T : Tanglegram} {t : PlaneTree} (hn : t.leafOrder.Nodup)
    (sub : t.clades ⊆ forest T) (k : PairEdge T → ↥t.forkCuts)
    (sep : ∀ e, CutSeparates (k e).val (pairLabels e).1 (pairLabels e).2)
    (v : ↥t.forkCuts → ZMod 2) :
    ∃ f : Coeff, ∀ e, mass (forest T) f e.val = v (k e) := by
  classical
  choose g hg using fun c => single_cut hn sub k sep c (v c)
  refine ⟨fun C => ∑ c, g c C, fun e => ?_⟩
  have eq : mass (forest T) (fun C => ∑ c, g c C) e.val =
      ∑ c, mass (forest T) (g c) e.val := by
    unfold mass
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro C _
    split <;> simp
  rw [eq]
  simp [hg]

end FourLeaf.Interaction
