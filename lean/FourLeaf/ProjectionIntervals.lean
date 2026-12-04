import FourLeaf.Spec
import Tanglegrams.CladeIntervals

/-! # Convexity of a clade relative to protected comparisons -/

namespace FourLeaf.Interaction

open Tanglegrams Critical

private theorem idx_bounds {u v w : List Nat} (hn : (u ++ v ++ w).Nodup)
    {x : Nat} (hx : x ∈ v) :
    u.length ≤ (u ++ v ++ w).idxOf x ∧ (u ++ v ++ w).idxOf x < u.length + v.length := by
  have h : x ∉ u := fun hu =>
    (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 _ hu _ hx rfl
  rw [List.idxOf_append_of_mem (List.mem_append_right u hx), List.idxOf_append_of_notMem h]
  have := List.idxOf_lt_length_of_mem hx
  omega

theorem clade_between {t : PlaneTree} {o : List Nat}
    (hn : t.leafOrder.Nodup) (ho : o ∈ t.frontiers)
    {C : Finset Nat} (hc : C ∈ t.clades) {a b x : Nat}
    (ha : a ∈ C) (hb : b ∈ C) (hax : o.idxOf a ≤ o.idxOf x)
    (hxb : o.idxOf x ≤ o.idxOf b) : x ∈ C := by
  have hn' := (PlaneTree.mem_frontiers_perm ho).nodup_iff.mpr hn
  obtain ⟨u, v, w, rfl, rfl⟩ := PlaneTree.clade_is_interval hc ho
  have h₁ := idx_bounds hn' (List.mem_toFinset.mp ha)
  have h₂ := idx_bounds hn' (List.mem_toFinset.mp hb)
  by_contra h
  have h' : x ∉ v := fun hx => h (List.mem_toFinset.mpr hx)
  by_cases hu : x ∈ u
  · rw [List.idxOf_append_of_mem (List.mem_append_left v hu)] at hax
    rw [List.idxOf_append_of_mem hu] at hax
    have := List.idxOf_lt_length_of_mem hu
    omega
  · have huv : x ∉ u ++ v := by simp [hu, h']
    rw [List.idxOf_append_of_notMem huv, List.length_append] at hxb
    omega

private theorem le_transfer {T : Tanglegram} {W J : Finset Nat} {l : Tanglegram.Layout}
    (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (hl : l ∈ T.layouts) (hp : Protects T W J l)
    {a b : Nat} (ha : a ∈ W ∪ J) (hb : b ∈ W ∪ J)
    (mark : a ∈ J ∨ b ∈ J) (hle : l.1.idxOf a ≤ l.1.idxOf b) :
    l.2.idxOf a ≤ l.2.idxOf b := by
  by_contra! h
  have ne : a ≠ b := fun e => by subst b; omega
  have sub := Finset.union_subset hW hJ
  have order := PlaneTree.mem_frontiers_perm (Finset.mem_product.mp hl).1
  have ma : a ∈ l.1 := order.mem_iff.mpr (List.mem_toFinset.mp (sub ha))
  have lt := lt_of_le_of_ne hle (fun e => ne ((List.idxOf_inj ma).mp e))
  have pair : ({a, b} : Finset Nat) ⊆ W ∪ J :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have labels : ({a, b} : Finset Nat) ∈ T.labels.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨pair.trans sub, by simp [ne]⟩
  have cross : Tanglegram.Crosses l {a, b} := ⟨a, by simp, b, by simp, lt, h⟩
  have hw := hp {a, b} (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨labels, cross⟩, pair⟩)
  rcases mark with hJ' | hJ'
  · exact Finset.disjoint_left.mp hd (hw (by simp)) hJ'
  · exact Finset.disjoint_left.mp hd (hw (by simp)) hJ'

/-- Convexity transfers to the left reference order whenever both comparisons involve marks. -/
def MarkedConvex (T : Tanglegram) (W J : Finset Nat) (p : Nat → Nat) : Prop :=
  ∀ C ∈ T.left.clades ∪ T.right.clades, ∀ a ∈ W ∪ J, ∀ b ∈ W ∪ J, ∀ x ∈ W ∪ J,
    (a ∈ J ∨ x ∈ J) → (x ∈ J ∨ b ∈ J) →
    a ∈ C → b ∈ C → p a ≤ p x → p x ≤ p b → x ∈ C

theorem markedConvex_of_protects {T : Tanglegram} {W J : Finset Nat} {l : Tanglegram.Layout}
    (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (hl : l ∈ T.layouts) (hp : Protects T W J l) :
    MarkedConvex T W J (fun a => l.1.idxOf a) := by
  intro C hc a ha b hb x hx max mxb ac bc ax xb
  rcases Finset.mem_union.mp hc with left | right
  · exact clade_between T.leftNodup (Finset.mem_product.mp hl).1 left ac bc ax xb
  · exact clade_between T.rightNodup (Finset.mem_product.mp hl).2 right ac bc
      (le_transfer hW hJ hd hl hp ha hx max ax)
      (le_transfer hW hJ hd hl hp hx hb mxb xb)

end FourLeaf.Interaction
