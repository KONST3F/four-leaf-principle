import FourLeaf.LadderFrame

/-! # The terminal comparison alternates at each new rung -/

namespace FourLeaf.Ladder.Frame

open Tanglegrams

variable {n : Nat} {F : Frame n} {H : Finset (Finset Nat)}

/-- Outside holes, the terminal pair and pairs touching a deleted label, all orders agree. -/
def Bits.Safe (o : F.Bits) (H : Finset (Finset Nat)) (deleted : Finset Nat) : Prop :=
  ∀ x y, x < y → y < n+2 → ({x, y} : Finset Nat) ∉ H → (x ≠ n ∨ y ≠ n+1) →
    x ∉ deleted → y ∉ deleted → o.agrees x y

/-- The terminal comparison has forced crossing bit s. After deleting any label
except the last, the opposite bit becomes possible, ignoring pairs touching that label.
The last label itself will be handled by the next rung or terminal pair. -/
structure Signal (F : Frame n) (H : Finset (Finset Nat)) (s : Bool) : Prop where
  holes : H ⊆ F.tree.labels.powersetCard 2
  forced : ∀ o : F.Bits, o.Safe H ∅ → (o.p == o.q) = s
  realizes : ∃ o : F.Bits, o.Safe H ∅
  repair : ∀ x < n+1, ∃ o : F.Bits, o.Safe H {x} ∧ (o.p == o.q) = !s

def addHole (H : Finset (Finset Nat)) (n : Nat) : Finset (Finset Nat) :=
  insert {n, n+1} H

private theorem outside {s : Bool} (sig : F.Signal H s) {x y : Nat} (hy : n+2 ≤ y) :
    ({x, y} : Finset Nat) ∉ addHole H n := by
  intro h
  have my : y ∈ ({x, y} : Finset Nat) := by simp
  rcases Finset.mem_insert.mp h with eq | old
  · rw [eq] at my
    simp at my
    omega
  · have h' := (Finset.mem_powersetCard.mp (sig.holes old)).1 my
    rw [F.labels, Finset.mem_range] at h'
    omega

private theorem restrict_safe (o : F.Bits) {f g h i : Bool}
    (safe : (o.extend f g h i).Safe (addHole H n) ∅) : o.Safe H ∅ := by
  intro x y xy hy hole nonterm _ _
  apply (o.old f g h i xy hy).mp
  refine safe x y xy (by omega) ?_ (Or.inl (by omega)) (by simp) (by simp)
  intro mem
  rcases Finset.mem_insert.mp mem with eq | old
  · have mx : x ∈ ({n, n+1} : Finset Nat) := eq ▸ (show x ∈ ({x, y} : Finset Nat) by simp)
    have my : y ∈ ({n, n+1} : Finset Nat) := eq ▸ (show y ∈ ({x, y} : Finset Nat) by simp)
    simp at mx my
    omega
  · exact hole old

/-- Choose the new left root bit f. Unless f differs from q, the only
new nonterminal error is on the comparison (n+1, n+2). -/
private theorem extend_safe {o : F.Bits} {D E : Finset Nat} (safe : o.Safe H D)
    (sub : D ⊆ E) (f : Bool) (h : f ≠ o.q ∨ n+1 ∈ E ∨ n+2 ∈ E) :
    (o.extend f o.p o.p f).Safe (addHole H n) E := by
  intro x y xy hy hole nonterm xd yd
  by_cases old : y < n+2
  · apply (o.old _ _ _ _ xy old).mpr
    refine safe x y xy old (fun h => hole (Finset.mem_insert_of_mem h)) ?_
      (fun a => xd (sub a)) (fun a => yd (sub a))
    by_contra! he
    obtain ⟨rfl, rfl⟩ := he
    exact hole (Finset.mem_insert_self _ _)
  by_cases fresh : y = n+2
  · subst y
    rw [o.freshLeft _ _ _ _ xy]
    split
    · next e =>
        subst x
        exact h.resolve_right (not_or_intro xd yd)
    · rfl
  have eq : y = n+3 := by omega
  subst y
  rw [o.freshRight _ _ _ _ (by omega)]
  split <;> rfl

private theorem toggle (p q : Bool) : ((!q) == p) = !(p == q) := by
  cases p <;> cases q <;> rfl

/-- The old terminal pair becomes free. The new one carries the opposite bit. -/
theorem Signal.grow {s : Bool} (sig : F.Signal H s) :
    F.grow.Signal (addHole H n) (!s) := by
  constructor
  · intro e he
    rw [F.grow.labels]
    rcases Finset.mem_insert.mp he with rfl | old
    · refine Finset.mem_powersetCard.mpr ⟨?_, by simp⟩
      exact Finset.insert_subset (Finset.mem_range.mpr (by omega))
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))
    · obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp (sig.holes old)
      rw [F.labels] at sub
      exact Finset.mem_powersetCard.mpr
        ⟨sub.trans (Finset.range_mono (by omega)), card⟩
  · intro o safe
    obtain ⟨b, f, g, h, i, rfl⟩ := o.exists_base
    have forced := sig.forced b (restrict_safe b safe)
    have c := safe (n+1) (n+2) (by omega) (by omega) (outside sig (by omega))
      (Or.inl (by omega)) (by simp) (by simp)
    have d := safe (n+1) (n+3) (by omega) (by omega) (outside sig (by omega))
      (Or.inl (by omega)) (by simp) (by simp)
    rw [b.freshLeft _ _ _ _ (by omega), ite_eq_left rfl] at c
    rw [b.freshRight _ _ _ _ (by omega), ite_eq_right (by omega)] at d
    change (f == g) = !s
    rw [← d, ← forced]
    have e : f = !b.q := by
      revert c
      cases f <;> cases b.q <;> decide
    rw [e, toggle]
  · obtain ⟨o, ok⟩ := sig.realizes
    exact ⟨_, extend_safe ok Finset.Subset.rfl (!o.q) (Or.inl (by simp))⟩
  · intro x hx
    by_cases old : x < n+1
    · obtain ⟨o, ok, sign⟩ := sig.repair x old
      refine ⟨_, extend_safe ok Finset.Subset.rfl (!o.q) (Or.inl (by simp)), ?_⟩
      exact (toggle _ _).trans (congrArg Bool.not sign)
    · obtain ⟨o, ok⟩ := sig.realizes
      have touch : n+1 ∈ ({x} : Finset Nat) ∨ n+2 ∈ ({x} : Finset Nat) := by simp; omega
      refine ⟨_, extend_safe ok (Finset.empty_subset _) o.q (Or.inr touch), ?_⟩
      change (o.q == o.p) = !(!s)
      rw [Bool.not_not, ← sig.forced o ok]
      cases o.p <;> cases o.q <;> rfl

end FourLeaf.Ladder.Frame
