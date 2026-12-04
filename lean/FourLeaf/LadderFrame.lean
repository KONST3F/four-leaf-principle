import FourLeaf.Weights

/-!
# A ladder with two terminal leaves

At stage n the terminal labels are n and n+1. The left tree has n as its
last child at the root, the right tree has n+1. Root flips p and q agree
exactly when the terminal comparison is crossed.
-/

namespace FourLeaf.Ladder

open Tanglegrams Critical Critical.TreeBridge PlaneTree

structure Frame (n : Nat) where
  u : PlaneTree
  v : PlaneTree
  nu : u.leafOrder.Nodup
  nv : v.leafOrder.Nodup
  memU : ∀ x, x ∈ u.leafOrder ↔ x < n + 2 ∧ x ≠ n
  memV : ∀ x, x ∈ v.leafOrder ↔ x < n + 1

namespace Frame

variable {n : Nat} (F : Frame n)

def left : PlaneTree := fork F.u (leaf n)
def right : PlaneTree := fork F.v (leaf (n+1))

theorem left_mem (x : Nat) : x ∈ F.left.leafOrder ↔ x < n + 2 := by
  simp [left, leafOrder, F.memU]
  omega

theorem right_mem (x : Nat) : x ∈ F.right.leafOrder ↔ x < n + 2 := by
  simp [right, leafOrder, F.memV]
  omega

theorem left_set : F.left.leafOrder.toFinset = Finset.range (n+2) := by
  ext x
  simp [F.left_mem]

theorem right_set : F.right.leafOrder.toFinset = Finset.range (n+2) := by
  ext x
  simp [F.right_mem]

private theorem nodup_add {u : List Nat} {x : Nat} (h : u.Nodup) (hx : x ∉ u) :
    (u ++ [x]).Nodup := by
  refine List.nodup_append.mpr ⟨h, by simp, ?_⟩
  intro a ha b hb eq
  simp only [List.mem_singleton] at hb
  exact hx ((eq.trans hb) ▸ ha)

def tree : Tanglegram where
  left := F.left
  right := F.right
  leftNodup := nodup_add F.nu (by simp [F.memU])
  rightNodup := nodup_add F.nv (by simp [F.memV])
  sameLabels := F.left_set.trans F.right_set.symm

theorem labels : F.tree.labels = Finset.range (n+2) := F.left_set

/-- Replace the old terminal pair by a fresh pair. -/
def grow : Frame (n+2) where
  u := fork F.u (fork (leaf n) (leaf (n+3)))
  v := fork (fork F.v (leaf (n+2))) (leaf (n+1))
  nu := by
    simp only [leafOrder, ← List.append_assoc]
    exact nodup_add (nodup_add F.nu (by simp [F.memU])) (by simp [F.memU])
  nv := by
    simp only [leafOrder]
    exact nodup_add (nodup_add F.nv (by simp [F.memV])) (by simp [F.memV])
  memU := by
    intro x
    simp [leafOrder, F.memU]
    omega
  memV := by
    intro x
    simp [leafOrder, F.memV]
    omega

structure Bits where
  p : Bool
  q : Bool
  u : Orientation F.u
  v : Orientation F.v

namespace Bits

variable {F}

def ol (o : F.Bits) : Orientation F.tree.left := (o.p, o.u, PUnit.unit)
def orr (o : F.Bits) : Orientation F.tree.right := (o.q, o.v, PUnit.unit)
def agrees (o : F.Bits) (x y : Nat) : Prop :=
  pairBefore F.tree.left o.ol x y = pairBefore F.tree.right o.orr x y

def extend (o : F.Bits) (f g h i : Bool) : F.grow.Bits :=
  ⟨f, g, (o.p, o.u, h, PUnit.unit, PUnit.unit), (o.q, (i, o.v, PUnit.unit), PUnit.unit)⟩

theorem exists_base (o : F.grow.Bits) :
    ∃ b : F.Bits, ∃ f g h i, b.extend f g h i = o := by
  rcases o with ⟨f, g, u, v⟩
  change Bool × Orientation F.u × Bool × PUnit × PUnit at u
  change Bool × (Bool × Orientation F.v × PUnit) × PUnit at v
  rcases u with ⟨p, u, h, ⟨⟩, ⟨⟩⟩
  rcases v with ⟨q, ⟨i, v, ⟨⟩⟩, ⟨⟩⟩
  exact ⟨⟨p, q, u, v⟩, f, g, h, i, rfl⟩

theorem terminal (o : F.Bits) : o.agrees n (n+1) ↔ o.p ≠ o.q := by
  simp [agrees, ol, orr, tree, left, right, pairBefore, leafOrder, F.memU, F.memV]
  cases o.p <;> cases o.q <;> decide

theorem old (o : F.Bits) (f g h i : Bool) {x y : Nat} (xy : x < y) (hy : y < n+2) :
    (o.extend f g h i).agrees x y ↔ o.agrees x y := by
  have hx : x < n+1 := by omega
  have hx' : x < n+2 := by omega
  have xn : x ≠ n+1 := by omega
  have xc : x ≠ n+2 := by omega
  have xd : x ≠ n+3 := by omega
  have yc : y ≠ n+2 := by omega
  have yd : y ≠ n+3 := by omega
  by_cases a : x = n <;> by_cases b : y = n <;> by_cases c : y = n+1
  all_goals try omega
  all_goals have e : y < n+1 ↔ y ≠ n+1 := by omega
  all_goals simp only [agrees, ol, orr, extend, tree, left, right, grow, pairBefore,
    leafOrder, List.mem_append, List.mem_cons, List.not_mem_nil, F.memU, F.memV,
    hx, hx', hy, xn, xc, xd, yc, yd, e, c]
  all_goals simp [a, b, c]

theorem freshLeft (o : F.Bits) (f g h i : Bool) {x : Nat} (hx : x < n+2) :
    (o.extend f g h i).agrees x (n+2) ↔
      (if x = n+1 then f ≠ o.q else f = i) := by
  by_cases e : x = n+1
  · subst x
    simp [agrees, ol, orr, extend, tree, left, right, grow, pairBefore, leafOrder, F.memU, F.memV]
    cases f <;> cases o.q <;> decide
  · have hx' : x < n+1 := by omega
    have xc : x ≠ n+2 := by omega
    have xd : x ≠ n+3 := by omega
    have hx'' : x ≠ n ∨ x = n := or_iff_not_imp_left.mpr (by simp)
    simp only [agrees, ol, orr, extend, tree, left, right, grow, pairBefore, leafOrder,
      List.mem_append, List.mem_cons, List.not_mem_nil, F.memU, F.memV]
    simp [hx, hx', e, xc, xd, hx'']

theorem freshRight (o : F.Bits) (f g h i : Bool) {x : Nat} (hx : x < n+2) :
    (o.extend f g h i).agrees x (n+3) ↔
      (if x = n then h = g else o.p = g) := by
  have xc : x ≠ n+2 := by omega
  have xd : x ≠ n+3 := by omega
  have e : x < n+1 ↔ x ≠ n+1 := by omega
  simp only [agrees, ol, orr, extend, tree, left, right, grow, pairBefore, leafOrder,
    List.mem_append, List.mem_cons, List.not_mem_nil, F.memU, F.memV]
  by_cases a : x = n <;> by_cases b : x = n+1 <;> simp [hx, xc, xd, e, a, b] <;> grind only

end Bits
end Frame
end FourLeaf.Ladder
