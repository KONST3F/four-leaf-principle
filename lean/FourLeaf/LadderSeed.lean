import FourLeaf.LadderSignal

/-! # Two four-label seeds and the induction for arbitrary numbers of holes -/

namespace FourLeaf.Ladder.Frame

open Tanglegrams Critical Critical.TreeBridge PlaneTree

private def seed (s : Bool) : Frame 2 where
  u := fork (fork (leaf 0) (leaf 3)) (leaf 1)
  v := fork (fork (leaf (if s then 2 else 1)) (leaf (if s then 0 else 2)))
    (leaf (if s then 1 else 0))
  nu := by decide
  nv := by cases s <;> decide
  memU := by intro x; simp [leafOrder]; omega
  memV := by intro x; cases s <;> simp [leafOrder] <;> omega

private abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool

private def unpack (s : Bool) (c : Code) : (seed s).Bits :=
  let (p, a, b, q, u, v) := c
  ⟨p, q, (a, (b, PUnit.unit, PUnit.unit), PUnit.unit),
    (u, (v, PUnit.unit, PUnit.unit), PUnit.unit)⟩

private theorem unpack_surj (s : Bool) (o : (seed s).Bits) : ∃ c, unpack s c = o := by
  rcases o with ⟨p, q, left, right⟩
  change Bool × (Bool × PUnit × PUnit) × PUnit at left right
  rcases left with ⟨a, ⟨b, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases right with ⟨u, ⟨v, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  exact ⟨(p, a, b, q, u, v), rfl⟩

private def test (s : Bool) (c : Code) (D : Finset Nat) : Prop :=
  ∀ x y : Fin 4, x.val < y.val → (x.val ≠ 2 ∨ y.val ≠ 3) →
    x.val ∉ D → y.val ∉ D → (unpack s c).agrees x.val y.val

private instance (s : Bool) (c : Code) (D : Finset Nat) : Decidable (test s c D) := by
  unfold test Bits.agrees
  infer_instance

private theorem test_iff (s : Bool) (c : Code) (D : Finset Nat) :
    test s c D ↔ (unpack s c).Safe ∅ D := by
  constructor
  · intro h x y xy hy _ nterm dx dy
    exact h ⟨x, by omega⟩ ⟨y, hy⟩ xy nterm dx dy
  · intro h x y xy nterm dx dy
    exact h x y xy y.isLt (by simp) nterm dx dy

private def witness : Bool → Code
  | true => (false, true, false, false, true, true)
  | false => (false, false, true, true, true, false)

private def repairCode (s : Bool) (x : Nat) : Code :=
  if s then
    if x = 0 then (false, false, false, true, true, false)
    else (false, false, true, true, false, x == 1)
  else
    if x = 1 then (false, false, false, false, true, false)
    else (false, true, false, false, false, false)

private theorem seed_signal (s : Bool) : (seed s).Signal ∅ s := by
  constructor
  · exact Finset.empty_subset _
  · have checked : ∀ b : Bool, ∀ c : Code, test b c ∅ →
        ((unpack b c).p == (unpack b c).q) = b := by decide +kernel
    intro o ok
    obtain ⟨c, rfl⟩ := unpack_surj s o
    exact checked s c ((test_iff _ _ _).mpr ok)
  · exact ⟨_, (test_iff s (witness s) ∅).mp (by cases s <;> decide)⟩
  · have checked : ∀ b : Bool, ∀ x : Fin 3,
        test b (repairCode b x) {x.val} ∧
          ((unpack b (repairCode b x)).p == (unpack b (repairCode b x)).q) = !b := by
      decide +kernel
    intro x hx
    obtain ⟨ok, bit⟩ := checked s ⟨x, hx⟩
    exact ⟨_, (test_iff _ _ _).mp ok, bit⟩

/-- Both signs are available at every length. -/
theorem exists_signal (t : Nat) (s : Bool) :
    ∃ (n : Nat) (F : Frame n) (H : Finset (Finset Nat)),
      n = 2 + 2*t ∧ H.card ≤ t ∧ ({n, n+1} : Finset Nat) ∉ H ∧ F.Signal H s := by
  induction t generalizing s with
  | zero =>
    exact ⟨2, seed s, ∅, rfl, by simp, by simp, seed_signal s⟩
  | succ t ih =>
    obtain ⟨n, F, H, hn, hc, _, sig⟩ := ih (!s)
    refine ⟨n+2, F.grow, addHole H n, by omega, ?_, ?_, by simpa using sig.grow⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · intro h
      have m : n+2 ∈ ({n+2, n+2+1} : Finset Nat) := by simp
      rcases Finset.mem_insert.mp h with eq | old
      · rw [eq] at m
        simp at m
      · have bad := (Finset.mem_powersetCard.mp (sig.holes old)).1 m
        simp [F.labels] at bad

end FourLeaf.Ladder.Frame
