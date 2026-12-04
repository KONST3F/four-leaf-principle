import Std

/-!
# Two noncrossing chord families on six vertices

A chord `(i, j)` stands for the interval of labels `[i, j)`. The two
families need not be maximal. This lets us apply the lemma to traces
without constructing triangulations or adjoining boundary sides.
-/

namespace FourLeaf.Hexagon

abbrev Chords := Nat → Nat → Prop

/-- Interleaved endpoints are forbidden within one family. -/
def Noncrossing (P : Chords) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d ≤ 5 → ¬ (P a c ∧ P b d)

/-- Whether a connector uses the first (true) or second (false) vertex of side i. -/
def UsesLeft (P : Chords) (i j : Nat) (b : Bool) : Prop :=
  P (if b then i else i + 1) j ∨ P (if b then i else i + 1) (j + 1)

/-- Whether a connector uses the second (true) or first (false) vertex of side j. -/
def UsesRight (P : Chords) (i j : Nat) (b : Bool) : Prop :=
  P i (if b then j + 1 else j) ∨ P (i + 1) (if b then j + 1 else j)

/-- At least one endpoint is unused, or no endpoint is shared between the families. -/
def Good (P Q : Chords) (i j : Nat) : Prop :=
  ¬ (UsesLeft P i j true ∨ UsesLeft Q i j true) ∨
  ¬ (UsesLeft P i j false ∨ UsesLeft Q i j false) ∨
  ¬ (UsesRight P i j true ∨ UsesRight Q i j true) ∨
  ¬ (UsesRight P i j false ∨ UsesRight Q i j false) ∨
  (¬ (UsesLeft P i j true ∧ UsesLeft Q i j true) ∧
    ¬ (UsesLeft P i j false ∧ UsesLeft Q i j false) ∧
    ¬ (UsesRight P i j true ∧ UsesRight Q i j true) ∧
    ¬ (UsesRight P i j false ∧ UsesRight Q i j false))

private theorem of_not_good {P Q : Chords} {i j : Nat} (h : ¬ Good P Q i j) :
    (UsesLeft P i j true ∨ UsesLeft Q i j true) ∧
    (UsesLeft P i j false ∨ UsesLeft Q i j false) ∧
    (UsesRight P i j true ∨ UsesRight Q i j true) ∧
    (UsesRight P i j false ∨ UsesRight Q i j false) ∧
    ((UsesLeft P i j true ∧ UsesLeft Q i j true) ∨
     (UsesLeft P i j false ∧ UsesLeft Q i j false) ∨
     (UsesRight P i j true ∧ UsesRight Q i j true) ∨
     (UsesRight P i j false ∧ UsesRight Q i j false)) := by
  unfold Good at h
  grind only

/-- Some two nonadjacent sides among 01, 12, 23, 34, 45 are good. -/
theorem exists_good {P Q : Chords} (hp : Noncrossing P) (hq : Noncrossing Q) :
    ∃ i j, i + 1 < j ∧ j < 5 ∧ Good P Q i j := by
  apply Classical.byContradiction
  intro h
  have bad (i j : Nat) (hij : i + 1 < j) (hj : j < 5) : ¬ Good P Q i j :=
    fun hgood => h ⟨i, j, hij, hj, hgood⟩
  have p0123 := hp 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have q0123 := hq 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have p0124 := hp 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
  have q0124 := hq 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
  have p0125 := hp 0 1 2 5 (by decide) (by decide) (by decide) (by decide)
  have q0125 := hq 0 1 2 5 (by decide) (by decide) (by decide) (by decide)
  have p0134 := hp 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have q0134 := hq 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have p0135 := hp 0 1 3 5 (by decide) (by decide) (by decide) (by decide)
  have q0135 := hq 0 1 3 5 (by decide) (by decide) (by decide) (by decide)
  have p0145 := hp 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have q0145 := hq 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have p0234 := hp 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have q0234 := hq 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have p0235 := hp 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have q0235 := hq 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have p0245 := hp 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have q0245 := hq 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have p0345 := hp 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have q0345 := hq 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have p1234 := hp 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have q1234 := hq 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have p1235 := hp 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have q1235 := hq 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have p1245 := hp 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have q1245 := hq 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have p1345 := hp 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have q1345 := hq 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have p2345 := hp 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have q2345 := hq 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have b02 := of_not_good (bad 0 2 (by decide) (by decide))
  have b03 := of_not_good (bad 0 3 (by decide) (by decide))
  have b14 := of_not_good (bad 1 4 (by decide) (by decide))
  have b24 := of_not_good (bad 2 4 (by decide) (by decide))
  clear hp hq bad h
  simp [UsesLeft, UsesRight] at b02 b03 b14 b24
  grind (splits := 100) only

end FourLeaf.Hexagon
