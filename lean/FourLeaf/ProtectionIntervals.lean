import FourLeaf.ProtectionGlue

/-! Interval constraints for restrictions of rooted binary hierarchies.
A comparison is a bit. We only constrain it on distinct present labels. -/

namespace FourLeaf.Protection

abbrev OrderBits := ℕ → ℕ → Bool

def Skew (X : Finset ℕ) (o : OrderBits) : Prop :=
  ∀ ⦃a⦄, a ∈ X → ∀ ⦃b⦄, b ∈ X → a ≠ b → o a b = !o b a

def Interval (X C : Finset ℕ) (o : OrderBits) : Prop :=
  ∀ ⦃a⦄, a ∈ X → a ∈ C → ∀ ⦃b⦄, b ∈ X → b ∈ C →
    ∀ ⦃z⦄, z ∈ X → z ∉ C → o a z = o b z

def toggleWithin (V : Finset ℕ) (o : OrderBits) : OrderBits :=
  fun a b => if a ∈ V ∧ b ∈ V then !o a b else o a b

def Lam (A B : Finset ℕ) : Prop := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

variable {X A B C V : Finset ℕ} {o : OrderBits}

theorem Skew.mono (h : Skew X o) (hs : A ⊆ X) : Skew A o :=
  fun _ ha _ hb => h (hs ha) (hs hb)

theorem Interval.mono (h : Interval X C o) (hs : A ⊆ X) : Interval A C o :=
  fun _ ha ca _ hb cb _ hz => h (hs ha) ca (hs hb) cb (hs hz)

theorem Skew.toggle (h : Skew X o) (V : Finset ℕ) : Skew X (toggleWithin V o) := by
  intro a ha b hb hn
  unfold toggleWithin
  rw [h ha hb hn]
  by_cases x : a ∈ V <;> by_cases y : b ∈ V <;> simp [x, y]

theorem Interval.toggle (h : Interval X C o) (hl : Lam V C) :
    Interval X C (toggleWithin V o) := by
  intro a ha ca b hb cb z hz nz
  unfold toggleWithin
  rw [h ha ca hb cb hz nz]
  rcases hl with h | h | h
  · simp [show z ∉ V from fun hm => nz (h hm)]
  · simp [h ca, h cb]
  · simp [Finset.disjoint_left.mp h.symm ca, Finset.disjoint_left.mp h.symm cb]

theorem Interval.outside (h : Interval X C o) (sk : Skew X o)
    {a b z : ℕ} (ha : a ∈ X) (ca : a ∈ C) (hb : b ∈ X) (cb : b ∈ C)
    (hz : z ∈ X) (nz : z ∉ C) : o z a = o z b := by
  rw [sk hz ha (by rintro rfl; contradiction), sk hz hb (by rintro rfl; contradiction),
    h ha ca hb cb hz nz]

/-- A binary split, with its two children stored as sets. -/
structure Split (V : Finset ℕ) where
  left : Finset ℕ
  right : Finset ℕ
  union_eq : left ∪ right = V
  disjoint : Disjoint left right
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty

namespace Split

variable (s : Split V)

theorem left_sub : s.left ⊆ V := Finset.subset_union_left.trans s.union_eq.subset
theorem right_sub : s.right ⊆ V := Finset.subset_union_right.trans s.union_eq.subset

theorem mem_iff {a : ℕ} : a ∈ V ↔ a ∈ s.left ∨ a ∈ s.right := by
  conv_lhs => rw [← s.union_eq]
  exact Finset.mem_union

theorem opposite {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V)
    (hne : decide (a ∈ s.left) ≠ decide (b ∈ s.left)) :
    (a ∈ s.left ∧ b ∈ s.right) ∨ (b ∈ s.left ∧ a ∈ s.right) := by
  by_cases x : a ∈ s.left <;> by_cases y : b ∈ s.left
  · simp [x, y] at hne
  · exact Or.inl ⟨x, (s.mem_iff.mp hb).resolve_left y⟩
  · exact Or.inr ⟨y, (s.mem_iff.mp ha).resolve_left x⟩
  · simp [x, y] at hne

theorem constant (sk : Skew X o) (l : Interval X s.left o) (r : Interval X s.right o)
    {a b c d : ℕ} (ha : a ∈ X) (la : a ∈ s.left) (hb : b ∈ X) (rb : b ∈ s.right)
    (hc : c ∈ X) (lc : c ∈ s.left) (hd : d ∈ X) (rd : d ∈ s.right) :
    o a b = o c d :=
  (l ha la hc lc hb (Finset.disjoint_left.mp s.disjoint.symm rb)).trans
    (r.outside sk hb rb hd rd hc (Finset.disjoint_left.mp s.disjoint lc))

end Split

/-- A hierarchy with full binary branching. We will also use this structure
for traces on an arbitrary subset, including relabelled single-leaf extensions. -/
structure Hierarchy (X : Finset ℕ) where
  cell : Finset ℕ → Prop
  root : cell X
  sub : ∀ ⦃V⦄, cell V → V ⊆ X
  lam : ∀ ⦃A⦄, cell A → ∀ ⦃B⦄, cell B → Lam A B
  split : ∀ V, cell V → 1 < V.card → Split V
  kids : ∀ V h n, cell (split V h n).left ∧ cell (split V h n).right

namespace Hierarchy

variable (H : Hierarchy X)

/-- Admissibility on a subset is expressed directly on the original hierarchy. -/
def Fits (S : Finset ℕ) (p : OrderBits) : Prop :=
  Skew S p ∧ ∀ C, H.cell C → Interval S C p

theorem Fits.mono {H : Hierarchy X} (h : H.Fits B o) (hs : A ⊆ B) : H.Fits A o :=
  ⟨h.1.mono hs, fun C hc => (h.2 C hc).mono hs⟩

theorem Fits.toggle {H : Hierarchy X} (h : H.Fits B o) (hv : H.cell V) :
    H.Fits B (toggleWithin V o) :=
  ⟨h.1.toggle V, fun C hc => (h.2 C hc).toggle (H.lam hv hc)⟩

noncomputable def forks : Finset (Finset ℕ) := by
  classical
  exact X.powerset.filter fun V => H.cell V ∧ 1 < V.card

theorem mem_forks : V ∈ H.forks ↔ H.cell V ∧ 1 < V.card := by
  classical
  simp only [forks, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨H.sub h.1, h⟩⟩

end Hierarchy
end FourLeaf.Protection
