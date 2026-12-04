import FourLeaf.ProtectionShared

/-! Simultaneous gluing for arbitrary groups. Each group has one extra leaf
representing all its unmarked labels. The order of the marked leaves must
be the same in all groups. -/

namespace FourLeaf.Protection

variable {X Y : Finset ℕ} {A B : Hierarchy X} {g : ℕ}

structure Package (A B : Hierarchy X) (g : ℕ) where
  member : Hierarchy (insert g X) → Prop
  lift : ∀ F, member F → Lifts A F ∨ Lifts B F

namespace Package

variable (P : Package A B g)

def Fits (Y : Finset ℕ) (p : OrderBits) : Prop :=
  A.Fits Y p ∧ B.Fits Y p ∧ ∀ F, P.member F → F.Fits (insert g Y) p

def Locked (v : ↥A.forks) : Prop :=
  ¬ B.cell v.val ∨
    (∃ F, P.member F ∧ ¬ F.cell v.val) ∧ (∃ G, P.member G ∧ ¬ G.cell (insert g v.val))

theorem Fits.mono {P : Package A B g} {U : Finset ℕ} {p : OrderBits}
    (h : P.Fits Y p) (sub : U ⊆ Y) : P.Fits U p :=
  ⟨h.1.mono sub, h.2.1.mono sub, fun F m => (h.2.2 F m).mono (Finset.insert_subset_insert g sub)⟩

private theorem enlarge_restrict {p q : OrderBits} (h : ∀ a ∈ X, ∀ b ∈ X, q a b = p a b)
    (hp : A.Fits X p) : A.Fits X q := by
  constructor
  · intro a ha b hb ne
    rw [h a ha b hb, h b hb a ha, hp.1 ha hb ne]
  · intro C hc a ha ca b hb cb z hz nz
    rw [h a ha z hz, h b hb z hz, hp.2 C hc ha ca hb cb hz nz]

theorem free (ng : g ∉ X) (v : ↥A.forks) (h : ¬ P.Locked v)
    (p : OrderBits) (hp : P.Fits X p) :
    ∃ q, P.Fits X q ∧ ∀ a ∈ X, ∀ b ∈ X, q a b = toggleWithin v.val p a b := by
  classical
  have l := hp.1.toggle (A.mem_forks.mp v.2).1
  have r := hp.2.1.toggle (show B.cell v.val from Classical.byContradiction (fun n => h (Or.inl n)))
  by_cases e : ∃ F, P.member F ∧ ¬ F.cell v.val
  · have all (F) (m : P.member F) : F.cell (insert g v.val) := by
      by_contra n
      exact h (Or.inr ⟨e, F, m, n⟩)
    have same (a) (ha : a ∈ X) (b) (hb : b ∈ X) :
        toggleWithin (insert g v.val) p a b = toggleWithin v.val p a b := by
      have ag : a ≠ g := fun eq => ng (eq ▸ ha)
      have bg : b ≠ g := fun eq => ng (eq ▸ hb)
      simp [toggleWithin, ag, bg]
    exact ⟨_, ⟨enlarge_restrict same l, enlarge_restrict same r,
      fun F m => (hp.2.2 F m).toggle (all F m)⟩, same⟩
  · have all (F) (m : P.member F) : F.cell v.val := by
      by_contra n
      exact e ⟨F, m, n⟩
    exact ⟨_, ⟨l, r, fun F m => (hp.2.2 F m).toggle (all F m)⟩, fun _ _ _ _ => rfl⟩

theorem transfer (ng : g ∉ X) {v : ↥A.forks} (shared : B.cell v.val)
    (m : EdgeMarks A B v) (lock : P.Locked v) {p q : OrderBits}
    (hp : P.Fits m.labels p) (hq : P.Fits m.labels q) :
    delta p q m.a m.b = delta p q m.a m.c := by
  obtain ⟨⟨F, hf, nf⟩, G, hg, n⟩ := lock.resolve_left (fun k => k shared)
  exact m.transfer (P.lift F hf) (P.lift G hg) ng nf n (hp.2.2 F hf)
    (hq.2.2 F hf) (hp.2.2 G hg) (hq.2.2 G hg) hp.1 hq.1 hp.2.1 hq.2.1

private theorem cancel {a b c d e : Bool}
    (h : (a ^^ b) = (c ^^ d)) (k : (e ^^ b) = (c ^^ d)) : a = e := by
  have eq := h.trans k.symm
  cases b <;> simpa using eq

variable {ι : Type*} (D : ι → Package A B g)

/-- The local solutions need to agree on marks alone. They may place
their respective additional leaves differently. -/
def Together (Y : Finset ℕ) : Prop :=
  ∃ p : ι → OrderBits, (∀ i, (D i).Fits Y (p i)) ∧
    ∀ i j a, a ∈ Y → ∀ b, b ∈ Y → a ≠ b → p i a b = p j a b

theorem merge (ng : g ∉ X) (start : ∀ i, ∃ p, (D i).Fits X p)
    (loc : ∀ Y ⊆ X, Y.card ≤ 4 → Together D Y) : Together D X := by
  classical
  refine A.merge (fun i => (D i).Fits X) (fun i => (D i).Locked) start
    (fun _ _ h => h.1) (fun i => (D i).free ng) ?_
  intro i j v li lj p q hp hq above
  by_cases shared : B.cell v.val
  · have proper : v.val ≠ X := by
      obtain ⟨G, _, n⟩ := (li.resolve_left (fun k => k shared)).2
      intro e
      exact n (e.symm ▸ G.root)
    obtain ⟨m⟩ := edge_marks shared proper
    obtain ⟨t, ht, ag⟩ := loc m.labels m.sub m.card
    have l := (D i).transfer ng shared m li (hp.mono m.sub) (ht i)
    have r := (D j).transfer ng shared m lj (hq.mono m.sub) (ht j)
    unfold delta at l r
    rw [← ag i j m.a m.am m.b m.bm m.ab, ← ag i j m.a m.am m.c m.cm m.ac,
      ← m.s.above hp.1 hq.1 above m.av m.cs] at r
    exact A.agree_read hp.1 hq.1 v m.av m.bv m.left (cancel l r)
  · refine family_rigid shared shared ?_ hp.1 hp.2.1 hq.1 hq.2.1 above
    intro Y sub card
    obtain ⟨t, ht, _⟩ := loc Y sub card
    exact ⟨t i, (ht i).1, (ht i).2.1, (ht i).2.1⟩

end Package
end FourLeaf.Protection
