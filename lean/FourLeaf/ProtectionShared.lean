import FourLeaf.ProtectionDelta

/-! A common binary edge, and the four marked labels witnessing its parity.
The two refinements can have different siblings and different splits below
the same clade. -/

namespace FourLeaf.Protection

variable {X Y : Finset ℕ} {A B : Hierarchy X} {v : ↥A.forks} {g : ℕ}

/-- Two marks below a common edge, separated in both trees, and one
representative of the sibling in each refinement. -/
structure EdgeMarks (A B : Hierarchy X) (v : ↥A.forks) where
  w : ↥B.forks
  same : w.val = v.val
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  av : a ∈ v.val
  bv : b ∈ v.val
  left : A.colour v a ≠ A.colour v b
  right : B.colour w a ≠ B.colour w b
  S : Finset ℕ
  T : Finset ℕ
  s : Sibling A v S
  t : Sibling B w T
  cs : c ∈ S
  dt : d ∈ T
  choice : c = d ∨ Disjoint S T

theorem edge_marks (shared : B.cell v.val) (proper : v.val ≠ X) :
    Nonempty (EdgeMarks A B v) := by
  let w : ↥B.forks := ⟨v.val, B.mem_forks.mpr ⟨shared, (A.mem_forks.mp v.2).2⟩⟩
  obtain ⟨a, ha, b, hb, l, r⟩ := (A.varies_self v).two (B.varies_self w)
  obtain ⟨S, s⟩ := A.sibling v proper
  obtain ⟨T, t⟩ := B.sibling w proper
  by_cases h : Disjoint S T
  · obtain ⟨c, hc⟩ := s.nonempty
    obtain ⟨d, hd⟩ := t.nonempty
    exact ⟨⟨w, rfl, a, b, c, d, ha, hb, l, r, S, T, s, t, hc, hd, Or.inr h⟩⟩
  · obtain ⟨c, hc, ht⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨⟨w, rfl, a, b, c, c, ha, hb, l, r, S, T, s, t, hc, ht, Or.inl rfl⟩⟩

namespace EdgeMarks

variable (m : EdgeMarks A B v)

def labels : Finset ℕ := {m.a, m.b, m.c, m.d}

theorem sub : m.labels ⊆ X :=
  Finset.insert_subset (A.active_sub v m.av) (Finset.insert_subset (A.active_sub v m.bv)
    (Finset.insert_subset (m.s.sub m.cs) (Finset.singleton_subset_iff.mpr (m.t.sub m.dt))))

theorem card : m.labels.card ≤ 4 := four_small ..

theorem ab : m.a ≠ m.b := fun e => m.left (congrArg (A.colour v) e)

theorem ac : m.a ≠ m.c := by
  intro e
  exact Finset.disjoint_left.mp m.s.dis m.av (e.symm ▸ m.cs)

theorem am : m.a ∈ m.labels := by simp [labels]
theorem bm : m.b ∈ m.labels := by simp [labels]
theorem cm : m.c ∈ m.labels := by simp [labels]
theorem dm : m.d ∈ m.labels := by simp [labels]

variable {p q : OrderBits}

/-- A frame losing the smaller lift fixes the side of the added leaf
relative to the pair below the edge. -/
theorem inner {F : Hierarchy (insert g X)}
    (lift : Lifts A F ∨ Lifts B F) (ng : g ∉ X) (no : ¬ F.cell v.val)
    (fp : F.Fits (insert g m.labels) p) (fq : F.Fits (insert g m.labels) q)
    (outside : Interval (insert g m.labels) v.val (delta p q)) :
    Interval (insert g m.labels) (insert g v.val) (delta p q) ∧
      delta p q m.a m.b = delta p q m.a g := by
  have a : m.a ∈ insert g m.labels := Finset.mem_insert_of_mem m.am
  have b : m.b ∈ insert g m.labels := Finset.mem_insert_of_mem m.bm
  rcases lift with l | l
  · exact ⟨delta_cell fp fq (l.inside ng v no).1,
      delta_inside l ng v no m.av m.bv m.left a b (Finset.mem_insert_self ..) fp fq outside⟩
  · have nw : ¬ F.cell m.w.val := m.same.symm ▸ no
    have k := delta_cell fp fq (l.inside ng m.w nw).1
    rw [m.same] at k
    exact ⟨k, delta_inside l ng m.w nw (m.same.symm ▸ m.av) (m.same.symm ▸ m.bv)
      m.right a b (Finset.mem_insert_self ..) fp fq (m.same.symm ▸ outside)⟩

/-- A frame losing the larger lift fixes the side relative to the sibling.
The second frame can be on the same side as the first one. -/
theorem transfer {F G : Hierarchy (insert g X)}
    (lf : Lifts A F ∨ Lifts B F) (lg : Lifts A G ∨ Lifts B G) (ng : g ∉ X)
    (nf : ¬ F.cell v.val) (ng' : ¬ G.cell (insert g v.val))
    (fp : F.Fits (insert g m.labels) p) (fq : F.Fits (insert g m.labels) q)
    (gp : G.Fits (insert g m.labels) p) (gq : G.Fits (insert g m.labels) q)
    (ap : A.Fits m.labels p) (aq : A.Fits m.labels q)
    (bp : B.Fits m.labels p) (bq : B.Fits m.labels q) :
    delta p q m.a m.b = delta p q m.a m.c := by
  have a : m.a ∈ insert g m.labels := Finset.mem_insert_of_mem m.am
  have c : m.c ∈ insert g m.labels := Finset.mem_insert_of_mem m.cm
  have d : m.d ∈ insert g m.labels := Finset.mem_insert_of_mem m.dm
  have h : g ∈ insert g m.labels := Finset.mem_insert_self ..
  rcases lg with l | l
  · have out := delta_cell gp gq (l.outside ng m.s ng').1
    obtain ⟨inside, e⟩ := m.inner lf ng nf fp fq out
    exact e.trans (delta_outside l ng m.s ng' m.av m.cs a c h gp gq inside)
  · have nw : ¬ G.cell (insert g m.w.val) := by rwa [m.same]
    have out := delta_cell gp gq (l.outside ng m.t nw).1
    rw [m.same] at out
    obtain ⟨inside, e⟩ := m.inner lf ng nf fp fq out
    have right := delta_outside l ng m.t nw (m.same.symm ▸ m.av) m.dt a d h gp gq
      (m.same.symm ▸ inside)
    exact e.trans (right.trans (delta_sibling m.s m.t m.same m.av m.cs m.dt m.choice
      m.am m.cm m.dm ap aq bp bq).symm)

end EdgeMarks
end FourLeaf.Protection
