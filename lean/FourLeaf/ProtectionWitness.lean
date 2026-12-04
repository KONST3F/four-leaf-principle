import FourLeaf.ProtectionColours

/-! A witness at the upper endpoint of a private edge ties the orientation
of that edge to its parent. Everything in this file concerns at most four labels. -/

namespace FourLeaf.Protection

variable {X V S D E F : Finset ℕ} {a b c d e : ℕ} {p q : OrderBits}

/-- The sibling of a non-root fork in the reference hierarchy. -/
structure Sibling (A : Hierarchy X) (v : ↥A.forks) (S : Finset ℕ) : Prop where
  nonempty : S.Nonempty
  sub : S ⊆ X
  dis : Disjoint v.val S
  cell : A.cell S
  parent : A.cell (v.val ∪ S)
  split : ∃ u : ↥A.forks, v.val ⊂ u.val ∧
    ((v.val = (A.active u).left ∧ S = (A.active u).right) ∨
     (v.val = (A.active u).right ∧ S = (A.active u).left))

theorem Hierarchy.sibling (A : Hierarchy X) (v : ↥A.forks) (hn : v.val ≠ X) :
    ∃ S, Sibling A v S := by
  obtain ⟨u, h, eq⟩ := A.exists_parent v hn
  obtain ⟨l, r⟩ := A.active_kids u
  have root := (A.mem_forks.mp u.2).1
  rcases eq with e | e
  · refine ⟨_, (A.active u).right_nonempty, A.sub r, ?_, r, ?_, u, h, Or.inl ⟨e, rfl⟩⟩
    · rw [e]
      exact (A.active u).disjoint
    · rwa [e, (A.active u).union_eq]
  · refine ⟨_, (A.active u).left_nonempty, A.sub l, ?_, l, ?_, u, h, Or.inr ⟨e, rfl⟩⟩
    · rw [e]
      exact (A.active u).disjoint.symm
    · rwa [e, Finset.union_comm, (A.active u).union_eq]

theorem Sibling.above {A : Hierarchy X} {v : ↥A.forks} (s : Sibling A v S)
    (hp : A.Fits X p) (hq : A.Fits X q)
    (eq : ∀ u : ↥A.forks, v.val.card < u.val.card → A.read p u = A.read q u)
    (av : a ∈ v.val) (cs : c ∈ S) : p a c = q a c := by
  obtain ⟨u, h, split⟩ := s.split
  have e := eq u (Finset.card_lt_card h)
  rcases split with ⟨vl, sr⟩ | ⟨vr, sl⟩
  · exact (A.read_eq hp u (vl ▸ av) (sr ▸ cs)).symm.trans (e.trans
      (A.read_eq hq u (vl ▸ av) (sr ▸ cs)))
  · have ne : a ≠ c := by rintro rfl; exact Finset.disjoint_left.mp s.dis av cs
    rw [hp.1 (A.active_sub v av) (s.sub cs) ne, hq.1 (A.active_sub v av) (s.sub cs) ne]
    exact congrArg Bool.not ((A.read_eq hp u (sl ▸ cs) (vr ▸ av)).symm.trans
      (e.trans (A.read_eq hq u (sl ▸ cs) (vr ▸ av))))

/-- Three distinct neighbours of one leaf are impossible even using only
skew symmetry and the three required interval identities. -/
theorem no_three_neighbours {Y : Finset ℕ} (sk : Skew Y p)
    (hc : c ∈ Y) (hd : d ∈ Y) (he : e ∈ Y)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (ac : p a d = p c d ∧ p a e = p c e)
    (ad : p a c = p d c ∧ p a e = p d e)
    (ae : p a c = p e c ∧ p a d = p e d) : False := by
  have h₁ := ac.1.symm.trans ae.2
  have h₂ := ac.2.symm.trans ad.2
  have h₃ := ad.1.symm.trans ae.1
  rw [sk he hd de.symm] at h₁
  rw [sk hd hc cd.symm, sk he hc ce.symm, h₁, ← h₂] at h₃
  cases h : p c e <;> simp [h] at h₃

/-- The external witness is preferentially taken in the sibling. -/
def Witness (V S U : Finset ℕ) (d : ℕ) : Prop :=
  d ∈ U ∧ d ∉ V ∧ (d ∈ S ∨ Disjoint S U)

theorem exists_witness (h : V ⊂ D) (hs : Disjoint V S) : ∃ d, Witness V S D d := by
  by_cases k : Disjoint S D
  · obtain ⟨d, hd, n⟩ := Finset.not_subset.mp h.2
    exact ⟨d, hd, n, Or.inr k⟩
  · obtain ⟨d, ds, dd⟩ := Finset.not_disjoint_iff.mp k
    exact ⟨d, dd, Finset.disjoint_left.mp hs.symm ds, Or.inl ds⟩

/-- A common witness formula for any order satisfying the two hierarchies
on a subset containing its four arguments. -/
theorem witness_formula {A B : Hierarchy X} {v : ↥A.forks} {w : ↥B.forks}
    (s : Sibling A v S) (vw : v.val ⊆ w.val) (av : a ∈ v.val) (bv : b ∈ v.val)
    (ab : B.colour w a ≠ B.colour w b) (cs : c ∈ S) (wit : Witness v.val S w.val d)
    {Y : Finset ℕ} (hp : A.Fits Y p) (hq : B.Fits Y p)
    (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hd : d ∈ Y) :
    (p a b ^^ p a c) = (decide (B.colour w d = B.colour w a) ^^ decide (d ∉ S)) := by
  classical
  have acd : (p a d ^^ p a c) = decide (d ∉ S) := by
    by_cases ds : d ∈ S
    · have e := (hp.2 _ s.cell).outside hp.1 hd ds hc cs ha (Finset.disjoint_left.mp s.dis av)
      simp [ds, e]
    · have cn := Finset.disjoint_left.mp (wit.2.2.resolve_left ds) cs
      have ac := hp.2 _ s.parent ha (Finset.mem_union_left _ av) hc
        (Finset.mem_union_right _ cs) hd (by simp [wit.2.1, ds])
      have ad := hq.2 _ (B.mem_forks.mp w.2).1 ha (vw av) hd wit.1 hc cn
      rw [ac, ad, hp.1 hc hd (by rintro rfl; contradiction)]
      simp [ds]
  have abd : (p a b ^^ p a d) = decide (B.colour w d = B.colour w a) := by
    let Z := Y ∩ w.val
    have az : a ∈ Z := Finset.mem_inter.mpr ⟨ha, vw av⟩
    have bz : b ∈ Z := Finset.mem_inter.mpr ⟨hb, vw bv⟩
    have dz : d ∈ Z := Finset.mem_inter.mpr ⟨hd, wit.1⟩
    have reg := B.respects w (hq.mono (show Z ⊆ Y from Finset.inter_subset_left))
      Finset.inter_subset_right
    have eq := hp.2 _ (A.mem_forks.mp v.2).1 ha av hb bv hd wit.2.1
    by_cases e : B.colour w d = B.colour w a
    · have ne : d ≠ b := fun h => ab (e.symm.trans (congrArg (B.colour w) h))
      rw [← reg dz az bz e ab, hp.1 hd hb ne, eq]
      simp [e]
    · have f : B.colour w d = B.colour w b := by
        cases x : B.colour w a <;> cases y : B.colour w b <;> cases z : B.colour w d <;>
          simp_all
      have ne : b ≠ a := fun h => ab (congrArg (B.colour w) h.symm)
      have nd : d ≠ a := fun h => e (congrArg (B.colour w) h)
      rw [hp.1 ha hb ne.symm, ← reg dz bz az f ab.symm, hp.1 hd ha nd]
      simp [e]
  rw [← abd, ← acd]
  cases p a b <;> cases p a c <;> cases p a d <;> rfl

end FourLeaf.Protection
