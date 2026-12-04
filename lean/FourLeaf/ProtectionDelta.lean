import FourLeaf.ProtectionLift

/-! Comparing two feasible orders on a panel. Their difference is symmetric,
so even constraints involving order reversal become equalities. -/

namespace FourLeaf.Protection

variable {X Y S C V : Finset ℕ} {p q : OrderBits} {a b c d g : ℕ}

def delta (p q : OrderBits) : OrderBits := fun a b => p a b ^^ q a b

theorem delta_symm (hp : Skew Y p) (hq : Skew Y q)
    (ha : a ∈ Y) (hb : b ∈ Y) : delta p q a b = delta p q b a := by
  by_cases e : a = b
  · subst b
    rfl
  unfold delta
  rw [hp ha hb e, hq ha hb e]
  cases p b a <;> cases q b a <;> rfl

theorem delta_cell {H : Hierarchy X} (hp : H.Fits Y p) (hq : H.Fits Y q)
    (h : H.cell C) : Interval Y C (delta p q) := by
  intro i hi ic j hj jc z hz nz
  unfold delta
  rw [hp.2 C h hi ic hj jc hz nz, hq.2 C h hi ic hj jc hz nz]

theorem delta_inside {A : Hierarchy X} {F : Hierarchy (insert g X)}
    (lift : Lifts A F) (ng : g ∉ X) (v : ↥A.forks) (no : ¬ F.cell v.val)
    (av : a ∈ v.val) (bv : b ∈ v.val) (ab : A.colour v a ≠ A.colour v b)
    (ha : a ∈ Y) (hb : b ∈ Y) (hg : g ∈ Y)
    (fp : F.Fits Y p) (fq : F.Fits Y q)
    (outside : Interval Y v.val (delta p q)) : delta p q a b = delta p q a g := by
  have gn : g ∉ v.val := fun h => ng (A.active_sub v h)
  have ag : a ≠ g := by rintro rfl; contradiction
  have bg : b ≠ g := by rintro rfl; contradiction
  have eq := outside ha av hb bv hg gn
  have leftCase (D) (hd : F.cell (insert g D)) (ad : a ∈ D) (bn : b ∉ D) :
      delta p q a b = delta p q a g := by
    rw [delta_cell fp fq hd ha (Finset.mem_insert_of_mem ad) hg (Finset.mem_insert_self ..)
      hb (by simp [bg, bn]), delta_symm fp.1 fq.1 hg hb, eq]
  have rightCase (D) (hd : F.cell (insert g D)) (bd : b ∈ D) (an : a ∉ D) :
      delta p q a b = delta p q a g := by
    rw [delta_symm fp.1 fq.1 ha hb,
      delta_cell fp fq hd hb (Finset.mem_insert_of_mem bd) hg (Finset.mem_insert_self ..)
        ha (by simp [ag, an]), delta_symm fp.1 fq.1 hg ha]
  have dis := (A.active v).disjoint
  rcases (A.active v).opposite av bv ab with ⟨l, r⟩ | ⟨l, r⟩
  · exact (lift.inside ng v no).2.elim
      (fun h => leftCase _ h l (Finset.disjoint_left.mp dis.symm r))
      (fun h => rightCase _ h r (Finset.disjoint_left.mp dis l))
  · exact (lift.inside ng v no).2.elim
      (fun h => rightCase _ h l (Finset.disjoint_left.mp dis.symm r))
      (fun h => leftCase _ h r (Finset.disjoint_left.mp dis l))

theorem delta_outside {A : Hierarchy X} {F : Hierarchy (insert g X)}
    (lift : Lifts A F) (ng : g ∉ X) {v : ↥A.forks} (s : Sibling A v S)
    (no : ¬ F.cell (insert g v.val)) (av : a ∈ v.val) (cs : c ∈ S)
    (ha : a ∈ Y) (hc : c ∈ Y) (hg : g ∈ Y)
    (fp : F.Fits Y p) (fq : F.Fits Y q)
    (inside : Interval Y (insert g v.val) (delta p q)) : delta p q a g = delta p q a c := by
  have an := Finset.disjoint_left.mp s.dis av
  have cn := Finset.disjoint_left.mp s.dis.symm cs
  have ag : a ≠ g := fun e => ng (e ▸ A.active_sub v av)
  have cg : c ≠ g := fun e => ng (e ▸ s.sub cs)
  rcases (lift.outside ng s no).2 with h | h
  · rw [delta_symm fp.1 fq.1 ha hg,
      delta_cell fp fq h hg (Finset.mem_insert_self ..) hc (Finset.mem_insert_of_mem cs) ha
        (by simp [ag, an]), delta_symm fp.1 fq.1 hc ha]
  · have gn : g ∉ v.val ∪ S := fun m => ng (A.sub s.parent m)
    rw [delta_cell fp fq h ha (Finset.mem_union_left _ av) hc (Finset.mem_union_right _ cs) hg gn,
      delta_symm fp.1 fq.1 hc hg, inside hg (Finset.mem_insert_self ..) ha
        (Finset.mem_insert_of_mem av) hc (by simp [cg, cn])]

/-- Choose the same sibling representative whenever possible. If the sibling
sets are disjoint, they lie on opposite sides of the child in both orders. -/
theorem delta_sibling {A B : Hierarchy X} {v : ↥A.forks} {w : ↥B.forks}
    (s : Sibling A v S) (t : Sibling B w C) (eq : w.val = v.val)
    (av : a ∈ v.val) (cs : c ∈ S) (dc : d ∈ C) (choice : c = d ∨ Disjoint S C)
    (ha : a ∈ Y) (hc : c ∈ Y) (hd : d ∈ Y)
    (ap : A.Fits Y p) (aq : A.Fits Y q) (bp : B.Fits Y p) (bq : B.Fits Y q) :
    delta p q a c = delta p q a d := by
  rcases choice with rfl | dis
  · rfl
  have dn : d ∉ v.val ∪ S := by
    rw [← eq]
    exact fun m => (Finset.mem_union.mp m).elim (Finset.disjoint_left.mp t.dis.symm dc)
      (Finset.disjoint_left.mp dis.symm dc)
  have cn : c ∉ w.val ∪ C := by
    rw [eq]
    exact fun m => (Finset.mem_union.mp m).elim (Finset.disjoint_left.mp s.dis.symm cs)
      (Finset.disjoint_left.mp dis cs)
  rw [delta_cell ap aq s.parent ha (Finset.mem_union_left _ av) hc (Finset.mem_union_right _ cs) hd dn,
    delta_cell bp bq t.parent ha (Finset.mem_union_left _ (eq.symm ▸ av)) hd
      (Finset.mem_union_right _ dc) hc cn, delta_symm ap.1 aq.1 hc hd]

end FourLeaf.Protection
