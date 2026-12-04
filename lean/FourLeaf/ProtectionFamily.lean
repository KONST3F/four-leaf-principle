import FourLeaf.ProtectionWitness

/-! Common orders for a family of binary hierarchies. The pairwise input
is ordinary quartet planarity, applied after actual restriction and relabelling. -/

namespace FourLeaf.Protection

variable {X V S D E : Finset ℕ} {a b : ℕ}

def Joint (V S D E : Finset ℕ) : Prop :=
  ∃ c ∈ S, ∃ d e, Witness V S D d ∧ Witness V S E e ∧ (d = c ∨ e = c ∨ d = e)

private theorem joint_or_disjoint (vd : V ⊂ D) (ve : V ⊂ E)
    (sn : S.Nonempty) (vs : Disjoint V S) :
    Joint V S D E ∨
    (Disjoint S D ∧ Disjoint S E ∧ ∃ d ∈ D, d ∉ V ∧ d ∉ E ∧ ∃ e ∈ E, e ∉ V ∧ e ∉ D) := by
  obtain ⟨c, cs⟩ := sn
  obtain ⟨d, hd⟩ := exists_witness vd vs
  obtain ⟨e, he⟩ := exists_witness ve vs
  rcases hd.2.2 with ds | sd
  · exact Or.inl ⟨d, ds, d, e, hd, he, Or.inl rfl⟩
  rcases he.2.2 with es | se
  · exact Or.inl ⟨e, es, d, e, hd, he, Or.inr (Or.inl rfl)⟩
  by_cases de : d ∈ E
  · exact Or.inl ⟨c, cs, d, d, hd, ⟨de, hd.2.1, Or.inr se⟩, Or.inr (Or.inr rfl)⟩
  by_cases ed : e ∈ D
  · exact Or.inl ⟨c, cs, e, e, ⟨ed, he.2.1, Or.inr sd⟩, he, Or.inr (Or.inr rfl)⟩
  exact Or.inr ⟨sd, se, d, hd.1, hd.2.1, de, e, he.1, he.2.1, ed⟩

theorem four_small (a b c d : ℕ) : ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
  have h := Finset.card_insert_le a ({b, c, d} : Finset ℕ)
  have k := Finset.card_insert_le b ({c, d} : Finset ℕ)
  have l := Finset.card_insert_le c ({d} : Finset ℕ)
  simp only [Finset.card_singleton] at l
  omega

/-- If both partners lock the same edge, choose compatible external witnesses. -/
theorem joint_witness {A B C : Hierarchy X} {v : ↥A.forks} {w : ↥B.forks} {u : ↥C.forks}
    (s : Sibling A v S) (vw : v.val ⊂ w.val) (vu : v.val ⊂ u.val)
    (localFit : ∀ Y ⊆ X, Y.card ≤ 4 → ∃ p, A.Fits Y p ∧ B.Fits Y p ∧ C.Fits Y p) :
    Joint v.val S w.val u.val := by
  rcases joint_or_disjoint vw vu s.nonempty s.dis with ok | ⟨sw, su, d, dw, dv, du, e, eu, ev, ew⟩
  · exact ok
  obtain ⟨c, cs⟩ := s.nonempty
  obtain ⟨a, av, _⟩ := A.varies_self v
  have ax := A.active_sub v av
  have cx := s.sub cs
  have dx := B.active_sub w dw
  have ex := C.active_sub u eu
  have cw := Finset.disjoint_left.mp sw cs
  have cu := Finset.disjoint_left.mp su cs
  have ds := Finset.disjoint_left.mp sw.symm dw
  have es := Finset.disjoint_left.mp su.symm eu
  have sub : ({a, c, d, e} : Finset ℕ) ⊆ X :=
    Finset.insert_subset ax (Finset.insert_subset cx (Finset.insert_subset dx
      (Finset.singleton_subset_iff.mpr ex)))
  obtain ⟨p, pa, pb, pc⟩ := localFit _ sub (four_small ..)
  have ac := pa.2 _ s.parent
  have ad := pb.2 _ (B.mem_forks.mp w.2).1
  have ae := pc.2 _ (C.mem_forks.mp u.2).1
  have am : a ∈ ({a, c, d, e} : Finset ℕ) := by simp
  have cm : c ∈ ({a, c, d, e} : Finset ℕ) := by simp
  have dm : d ∈ ({a, c, d, e} : Finset ℕ) := by simp
  have em : e ∈ ({a, c, d, e} : Finset ℕ) := by simp
  exfalso
  apply no_three_neighbours (a := a) pa.1 cm dm em
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  · exact ⟨ac am (Finset.mem_union_left _ av) cm (Finset.mem_union_right _ cs) dm (by simp [dv, ds]),
      ac am (Finset.mem_union_left _ av) cm (Finset.mem_union_right _ cs) em (by simp [ev, es])⟩
  · exact ⟨ad am (vw.1 av) dm dw cm cw, ad am (vw.1 av) dm dw em ew⟩
  · exact ⟨ae am (vu.1 av) em eu cm cu, ae am (vu.1 av) em eu dm du⟩

theorem same_xor {a b c d e f : Bool}
    (ab : (a ^^ b) = (c ^^ d)) (ef : (e ^^ f) = (c ^^ d)) (bf : b = f) : a = e := by
  subst f
  have h := ab.trans ef.symm
  cases b <;> simpa using h

theorem family_rigid {A B C : Hierarchy X} {v : ↥A.forks}
    (lb : ¬ B.cell v.val) (lc : ¬ C.cell v.val)
    (localFit : ∀ Y ⊆ X, Y.card ≤ 4 → ∃ p, A.Fits Y p ∧ B.Fits Y p ∧ C.Fits Y p)
    {p q : OrderBits} (pa : A.Fits X p) (pb : B.Fits X p) (qa : A.Fits X q) (qc : C.Fits X q)
    (above : ∀ u : ↥A.forks, v.val.card < u.val.card → A.read p u = A.read q u) :
    A.read p v = A.read q v := by
  have n := (A.mem_forks.mp v.2).2
  obtain ⟨w, vw, wl, wr, _⟩ := B.exists_span (A.active_sub v) n
  obtain ⟨u, vu, ul, ur, _⟩ := C.exists_span (A.active_sub v) n
  have sw := Finset.ssubset_iff_subset_ne.mpr ⟨vw, fun e => lb (e.symm ▸ (B.mem_forks.mp w.2).1)⟩
  have su := Finset.ssubset_iff_subset_ne.mpr ⟨vu, fun e => lc (e.symm ▸ (C.mem_forks.mp u.2).1)⟩
  obtain ⟨S, s⟩ := A.sibling v (fun e => lb (e.symm ▸ B.root))
  obtain ⟨c, cs, d, e, wd, ue, small⟩ := joint_witness s sw su localFit
  have triples (a) (av : a ∈ v.val) (b) (bv : b ∈ v.val) (t) (tv : t ∈ v.val) :
      ∃ o, Skew {a, b, t} o ∧ Respects {a, b, t} o (A.colour v) ∧
        Respects {a, b, t} o (B.colour w) ∧ Respects {a, b, t} o (C.colour u) := by
    have sub : ({a, b, t} : Finset ℕ) ⊆ v.val :=
      Finset.insert_subset av (Finset.insert_subset bv (Finset.singleton_subset_iff.mpr tv))
    obtain ⟨o, l, r, j⟩ := localFit _ (sub.trans (A.active_sub v))
      (by simpa using four_small a b t t)
    exact ⟨o, l.1, A.respects v l sub, B.respects w r (sub.trans vw), C.respects u j (sub.trans vu)⟩
  obtain ⟨a, av, b, bv, ha, hb, hc⟩ :=
    (A.varies_self v).three (B.varies w wl wr) (C.varies u ul ur) triples
  have ax := A.active_sub v av
  have bx := A.active_sub v bv
  have cx := s.sub cs
  have dx := B.active_sub w wd.1
  have ex := C.active_sub u ue.1
  let Y : Finset ℕ := {a, b, c, d, e}
  have sub : Y ⊆ X := Finset.insert_subset ax (Finset.insert_subset bx
    (Finset.insert_subset cx (Finset.insert_subset dx (Finset.singleton_subset_iff.mpr ex))))
  have card : Y.card ≤ 4 := by
    dsimp [Y]
    rcases small with rfl | rfl | rfl
    · simpa using four_small a b d e
    · rw [Finset.insert_comm e d]
      simpa using four_small a b d e
    · simpa using four_small a b c d
  obtain ⟨o, oa, ob, oc⟩ := localFit Y sub card
  have p1 := witness_formula s vw av bv hb cs wd pa pb ax bx cx dx
  have p2 := witness_formula s vw av bv hb cs wd oa ob
    (by simp [Y]) (by simp [Y]) (by simp [Y]) (by simp [Y])
  have q1 := witness_formula s vu av bv hc cs ue qa qc ax bx cx ex
  have q2 := witness_formula s vu av bv hc cs ue oa oc
    (by simp [Y]) (by simp [Y]) (by simp [Y]) (by simp [Y])
  exact A.agree_read pa qa v av bv ha
    (same_xor (p1.trans p2.symm) (q1.trans q2.symm) (s.above pa qa above av cs))

/-- Many-tree common order from pairwise common orders and local agreement
of triples of hierarchies. Pairwise existence is discharged separately by
the ordinary two-tree quartet theorem. -/
theorem family_merge {ι : Type*} [Nonempty ι] (A : Hierarchy X) (B : ι → Hierarchy X)
    (pair : ∀ i, ∃ p, A.Fits X p ∧ (B i).Fits X p)
    (localFit : ∀ i j Y, Y ⊆ X → Y.card ≤ 4 →
      ∃ p, A.Fits Y p ∧ (B i).Fits Y p ∧ (B j).Fits Y p) :
    ∃ p, A.Fits X p ∧ ∀ i, (B i).Fits X p := by
  classical
  obtain ⟨t, ht, e⟩ := A.merge (fun i p => A.Fits X p ∧ (B i).Fits X p)
    (fun i v => ¬ (B i).cell v.val) pair (fun _ _ h => h.1)
    (fun i v h p hp => ⟨toggleWithin v.val p, ⟨hp.1.toggle (A.mem_forks.mp v.2).1,
      hp.2.toggle (not_not.mp h)⟩, fun _ _ _ _ => rfl⟩)
    (fun i j _ l r _ _ p q => family_rigid l r (localFit i j) p.1 p.2 q.1 q.2)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨t i, (ht i).1, fun j => ⟨(ht i).1.1, ?_⟩⟩
  intro D hD a ha da b hb db z hz nz
  have az : a ≠ z := by rintro rfl; contradiction
  have bz : b ≠ z := by rintro rfl; contradiction
  rw [e i j a ha z hz az, e i j b hb z hz bz]
  exact (ht j).2.2 D hD ha da hb db hz nz

end FourLeaf.Protection
