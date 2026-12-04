import FourLeaf.ProtectionInterfaces
import FourLeaf.ProjectionIntervals
import FourLeaf.CladeBits

/-! # From protection to panels and back

Two old leaves are identified when every protected restriction places them
on the same side of each retained mark. This relation includes leaves in a
common unmarked child clade on either side. This inclusion suffices to glue
the individual panel orientations, one fork at a time.
-/

namespace FourLeaf.Protection

open Tanglegrams Tanglegrams.PlaneTree Critical Critical.TreeBridge

variable {T : Tanglegram} {W J I C : Finset Nat} {g x y a b : Nat}
  {t : PlaneTree} {k : ForkCut}

private def Agree (T : Tanglegram) (W I : Finset Nat)
    (l : Orientation T.left) (r : Orientation T.right) : Prop :=
  ∀ a ∈ W ∪ I, ∀ b ∈ I, a ≠ b →
    pairBefore T.left l a b = pairBefore T.right r a b

private theorem agree_iff (hw : W ⊆ T.labels) (hi : I ⊆ T.labels) (hd : Disjoint W I)
    (l : Orientation T.left) (r : Orientation T.right) :
    Agree T W I l r ↔ Protects T W I (layoutOf T l r) := by
  have eq : ∀ a ∈ W ∪ I, ∀ b ∈ I, a ≠ b →
      (Tanglegram.Crosses (layoutOf T l r) {a, b} ↔
        pairBefore T.left l a b ≠ pairBefore T.right r a b) := by
    intro a ha b hb hne
    rw [crosses_pair_iff T l r (Finset.union_subset hw hi ha) (hi hb) hne, crossingParity]
    cases pairBefore T.left l a b <;> cases pairBefore T.right r a b <;> decide
  constructor
  · intro h p hp
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hm
    obtain ⟨a, b, hn, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hm).2
    have ha := hs (show a ∈ ({a, b} : Finset Nat) by simp)
    have hb := hs (show b ∈ ({a, b} : Finset Nat) by simp)
    apply Finset.insert_subset
    · exact (Finset.mem_union.mp ha).resolve_right fun hi' =>
        (eq b hb a hi' hn.symm).mp (Finset.pair_comm a b ▸ hc) (h b hb a hi' hn.symm)
    · exact Finset.singleton_subset_iff.mpr ((Finset.mem_union.mp hb).resolve_right fun hi' =>
        (eq a ha b hi' hn).mp hc (h a ha b hi' hn))
  · intro h a ha b hb hn
    by_contra e
    have hs : ({a, b} : Finset Nat) ⊆ W ∪ I :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb))
    have hm : ({a, b} : Finset Nat) ∈ T.labels.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.union_subset hw hi), by simp [hn]⟩
    have hw' := h _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hm, (eq a ha b hb hn).mpr e⟩, hs⟩)
    exact Finset.disjoint_left.mp hd (hw' (by simp)) hb

theorem protectable_empty_iff (T : Tanglegram) (J : Finset ℕ) (hJ : J ⊆ T.labels) :
    Protectable T ∅ J ↔ ∃ p, Skew J p ∧ Realizes T.left id J p ∧ Realizes T.right id J p := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨l, r, rfl⟩ := (mem_layouts_iff_exists_orientation T u).mp hu
    have e := (agree_iff (Finset.empty_subset _) hJ (by simp) l r).mpr h
    refine ⟨pairBefore T.left l, ?_, ⟨l, fun _ _ _ _ _ => rfl⟩,
      ⟨r, fun a ha b hb => e a (Finset.mem_union_right _ ha) b hb⟩⟩
    intro a ha b hb hn
    exact pairBefore_swap l T.leftNodup (List.mem_toFinset.mp (hJ hb))
      (List.mem_toFinset.mp (hJ ha)) hn.symm
  · rintro ⟨p, _, ⟨l, hl⟩, ⟨r, hr⟩⟩
    refine ⟨_, layoutOf_mem T l r, (agree_iff (Finset.empty_subset _) hJ (by simp) l r).mp ?_⟩
    intro a ha b hb hn
    rw [Finset.empty_union] at ha
    exact (hl a ha b hb hn).symm.trans (hr a ha b hb hn)

private theorem same_before (ht : t.leafOrder.Nodup) (o : Orientation t)
    (hc : C ∈ t.clades) (hx : x ∈ C) (hy : y ∈ C)
    (hb : b ∈ t.leafLabels) (hn : b ∉ C) :
    pairBefore t o x b = pairBefore t o y b := by
  have sub := subset_leafOrder_of_mem_clades hc
  have ex := pairBefore_iff_index o ht (List.mem_toFinset.mp (sub hx))
    (List.mem_toFinset.mp hb) (fun e => hn (e ▸ hx))
  have ey := pairBefore_iff_index o ht (List.mem_toFinset.mp (sub hy))
    (List.mem_toFinset.mp hb) (fun e => hn (e ▸ hy))
  apply Bool.eq_iff_iff.mpr
  rw [ex, ey]
  have h := orientedFrontier_mem t o
  constructor
  · intro hlt
    by_contra! hle
    exact hn (Interaction.clade_between ht h hc hx hy hlt.le hle)
  · intro hlt
    by_contra! hle
    exact hn (Interaction.clade_between ht h hc hy hx hlt.le hle)

private def groups (T : Tanglegram) (W J : Finset Nat) : Setoid ↥W where
  r x y := ∀ I ⊆ J, ∀ l r, Agree T W I l r → ∀ b ∈ I,
    pairBefore T.left l x.val b = pairBefore T.left l y.val b
  iseqv := ⟨fun _ _ _ _ _ _ _ _ => rfl,
    fun h I hi l r e b hb => (h I hi l r e b hb).symm,
    fun h h' I hi l r e b hb => (h I hi l r e b hb).trans (h' I hi l r e b hb)⟩

private theorem same_group (hj : J ⊆ T.labels) (hd : Disjoint W J)
    (hc : C ∈ T.left.clades ∨ C ∈ T.right.clades) (hn : Disjoint C J)
    (x y : ↥W) (hx : x.val ∈ C) (hy : y.val ∈ C) :
    Quotient.mk (groups T W J) x = Quotient.mk (groups T W J) y := by
  apply Quotient.sound
  change ∀ I ⊆ J, ∀ l r, Agree T W I l r → ∀ b ∈ I,
    pairBefore T.left l x.val b = pairBefore T.left l y.val b
  intro I hi l r h b hb
  have nb : b ∉ C := fun hbc => Finset.disjoint_left.mp hn hbc (hi hb)
  rcases hc with hc | hc
  · exact same_before T.leftNodup l hc hx hy (hj (hi hb)) nb
  · have e (u : ↥W) := h u.val (Finset.mem_union_left _ u.property) b hb
      (fun eq => Finset.disjoint_left.mp hd (eq ▸ u.property) (hi hb))
    rw [e x, e y]
    exact same_before T.rightNodup r hc hx hy ((right_labels_eq T).symm ▸ hj (hi hb)) nb


private theorem mark_eq (ng : g ∉ I) (ha : a ∈ I) (x : Nat) : atLeaf g x a = a :=
  ite_eq_right (fun e : a = g => ng (e ▸ ha))

private theorem before_rev (ht : t.leafOrder.Nodup) (o : Orientation t)
    (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) (hn : a ≠ b) :
    pairBefore t o b a = !pairBefore t o a b :=
  pairBefore_swap o ht (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hn

private theorem to_panels (hw : W ⊆ T.labels) (hj : J ⊆ T.labels)
    (hd : Disjoint W J) (ng : g ∉ J) (hi : I ⊆ J)
    (h : Protectable T W I) : Panels T W I g (groups T W J) := by
  obtain ⟨u, hu, hp⟩ := h
  obtain ⟨l, r, rfl⟩ := (mem_layouts_iff_exists_orientation T u).mp hu
  have e := (agree_iff hw (hi.trans hj) (hd.mono_right hi) l r).mpr hp
  have ngi : g ∉ I := fun h => ng (hi h)
  have ne (v : ↥W) {d} (hd' : d ∈ I) : v.val ≠ d :=
    fun he => Finset.disjoint_left.mp hd (he ▸ v.property) (hi hd')
  have rev (v : ↥W) {d} (hd' : d ∈ I) :=
    before_rev T.leftNodup l (hw v.property) (hj (hi hd')) (ne v hd')
  let p : Quotient (groups T W J) → OrderBits := fun q a b =>
    pairBefore T.left l (atLeaf g q.out.val a) (atLeaf g q.out.val b)
  refine ⟨p, ?_, ?_⟩
  · intro i j a ha b hb _
    simp only [p, mark_eq ngi ha, mark_eq ngi hb]
  intro x
  let q := Quotient.mk (groups T W J) x
  have rel : (groups T W J).r q.out x := Quotient.exact (Quotient.out_eq q)
  have he : ∀ d ∈ I, pairBefore T.left l q.out.val d = pairBefore T.left l x.val d :=
    rel I hi l r e
  have pp : ∀ a ∈ insert g I, ∀ b ∈ insert g I, a ≠ b →
      p q a b = pairBefore T.left l (atLeaf g x.val a) (atLeaf g x.val b) := by
    intro a ha₀ b hb₀ hn
    unfold p
    rcases Finset.mem_insert.mp ha₀ with rfl | ha <;>
      rcases Finset.mem_insert.mp hb₀ with rfl | hb
    · contradiction
    · rw [mark_eq ngi hb, mark_eq ngi hb]
      simpa only [atLeaf, ↓reduceIte] using he b hb
    · rw [mark_eq ngi ha, mark_eq ngi ha]
      simp only [atLeaf, ↓reduceIte, rev q.out ha, rev x ha, he a ha]
    · rw [mark_eq ngi ha, mark_eq ngi hb, mark_eq ngi ha, mark_eq ngi hb]
  change Skew _ (p q) ∧ Realizes _ _ _ (p q) ∧ Realizes _ _ _ (p q)
  refine ⟨?_, ⟨l, pp⟩, r, ?_⟩
  · intro a ha₀ b hb₀ hn
    rw [pp a ha₀ b hb₀ hn, pp b hb₀ a ha₀ hn.symm]
    rcases Finset.mem_insert.mp ha₀ with rfl | ha <;>
      rcases Finset.mem_insert.mp hb₀ with rfl | hb
    · contradiction
    · rw [mark_eq ngi hb]
      simp only [atLeaf, ↓reduceIte, rev x hb, Bool.not_not]
    · rw [mark_eq ngi ha]
      simp only [atLeaf, ↓reduceIte, rev x ha]
    · rw [mark_eq ngi ha, mark_eq ngi hb]
      exact before_rev T.leftNodup l (hj (hi hb)) (hj (hi ha)) hn.symm
  · intro a ha₀ b hb₀ hn
    rw [pp a ha₀ b hb₀ hn]
    rcases Finset.mem_insert.mp ha₀ with rfl | ha <;>
      rcases Finset.mem_insert.mp hb₀ with rfl | hb
    · contradiction
    · rw [mark_eq ngi hb]
      simpa only [atLeaf, ↓reduceIte] using
        e x.val (Finset.mem_union_left _ x.property) b hb (ne x hb)
    · rw [mark_eq ngi ha]
      have er := before_rev T.rightNodup r
        ((right_labels_eq T).symm ▸ hw x.property) ((right_labels_eq T).symm ▸ hj (hi ha))
        (ne x ha)
      simp only [atLeaf, ↓reduceIte, rev x ha, er, e x.val (Finset.mem_union_left _ x.property)
        a ha (ne x ha)]
    · rw [mark_eq ngi ha, mark_eq ngi hb]
      exact e a (Finset.mem_union_right _ ha) b hb hn


private theorem read_before (ht : t.leafOrder.Nodup) (o : Orientation t)
    (hk : k ∈ t.forkCuts) (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels)
    (hn : a ≠ b) (hs : CutSeparates k a b) :
    pairBefore t o a b = (pairBefore t (reference t) a b ^^ readCutBit t o k) := by
  rw [pairBefore_eq_xor o (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hn]
  have h := pairFlip_ofCutBits (readCutBit t o) ht hk hs
  rw [ofCutBits_readCutBit ht] at h
  rw [h]

private def Needs (J : Finset Nat) (x : Nat) (k : ForkCut) : Prop :=
  ∃ a ∈ insert x J, ∃ b ∈ J, CutSeparates k a b

private theorem unmarked_child (hk : k ∈ t.forkCuts) (nx : Needs J x k) (ny : Needs J y k)
    (no : ¬ ∃ a ∈ J, ∃ b ∈ J, CutSeparates k a b) :
    ∃ C ∈ t.clades, Disjoint C J ∧ x ∈ C ∧ y ∈ C ∧
      ∃ b ∈ J, CutSeparates k x b ∧ CutSeparates k y b := by
  have get : ∀ u, Needs J u k → ∃ b ∈ J, CutSeparates k u b := by
    rintro u ⟨a, ha, b, hb, h⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨b, hb, h⟩
    · exact (no ⟨a, ha, b, hb, h⟩).elim
  obtain ⟨b, hb, hx⟩ := get x nx
  obtain ⟨d, hd, hy⟩ := get y ny
  obtain ⟨hl, hr, _⟩ := Interaction.children_clades hk
  rcases hx with ⟨hx, hb'⟩ | ⟨hx, hb'⟩ <;> rcases hy with ⟨hy, hd'⟩ | ⟨hy, hd'⟩
  · refine ⟨_, hl, Finset.disjoint_left.mpr ?_, hx, hy, b, hb, Or.inl ⟨hx, hb'⟩, Or.inl ⟨hy, hb'⟩⟩
    exact fun a ha ha' => no ⟨a, ha', b, hb, Or.inl ⟨ha, hb'⟩⟩
  · exact (no ⟨d, hd, b, hb, Or.inl ⟨hd', hb'⟩⟩).elim
  · exact (no ⟨b, hb, d, hd, Or.inl ⟨hb', hd'⟩⟩).elim
  · refine ⟨_, hr, Finset.disjoint_left.mpr ?_, hx, hy, b, hb, Or.inr ⟨hx, hb'⟩, Or.inr ⟨hy, hb'⟩⟩
    exact fun a ha ha' => no ⟨a, ha', b, hb, Or.inr ⟨ha, hb'⟩⟩

private theorem glue (ht : t.leafOrder.Nodup) (hw : W ⊆ t.leafLabels)
    (hj : J ⊆ t.leafLabels) (hd : Disjoint W J)
    (o : ↥W → Orientation t)
    (marks : ∀ x y a, a ∈ J → ∀ b ∈ J, a ≠ b →
      pairBefore t (o x) a b = pairBefore t (o y) a b)
    (child : ∀ C ∈ t.clades, Disjoint C J → ∀ x y : ↥W, x.val ∈ C → y.val ∈ C →
      ∀ b ∈ J, pairBefore t (o x) x.val b = pairBefore t (o y) y.val b) :
    ∃ v : Orientation t, ∀ x : ↥W, ∀ a ∈ insert x.val J, ∀ b ∈ J, a ≠ b →
      pairBefore t v a b = pairBefore t (o x) a b := by
  classical
  have ne (x : ↥W) {b} (hb : b ∈ J) : x.val ≠ b :=
    fun e => Finset.disjoint_left.mp hd (e ▸ x.property) hb
  have consistent : ∀ k ∈ t.forkCuts, ∀ x y : ↥W, Needs J x.val k → Needs J y.val k →
      readCutBit t (o x) k = readCutBit t (o y) k := by
    intro k hk x y nx ny
    by_cases h : ∃ a ∈ J, ∃ b ∈ J, CutSeparates k a b
    · obtain ⟨a, ha, b, hb, hs⟩ := h
      have hn : a ≠ b := by
        rintro rfl
        have hd' := Finset.disjoint_left.mp (forkCut_children_disjoint ht hk)
        exact hs.elim (fun h => hd' h.1 h.2) (fun h => hd' h.2 h.1)
      have e := marks x y a ha b hb hn
      rw [read_before ht _ hk (hj ha) (hj hb) hn hs,
        read_before ht (o y) hk (hj ha) (hj hb) hn hs] at e
      cases pairBefore t (reference t) a b <;> simpa using e
    obtain ⟨C, hc, hcj, hx, hy, b, hb, sx, sy⟩ := unmarked_child hk nx ny h
    have e := child C hc hcj x y hx hy b hb
    rw [read_before ht _ hk (hw x.property) (hj hb) (ne x hb) sx,
      read_before ht (o y) hk (hw y.property) (hj hb) (ne y hb) sy,
      same_before ht (reference t) hc hx hy (hj hb)
        (fun h => Finset.disjoint_left.mp hcj h hb)] at e
    cases pairBefore t (reference t) y.val b <;> simpa using e
  let bits : ForkCut → Bool := fun k =>
    if h : ∃ x : ↥W, Needs J x.val k then readCutBit t (o h.choose) k else false
  refine ⟨ofCutBits t bits, ?_⟩
  intro x a ha b hb hn
  have ma : a ∈ t.leafLabels := Finset.insert_subset (hw x.property) hj ha
  obtain ⟨k, hk, hs⟩ := exists_forkCut_separating ma (hj hb) hn
  have nx : Needs J x.val k := ⟨a, ha, b, hb, hs⟩
  have ex : ∃ x : ↥W, Needs J x.val k := ⟨x, nx⟩
  have e : bits k = readCutBit t (o x) k := by
    simp only [bits, dite_eq_left ex]
    exact consistent k hk ex.choose x ex.choose_spec nx
  rw [pairBefore_eq_xor _ (List.mem_toFinset.mp ma) (List.mem_toFinset.mp (hj hb)) hn,
    pairFlip_ofCutBits bits ht hk hs, e, read_before ht (o x) hk ma (hj hb) hn hs]


private theorem join_side (hw : W ⊆ T.labels) (hj : J ⊆ T.labels)
    (hd : Disjoint W J) (ng : g ∉ J)
    (p : Quotient (groups T W J) → OrderBits)
    (marks : ∀ i j a, a ∈ J → ∀ b ∈ J, a ≠ b → p i a b = p j a b)
    (ht : t.leafOrder.Nodup) (he : t.leafLabels = T.labels)
    (side : ∀ C ∈ t.clades, C ∈ T.left.clades ∨ C ∈ T.right.clades)
    (real : ∀ x : ↥W, Realizes t (atLeaf g x.val) (insert g J)
      (p (Quotient.mk (groups T W J) x))) :
    ∃ v : Orientation t,
      (∀ x : ↥W, ∀ b ∈ J, pairBefore t v x.val b = p (Quotient.mk (groups T W J) x) g b) ∧
      (∀ x : ↥W, ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
        pairBefore t v a b = p (Quotient.mk (groups T W J) x) a b) := by
  unfold Realizes at real
  choose o ho using real
  have old (x : ↥W) (b) (hb : b ∈ J) :
      pairBefore t (o x) x.val b = p (Quotient.mk (groups T W J) x) g b := by
    rw [ho x g (by simp) b (by simp [hb]) (fun e => ng (e.symm ▸ hb)), mark_eq ng hb]
    simp [atLeaf]
  have both (x : ↥W) (a) (ha : a ∈ J) (b) (hb : b ∈ J) (hn : a ≠ b) :
      pairBefore t (o x) a b = p (Quotient.mk (groups T W J) x) a b := by
    rw [ho x a (by simp [ha]) b (by simp [hb]) hn, mark_eq ng ha, mark_eq ng hb]
  obtain ⟨v, hv⟩ := glue ht (he.symm ▸ hw) (he.symm ▸ hj) hd o
    (fun x y a ha b hb hn => (both x a ha b hb hn).trans
      ((marks _ _ a ha b hb hn).trans (both y a ha b hb hn).symm))
    (fun C hc h x y hx hy b hb => by
      rw [old x b hb, old y b hb, same_group hj hd (side C hc) h x y hx hy])
  refine ⟨v, ?_, ?_⟩
  · intro x b hb
    have hn : x.val ≠ b := fun e => Finset.disjoint_left.mp hd (e ▸ x.property) hb
    rw [hv x _ (Finset.mem_insert_self ..) b hb hn, old x b hb]
  · intro x a ha b hb hn
    rw [hv x _ (Finset.mem_insert_of_mem ha) b hb hn, both x a ha b hb hn]

/-- A single quotient of the old labels works on all restrictions in the
forward direction. In the reverse direction all marks must be retained. -/
theorem panels_iff (T : Tanglegram) (W J : Finset ℕ) (hW : W ⊆ T.labels)
    (hJ : J ⊆ T.labels) (hd : Disjoint W J) (nw : W.Nonempty) (g : ℕ) (ng : g ∉ J) :
    ∃ r : Setoid ↥W, (∀ I ⊆ J, Protectable T W I → Panels T W I g r) ∧
      (Panels T W J g r → Protectable T W J) := by
  refine ⟨groups T W J, fun _ hi => to_panels hW hJ hd ng hi, ?_⟩
  rintro ⟨p, hm, hp⟩
  obtain ⟨l, lo, lb⟩ := join_side hW hJ hd ng p hm T.leftNodup rfl
    (fun _ h => Or.inl h) (fun x => (hp x).2.1)
  obtain ⟨r, ro, rb⟩ := join_side hW hJ hd ng p hm T.rightNodup (right_labels_eq T)
    (fun _ h => Or.inr h) (fun x => (hp x).2.2)
  refine ⟨_, layoutOf_mem T l r, (agree_iff hW hJ hd l r).mp ?_⟩
  intro a ha b hb hn
  rcases Finset.mem_union.mp ha with hw | hj
  · exact (lo ⟨a, hw⟩ b hb).trans (ro ⟨a, hw⟩ b hb).symm
  · obtain ⟨x, hx⟩ := nw
    exact (lb ⟨x, hx⟩ a hj b hb hn).trans (rb ⟨x, hx⟩ a hj b hb hn).symm

end FourLeaf.Protection
