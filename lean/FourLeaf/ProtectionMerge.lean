import FourLeaf.ProtectionForks

/-! Gluing orders on a common binary hierarchy. A private auxiliary leaf is
allowed in each package. Only bits on the common domain need to agree. -/

namespace FourLeaf.Protection.Hierarchy

variable {X : Finset ℕ} (H : Hierarchy X)

theorem exists_separator {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) :
    ∃ v : ↥H.forks, a ∈ v.val ∧ b ∈ v.val ∧
      decide (a ∈ (H.active v).left) ≠ decide (b ∈ (H.active v).left) := by
  have hs : ({a, b} : Finset ℕ) ⊆ X := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨v, sub, ⟨c, hc⟩, ⟨d, hd⟩, _⟩ := H.exists_span hs (by simp [hn])
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hc hd
  refine ⟨v, sub (by simp), sub (by simp), ?_⟩
  have hn' := Finset.disjoint_left.mp (H.active v).disjoint.symm hd.2
  rcases hc with ⟨rfl | rfl, h⟩ <;> rcases hd with ⟨rfl | rfl, _⟩ <;> simp_all

theorem read_toggle (v : ↥H.forks) (p q : OrderBits)
    (h : ∀ a ∈ X, ∀ b ∈ X, q a b = toggleWithin v.val p a b) :
    H.read q v = !H.read p v := by
  have l := (H.active v).left_sub (H.active v).left_nonempty.choose_spec
  have r := (H.active v).right_sub (H.active v).right_nonempty.choose_spec
  unfold read
  rw [h _ (H.active_sub v l) _ (H.active_sub v r)]
  simp [toggleWithin, l, r]

theorem read_toggle_above (v u : ↥H.forks) (hne : u ≠ v) (hle : v.val.card ≤ u.val.card)
    (p q : OrderBits) (h : ∀ a ∈ X, ∀ b ∈ X, q a b = toggleWithin v.val p a b) :
    H.read q u = H.read p u := by
  have l := (H.active u).left_nonempty.choose_spec
  have r := (H.active u).right_nonempty.choose_spec
  have lu := (H.active u).left_sub l
  have ru := (H.active u).right_sub r
  unfold read
  rw [h _ (H.active_sub u lu) _ (H.active_sub u ru)]
  apply ite_eq_right
  rintro ⟨lv, rv⟩
  rcases H.lam (H.mem_forks.mp u.2).1 (H.mem_forks.mp v.2).1 with sub | sub | dis
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le sub hle))
  · have lt := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun e => hne (Subtype.ext e.symm)⟩
    rcases H.splits_subset u (H.mem_forks.mp v.2).1 lt with a | b
    · exact Finset.disjoint_left.mp (H.active u).disjoint (a rv) r
    · exact Finset.disjoint_left.mp (H.active u).disjoint l (b lv)
  · exact Finset.disjoint_left.mp dis lu lv

theorem merge {ι : Type*} (good : ι → OrderBits → Prop) (locked : ι → ↥H.forks → Prop)
    (start : ∀ i, ∃ p, good i p)
    (fits : ∀ i p, good i p → H.Fits X p)
    (free : ∀ i v, ¬ locked i v → ∀ p, good i p →
      ∃ q, good i q ∧ ∀ a ∈ X, ∀ b ∈ X, q a b = toggleWithin v.val p a b)
    (rigid : ∀ i j v, locked i v → locked j v →
      ∀ p q, good i p → good j q →
      (∀ u : ↥H.forks, v.val.card < u.val.card → H.read p u = H.read q u) →
      H.read p v = H.read q v) :
    ∃ t : ι → OrderBits, (∀ i, good i (t i)) ∧
      ∀ i j a, a ∈ X → ∀ b, b ∈ X → a ≠ b → t i a b = t j a b := by
  classical
  let G : Glue ι ↥H.forks (fun _ => OrderBits) := {
    keys := H.forks.attach
    size := fun u => u.val.card
    valid := good
    read := fun _ => H.read
    locked := locked
    reflect := by
      intro i v _ h p hp b
      by_cases he : H.read p v = b
      · exact ⟨p, hp, he, fun _ _ _ _ => rfl⟩
      obtain ⟨q, hq, eq⟩ := free i v h p hp
      refine ⟨q, hq, ?_, fun u _ hn hl => H.read_toggle_above v u hn hl p q eq⟩
      rw [H.read_toggle v p q eq]
      cases h' : H.read p v <;> cases b <;> simp_all
    coherent := fun i j v _ hi hj p q hp hq e =>
      rigid i j v hi hj p q hp hq (fun u h => e u (Finset.mem_attach ..) h)
  }
  obtain ⟨t, ht, e⟩ := G.exists_agreement start
  refine ⟨t, ht, ?_⟩
  intro i j a ha b hb hn
  obtain ⟨v, av, bv, split⟩ := H.exists_separator ha hb hn
  exact H.read_agree (fits i _ (ht i)) (fits j _ (ht j)) v
    (e v (Finset.mem_attach ..) i j) av bv split

end FourLeaf.Protection.Hierarchy
