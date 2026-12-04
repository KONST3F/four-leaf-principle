import FourLeaf.ProjectionSpec
import FourLeaf.Hexagon
import FourLeaf.Spec

/-!
# From actual clades to a good pair

Take five marks in reference order. Record only the traces of clades that
are intervals on these marks. Laminarity implies noncrossing even without
assuming that every trace is an interval. A lift of the interval between
two selected marks necessarily gives one of the four connecting chords.
-/

namespace FourLeaf

open Tanglegrams Hexagon

private theorem ordered_sample (p : Nat → Nat) (J : Finset Nat)
    (hinj : Set.InjOn p J) (n : Nat) (hn : n ≤ J.card) :
    ∃ f : Nat → Nat, (∀ k < n, f k ∈ J) ∧
      ∀ i j, i < j → j < n → p (f i) < p (f j) := by
  induction n generalizing J with
  | zero => exact ⟨id, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, least⟩ := Finset.exists_min_image J p
      (Finset.card_pos.mp (by omega))
    obtain ⟨f, hf, hlt⟩ := ih (J.erase a)
      (fun _ hx _ hy => hinj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2)
      (by rw [Finset.card_erase_of_mem ha]; omega)
    refine ⟨fun k => Nat.casesOn k a f, ?_, ?_⟩
    · rintro (_ | k) hk
      · exact ha
      · exact (Finset.mem_erase.mp (hf k (by omega))).2
    · rintro (_ | i) (_ | j) hij hj
      · omega
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hf j (by omega))
        exact lt_of_le_of_ne (least _ hm) (fun h => hne (hinj hm ha h.symm))
      · omega
      · exact hlt i j (by omega) (by omega)

/-- A trace is recorded if it is the half-open interval [a, b) on the five samples. -/
private def traces (t : PlaneTree) (f : Nat → Nat) : Chords :=
  fun a b => ∃ C ∈ t.clades, ∀ k < 5, f k ∈ C ↔ a ≤ k ∧ k < b

private theorem traces_noncrossing {t : PlaneTree} (h : t.leafOrder.Nodup)
    (f : Nat → Nat) : Noncrossing (traces t f) := by
  rintro a b c d hab hbc hcd hd ⟨⟨C, hc, hC⟩, E, he, hE⟩
  rcases PlaneTree.clades_laminar h hc he with sub | sub | dis
  · have := (hE a (by omega)).mp (sub ((hC a (by omega)).mpr (by omega)))
    omega
  · have := (hC c (by omega)).mp (sub ((hE c (by omega)).mpr (by omega)))
    omega
  · exact Finset.disjoint_left.mp dis
      ((hC b (by omega)).mpr (by omega)) ((hE b (by omega)).mpr (by omega))

private theorem lift_trace {t : PlaneTree} {J : Finset Nat} {l : Tanglegram.Layout}
    {f : Nat → Nat} (hf : ∀ k < 5, f k ∈ J)
    (hlt : ∀ i j, i < j → j < 5 → l.1.idxOf (f i) < l.1.idxOf (f j))
    {i j : Nat} (hij : i + 1 < j) (hj : j < 5)
    {C : Finset Nat} (h : IsLift t J l (f i) (f j) C) :
    UsesLeft (traces t f) i j (decide (f i ∈ C)) ∧
    UsesRight (traces t f) i j (decide (f j ∈ C)) := by
  have ord (a b : Nat) (ha : a < 5) (hb : b < 5) :
      l.1.idxOf (f a) < l.1.idxOf (f b) ↔ a < b := by
    refine ⟨fun hlt' => ?_, fun hab => hlt _ _ hab hb⟩
    rcases lt_trichotomy a b with lt | rfl | gt
    · exact lt
    · exact (Nat.lt_irrefl _ hlt').elim
    · exact (Nat.lt_asymm hlt' (hlt _ _ gt ha)).elim
  have inj (a b : Nat) (ha : a < 5) (hb : b < 5) (he : f a = f b) : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with lt | gt
    · have := (ord a b ha hb).mpr lt
      rw [he] at this
      omega
    · have := (ord b a hb ha).mpr gt
      rw [he] at this
      omega
  have hi : i < 5 := by omega
  have conn : traces t f (if f i ∈ C then i else i + 1) (if f j ∈ C then j + 1 else j) := by
    refine ⟨C, h.1, fun k hk => ?_⟩
    by_cases ki : k = i
    · subst k
      by_cases a : f i ∈ C <;> by_cases b : f j ∈ C <;> simp [a, b] <;> omega
    by_cases kj : k = j
    · subst k
      by_cases a : f i ∈ C <;> by_cases b : f j ∈ C <;> simp [a, b] <;> omega
    have hd : f k ∈ J \ {f i, f j} := by
      simp only [Finset.mem_sdiff, hf k hk, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact not_or_intro (fun he => ki (inj k i hk hi he)) (fun he => kj (inj k j hk hj he))
    have mem : f k ∈ C ↔ i < k ∧ k < j := by
      calc
        _ ↔ f k ∈ C ∩ (J \ {f i, f j}) := by simp [hd]
        _ ↔ _ := by rw [h.2]; simp [betweenMarks, hf k hk, ord i k hi hk, ord k j hk hj]
    rw [mem]
    split <;> split <;> omega
  by_cases hy : f i ∈ C <;> by_cases hz : f j ∈ C <;>
    simp [UsesLeft, UsesRight, hy, hz] at conn ⊢ <;> grind only

private theorem choose_sides {T : Tanglegram} {J : Finset Nat} {l : Tanglegram.Layout}
    {f : Nat → Nat} (hf : ∀ k < 5, f k ∈ J)
    (hlt : ∀ i j, i < j → j < 5 → l.1.idxOf (f i) < l.1.idxOf (f j))
    {i j : Nat} (hij : i + 1 < j) (hj : j < 5)
    (hg : Good (traces T.left f) (traces T.right f) i j) :
    GoodPair T J l (f i) (f j) := by
  refine ⟨hlt _ _ (by omega) hj, ⟨f (i + 1), Finset.mem_filter.mpr
    ⟨hf _ (by omega), hlt _ _ (by omega) (by omega), hlt _ _ hij hj⟩⟩, ?_⟩
  have hL {C} (h : IsLift T.left J l (f i) (f j) C) := lift_trace hf hlt hij hj h
  have hR {C} (h : IsLift T.right J l (f i) (f j) C) := lift_trace hf hlt hij hj h
  rcases hg with h | h | h | h | ⟨a, b, c, d⟩
  · left
    refine ⟨False, fun C hc => iff_false_intro (fun he => h ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl (by simpa [he] using (hL hc).1)
    · exact Or.inr (by simpa [he] using (hR hc).1)
  · left
    refine ⟨True, fun C hc => iff_true_intro (Classical.byContradiction fun he => h ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl (by simpa [he] using (hL hc).1)
    · exact Or.inr (by simpa [he] using (hR hc).1)
  · right; left
    refine ⟨False, fun C hc => iff_false_intro (fun he => h ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl (by simpa [he] using (hL hc).2)
    · exact Or.inr (by simpa [he] using (hR hc).2)
  · right; left
    refine ⟨True, fun C hc => iff_true_intro (Classical.byContradiction fun he => h ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl (by simpa [he] using (hL hc).2)
    · exact Or.inr (by simpa [he] using (hR hc).2)
  · right; right
    intro C E hc he
    obtain ⟨u, v⟩ := hL hc
    obtain ⟨w, x⟩ := hR he
    constructor
    · by_cases p : f i ∈ C <;> by_cases q : f i ∈ E <;>
        simp [p, q] at u w ⊢ <;> grind only
    · by_cases p : f j ∈ C <;> by_cases q : f j ∈ E <;>
        simp [p, q] at v x ⊢ <;> grind only

/-- The reference order can be arbitrary for the choice itself. -/
theorem exists_goodPair_of_subset (T : Tanglegram) (J : Finset Nat) (l : Tanglegram.Layout)
    (hsub : J ⊆ l.1.toFinset) (hn : 5 ≤ J.card) :
    ∃ y ∈ J, ∃ z ∈ J, y ≠ z ∧ GoodPair T J l y z := by
  obtain ⟨f, hf, hlt⟩ := ordered_sample (fun a => l.1.idxOf a) J
    (fun _ ha _ _ he => (List.idxOf_inj (List.mem_toFinset.mp (hsub ha))).mp he) 5 hn
  obtain ⟨i, j, hij, hj, hg⟩ := exists_good
    (traces_noncrossing T.leftNodup f) (traces_noncrossing T.rightNodup f)
  refine ⟨f i, hf _ (by omega), f j, hf _ hj, ?_, choose_sides hf hlt hij hj hg⟩
  intro e
  have h := hlt i j (by omega) hj
  rw [e] at h
  omega

/-- Choose two nonadjacent marks in an actual protected layout.
The stronger lemma above shows that the selection does not use protection. -/
theorem exists_goodPair (T : Tanglegram) (W J : Finset Nat) (hJ : J ⊆ T.labels)
    (hn : 5 ≤ J.card) (_hd : Disjoint W J) (l : Tanglegram.Layout)
    (hl : l ∈ T.layouts) (_hp : Protects T W J l) :
    ∃ y ∈ J, ∃ z ∈ J, y ≠ z ∧ GoodPair T J l y z := by
  have h := PlaneTree.mem_frontiers_perm (Finset.mem_product.mp hl).1
  exact exists_goodPair_of_subset T J l
    (by rw [List.toFinset_eq_of_perm _ _ h]; exact hJ) hn

end FourLeaf
