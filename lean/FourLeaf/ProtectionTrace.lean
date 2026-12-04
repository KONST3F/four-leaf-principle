import FourLeaf.ProtectionInterfaces
import FourLeaf.ProjectionIntervals

/-! # Tracing a genuine hierarchy on an injectively labelled panel -/

namespace FourLeaf.Protection.Frame
open Tanglegrams Tanglegrams.PlaneTree Critical.TreeBridge

variable {X S : Finset ℕ} {g : ℕ}

def pull (X : Finset ℕ) (f : ℕ → ℕ) (C : Finset ℕ) := X.filter fun a => f a ∈ C

theorem pull_sub (X : Finset ℕ) (f : ℕ → ℕ) {A B : Finset ℕ} (h : A ⊆ B) :
    pull X f A ⊆ pull X f B := fun _ ha =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, h (Finset.mem_filter.mp ha).2⟩

private theorem trace_split (F : Frame X) (t : PlaneTree) (hn : t.leafOrder.Nodup)
    (C : Finset ℕ) (hc : C ∈ t.clades) (n : 1 < (pull X F.lab C).card) :
    ∃ s : Split (pull X F.lab C),
      (∃ A ∈ t.clades, pull X F.lab A = s.left) ∧
      (∃ B ∈ t.clades, pull X F.lab B = s.right) := by
  induction t generalizing C with
  | leaf a =>
    have eq : C = {a} := by simpa [clades] using hc
    subst C
    exfalso
    obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp n
    simp [pull] at hx hy
    exact ne (F.inj hx.1 hy.1 (hx.2.trans hy.2.symm))
  | fork l r il ir =>
    have nd := List.nodup_append.mp hn
    have left (A) (h : A ∈ l.clades) : A ∈ (fork l r).clades :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have right (A) (h : A ∈ r.clades) : A ∈ (fork l r).clades :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have liftL (D) (h : D ∈ l.clades) (n' : 1 < (pull X F.lab D).card) :
        ∃ s : Split (pull X F.lab D),
          (∃ A ∈ (fork l r).clades, pull X F.lab A = s.left) ∧
          (∃ B ∈ (fork l r).clades, pull X F.lab B = s.right) := by
      obtain ⟨s, ⟨a, ha, ea⟩, b, hb, eb⟩ := il nd.1 D h n'
      exact ⟨s, ⟨a, left a ha, ea⟩, b, left b hb, eb⟩
    have liftR (D) (h : D ∈ r.clades) (n' : 1 < (pull X F.lab D).card) :
        ∃ s : Split (pull X F.lab D),
          (∃ A ∈ (fork l r).clades, pull X F.lab A = s.left) ∧
          (∃ B ∈ (fork l r).clades, pull X F.lab B = s.right) := by
      obtain ⟨s, ⟨a, ha, ea⟩, b, hb, eb⟩ := ir nd.2.1 D h n'
      exact ⟨s, ⟨a, right a ha, ea⟩, b, right b hb, eb⟩
    rcases Finset.mem_insert.mp hc with rfl | h
    · let L := pull X F.lab l.leafOrder.toFinset
      let R := pull X F.lab r.leafOrder.toFinset
      have eq : L ∪ R = pull X F.lab (fork l r).leafOrder.toFinset := by
        ext x
        simp [L, R, pull, leafOrder, and_or_left]
      have dis : Disjoint L R := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        simp [L, R, pull] at hx hy
        exact nd.2.2 _ hx.2 _ hy.2 rfl
      by_cases hl : L.Nonempty
      · by_cases hr : R.Nonempty
        · exact ⟨⟨L, R, eq, dis, hl, hr⟩, ⟨_, left _ l.leafOrder_mem_clades, rfl⟩,
            _, right _ r.leafOrder_mem_clades, rfl⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.union_empty] at eq
          rw [← eq] at n ⊢
          exact liftL _ l.leafOrder_mem_clades n
      · rw [Finset.not_nonempty_iff_eq_empty.mp hl, Finset.empty_union] at eq
        rw [← eq] at n ⊢
        exact liftR _ r.leafOrder_mem_clades n
    · exact (Finset.mem_union.mp h).elim (fun h => liftL _ h n) (fun h => liftR _ h n)

def Cell (F : Frame X) (V : Finset ℕ) := ∃ C ∈ F.tree.clades, pull X F.lab C = V

private theorem split_exists (F : Frame X) (V) (h : F.Cell V) (n : 1 < V.card) :
    ∃ s : Split V, F.Cell s.left ∧ F.Cell s.right := by
  obtain ⟨C, hc, rfl⟩ := h
  exact trace_split F _ F.nodup C hc n

noncomputable def hierarchy (F : Frame X) : Hierarchy X where
  cell := F.Cell
  root := ⟨_, F.tree.leafOrder_mem_clades, Finset.filter_eq_self.mpr F.inside⟩
  sub := by rintro _ ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  lam := by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩
    rcases clades_laminar F.nodup ha hb with h | h | h
    · exact Or.inl (pull_sub _ _ h)
    · exact Or.inr (Or.inl (pull_sub _ _ h))
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2))
  split := fun V h n => (F.split_exists V h n).choose
  kids := fun V h n => (F.split_exists V h n).choose_spec

theorem lifts (A : Frame X) (B : Frame (insert g X)) (ht : A.tree = B.tree)
    (he : ∀ x ∈ X, A.lab x = B.lab x) : Lifts A.hierarchy B.hierarchy := by
  rintro _ ⟨C, hc, rfl⟩
  rw [ht] at hc
  have eq : pull X B.lab C = pull X A.lab C :=
    Finset.filter_congr fun x hx => by rw [he x hx]
  by_cases h : B.lab g ∈ C
  · right
    refine ⟨C, hc, ?_⟩
    rw [← eq]
    simp [pull, Finset.filter_insert, h]
  · left
    refine ⟨C, hc, ?_⟩
    rw [← eq]
    simp [pull, Finset.filter_insert, h]

end FourLeaf.Protection.Frame
