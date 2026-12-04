import Tanglegrams.Model

/-! A downward gluing argument for orientation choices on a binary reference tree.
The key of a fork is its set of descendants. A legal reflection can change
that fork while preserving every other fork of at least the same size. -/

namespace FourLeaf.Protection

/-- A family of constraints with a collection of observable Boolean coordinates.
Each constraint may have its own auxiliary variables. -/
structure Glue (ι α : Type*) (β : ι → Type*) where
  keys : Finset α
  size : α → ℕ
  valid : ∀ i, β i → Prop
  read : ∀ i, β i → α → Bool
  locked : ι → α → Prop
  reflect : ∀ i k, k ∈ keys → ¬ locked i k → ∀ x, valid i x → ∀ b : Bool,
    ∃ y, valid i y ∧ read i y k = b ∧
      ∀ j ∈ keys, j ≠ k → size k ≤ size j → read i y j = read i x j
  coherent : ∀ i j k, k ∈ keys → locked i k → locked j k →
    ∀ x y, valid i x → valid j y →
    (∀ u ∈ keys, size k < size u → read i x u = read j y u) →
    read i x k = read j y k

namespace Glue

variable {ι α : Type*} {β : ι → Type*} (G : Glue ι α β)

/-- All remaining disagreements may be removed by processing the largest first. -/
private theorem repair (S : Finset α) (hS : S ⊆ G.keys)
    (x : ∀ i, β i) (hx : ∀ i, G.valid i (x i))
    (agree : ∀ u ∈ G.keys, u ∉ S → ∀ i j, G.read i (x i) u = G.read j (x j) u)
    (lower : ∀ k ∈ S, ∀ u ∈ G.keys, u ∉ S → G.size k ≤ G.size u) :
    ∃ y : ∀ i, β i, (∀ i, G.valid i (y i)) ∧
      ∀ u ∈ G.keys, ∀ i j, G.read i (y i) u = G.read j (y j) u := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨x, hx, fun u hu => agree u hu (by simp)⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S G.size hne
    have consensus : ∃ b : Bool, ∀ i, G.locked i k → G.read i (x i) k = b := by
      by_cases h : ∃ j, G.locked j k
      · obtain ⟨j, hj⟩ := h
        refine ⟨G.read j (x j) k, fun i hi => G.coherent i j k (hS hk) hi hj _ _ (hx i) (hx j) ?_⟩
        intro u hu hlt
        exact agree u hu (fun hmem => Nat.not_lt_of_ge (hmax u hmem) hlt) i j
      · exact ⟨false, fun i hi => (h ⟨i, hi⟩).elim⟩
    obtain ⟨b, hb⟩ := consensus
    have step (i : ι) : ∃ y, G.valid i y ∧ G.read i y k = b ∧
        ∀ u ∈ G.keys, u ∉ S → G.read i y u = G.read i (x i) u := by
      by_cases h : G.locked i k
      · exact ⟨x i, hx i, hb i h, fun _ _ _ => rfl⟩
      obtain ⟨y, hy, he, hp⟩ := G.reflect i k (hS hk) h _ (hx i) b
      refine ⟨y, hy, he, fun u hu hn => hp u hu ?_ (lower k hk u hu hn)⟩
      rintro rfl
      exact hn hk
    choose y hy he hp using step
    refine ih (S.erase k) (Finset.erase_ssubset hk) ((Finset.erase_subset ..).trans hS) y hy ?_ ?_
    · intro u hu hn i j
      by_cases h : u = k
      · subst u
        exact (he i).trans (he j).symm
      have hout : u ∉ S := fun hm => hn (Finset.mem_erase.mpr ⟨h, hm⟩)
      rw [hp i u hu hout, hp j u hu hout, agree u hu hout i j]
    · intro v hv u hu hn
      have hv' := (Finset.mem_erase.mp hv).2
      by_cases h : u = k
      · subst u
        exact hmax v hv'
      exact lower v hv' u hu (fun hm => hn (Finset.mem_erase.mpr ⟨h, hm⟩))

theorem exists_agreement (h : ∀ i, ∃ x, G.valid i x) :
    ∃ y : ∀ i, β i, (∀ i, G.valid i (y i)) ∧
      ∀ u ∈ G.keys, ∀ i j, G.read i (y i) u = G.read j (y j) u := by
  choose x hx using h
  exact G.repair G.keys Finset.Subset.rfl x hx
    (fun _ hu hn => (hn hu).elim) (fun _ _ _ hu hn => (hn hu).elim)

end Glue
end FourLeaf.Protection
