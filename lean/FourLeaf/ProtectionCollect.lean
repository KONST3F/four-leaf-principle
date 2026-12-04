import FourLeaf.ProtectionInterfaces
import FourLeaf.ProtectionPackages

/-! Collecting all the single-label restrictions belonging to one group.
Only the two-frame base case refers to the ordinary quartet criterion. -/

namespace FourLeaf.Protection

open Tanglegrams

variable {X Y : Finset ℕ} {A B : Hierarchy X} {g : ℕ}

/-- The trace interface is instantiated on genuine binary trees at the entry point. -/
structure Traces where
  view : ∀ {S : Finset ℕ}, Frame S → Hierarchy S
  fits : ∀ {S U} (F : Frame S), U ⊆ S → ∀ p,
    (view F).Fits U p ↔ Skew U p ∧ Realizes F.tree F.lab U p
  lifts : ∀ {S g} (F : Frame S) (G : Frame (insert g S)),
    F.tree = G.tree → (∀ x ∈ S, F.lab x = G.lab x) → Lifts (view F) (view G)
  pair : ∀ {S} (F G : Frame S),
    (∀ U ⊆ S, U.card ≤ 4 → ∃ p, (view F).Fits U p ∧ (view G).Fits U p) →
      ∃ p, (view F).Fits S p ∧ (view G).Fits S p

theorem Lifts.restrict {F : Hierarchy (insert g X)} (l : Lifts A F) (ng : g ∉ X)
    {p : OrderBits} (sub : Y ⊆ X) (h : F.Fits (insert g Y) p) : A.Fits Y p := by
  have k := h.mono (Finset.subset_insert g Y)
  refine ⟨k.1, ?_⟩
  intro C hc
  rcases l C hc with m | m
  · exact k.2 C m
  intro a ha ca b hb cb z hz nz
  have n : z ≠ g := fun e => ng (e ▸ sub hz)
  exact k.2 _ m ha (Finset.mem_insert_of_mem ca) hb (Finset.mem_insert_of_mem cb)
    hz (by simp [n, nz])

namespace Traces

variable (R : Traces)

/-- One component is feasible if all its members simultaneously fit each
small marked restriction with the common auxiliary leaf still present. -/
theorem collect (members : Frame (insert g X) → Prop)
    (ex : ∃ F, members F)
    (loc : ∀ Y ⊆ X, Y.card ≤ 4 → ∃ p, ∀ F, members F → (R.view F).Fits (insert g Y) p) :
    ∃ p, ∀ F, members F → (R.view F).Fits (insert g X) p := by
  have all (U : Finset ℕ) (sub : U ⊆ insert g X) (card : U.card ≤ 4) :
      ∃ p, ∀ F, members F → (R.view F).Fits U p := by
    have inc : U ⊆ insert g (U ∩ X) := by
      intro a ha
      rcases Finset.mem_insert.mp (sub ha) with e | m
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha, m⟩)
    obtain ⟨p, h⟩ := loc (U ∩ X) Finset.inter_subset_right
      ((Finset.card_le_card Finset.inter_subset_left).trans card)
    exact ⟨p, fun F m => (h F m).mono inc⟩
  obtain ⟨F, hf⟩ := ex
  let : Nonempty (Subtype members) := ⟨⟨F, hf⟩⟩
  obtain ⟨p, _, h⟩ := family_merge (R.view F) (fun i : Subtype members => R.view i.val)
    (by
      intro i
      apply R.pair
      intro U sub n
      obtain ⟨p, k⟩ := all U sub n
      exact ⟨p, k F hf, k _ i.2⟩)
    (by
      intro i j U sub n
      obtain ⟨p, k⟩ := all U sub n
      exact ⟨p, k F hf, k _ i.2, k _ j.2⟩)
  exact ⟨p, fun G hg => h ⟨G, hg⟩⟩

/-- A collection of single-label frames over each group, with both sides
represented. The old marks are the common restriction of all these frames. -/
structure Groups (R : Traces) (A B : Hierarchy X) (g : ℕ) (ι : Type*) where
  member : ι → Frame (insert g X) → Prop
  lift : ∀ i F, member i F → Lifts A (R.view F) ∨ Lifts B (R.view F)
  left : ∀ i, ∃ F, member i F ∧ Lifts A (R.view F)
  right : ∀ i, ∃ F, member i F ∧ Lifts B (R.view F)

namespace Groups

variable {R : Traces} {ι : Type*} (G : Groups R A B g ι)

def pack (i : ι) : Package A B g where
  member H := ∃ F, G.member i F ∧ R.view F = H
  lift := by
    rintro _ ⟨F, h, rfl⟩
    exact G.lift i F h

def Compatible (Y : Finset ℕ) : Prop :=
  ∃ p : ι → OrderBits,
    (∀ i j a, a ∈ Y → ∀ b, b ∈ Y → a ≠ b → p i a b = p j a b) ∧
    ∀ i F, G.member i F → (R.view F).Fits (insert g Y) (p i)

theorem pack_fit (ng : g ∉ X) (sub : Y ⊆ X) {i : ι} {p : OrderBits}
    (h : ∀ F, G.member i F → (R.view F).Fits (insert g Y) p) : (G.pack i).Fits Y p := by
  obtain ⟨L, l, ll⟩ := G.left i
  obtain ⟨M, m, lm⟩ := G.right i
  refine ⟨ll.restrict ng sub (h L l), lm.restrict ng sub (h M m), ?_⟩
  rintro _ ⟨F, hf, rfl⟩
  exact h F hf

theorem merge (ng : g ∉ X) (loc : ∀ Y ⊆ X, Y.card ≤ 4 → G.Compatible Y) :
    G.Compatible X := by
  have start (i : ι) : ∃ p, (G.pack i).Fits X p := by
    obtain ⟨L, l, _⟩ := G.left i
    obtain ⟨p, h⟩ := R.collect (G.member i) ⟨L, l⟩ (by
      intro Y sub card
      obtain ⟨p, _, hp⟩ := loc Y sub card
      exact ⟨p i, hp i⟩)
    exact ⟨p, G.pack_fit ng Finset.Subset.rfl h⟩
  obtain ⟨p, hp, e⟩ := Package.merge G.pack ng start (by
    intro Y sub card
    obtain ⟨p, e, hp⟩ := loc Y sub card
    exact ⟨p, fun i => G.pack_fit ng sub (hp i), e⟩)
  exact ⟨p, e, fun i F m => (hp i).2.2 _ ⟨F, m, rfl⟩⟩

end Groups
end Traces
end FourLeaf.Protection
