import FourLeaf.CladeBits

/-! # Exact clade coordinates for differences of actual layouts -/

namespace FourLeaf.Interaction
open Tanglegrams Tanglegrams.PlaneTree Critical

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem read_bit : ∀ a b c d e : Bool,
    bit ((a ^^ b) ^^ c) = bit ((a ^^ d) ^^ e) + (bit (b ^^ d) + bit (c ^^ e)) := by
  decide

private theorem write_bit : ∀ b : Bool, ∀ z : ZMod 2,
    bit ((b ^^ decide (z ≠ 0)) ^^ b) = z := by
  decide

private theorem bit_at {T : Tanglegram} (e : PairEdge T)
    (v : LeftNode T ⊕ RightNode T → Bool) :
    (if Tanglegram.Crosses (layoutOfCutBits T v) e.val then 1 else 0 : ZMod 2) =
    bit ((referenceMask T e ^^ v (.inl (leftCut e))) ^^ v (.inr (rightCut e))) := by
  have h := crossings_at_edge_iff T v e
  rw [Tanglegram.crossings, Finset.mem_filter, and_iff_right e.property] at h
  simp only [bit, h]

private theorem split_mass (T : Tanglegram) (f : Coeff) :
    ∃ v : LeftNode T ⊕ RightNode T → ZMod 2, ∀ e : PairEdge T,
      mass (forest T) f e.val = v (.inl (leftCut e)) + v (.inr (rightCut e)) := by
  let R := T.right.clades \ T.left.clades
  refine ⟨Sum.elim (fun c => mass T.left.clades f (cutClade c.val))
    (fun c => mass R f (cutClade c.val)), fun e => ?_⟩
  have he : forest T = T.left.clades ∪ R := by
    ext C
    simp only [forest, R, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hd : Disjoint T.left.clades R :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  rw [he]
  unfold mass
  rw [Finset.sum_union hd]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro C hc
    simp only [pair_least e T.leftNodup (leftCut_separates e) hc]
  · apply Finset.sum_congr rfl
    intro C hc
    simp only [pair_least e T.rightNodup (rightCut_separates e) (Finset.mem_sdiff.mp hc).1]

theorem clade_bridge (T : Tanglegram) (l : Tanglegram.Layout) (hl : l ∈ T.layouts) :
    (∀ a ∈ T.layouts, ∃ f : Coeff, ∀ x ∈ T.labels, ∀ y ∈ T.labels, x ≠ y →
      crossBit a x y = crossBit l x y + mass (forest T) f {x, y}) ∧
    (∀ f : Coeff, ∃ a ∈ T.layouts, ∀ x ∈ T.labels, ∀ y ∈ T.labels, x ≠ y →
      crossBit a x y = crossBit l x y + mass (forest T) f {x, y}) := by
  obtain ⟨u, rfl⟩ := exists_layoutOfCutBits T hl
  constructor
  · intro a ha
    obtain ⟨v, rfl⟩ := exists_layoutOfCutBits T ha
    obtain ⟨f, hf⟩ := encode_cuts T.leftNodup Finset.subset_union_left
      (leftCut (T := T)) leftCut_separates (fun c => bit (v (.inl c) ^^ u (.inl c)))
    obtain ⟨g, hg⟩ := encode_cuts T.rightNodup Finset.subset_union_right
      (rightCut (T := T)) rightCut_separates (fun c => bit (v (.inr c) ^^ u (.inr c)))
    refine ⟨fun C => f C + g C, ?_⟩
    intro x hx y hy hxy
    let e := edgeOfPair (T := T) hx hy hxy
    change (if Tanglegram.Crosses _ e.val then 1 else 0 : ZMod 2) =
      (if Tanglegram.Crosses _ e.val then 1 else 0) + mass _ _ e.val
    rw [bit_at, bit_at, mass_plus, hf, hg]
    exact read_bit _ _ _ _ _
  · intro f
    obtain ⟨v, hv⟩ := split_mass T f
    let b := fun c => u c ^^ decide (v c ≠ 0)
    refine ⟨layoutOfCutBits T b, layoutOfCutBits_mem T b, ?_⟩
    intro x hx y hy hxy
    let e := edgeOfPair (T := T) hx hy hxy
    change (if Tanglegram.Crosses _ e.val then 1 else 0 : ZMod 2) =
      (if Tanglegram.Crosses _ e.val then 1 else 0) + mass _ _ e.val
    rw [bit_at, bit_at, hv, read_bit _ _ _ (u (.inl (leftCut e))) (u (.inr (rightCut e)))]
    simp only [b, write_bit]

end FourLeaf.Interaction
