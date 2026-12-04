import FourLeaf
import FourLeaf.Seven

open Tanglegrams Critical FourLeaf

/- Independent type checks spell out the targets, including the strict growth
condition, the old criticality predicate and the quantifier order for holes. -/

example (T : Tanglegram) (w : Finset Nat → ℝ) (W J : Finset Nat)
    (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (hw : ∀ p ∈ (W ∪ J).powersetCard 2, 0 ≤ w p ∧ (¬ p ⊆ W → 0 < w p))
    (h : price T w W < price T w (W ∪ J)) :
    ∃ I ⊆ J, I.card ≤ 4 ∧ price T w W < price T w (W ∪ I) :=
  fourLeafPrinciple T w W J hW hJ hd hw h

example (r : Nat) (hr : 0 < r) :
    (∀ T : Tanglegram, Critical.RCritical r T → T.labels.card ≤ 4*r) ∧
    ∃ T : Tanglegram, Critical.RCritical r T ∧ T.labels.card = 4*r :=
  exactMaximum r hr

example (r t : Nat) (hr : 0 < r) :
    (∀ (T : Tanglegram) (H : Finset (Finset Nat)),
      (H ⊆ T.labels.powersetCard 2 ∧ H.card ≤ t) →
      (0 < r ∧ (r : ℝ) ≤ price T (fun p => if p ∈ H then 0 else 1) T.labels ∧
        ∀ S ⊂ T.labels, price T (fun p => if p ∈ H then 0 else 1) S < r) →
      T.labels.card ≤ 4*r + 2*t) ∧
    ∃ (T : Tanglegram) (H : Finset (Finset Nat)),
      (H ⊆ T.labels.powersetCard 2 ∧ H.card ≤ t) ∧
      (0 < r ∧ (r : ℝ) ≤ price T (fun p => if p ∈ H then 0 else 1) T.labels ∧
        ∀ S ⊂ T.labels, price T (fun p => if p ∈ H then 0 else 1) S < r) ∧
      T.labels.card = 4*r + 2*t :=
  exactMaximumWithHoles r t hr

example (T : Tanglegram) (r : Nat) (h : r ≤ T.crossingNumber) :
    ∃ S ⊆ T.labels, S.card ≤ 4 * r ∧ r ≤ Critical.crossingNumberOn T S :=
  linear_witness T r h

example (T : Tanglegram) (v : Finset Nat → Nat) (H : Finset (Finset Nat)) (t r : Nat)
    (holes : H ⊆ T.labels.powersetCard 2 ∧ H.card ≤ t)
    (pos : ∀ p ∈ T.labels.powersetCard 2, p ∉ H → 0 < v p)
    (hr : (r : ℝ) ≤ price T (fun p => (v p : ℝ)) T.labels) :
    ∃ S ⊆ T.labels, S.card ≤ 4 * r + 2 * t ∧
      (r : ℝ) ≤ price T (fun p => (v p : ℝ)) S :=
  integer_witness T v H t holes pos r hr

#print axioms FourLeaf.fourLeafPrinciple
#print axioms FourLeaf.weighted_extension
#print axioms FourLeaf.price_eq_of_prune
#print axioms FourLeaf.unit_price
#print axioms FourLeaf.protection_local
#print axioms FourLeaf.exists_goodPair
#print axioms FourLeaf.Interaction.clade_bridge
#print axioms FourLeaf.Interaction.pairInteraction
#print axioms FourLeaf.hasFourLeafExtension
#print axioms FourLeaf.linear_witness
#print axioms FourLeaf.pruned_witness
#print axioms FourLeaf.unit_critical_iff
#print axioms FourLeaf.exactMaximum
#print axioms FourLeaf.integer_witness
#print axioms FourLeaf.integer_critical_bound
#print axioms FourLeaf.exists_ladder
#print axioms FourLeaf.exists_withHoles
#print axioms FourLeaf.exactMaximumWithHoles

#print axioms FourLeaf.Seven.seven_leaf_regression
