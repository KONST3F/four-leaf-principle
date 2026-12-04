import FourLeaf.ProtectionPanels
import FourLeaf.ProtectionFrame
import FourLeaf.ProtectionGroups

/-! # Locality of protection

A fixed set of old labels is always retained. If every choice of up to four
additional labels can be protected on the corresponding restriction, all the
additional labels can be protected together. No hypothesis about clean labels,
the old minimum, or the choice of a common order is required.
-/

namespace FourLeaf

open Tanglegrams Protection

private noncomputable def actualTraces : Traces where
  view := Frame.hierarchy
  fits := Frame.fits_iff
  lifts := Frame.lifts
  pair := Frame.pair

/-- If simultaneous protection fails, it fails with at most four marked
labels, keeping every old label. -/
theorem protection_local (T : Tanglegram) (W J : Finset ℕ)
    (hW : W ⊆ T.labels) (hJ : J ⊆ T.labels) (hd : Disjoint W J)
    (h : ∀ I ⊆ J, I.card ≤ 4 → Protectable T W I) : Protectable T W J := by
  rcases W.eq_empty_or_nonempty with rfl | nw
  · exact actualTraces.marks_only hJ
      (fun I sub => protectable_empty_iff T I (sub.trans hJ)) h
  obtain ⟨g, hg⟩ := (show ∃ g, g ∈ W from nw)
  have ng := Finset.disjoint_left.mp hd hg
  obtain ⟨r, localPanels, assemble⟩ := panels_iff T W J hW hJ hd ⟨g, hg⟩ g ng
  apply assemble
  apply actualTraces.panels_local (ng := ng) (r := r) hW hJ hd
  exact fun I sub small => localPanels I sub (h I sub small)

end FourLeaf
