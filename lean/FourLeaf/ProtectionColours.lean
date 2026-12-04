import FourLeaf.ProtectionMerge

/-! Three nonconstant binary partitions have a simultaneously separated pair
whenever their restrictions to triples admit compatible orders. -/

namespace FourLeaf.Protection

variable {V X : Finset ℕ}

/-- The colours of a partition are the two children of a spanning fork. -/
def Varies (V : Finset ℕ) (f : ℕ → Bool) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V, f a ≠ f b

def Respects (S : Finset ℕ) (p : OrderBits) (f : ℕ → Bool) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    f a = f b → f b ≠ f c → p a c = p b c

theorem Varies.other {f : ℕ → Bool} (h : Varies V f) (x : ℕ) :
    ∃ y ∈ V, f x ≠ f y := by
  obtain ⟨a, ha, b, hb, ne⟩ := h
  by_cases e : f x = f a
  · exact ⟨b, hb, e.symm ▸ ne⟩
  · exact ⟨a, ha, e⟩

theorem Varies.two {f g : ℕ → Bool} (hf : Varies V f) (hg : Varies V g) :
    ∃ a ∈ V, ∃ b ∈ V, f a ≠ f b ∧ g a ≠ g b := by
  obtain ⟨a, ha, b, hb, ne⟩ := hf
  by_cases h : g a = g b
  · obtain ⟨c, hc, nc⟩ := hg.other a
    by_cases e : f a = f c
    · exact ⟨b, hb, c, hc, fun eq => ne (e.trans eq.symm), h ▸ nc⟩
    · exact ⟨a, ha, c, hc, e, nc⟩
  · exact ⟨a, ha, b, hb, ne, h⟩

private theorem two_values {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem incompatible {f g h : ℕ → Bool} {p : OrderBits}
    (sk : Skew X p) (F : Respects X p f) (G : Respects X p g) (H : Respects X p h)
    {a b c : ℕ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (fab : f a ≠ f b) (fac : f a = f c) (gab : g a ≠ g b) (gbc : g b = g c)
    (hab : h a = h b) (hac : h a ≠ h c) : False := by
  have ab : a ≠ b := fun e => fab (congrArg f e)
  have ac : a ≠ c := fun e => hac (congrArg h e)
  have bc : b ≠ c := fun e => hac (hab.trans (congrArg h e))
  have l := F hc ha hb fac.symm fab
  have r := G hc hb ha gbc.symm gab.symm
  have m := H hb ha hc hab.symm hac
  rw [sk hc hb bc.symm, m, sk ha hc ac, r, sk hb ha ab.symm] at l
  cases e : p a b <;> simp [e] at l

theorem Varies.three {f g h : ℕ → Bool} (hf : Varies V f) (hg : Varies V g) (hh : Varies V h)
    (localFit : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∃ p, Skew {a, b, c} p ∧
      Respects {a, b, c} p f ∧ Respects {a, b, c} p g ∧ Respects {a, b, c} p h) :
    ∃ a ∈ V, ∃ b ∈ V, f a ≠ f b ∧ g a ≠ g b ∧ h a ≠ h b := by
  obtain ⟨a, ha, b, hb, fab, gab⟩ := hf.two hg
  by_cases hab : h a = h b
  · obtain ⟨c, hc, hac⟩ := hh.other a
    have hbc : h b ≠ h c := fun e => hac (hab.trans e)
    obtain ⟨p, sk, F, G, H⟩ := localFit a ha b hb c hc
    have am : a ∈ ({a, b, c} : Finset ℕ) := by simp
    have bm : b ∈ ({a, b, c} : Finset ℕ) := by simp
    have cm : c ∈ ({a, b, c} : Finset ℕ) := by simp
    by_cases fac : f a = f c
    · by_cases gbc : g b = g c
      · exact (incompatible sk F G H am bm cm fab fac gab gbc hab hac).elim
      · exact ⟨b, hb, c, hc, fun e => fab (fac.trans e.symm), gbc, hbc⟩
    · by_cases gac : g a = g c
      · exact (incompatible sk G F H am bm cm gab gac fab (two_values fab fac) hab hac).elim
      · exact ⟨a, ha, c, hc, fac, gac, hac⟩
  · exact ⟨a, ha, b, hb, fab, gab, hab⟩

namespace Hierarchy

variable (H : Hierarchy X)

def colour (v : ↥H.forks) (a : ℕ) := decide (a ∈ (H.active v).left)

theorem varies (v : ↥H.forks) (l : (V ∩ (H.active v).left).Nonempty)
    (r : (V ∩ (H.active v).right).Nonempty) : Varies V (H.colour v) := by
  obtain ⟨a, ha⟩ := l
  obtain ⟨b, hb⟩ := r
  obtain ⟨av, al⟩ := Finset.mem_inter.mp ha
  obtain ⟨bv, br⟩ := Finset.mem_inter.mp hb
  exact ⟨a, av, b, bv, by simp [colour, al, Finset.disjoint_left.mp (H.active v).disjoint.symm br]⟩

theorem varies_self (v : ↥H.forks) : Varies v.val (H.colour v) := by
  apply H.varies
  · simpa only [Finset.inter_eq_right.mpr (H.active v).left_sub] using (H.active v).left_nonempty
  · simpa only [Finset.inter_eq_right.mpr (H.active v).right_sub] using (H.active v).right_nonempty

theorem respects {S : Finset ℕ} {p : OrderBits} (v : ↥H.forks)
    (hp : H.Fits S p) (hs : S ⊆ v.val) : Respects S p (H.colour v) := by
  intro a ha b hb c hc he hn
  unfold colour at he hn
  by_cases bl : b ∈ (H.active v).left
  · have al : a ∈ (H.active v).left := by simpa [bl] using he
    have cl : c ∉ (H.active v).left := by simpa [bl] using hn
    exact hp.2 _ (H.active_kids v).1 ha al hb bl hc cl
  · have al : a ∉ (H.active v).left := by simpa [bl] using he
    have cl : c ∈ (H.active v).left := by simpa [bl] using hn
    exact hp.2 _ (H.active_kids v).2 ha (((H.active v).mem_iff.mp (hs ha)).resolve_left al)
      hb (((H.active v).mem_iff.mp (hs hb)).resolve_left bl) hc
      (Finset.disjoint_left.mp (H.active v).disjoint cl)

end Hierarchy
end FourLeaf.Protection
