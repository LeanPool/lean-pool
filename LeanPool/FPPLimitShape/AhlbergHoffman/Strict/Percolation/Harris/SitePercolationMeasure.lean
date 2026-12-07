/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/SitePercolationMeasure.lean, used under the Apache License
2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PercolationEvents

/-!
# Site configurations: relabelling sites along a bijection

`SiteConfig.relabel e` relabels site configurations along a bijection `e : V ≃ W`, `ω ↦ e '' ω`, as
a measurable equivalence. It gives the translation and reflection invariance of site percolation on
`ℤ^d`, and `BondPercolationSymmetry.lean` uses it for bond configurations.

References: G. Grimmett, *Percolation* (1999), §1.6 (site models).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Measure unitInterval
open scoped ENNReal

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

variable {V : Type*}

/-! ### The Bernoulli law on `Prop` and the product formula -/

/-! ### Lattice symmetries: relabelling sites along a bijection -/

section Relabel

variable {W : Type*}

/-- Relabelling of site configurations along a bijection `e : V ≃ W`, `ω ↦ e '' ω`, as a
measurable equivalence (each coordinate `w ∈ e '' ω ↔ e⁻¹ w ∈ ω` is measurable). Used for
the translation and reflection invariance of site percolation on `ℤ^d`. [cite:
GrimmettPercolation1999, §1.6] -/
def SiteConfig.relabel (e : V ≃ W) : SiteConfig V ≃ᵐ SiteConfig W where
  toEquiv := Equiv.setCongr e
  measurable_toFun := by
    refine measurable_set_iff.2 fun w => ?_
    have : (fun ω : Set V => w ∈ Equiv.setCongr e ω) = fun ω => e.symm w ∈ ω := by
      ext ω
      change w ∈ e '' ω ↔ _
      rw [Equiv.image_eq_preimage_symm]; rfl
    rw [this]; exact measurable_set_mem _
  measurable_invFun := by
    refine measurable_set_iff.2 fun v => ?_
    have : (fun ω : Set W => v ∈ (Equiv.setCongr e).symm ω) = fun ω => e v ∈ ω := by
      ext ω
      change v ∈ e.symm '' ω ↔ _
      rw [Equiv.image_eq_preimage_symm]; rfl
    rw [this]; exact measurable_set_mem _

/-- `relabel e ω = e '' ω`. [cite: GrimmettPercolation1999, §1.6] -/
@[simp] theorem SiteConfig.relabel_apply (e : V ≃ W) (ω : SiteConfig V) :
    SiteConfig.relabel e ω = e '' ω := rfl

/-- `w ∈ relabel e ω ↔ e⁻¹ w ∈ ω`. [cite: GrimmettPercolation1999, §1.6] -/
theorem SiteConfig.mem_relabel_iff (e : V ≃ W) (ω : SiteConfig V) (w : W) :
    w ∈ SiteConfig.relabel e ω ↔ e.symm w ∈ ω := by
  rw [SiteConfig.relabel_apply, Equiv.image_eq_preimage_symm]; rfl

end Relabel

end AhlbergHoffman.Strict.Percolation
