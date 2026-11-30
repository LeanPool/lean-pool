/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Smooth changes between regular coordinates on the same planar arc

Source: §2.3, lines 243–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The source compares measures in two coordinates on one edge; this module supplies
its regular coordinate transition without using any ODE or measure hypotheses.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- Two injective regular parametrizations of the same open planar arc differ by a smooth
bijection of the open unit interval, with nonzero derivative. Orientation may be reversed.

Source: §2.3, lines 243–249, expansion of the implicit coordinate comparison.
Proof: define phi by the unique g-preimage of f(r) in the open interval. Injectivity and
equality of open images make it bijective. The restriction of g to the compact closed
interval is an embedding, so its inverse, and hence phi, is continuous. At each interior
point choose a nonzero coordinate of g's derivative. The scalar inverse function theorem
makes phi locally the smooth inverse of this coordinate composed with the corresponding
coordinate of f. Finally differentiate f = g composed with phi. If phi's derivative were
zero, f's derivative would vanish, contrary to regularity. No endpoint density is involved.
-/
theorem regular_arc_reparametrization {f g : ℝ → (Fin 2 → ℝ)}
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f r)
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g r)
    (hfi : InjOn f (Icc (0 : ℝ) 1)) (hgi : InjOn g (Icc (0 : ℝ) 1))
    (hfr : ∀ r ∈ Icc (0 : ℝ) 1, deriv f r ≠ 0)
    (hgr : ∀ r ∈ Icc (0 : ℝ) 1, deriv g r ≠ 0)
    (himage : f '' Ioo (0 : ℝ) 1 = g '' Ioo (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo 0 1) ∧
      BijOn φ (Ioo 0 1) (Ioo 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, deriv φ r ≠ 0) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, f r = g (φ r) := by
  classical
  let φ : ℝ → ℝ := fun r ↦ Function.invFunOn g (Ioo 0 1) (f r)
  have hpre (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∃ t ∈ Ioo (0 : ℝ) 1, g t = f r := by
    rw [← mem_image, ← himage]
    exact mem_image_of_mem f hr
  have hmem (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : φ r ∈ Ioo (0 : ℝ) 1 :=
    Function.invFunOn_mem (hpre r hr)
  have heq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : f r = g (φ r) :=
    (Function.invFunOn_eq (hpre r hr)).symm
  have hbij : BijOn φ (Ioo 0 1) (Ioo 0 1) := by
    refine ⟨hmem, ?_, ?_⟩
    · intro r hr t ht h
      exact hfi (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht)
        ((heq r hr).trans ((congrArg g h).trans (heq t ht).symm))
    · intro t ht
      have ht' : g t ∈ f '' Ioo (0 : ℝ) 1 := by
        rw [himage]
        exact mem_image_of_mem g ht
      obtain ⟨r, hr, hrt⟩ := ht'
      refine ⟨r, hr, ?_⟩
      exact hgi (Ioo_subset_Icc_self (hmem r hr)) (Ioo_subset_Icc_self ht)
        ((heq r hr).symm.trans hrt)
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun r hr ↦ (hg r hr).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Ioo (0 : ℝ) 1) :=
    fun r hr ↦ (hf r (Ioo_subset_Icc_self hr)).continuousAt.continuousWithinAt
  have hgemb := hgc.domRestrict.isClosedEmbedding hgi.injective
  let p : Ioo (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun r ↦ ⟨φ r, Ioo_subset_Icc_self (hmem r r.property)⟩
  have hp : Continuous p := by
    apply hgemb.isEmbedding.continuous_iff.mpr
    convert hfc.domRestrict using 1
    funext r
    exact (heq r r.property).symm
  have hφc : ContinuousOn φ (Ioo (0 : ℝ) 1) := by
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hp)
  have hφs : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ φ r := by
    intro r hr
    have hgs := hg (φ r) (Ioo_subset_Icc_self (hmem r hr))
    have hgd := hgs.differentiableAt (by simp)
    obtain ⟨i, hi⟩ : ∃ i, deriv g (φ r) i ≠ 0 := by
      by_contra! h
      exact hgr (φ r) (Ioo_subset_Icc_self (hmem r hr)) (funext h)
    let G : ℝ → ℝ := fun t ↦ g t i
    have hG : ContDiffAt ℝ ∞ G (φ r) := (contDiffAt_pi.mp hgs) i
    let pr : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hGd : HasDerivAt G (deriv g (φ r) i) (φ r) :=
      pr.hasFDerivAt.comp_hasDerivAt (φ r) hgd.hasDerivAt
    let A := hGd.hasFDerivAt_equiv hi
    let ψ := hG.localInverse A (by simp)
    have hψ : ContDiffAt ℝ ∞ ψ (G (φ r)) := hG.to_localInverse A (by simp)
    have hleft : ∀ᶠ t in 𝓝 (φ r), ψ (G t) = t :=
      (hG.hasStrictFDerivAt A (by simp)).eventually_left_inverse
    have hφat : ContinuousAt φ r := (hφc r hr).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hlocal : (fun t ↦ ψ (f t i)) =ᶠ[𝓝 r] φ := by
      filter_upwards [hφat.eventually hleft, isOpen_Ioo.mem_nhds hr] with t ht htI
      simpa only [heq t htI] using ht
    have hfproj : ContDiffAt ℝ ∞ (fun t ↦ f t i) r :=
      (contDiffAt_pi.mp (hf r (Ioo_subset_Icc_self hr))) i
    have hbase : f r i = G (φ r) := congrFun (heq r hr) i
    rw [← hbase] at hψ
    exact (hψ.comp r hfproj).congr_of_eventuallyEq hlocal.symm
  refine ⟨φ, fun r hr ↦ (hφs r hr).contDiffWithinAt, hbij, ?_, heq⟩
  intro r hr hz
  have hgd := (hg (φ r) (Ioo_subset_Icc_self (hmem r hr))).differentiableAt (by simp)
  have hpd := (hφs r hr).differentiableAt (by simp)
  have hcomp := hgd.hasDerivAt.scomp r hpd.hasDerivAt
  have hlocal : f =ᶠ[𝓝 r] (fun t ↦ g (φ t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using heq t ht
  have hfder := hcomp.congr_of_eventuallyEq hlocal
  apply hfr r (Ioo_subset_Icc_self hr)
  rw [hfder.deriv, hz, zero_smul]

end Hilbert16
