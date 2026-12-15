/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Openness of the total image of a smooth family of coordinate charts
Source: manuscript §2.4, lines 253–280, the parameter-dependent saddle coordinates.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A smooth family of fiber diffeomorphisms has an open total image on each open
product contained in the fiber sources. Smoothness of the inverse is only needed
on each individual fiber image; openness of the total image is a conclusion.

Source: the inverse-chart argument of §2.4, expanded in G11_SeparatedSmoothFlightGerms.
Proof: differentiate both fiber inverse identities to obtain inverse state derivatives.
The derivative of (p,x) ↦ (p,H(p,x)) is block triangular with identity parameter block
and that invertible state block. Its explicit inverse sends (a,b) to
(a,B(b-J(a,0))). The inverse function theorem makes the total map locally open.
The images of these local neighborhoods cover the stated total image. -/
theorem smoothFiberImageOpen
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : Set P) (V : Set E) (hU : IsOpen U) (hV : IsOpen V)
    (H : P → OpenPartialHomeomorph E F)
    (hsource : ∀ p ∈ U, V ⊆ (H p).source)
    (hH : ContDiffOn ℝ ∞ (fun z : P × E ↦ H z.1 z.2) (U ×ˢ V))
    (hI : ∀ p ∈ U, ContDiffOn ℝ ∞ (H p).symm (H p '' V)) :
    IsOpen {z : P × F | z.1 ∈ U ∧ z.2 ∈ H z.1 '' V} := by
  let G : P × E → P × F := fun z ↦ (z.1, H z.1 z.2)
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ V) := contDiffOn_fst.prodMk hH
  have image_eq : G '' (U ×ˢ V) = {z : P × F | z.1 ∈ U ∧ z.2 ∈ H z.1 '' V} := by
    ext z
    constructor
    · rintro ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
      exact ⟨hp, x, hx, rfl⟩
    · rintro ⟨hp, x, hx, he⟩
      exact ⟨(z.1, x), ⟨hp, hx⟩, Prod.ext rfl he⟩
  rw [← image_eq, isOpen_iff_mem_nhds]
  rintro _ ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
  have hs := hsource p hp hx
  have hJ := (hH.contDiffAt ((hU.prod hV).mem_nhds ⟨hp, hx⟩)).differentiableAt
    (by simp)
  let J := fderiv ℝ (fun z : P × E ↦ H z.1 z.2) (p, x)
  have hd := hJ.hasFDerivAt.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
  let A := fderiv ℝ (H p) x
  have hA : HasFDerivAt (H p) A x := hd.differentiableAt.hasFDerivAt
  have hIV := (H p).isOpen_image_of_subset_source hV (hsource p hp)
  have hi := ((hI p hp).contDiffAt (hIV.mem_nhds ⟨x, hx, rfl⟩)).differentiableAt
    (by simp)
  let B := fderiv ℝ (H p).symm (H p x)
  have hB : HasFDerivAt (H p).symm B (H p x) := hi.hasFDerivAt
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E := by
    exact ((hB.comp x hA).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm ((H p).eventually_left_inverse hs))).unique (hasFDerivAt_id x)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ F := by
    have hA' : HasFDerivAt (H p) A ((H p).symm (H p x)) := by
      simpa only [(H p).left_inv hs] using hA
    exact ((hA'.comp (H p x) hB).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm ((H p).symm.eventually_left_inverse ((H p).map_source hs)))).unique
        (hasFDerivAt_id (H p x))
  have hJA (y : E) : J (0, y) = A y := by
    have he := hd.unique hA
    exact congrArg (fun L : E →L[ℝ] F ↦ L y) he
  have hsplit (a : P) (b : E) : J (a, b) = J (a, 0) + A b := by
    rw [← hJA b, ← map_add]
    simp
  let L : (P × E) →L[ℝ] (P × F) := (ContinuousLinearMap.fst ℝ P E).prod J
  have hL : Function.Bijective L := by
    constructor
    · intro a b he
      have hpab : a.1 = b.1 := congrArg (fun z : P × F ↦ z.1) he
      have hsab : A a.2 = A b.2 := by
        have := congrArg Prod.snd he
        change J a = J b at this
        change J (a.1, a.2) = J (b.1, b.2) at this
        rw [hsplit a.1 a.2, hsplit b.1 b.2, hpab] at this
        exact add_left_cancel this
      have hinj : Function.Injective A := by
        intro v w hvw
        have := congrArg B hvw
        simpa only [← ContinuousLinearMap.comp_apply, hBA,
          ContinuousLinearMap.id_apply] using this
      exact Prod.ext hpab (hinj hsab)
    · rintro ⟨a, b⟩
      refine ⟨(a, B (b - J (a, 0))), Prod.ext rfl ?_⟩
      change J (a, B (b - J (a, 0))) = b
      rw [hsplit, ← ContinuousLinearMap.comp_apply, hAB, ContinuousLinearMap.id_apply]
      exact add_sub_cancel _ _
  let e : (P × E) ≃L[ℝ] (P × F) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2)
  have hdG : HasFDerivAt G (e : (P × E) →L[ℝ] (P × F)) (p, x) :=
    hasFDerivAt_fst.prodMk hJ.hasFDerivAt
  have hg := hG.contDiffAt ((hU.prod hV).mem_nhds ⟨hp, hx⟩)
  have hstrict := hg.hasStrictFDerivAt hdG (by simp)
  rw [← hstrict.map_nhds_eq_of_equiv]
  change G ⁻¹' (G '' (U ×ˢ V)) ∈ 𝓝 (p, x)
  exact Filter.mem_of_superset ((hU.prod hV).mem_nhds ⟨hp, hx⟩)
    (fun z hz ↦ ⟨z, hz, rfl⟩)

end Hilbert16
