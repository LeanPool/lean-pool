/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.Geometry

/-! # Transversality of the incoming saddle face

Source: §2.4, lines 253–280, the corrected stable-to-unstable passage.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage.OpenIncoming
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The signed incoming face is transverse to the physical field at its nominal center.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–280;
PROOF_ROUTE Section 2 items 4–5.
Proof: the chart and its smooth inverse have mutually inverse differentials at (u,0).
The face tangent is the image of (0,1), while the field is the image of (-u*A,0).
Since u and A are positive, these coordinate vectors are independent. Injectivity of
the chart differential preserves independence. In real pair coordinates, a zero
2-by-2 determinant would produce a nontrivial linear relation, a contradiction.
-/
theorem incomingFaceTransverse {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : Geometry D₀) (k : Edge s) :
    let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    let o : ℝ → ℝ × ℝ := fun y ↦ E (G.H k 0 (G.u k, y))
    let w := E (parameterField d T 0 (G.H k 0 (G.u k, 0)))
    (deriv o 0).1 * w.2 - (deriv o 0).2 * w.1 ≠ 0 := by
  dsimp only
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let H := G.H k 0
  let B := Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  let z : ℝ × ℝ := (G.u k, 0)
  obtain ⟨hu, hv, hs, hbox, hH, hHi, _, _, hfield, _⟩ := G.charts k
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hz : z ∈ B := ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩,
    ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩⟩
  have hsub : B ⊆ H.source := (hbox 0 G.zero_mem).1
  have hHs : ContDiffOn ℝ ∞ H B := hH.comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨G.zero_mem, hx⟩)
  have hHis : ContDiffOn ℝ ∞ H.symm (H '' B) := hHi.comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ ⟨G.zero_mem, hx⟩)
  have hd := (hHs.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)
  have hdi := (hHis.contDiffAt ((H.isOpen_image_of_subset_source hB hsub).mem_nhds
    (mem_image_of_mem H hz))).differentiableAt (by simp)
  have hid : HasFDerivAt (fun x : ℝ × ℝ ↦ x)
      ((fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z)) z := by
    apply (hdi.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [hB.mem_nhds hz] with x hx
    exact (H.left_inv (hsub hx)).symm
  have hlin := hid.unique (hasFDerivAt_id z)
  have hinj : Function.Injective (fderiv ℝ H z) := by
    intro x y hxy
    have he := congrArg (fderiv ℝ H.symm (H z)) hxy
    have hx := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L x) hlin
    have hy := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L y) hlin
    exact hx.symm.trans (he.trans hy)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := E.toContinuousLinearMap.comp (fderiv ℝ H z)
  have hL : Function.Injective L := E.injective.comp hinj
  let c := -G.u k * G.A k 0 z
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu.ne')
    (ne_of_gt (hs.trans_le ((hfield 0 G.zero_mem).2 z hz).1))
  have ho : deriv (fun y ↦ E (H (G.u k, y))) 0 = L (0, 1) := by
    exact (E.hasFDerivAt.comp_hasDerivAt 0 (hd.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (G.u k)).prodMk (hasDerivAt_id 0)))).deriv
  have hw : E (parameterField d T 0 (H z)) = L (c, 0) := by
    have he := ((hfield 0 G.zero_mem).2 z hz).2.2
    simpa only [z, zero_mul, c, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using (congrArg E he).symm
  change (deriv (fun y ↦ E (H (G.u k, y))) 0).1 *
      (E (parameterField d T 0 (H z))).2 -
    (deriv (fun y ↦ E (H (G.u k, y))) 0).2 *
      (E (parameterField d T 0 (H z))).1 ≠ 0
  rw [ho, hw]
  let v := L (0, 1)
  let w := L (c, 0)
  change v.1 * w.2 - v.2 * w.1 ≠ 0
  intro hdet
  have hrel (a b : ℝ) (he : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
    have hp : a • ((0 : ℝ), (1 : ℝ)) + b • (c, (0 : ℝ)) = 0 := hL (by
      simpa only [map_add, map_smul, map_zero] using he)
    have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add,
      Prod.fst_zero] at hx
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero,
      Prod.snd_zero] at hy
    exact ⟨hy, (mul_eq_zero.mp hx).resolve_right hc⟩
  have h1 := hrel w.1 (-v.1) (by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
      Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul] <;> nlinarith)
  have h2 := hrel w.2 (-v.2) (by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
      Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul] <;> nlinarith)
  have hvzero : v = 0 := Prod.ext (neg_eq_zero.mp h1.2) (neg_eq_zero.mp h2.2)
  have he : ((0 : ℝ), (1 : ℝ)) = 0 := hL (by simpa only [map_zero] using hvzero)
  exact one_ne_zero (congrArg Prod.snd he)

end Hilbert16.HostCyclicPassage.OpenIncoming
