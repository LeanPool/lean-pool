/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Analysis.PlaneDetInjective

/-! # Transversality of fixed faces in a nominal saddle chart
Source: manuscript §2.4, lines 253–274. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- The two fixed faces of the supplied nominal chart are smooth, injective and
transverse to the original field. Differentiate the chart inverse identity to obtain
an injective state derivative, then transport the nonzero normal component of the
factorized saddle field. Source: manuscript §2.4, lines 253–274.
DAG: G11_NominalSaddleChartSections. -/
theorem nominalSaddleChartSections {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} {k : Edge s} (C : HostNominalSaddleChartData D k)
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius) :
    ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ C.H z.1 (u, z.2))
      (C.W ×ˢ Ioo (-C.radius) C.radius) ∧
    ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ C.H z.1 (z.2, v))
      (C.W ×ˢ Ioo (-C.radius) C.radius) ∧
    (∀ p ∈ C.W, InjOn (fun x ↦ C.H p (u, x)) (Ioo (-C.radius) C.radius)) ∧
    (∀ p ∈ C.W, InjOn (fun x ↦ C.H p (x, v)) (Ioo (-C.radius) C.radius)) ∧
    (∀ p ∈ C.W,
      deriv (fun x ↦ C.H p (u, x)) 0 0 * parameterField d T p (C.H p (u, 0)) 1 -
      deriv (fun x ↦ C.H p (u, x)) 0 1 * parameterField d T p (C.H p (u, 0)) 0 ≠ 0) ∧
    (∀ p ∈ C.W,
      deriv (fun x ↦ C.H p (x, v)) 0 0 * parameterField d T p (C.H p (0, v)) 1 -
      deriv (fun x ↦ C.H p (x, v)) 0 1 * parameterField d T p (C.H p (0, v)) 0 ≠ 0) := by
  obtain ⟨hW, h0W, hWD, hr, hc, hsource, hH, hI, hA, hB, hfield, hrest⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hbox : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hu' : u ∈ Ioo (-C.radius) C.radius := ⟨by linarith [hu.1], hu.2⟩
  have hv' : v ∈ Ioo (-C.radius) C.radius := ⟨by linarith [hv.1], hv.2⟩
  have hz : (0 : ℝ) ∈ Ioo (-C.radius) C.radius := ⟨neg_neg_of_pos hr, hr⟩
  have hd (p : Parameters s) (hp : p ∈ C.W) (z : ℝ × ℝ) (hz : z ∈ box) :
      HasFDerivAt (C.H p) (fderiv ℝ (C.H p) z) z := by
    exact (((hH.contDiffAt ((hW.prod hbox).mem_nhds ⟨hp, hz⟩)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  have hinj (p : Parameters s) (hp : p ∈ C.W) (z : ℝ × ℝ) (hz : z ∈ box) :
      Function.Injective (fderiv ℝ (C.H p) z) := by
    have hi : ContDiffOn ℝ ∞ (C.H p).symm (C.H p '' box) :=
      hI.comp (contDiffOn_const.prodMk contDiffOn_id) (fun w hw ↦ ⟨hp, hw⟩)
    have hi' := ((hi.contDiffAt (((C.H p).isOpen_image_of_subset_source hbox
      (hsource p hp).1).mem_nhds ⟨z, hz, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
    have heq : (fun w ↦ (C.H p).symm (C.H p w)) =ᶠ[nhds z] id := by
      filter_upwards [hbox.mem_nhds hz] with w hw
      exact (C.H p).left_inv ((hsource p hp).1 hw)
    have hid := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq heq
    have hcomp := (hi'.comp z (hd p hp z hz)).unique hid
    have hleft (w : ℝ × ℝ) :
        fderiv ℝ (C.H p).symm (C.H p z) (fderiv ℝ (C.H p) z w) = w :=
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L w) hcomp
    exact Function.LeftInverse.injective hleft
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hH.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
      (fun z hz ↦ ⟨hz.1, hu', hz.2⟩)
  · exact hH.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun z hz ↦ ⟨hz.1, hz.2, hv'⟩)
  · intro p hp x hx y hy heq
    exact congrArg Prod.snd ((C.H p).injOn ((hsource p hp).1 ⟨hu', hx⟩)
      ((hsource p hp).1 ⟨hu', hy⟩) heq)
  · intro p hp x hx y hy heq
    exact congrArg Prod.fst ((C.H p).injOn ((hsource p hp).1 ⟨hx, hv'⟩)
      ((hsource p hp).1 ⟨hy, hv'⟩) heq)
  · intro p hp
    have hdface : deriv (fun x ↦ C.H p (u, x)) 0 =
        fderiv ℝ (C.H p) (u, 0) (0, 1) := by
      exact ((hd p hp (u, 0) ⟨hu', hz⟩).comp_hasDerivAt 0
        ((hasDerivAt_const 0 u).prodMk (hasDerivAt_id 0))).deriv
    have hf := (hfield p hp).2 (u, 0) ⟨hu', hz⟩
    rw [hdface, ← hf.2.2]
    apply planeDet_ne_zero_of_injective _ (hinj p hp (u, 0) ⟨hu', hz⟩)
    dsimp only
    have hAp : 0 < C.A p (u, 0) := hc.trans_le hf.1
    simpa using mul_ne_zero hu.1.ne' hAp.ne'
  · intro p hp
    have hdface : deriv (fun x ↦ C.H p (x, v)) 0 =
        fderiv ℝ (C.H p) (0, v) (1, 0) := by
      exact ((hd p hp (0, v) ⟨hz, hv'⟩).comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 v))).deriv
    have hf := (hfield p hp).2 (0, v) ⟨hz, hv'⟩
    rw [hdface, ← hf.2.2]
    apply planeDet_ne_zero_of_injective _ (hinj p hp (0, v) ⟨hz, hv'⟩)
    dsimp only
    have hBp : 0 < C.B p (0, v) := hc.trans_le hf.2.1
    simpa using mul_ne_zero hv.1.ne' hBp.ne'

end Hilbert16
