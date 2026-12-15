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
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts

/-! # Exact source-field saddle charts in the target plane

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This adapter retains both confinement characterizations needed to identify the nominal
incident edges. Selecting positive half-axes and identifying the inner quadrant are separate.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- At any source corner, the actual parameter field admits smooth factorized charts
with its prescribed forward ratio, in the original parameter space and frozen plane.

Source: §2.4, lines 265–280, the chart step of the omitted cyclic neighborhood construction.
DAG: G11B_HostNominalSaddleChart.
Proof: restrict the supplied parameter neighborhood to the open strip where the last
ratio stays positive. Use a finite basis to identify the parameter space with a finite
real coordinate space, and the fixed pair/Plane linear equivalence for the state. The
source vertex jet gives a fixed equilibrium for every parameter. The source saddle
theorem supplies positive rates and an inverse diagonalizing frame. Apply
parameter_saddle_charts to this transported field. At each parameter its rate-uniqueness
clause compares the returned rates with the source rates, proving the exact ratio.
Set A=mu-f and B=lambda+g. Transport the forward chart, inverse chart, conjugacy and
both confinement clauses back through the fixed linear maps. The scalar half-orbits
and their exponential bounds are retained, with their physical derivatives and limits
transported by the same state equivalence. No sign choice or recutting is made here. -/
theorem hostNominalSaddleChart {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (D₀ : HostSectionGaps.Data d T) (k : Edge s) :
    Nonempty (HostNominalSaddleChartData D₀ k) := by
  obtain ⟨E⟩ : Nonempty ((Parameters s) ≃L[ℝ]
      (Fin (Module.finrank ℝ (Parameters s)) → ℝ)) :=
    ⟨(Module.finBasis ℝ (Parameters s)).equivFun.toContinuousLinearEquiv⟩
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let U := D₀.parameters ∩ {p : Parameters s | |p.2| < ratioRadius d}
  have hU : IsOpen U := (D₀.localData k).parameters_open.inter
    (isOpen_lt (continuous_snd.abs) continuous_const)
  have h0 : (0 : Parameters s) ∈ U :=
    ⟨(D₀.localData k).zero_mem, by
      simpa [ratioRadius] using half_pos (d.ratio_pos (last s))⟩
  let X : (Fin (Module.finrank ℝ (Parameters s)) → ℝ) → (ℝ × ℝ) → ℝ × ℝ :=
    fun p z ↦ C.symm (parameterField d T (E.symm p) (C z))
  have hX : ContDiff ℝ ∞
      (fun z : (Fin (Module.finrank ℝ (Parameters s)) → ℝ) × (ℝ × ℝ) ↦ X z.1 z.2) := by
    dsimp only [X]
    have hh := C.symm.contDiff.comp ((parameterField_contDiff d T).comp
      ((E.symm.contDiff.comp contDiff_fst).prodMk (C.contDiff.comp contDiff_snd)))
    simpa only [Function.comp_def] using hh
  have hpair (p) : X p = InvariantSaddles.pairValue
      (polynomialField d T (E.symm p).1 (E.symm p).2) := rfl
  have hsaddle (p) (hp : E.symm p ∈ U) :=
    (hostSaddleConnections d T hT (E.symm p).2 hp.2).1 (E.symm p).1 k
  have hdiag (p) (hp : E.symm p ∈ U) :
      ∃ (mu lam : ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
        0 < mu ∧ 0 < lam ∧ mu / lam = perturbedRatio d (E.symm p).2 k ∧
        ∀ z, fderiv ℝ (X p) (d.labeling.geometry.vertex k) (L z) =
          L (-mu * z.1, lam * z.2) := by
    obtain ⟨_, mu, lam, P, hm, hl, hr, hd⟩ := hsaddle p hp
    refine ⟨mu, lam, P.symm, hm, hl, hr, fun z ↦ ?_⟩
    apply P.injective
    rw [hpair, hd, P.apply_symm_apply, P.apply_symm_apply]
  obtain ⟨mu₀, lam₀, L₀, hm₀, hl₀, _, hd₀⟩ := hdiag 0 (by simpa using h0)
  obtain ⟨V, r, radius, c, mu, lam, J, f, g, hchart⟩ := parameter_saddle_charts
    (E.symm ⁻¹' U) (hU.preimage E.symm.continuous) 0 (by simpa using h0)
    univ isOpen_univ X hX.contDiffOn (fun _ ↦ d.labeling.geometry.vertex k)
    contDiffOn_const (by simp)
    (fun p hp ↦ by rw [hpair]; exact (hsaddle p hp).1)
    ⟨mu₀, lam₀, hm₀, hl₀, L₀, hd₀⟩
  dsimp only at hchart
  obtain ⟨hV, h0V, hVU, hr, hPV, hradius, hc, hmu, hlam, hpos, hsource,
    hdomain, hJ, hinv, hf, hg, hfg0, hbound, hconj, hframe, huniq,
    hbounds, hstable, hunstable, hforward, hbackward, hsections⟩ := hchart
  let W := E ⁻¹' V
  let box := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  let H := fun p : Parameters s ↦ (J (E p)).trans C.toHomeomorph.toOpenPartialHomeomorph
  let A := fun p z ↦ mu (E p) - f (E p) z
  let B := fun p z ↦ lam (E p) + g (E p) z
  have hW (p : Parameters s) (hp : p ∈ W) : E p ∈ V := hp
  have htransport : ContDiff ℝ ∞
      (fun z : Parameters s × (ℝ × ℝ) ↦ (E z.1, z.2)) :=
    (E.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hH (p : Parameters s) (z : ℝ × ℝ) : H p z = C (J (E p) z) := rfl
  have hiH (p : Parameters s) (z : Plane) : (H p).symm z = (J (E p)).symm (C.symm z) :=
    rfl
  have hJslice (p : Parameters s) (hp : p ∈ W) (z : ℝ × ℝ) (hz : z ∈ box) :
      HasFDerivAt (J (E p)) (fderiv ℝ (J (E p)) z) z := by
    have hh := (hJ.contDiffAt (x := (E p, z))
      ((hV.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hp, hz⟩)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  refine ⟨⟨W, radius, c, H, A, B, hV.preimage E.continuous,
    by simpa [W] using h0V,
    (fun p hp ↦ by simpa using (hVU hp).1), hradius, hc, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    refine ⟨fun z hz ↦ ⟨(hsource _ hp).1 hz, mem_univ _⟩, ?_⟩
    rw [hH, (hsource _ hp).2]
    rfl
  · exact C.contDiff.comp_contDiffOn (hJ.comp htransport.contDiffOn
      (fun z hz ↦ ⟨hz.1, hz.2⟩))
  · apply hinv.comp
      (((E.contDiff.comp contDiff_fst).prodMk
        (C.symm.contDiff.comp contDiff_snd)).contDiffOn)
    rintro z ⟨hp, w, hw, heq⟩
    refine ⟨hp, w, hw, ?_⟩
    change J (E z.1) w = C.symm z.2
    rw [← heq, hH, C.symm_apply_apply]
  · exact ((hmu.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1)).sub hf).comp
      htransport.contDiffOn (fun z hz ↦ ⟨hz.1, hz.2⟩)
  · exact ((hlam.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1)).add hg).comp
      htransport.contDiffOn (fun z hz ↦ ⟨hz.1, hz.2⟩)
  · intro p hp
    constructor
    · obtain ⟨mu', lam', L, hm', hl', hratio, hL⟩ := hdiag (E p) (hVU hp)
      obtain ⟨hmu', hlam'⟩ := huniq (E p) hp mu' lam' hm' hl' L hL
      simpa only [A, B, (hfg0 _ hp).1, (hfg0 _ hp).2, sub_zero, add_zero,
        ← hmu', ← hlam', E.symm_apply_apply] using hratio
    · intro z hz
      refine ⟨(hbound _ hp z hz).1, (hbound _ hp z hz).2, ?_⟩
      change (fderiv ℝ (C ∘ J (E p)) z) _ = _
      rw [(C.hasFDerivAt.comp z (hJslice p hp z hz)).fderiv]
      change C (fderiv ℝ (J (E p)) z (-z.1 * A p z, z.2 * B p z)) = _
      have hsign : -z.1 * A p z = z.1 * (-mu (E p) + f (E p) z) := by
        dsimp only [A]; ring
      rw [hsign, hconj _ hp z hz]
      change C (C.symm (parameterField d T (E.symm (E p)) (H p z))) = _
      rw [C.apply_symm_apply, E.symm_apply_apply]
  · intro p hp a ha
    obtain ⟨u, hu0, hu, hlim⟩ := hstable (E p) hp a ha
    refine ⟨u, hu0, ?_, ?_⟩
    · intro t ht
      obtain ⟨hut, hud, hpath, hest⟩ := hu t ht
      refine ⟨hut, ?_, ?_, hest⟩
      · convert hud using 1
        dsimp only [A]
        ring
      · simpa only [hH, X, Function.comp_def, ContinuousLinearEquiv.coe_coe,
          C.apply_symm_apply, E.symm_apply_apply] using
          C.hasFDerivAt.comp_hasDerivAt t hpath
    · exact C.continuous.continuousAt.tendsto.comp hlim
  · intro p hp a ha
    obtain ⟨v, hv0, hv, hlim⟩ := hunstable (E p) hp a ha
    refine ⟨v, hv0, ?_, ?_⟩
    · intro t ht
      obtain ⟨hvt, hvd, hpath, hest⟩ := hv t ht
      refine ⟨hvt, hvd, ?_, hest⟩
      simpa only [hH, X, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        C.apply_symm_apply, E.symm_apply_apply] using
        C.hasFDerivAt.comp_hasDerivAt t hpath
    · exact C.continuous.continuousAt.tendsto.comp hlim
  · intro p hp path hpath
    apply hforward (E p) hp (fun t ↦ C.symm (path t))
    intro t ht
    obtain ⟨⟨z, hz, heq⟩, hd⟩ := hpath t ht
    refine ⟨⟨z, hz, ?_⟩, ?_⟩
    · rw [← heq, hH, C.symm_apply_apply]
    · simpa only [X, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        C.apply_symm_apply, E.symm_apply_apply] using
        C.symm.hasFDerivAt.comp_hasDerivAt t hd
  · intro p hp path hpath
    apply hbackward (E p) hp (fun t ↦ C.symm (path t))
    intro t ht
    obtain ⟨⟨z, hz, heq⟩, hd⟩ := hpath t ht
    refine ⟨⟨z, hz, ?_⟩, ?_⟩
    · rw [← heq, hH, C.symm_apply_apply]
    · simpa only [X, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        C.apply_symm_apply, E.symm_apply_apply] using
        C.symm.hasFDerivAt.comp_hasDerivAt t hd

end Hilbert16.HostCyclicPassage
