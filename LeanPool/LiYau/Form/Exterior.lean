/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Davies
public import LeanPool.LiYau.Oscillation
public import LeanPool.LiYau.Form.BilinearProduct

/-! # An exterior energy estimate for the heat equation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}

omit [CompleteSpace X]
omit [μ.IsOpenPosMeasure] in
theorem gamma_vanish (o : IsOpen U) {c : ℝ} (j : ∀ x ∈ U, χ x = c) :
    ∀ᵐ x ∂μ, x ∈ U → h.localGamma d χ x = 0 := by
  have q := h.localGamma_local d (f := χ) (g := fun _ => 0) (c := c) o
    (Eventually.of_forall fun x hx => by rw [j x hx,zero_add])
  filter_upwards [(ae_restrict_iff' o.measurableSet).mp q,h.localGamma_constant d 0] with x hx he hi
  exact (hx hi).trans he

include m in
theorem exterior_cut (l : LipschitzWith 1 χ) (b : ∀ x, |χ x| ≤ 1) (o : IsOpen U)
    (j : ∀ x ∈ U, χ x = 0) (r : ∀ x ∈ V, χ x = 1) (i : MeasurableSet V)
    (e : ⇑(D.j a) =ᵐ[μ] f) (c : Continuous f) :
    ∃ w : F, (⇑(D.j w) =ᵐ[μ] fun x => f x * (χ x)^2) ∧
      (∫ x in V, h.localGamma d f x ∂μ) ≤ 2*D.energy a w + 4*(∫ x in Uᶜ, (f x)^2 ∂μ) := by
  obtain ⟨L,hL,_⟩ := (h.intrinsic_compatible d m).multiplier h l b
  have a1 : ⇑(D.j (L (L a))) =ᵐ[μ] fun x => f x * (χ x)^2 := by
    filter_upwards [hL (L a),hL a,e] with x hx hy hz
    erw [hx,hy,hz]
    ring
  obtain ⟨ig,eg⟩ := h.localBilin_mass d e a1
  obtain ⟨iq,_⟩ := h.localGamma_energy d e
  have ip := (sq_L2 _ e).1
  have hf : D.LocalDomain univ f := .of_global e
  obtain ⟨hc,q⟩ := h.intrinsic_rademacher d m isOpen_univ l.lipschitzOnWith
  simp only [Measure.restrict_univ,NNReal.coe_one,one_pow] at q
  obtain ⟨hs,z⟩ := h.localBilin_square d hf hc l.continuous
  have y := (h.localBilin_product d hf hf hs c (l.continuous.pow 2)).2
  refine ⟨_,a1,?_⟩
  rw [← eg,← integral_indicator i,← integral_indicator o.measurableSet.compl,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (ig.const_mul 2) ((ip.indicator o.measurableSet.compl).const_mul 4)]
  apply integral_mono_ae (iq.indicator i) ((ig.const_mul _).add
    ((ip.indicator o.measurableSet.compl).const_mul _))
  filter_upwards [q,z,y,h.localBilin_self d hf,h.localBilin_cs d f χ,h.gamma_vanish d o j]
    with x hq hz hy he hx hv
  dsimp only [Pi.add_apply]
  rw [hy,hz,he]
  have v1 : V.indicator (h.localGamma d f) x ≤ χ x ^ 2 * h.localGamma d f x := by
    by_cases h' : x ∈ V
    · rw [indicator_of_mem h',r x h',one_pow,one_mul]
    rw [indicator_of_notMem h']
    exact mul_nonneg (sq_nonneg _) (h.localGamma_nonneg d _ _)
  apply v1.trans
  by_cases h' : x ∈ U
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h'),j x h']
    simp
  rw [indicator_of_mem (mem_compl h')]
  have h1 := hx.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hq))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,Real.sq_sqrt (h.localGamma_nonneg d _ _)] at h2
  nlinarith only [sq_nonneg (χ x * h.localBilin d f χ x + 2*f x),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (χ x))]

end
end LiYau.FormData.IsDirichlet
