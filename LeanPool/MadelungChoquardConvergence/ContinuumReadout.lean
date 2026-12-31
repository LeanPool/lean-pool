/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.SlowMomentum
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Spatial and temporal derivatives of the continuum current readout -/

@[expose] public section

namespace C19Madelung

open Complex Filter LeanDirac
open LeanGauge.Matter (cross)
open scoped ComplexConjugate Topology
noncomputable section

theorem hasDerivAt_realPair {x y : ℝ → ℂ} {dx dy : ℂ} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => realPair (x s) (y s))
      (realPair dx (y t) + realPair (x t) dy) t := by
  have hc : HasDerivAt (fun s => conj (x s)) (conj dx) t :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hx
  have h := reCLM.hasFDerivAt.comp_hasDerivAt t (hc.mul hy)
  change HasDerivAt (fun s => (conj (x s) * y s).re)
    ((conj dx * y t + conj (x t) * dy).re) t at h
  simpa only [realPair, add_re] using h

theorem hasDerivAt_cross {x y : ℝ → ℂ} {dx dy : ℂ} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => cross (x s) (y s)) (bondRate (x t) (y t) dx dy) t := by
  have hc : HasDerivAt (fun s => conj (x s)) (conj dx) t :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hx
  have h := imCLM.hasFDerivAt.comp_hasDerivAt t (hc.mul hy)
  change HasDerivAt (fun s => (conj (x s) * y s).im)
    ((conj dx * y t + conj (x t) * dy).im) t at h
  simpa only [cross, bondRate, Complex.star_def, add_im] using h

theorem MatterJet.hasDerivAt_momentum {z g : ℝ → ℂ} {t : ℝ} {A : MatterJet}
    {V dV : ℝ} {a : Fin 3} (hz0 : z t = A.value) (hg0 : g t = A.grad a)
    (hz : HasDerivAt z (envelopeRate A.value A.lap V) t)
    (hg : HasDerivAt g (A.gradientRate V dV a) t) :
    HasDerivAt (fun s => cross (z s) (g s))
      (-A.stressDivergence a - A.density * dV) t := by
  have h := hasDerivAt_cross hz hg
  rw [hz0, hg0, show bondRate A.value (A.grad a) (envelopeRate A.value A.lap V)
      (A.gradientRate V dV a) = -A.stressDivergence a - A.density * dV by
    linear_combination A.continuum_momentum_balance V dV a] at h
  exact h

theorem MatterJet.hasDerivAt_density {z : ℝ → ℂ} {t : ℝ} {A : MatterJet}
    {V : ℝ} (hz0 : z t = A.value) (hz : HasDerivAt z (envelopeRate A.value A.lap V) t) :
    HasDerivAt (fun s => normSq (z s)) (-(2 * kinetic * cross A.value A.lap)) t := by
  have h := hasDerivAt_realPair hz hz
  rw [hz0, realPair_comm (envelopeRate A.value A.lap V) A.value] at h
  have hder : realPair A.value (envelopeRate A.value A.lap V) +
      realPair A.value (envelopeRate A.value A.lap V) =
      -(2 * kinetic * cross A.value A.lap) := by
    linear_combination A.continuity V
  rw [hder] at h
  have hsq (w : ℂ) : realPair w w = normSq w := by
    simp [realPair, Complex.normSq_apply, Complex.mul_re]
  simpa only [hsq] using h

/-- The physical continuity flux is twice the envelope kinetic coefficient
times the phase current. The divergence uses the same spatial derivatives
as the stress. -/
theorem MatterJet.current_divergence (A : MatterJet)
    (z g : Fin 3 → ℝ → ℂ)
    (hz0 : ∀ b, z b 0 = A.value) (hg0 : ∀ b, g b 0 = A.grad b)
    (hz : ∀ b, HasDerivAt (z b) (A.grad b) 0)
    (hg : ∀ b, HasDerivAt (g b) (A.hess b b) 0) :
    (∑ b, deriv (fun δ => cross (z b δ) (g b δ)) 0) = cross A.value A.lap := by
  have hd (b : Fin 3) :
      deriv (fun δ => cross (z b δ) (g b δ)) 0 = cross A.value (A.hess b b) := by
    rw [(hasDerivAt_cross (hz b) (hg b)).deriv, hz0, hg0]
    have hz' : cross (A.grad b) (A.grad b) = 0 := by
      simp [cross, Complex.mul_im]
      ring
    simp only [bondRate, hz', zero_add]
  simp_rw [hd]
  simp only [MatterJet.lap, cross, Finset.mul_sum, im_sum]

/-- Identify the contracted jet with the ordinary coordinate derivative of
the polynomial stress. The third-derivative hypothesis is the contracted
identity for the gradient of the trace, valid on a smooth common envelope. -/
theorem MatterJet.stress_coordinate_divergence (A : MatterJet) (a : Fin 3)
    (z ga gb hab : Fin 3 → ℝ → ℂ) (third : Fin 3 → ℂ)
    (hz0 : ∀ b, z b 0 = A.value) (ha0 : ∀ b, ga b 0 = A.grad a)
    (hb0 : ∀ b, gb b 0 = A.grad b) (hab0 : ∀ b, hab b 0 = A.hess a b)
    (hz : ∀ b, HasDerivAt (z b) (A.grad b) 0)
    (ha : ∀ b, HasDerivAt (ga b) (A.hess a b) 0)
    (hb : ∀ b, HasDerivAt (gb b) (A.hess b b) 0)
    (hd : ∀ b, HasDerivAt (hab b) (third b) 0)
    (hthird : (∑ b, third b) = A.gradLap a) :
    (∑ b, deriv (fun δ => kinetic *
      (realPair (ga b δ) (gb b δ) - realPair (z b δ) (hab b δ))) 0) =
      A.stressDivergence a := by
  have ht (b : Fin 3) := (((hasDerivAt_realPair (ha b) (hb b)).sub
    (hasDerivAt_realPair (hz b) (hd b))).const_mul kinetic).deriv
  have ht' (b : Fin 3) :
      deriv (fun δ => kinetic * (realPair (ga b δ) (gb b δ) -
        realPair (z b δ) (hab b δ))) 0 =
      kinetic * (realPair (A.hess a b) (A.grad b) +
        realPair (A.grad a) (A.hess b b) -
        (realPair (A.grad b) (A.hess a b) + realPair A.value (third b))) := by
    simpa only [hz0, ha0, hb0, hab0, Pi.sub_apply] using ht b
  simp only [ht']
  unfold MatterJet.stressDivergence
  rw [← hthird, realPair_sum, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Neighbor values along the resolved spatial directions, with first
derivatives taken along those same C19 offsets. -/
structure RaySamples (A : MatterJet) (V : ℝ) (dV : Fin 3 → ℝ) where
  /-- Matter value along each comparison ray. -/
  matter : C19Neighbor → ℝ → ℂ
  /-- Matter Laplacian along each comparison ray. -/
  lap : C19Neighbor → ℝ → ℂ
  /-- Regulator potential along each comparison ray. -/
  potential : C19Neighbor → ℝ → ℝ
  /-- Common matter value at the ray origins. -/
  matter_zero : ∀ d, matter d 0 = A.value
  /-- Common Laplacian at the ray origins. -/
  lap_zero : ∀ d, lap d 0 = A.lap
  /-- Common potential at the ray origins. -/
  potential_zero : ∀ d, potential d 0 = V
  /-- Directional derivative of the matter value. -/
  matter_deriv : ∀ d, HasDerivAt (matter d) (∑ b, (c19Coord b d : ℂ) * A.grad b) 0
  /-- Directional derivative of the Laplacian. -/
  lap_deriv : ∀ d, HasDerivAt (lap d) (∑ b, (c19Coord b d : ℂ) * A.gradLap b) 0
  /-- Directional derivative of the potential. -/
  potential_deriv : ∀ d, HasDerivAt (potential d) (∑ b, (c19Coord b d : ℝ) * dV b) 0

/-- Directional envelope momentum rate reconstructed from the sampled rays. -/
def RaySamples.rate {A : MatterJet} {V : ℝ} {dV : Fin 3 → ℝ}
    (S : RaySamples A V dV) (a : Fin 3) (δ : ℝ) : ℝ :=
  directionalRate a A.value (envelopeRate A.value A.lap V)
    (fun d => S.matter d δ) (fun d => envelopeRate (S.matter d δ) (S.lap d δ) (S.potential d δ))

theorem realPair_smul_right (r : ℝ) (x y : ℂ) :
    realPair x ((r : ℂ) * y) = r * realPair x y := by
  simp [realPair, Complex.mul_re, Complex.mul_im]
  ring

theorem RaySamples.rate_zero {A : MatterJet} {V : ℝ} {dV : Fin 3 → ℝ}
    (S : RaySamples A V dV) (a : Fin 3) : S.rate a 0 = 0 := by
  simp only [RaySamples.rate, directionalRate, S.matter_zero, S.lap_zero, S.potential_zero]
  simp [envelope_bond_rate, realPair_comm A.value A.lap]

/-- The linear-in-mesh directional rate becomes the continuum momentum
balance. Both χ-potential endpoints are retained before taking the limit. -/
theorem RaySamples.hasDerivAt_rate {A : MatterJet} {V : ℝ} {dV : Fin 3 → ℝ}
    (S : RaySamples A V dV) (a : Fin 3) :
    HasDerivAt (S.rate a) (-A.stressDivergence a - A.density * dV a) 0 := by
  let F (b : Fin 3) := kinetic * (realPair A.value (A.gradLap b) -
    realPair A.lap (A.grad b)) - A.density * dV b
  have hsq : realPair A.value A.value = A.density := by
    simp [realPair, MatterJet.density, Complex.normSq_apply, Complex.mul_re]
  have he (d : C19Neighbor) : HasDerivAt (fun δ =>
      bondRate A.value (S.matter d δ) (envelopeRate A.value A.lap V)
        (envelopeRate (S.matter d δ) (S.lap d δ) (S.potential d δ)))
      (∑ b, (c19Coord b d : ℝ) * F b) 0 := by
    have hL := hasDerivAt_realPair (hasDerivAt_const (0 : ℝ) A.value) (S.lap_deriv d)
    have hM := hasDerivAt_realPair (hasDerivAt_const (0 : ℝ) A.lap) (S.matter_deriv d)
    have hA := hasDerivAt_realPair (hasDerivAt_const (0 : ℝ) A.value) (S.matter_deriv d)
    have hV := (S.potential_deriv d).sub_const V
    have h := ((hL.sub hM).const_mul kinetic).sub (hV.mul hA)
    simp only [envelope_bond_rate]
    simp only [S.potential_zero, S.matter_zero, sub_self, zero_mul, add_zero, hsq] at h
    simp only [show ∀ y : ℂ, realPair 0 y = 0 by simp [realPair], zero_add] at h
    convert h using 1
    simp only [F, realPair_sum, ← Complex.ofReal_intCast, realPair_smul_right]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset C19Neighbor))
    (fun d _ => (he d).const_mul (c19Weight d * (c19Coord a d : ℝ)))
  have h := hs.div_const 12
  rw [c19_directional_average] at h
  have hf : F a = -A.stressDivergence a - A.density * dV a := by
    unfold F
    rw [A.stress_divergence_eq, realPair_comm A.lap (A.grad a)]
    ring
  rw [hf] at h
  exact h

theorem RaySamples.rate_limit {A : MatterJet} {V : ℝ} {dV : Fin 3 → ℝ}
    (S : RaySamples A V dV) (a : Fin 3) :
    Tendsto (fun δ => S.rate a δ / δ) (𝓝[≠] 0)
      (𝓝 (-A.stressDivergence a - A.density * dV a)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (S.hasDerivAt_rate a)
  have hs : slope (S.rate a) 0 = fun δ => S.rate a δ / δ := by
    funext δ
    rw [slope_def_field, S.rate_zero, sub_zero, sub_zero]
  rwa [hs] at h

/-- A quadratic sample consistency error vanishes even after the directional
current rate is divided by the mesh. This applies to the normalized native
force rate with a uniform bound in the two-endpoint error theorem. -/
theorem RaySamples.rate_limit_of_quadratic_error {A : MatterJet} {V : ℝ}
    {dV : Fin 3 → ℝ} (S : RaySamples A V dV) (a : Fin 3)
    (nativeRate : ℝ → ℝ) (M : ℝ)
    (herr : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |nativeRate δ - S.rate a δ| ≤ M * δ ^ 2) :
    Tendsto (fun δ => nativeRate δ / δ) (𝓝[≠] 0)
      (𝓝 (-A.stressDivergence a - A.density * dV a)) := by
  have hM : Tendsto (fun δ : ℝ => M * |δ|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => M * |δ|) := by fun_prop
    simpa only [abs_zero, mul_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun δ => (nativeRate δ - S.rate a δ) / δ) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hM
    filter_upwards [herr, self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with δ hδ hn
    have hne : δ ≠ 0 := hn
    have hp : 0 < |δ| := abs_pos.mpr hne
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ hp]
    rw [mul_assoc, ← pow_two, sq_abs]
    exact hδ
  have h := (S.rate_limit a).add hdiff
  have hf : (fun δ => S.rate a δ / δ + (nativeRate δ - S.rate a δ) / δ) =
      fun δ => nativeRate δ / δ := by
    funext δ
    rw [← add_div]
    congr 1
    abel
  simpa only [hf, add_zero] using h

end
end C19Madelung
