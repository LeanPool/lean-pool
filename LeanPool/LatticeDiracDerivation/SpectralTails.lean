/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDiracDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.CanonicalSpectralExactChain
public import LeanPool.LatticeDiracDerivation.GlobalSpectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Continuous-time free spectral phases. The finite C19 frequency and the
positive Dirac frequency differ. A separate initial readout error is retained. -/

@[expose] public section

namespace LeanDirac
noncomputable section
open Filter Topology

/-- Positive energy obtained from the quadratic C19 symbol at native mass 19. -/
def tangentEnergy (k : LatticeMomentum) := Real.sqrt (19 ^ 2 + c19QuadraticSymbol k)

theorem tangent_square (k : LatticeMomentum) :
    tangentEnergy k ^ 2 = 19 ^ 2 + c19QuadraticSymbol k := by
  apply Real.sq_sqrt
  unfold c19QuadraticSymbol
  positivity

theorem tangent_lower (k : LatticeMomentum) : 19 ≤ tangentEnergy k := by
  have hn : 0 ≤ tangentEnergy k := Real.sqrt_nonneg _
  have hp : 0 ≤ c19QuadraticSymbol k := by unfold c19QuadraticSymbol; positivity
  nlinarith [tangent_square k]

/-- The oscillation on the lattice side is that of the native transverse generator. -/
theorem positive_native_generator (k : LatticeMomentum) (q : UniformCell2) :
    let E := freeFermionExactC19PositiveEnergy 19 k
    let p := uniformPositiveFrequencyPhase E q
    uniformVacuumNativeGenerator 19 k p =
      ((fun i => -Complex.I * (E:ℂ) * p.1 i), (fun i => -Complex.I * (E:ℂ) * p.2 i)) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [uniformVacuumNativeGenerator,uniformPositiveFrequencyPhase,
    uniformVacuumModalAcceleration]
  rw [show uniformVacuumModalSquare 19 k = freeFermionExactC19PositiveEnergy 19 k ^ 2 from
    (free_fermion_exact_c19_positive_energy_square _ _).symm, Complex.ofReal_pow]
  ring_nf
  simp [Complex.I_sq]

/-- The comparison frequency belongs to the actual positive-energy spinor. -/
theorem tangent_eigenstate (k : LatticeMomentum) (q : UniformCell2) :
    let E := tangentEnergy k
    let z := normalizedPositiveFrequencyEmbedding 19 E (c19ContinuumSpeed*k 0)
      (c19ContinuumSpeed*k 1) (c19ContinuumSpeed*k 2) q
    cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (E:ℂ)*z j := by
  have hp : tangentEnergy k + 19 ≠ 0 := by linarith [tangent_lower k]
  have hs : tangentEnergy k ^ 2 = 19^2 + (c19ContinuumSpeed*k 0)^2 +
      (c19ContinuumSpeed*k 1)^2 + (c19ContinuumSpeed*k 2)^2 := by
    rw [tangent_square,c19QuadraticSymbol,mul_pow,mul_pow,mul_pow,
      show c19ContinuumSpeed ^ 2 = 12 by unfold c19ContinuumSpeed; norm_num]
    ring
  simpa only [Complex.ofReal_ofNat, uniformContinuumPx, uniformContinuumPy,
    uniformContinuumPz] using
    normalized_positive_frequency_is_energy_eigenstate _ _ _ _ _ hp hs q

theorem free_phase_gap (k : LatticeMomentum) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ j, |k j| ≤ r) (hs : 2 * r ≤ 1) :
    |freeFermionExactC19PositiveEnergy 19 k - tangentEnergy k| ≤ 40 * r ^ 4 / 38 := by
  let E := freeFermionExactC19PositiveEnergy 19 k
  have hp : 38 ≤ E + tangentEnergy k := by
    have h := free_fermion_exact_c19_positive_energy_ge_abs_mass 19 k
    norm_num at h
    unfold E
    linarith [tangent_lower k]
  have eq : (E - tangentEnergy k) * (E + tangentEnergy k) = c19SpatialRemainder k := by
    rw [show (E-tangentEnergy k)*(E+tangentEnergy k) = E^2-tangentEnergy k^2 by ring,
      tangent_square]
    unfold E
    rw [free_fermion_exact_c19_positive_energy_square,free_fermion_exact_c19_energy_sq_eq,
      c19_symbol_exact_quadratic_plus_remainder]
    ring
  have hz := c19_spatial_remainder_bound k r hr hb hs
  rw [← eq, abs_mul, abs_of_pos (show 0 < E + tangentEnergy k by linarith)] at hz
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<38)).mpr
    ((mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hz)

/-- Complex component with spatial phase and energy-dependent time phase. -/
def oscillation (a : ℂ) (x E t : ℝ) := a * Complex.exp (Complex.I * ((x - t * E : ℝ) : ℂ))

theorem oscillation_norm (a : ℂ) (x E t : ℝ) : ‖oscillation a x E t‖ = ‖a‖ := by
  rw [oscillation,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]

theorem oscillation_error (a b : ℂ) (x E F t : ℝ) :
    ‖oscillation a x E t - oscillation b x F t‖ ≤ ‖a - b‖ + ‖b‖ * |t| * |E - F| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (oscillation b x E t) _).trans (add_le_add ?_ ?_)
  · unfold oscillation
    rw [← sub_mul,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one]
  · unfold oscillation
    rw [← mul_sub,norm_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    conv_lhs =>
      rw [show x-t*E = (x-t*F) + (-(t*(E-F))) by ring,
        Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [← mul_sub_one,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
      (by rw [Real.norm_eq_abs,abs_neg,abs_mul])

/-- Uniform in the spatial phase and on any bounded interval. -/
theorem oscillation_band (a b : ℂ) (x t T : ℝ) (ht : |t| ≤ T)
    (k : LatticeMomentum) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ j, |k j| ≤ r) (hs : 2 * r ≤ 1) :
    ‖oscillation a x (freeFermionExactC19PositiveEnergy 19 k) t -
      oscillation b x (tangentEnergy k) t‖ ≤ ‖a - b‖ + ‖b‖ * T * (40 * r ^ 4 / 38) :=
  (oscillation_error _ _ _ _ _ _).trans (by
    have hT := (abs_nonneg _).trans ht
    gcongr
    exact free_phase_gap k r hr hb hs)

/-- A triangular array of modes. Only each fixed index must enter the
long-wave band. A common summable amplitude envelope controls its complement. -/
theorem spectral_tail_limit {ι : Type} (k : ℕ → ι → LatticeMomentum)
    (a b : ℕ → ι → ℂ) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (T : ℝ)
    (ht : ∀ n, |t n| ≤ T) (M : ι → ℝ) (hm : Summable M)
    (ha : ∀ n i, ‖a n i‖ ≤ M i) (hb : ∀ n i, ‖b n i‖ ≤ M i)
    (matchData : ∀ i, Tendsto (fun n => a n i - b n i) atTop (𝓝 0))
    (r : ℕ → ι → ℝ) (hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0))
    (band : ∀ n i j, |k n i j| ≤ r n i) :
    Tendsto (fun n =>
      (∑' i, oscillation (a n i) (x n i) (freeFermionExactC19PositiveEnergy 19 (k n i)) (t n)) -
      (∑' i, oscillation (b n i) (x n i) (tangentEnergy (k n i)) (t n))) atTop (𝓝 0) := by
  let f (n : ℕ) (i : ι) := oscillation (a n i) (x n i)
    (freeFermionExactC19PositiveEnergy 19 (k n i)) (t n)
  let g (n : ℕ) (i : ι) := oscillation (b n i) (x n i) (tangentEnergy (k n i)) (t n)
  have hf (n i) : ‖f n i‖ ≤ M i := by unfold f; rw [oscillation_norm]; exact ha n i
  have hg (n i) : ‖g n i‖ ≤ M i := by unfold g; rw [oscillation_norm]; exact hb n i
  have term (i : ι) : Tendsto (fun n => f n i - g n i) atTop (𝓝 0) := by
    have hT : 0 ≤ T := (abs_nonneg _).trans (ht 0)
    have small : ∀ᶠ n in atTop, r n i < 1/2 :=
      (hr i).eventually (gt_mem_nhds (by norm_num))
    have he : Tendsto (fun n => ‖a n i-b n i‖ + M i * T * (40*(r n i)^4/38))
        atTop (𝓝 0) := by
      simpa using (matchData i).norm.add
        (((((hr i).pow 4).const_mul 40).div_const 38).const_mul (M i * T))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ he
    filter_upwards [small] with n hn
    apply (oscillation_band _ _ _ _ T (ht n) _ (r n i)
      ((abs_nonneg _).trans (band n i 0)) (band n i) (by linarith)).trans
    gcongr
    exact hb n i
  have hlim := tendsto_tsum_of_dominated_convergence (f := fun n i => f n i - g n i)
    (g := fun _ => 0) (hm.add hm) term (Eventually.of_forall fun n i =>
      (norm_sub_le _ _).trans (add_le_add (hf n i) (hg n i)))
  rw [tsum_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun n =>
    (hm.of_norm_bounded (hf n)).tsum_sub (hm.of_norm_bounded (hg n)))

/-- Selected normalized positive-frequency component for an energy and momentum pair. -/
def branchComponent (q : UniformCell2) (j : Fin 4) (z : ℝ × LatticeMomentum) :=
  normalizedPositiveFrequencyEmbedding 19 z.1 (c19ContinuumSpeed*z.2 0)
    (c19ContinuumSpeed*z.2 1) (c19ContinuumSpeed*z.2 2) q j

theorem native_component (k : LatticeMomentum) (q : UniformCell2) (j : Fin 4) :
    let E := freeFermionExactC19PositiveEnergy 19 k
    canonicalSpectralMomentumReadout 19 E k (uniformPositiveFrequencyPhase E q) j =
      branchComponent q j (E,k) := by
  intro E
  have hp : E ≠ 0 := by
    have h := free_fermion_exact_c19_positive_energy_ge_abs_mass 19 k
    norm_num at h
    unfold E
    linarith
  have hd : uniformPositiveFrequencyPhase E q =
      nativePhaseOfFrequencyAmplitudes E q (fun _ => 0) := by
    simp [uniformPositiveFrequencyPhase,nativePhaseOfFrequencyAmplitudes]
  rw [hd,canonicalSpectralMomentumReadout,canonical_spectral_readout_positive_phase _ _ _ _ _ hp]
  rfl

private theorem data_match (k : ℕ → LatticeMomentum) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hb : ∀ n j, |k n j| ≤ r n)
    (q : UniformCell2) (j : Fin 4) :
    Tendsto (fun n => branchComponent q j (freeFermionExactC19PositiveEnergy 19 (k n), k n) -
      branchComponent q j (tangentEnergy (k n), k n)) atTop (𝓝 0) := by
  have hk : Tendsto k atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro d
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n d) hr
  have ht : Tendsto (fun n => tangentEnergy (k n)) atTop (𝓝 19) := by
    have hc : Continuous tangentEnergy := by unfold tangentEnergy c19QuadraticSymbol; fun_prop
    have hz : tangentEnergy 0 = 19 := by norm_num [tangentEnergy,c19QuadraticSymbol]
    simpa only [hz,Function.comp_def] using (hc.tendsto 0).comp hk
  have hg : Tendsto (fun n => freeFermionExactC19PositiveEnergy 19 (k n) -
      tangentEnergy (k n)) atTop (𝓝 0) := by
    have small := hr.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    have hlim : Tendsto (fun n => 40*(r n)^4/38) atTop (𝓝 0) := by
      simpa using (((hr.pow 4).const_mul 40).div_const 38)
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ hlim
    filter_upwards [small] with n h
    exact free_phase_gap _ _ ((abs_nonneg _).trans (hb n 0)) (hb n) (by linarith)
  have hn : Tendsto (fun n => freeFermionExactC19PositiveEnergy 19 (k n)) atTop (𝓝 19) := by
    simpa using hg.add ht
  have c : ContinuousAt (branchComponent q j) (19,0) := by
    unfold branchComponent
    fin_cases j <;>
      simp only [normalizedPositiveFrequencyEmbedding, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, positiveFrequencyRatio, positiveFrequencyScale,
        Nat.ofNat_nonneg, Real.sqrt_div', Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_ofNat, positivePauliSpatial, Complex.ofReal_mul] <;>
      fun_prop (disch := norm_num)
  simpa [Function.comp_def] using
    (c.tendsto.comp (hn.prodMk_nhds hk)).sub (c.tendsto.comp (ht.prodMk_nhds hk))

/-- Positive-frequency data with summable component envelopes, possibly
varying spatial samples and arbitrary observation times in a fixed window.
No uniform band cutoff across all mode indices is required. -/
theorem positive_packet_convergence {ι : Type} (k : ℕ → ι → LatticeMomentum)
    (q : ι → UniformCell2) (j : Fin 4) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (T : ℝ)
    (ht : ∀ n, |t n| ≤ T) (M : ι → ℝ) (hm : Summable M)
    (ha : ∀ n i, ‖branchComponent (q i) j
      (freeFermionExactC19PositiveEnergy 19 (k n i), k n i)‖ ≤ M i)
    (hb : ∀ n i, ‖branchComponent (q i) j (tangentEnergy (k n i), k n i)‖ ≤ M i)
    (r : ℕ → ι → ℝ) (hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0))
    (band : ∀ n i d, |k n i d| ≤ r n i) :
    Tendsto (fun n =>
      (∑' i, let E := freeFermionExactC19PositiveEnergy 19 (k n i)
             oscillation (canonicalSpectralMomentumReadout 19 E (k n i)
               (uniformPositiveFrequencyPhase E (q i)) j) (x n i) E (t n)) -
      (∑' i, oscillation (branchComponent (q i) j (tangentEnergy (k n i), k n i))
        (x n i) (tangentEnergy (k n i)) (t n))) atTop (𝓝 0) := by
  simp only [native_component]
  exact spectral_tail_limit k _ _ x t T ht M hm ha hb
    (fun i => data_match (fun n => k n i) (fun n => r n i) (hr i) (fun n => band n i) (q i) j)
    r hr band

end
end LeanDirac
