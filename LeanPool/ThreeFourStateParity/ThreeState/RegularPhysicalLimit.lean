/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularTwoState

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalAnalytic

public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Conditional physical (C5) endpoint attachment, allowing loss of mass -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Topology BigOperators Matrix.Norms.Operator

namespace C153.RegularTwoState
open C153.AnnularLogLift C153.BoundedPhysical C153.ThreeStateC1

private def approachAngle (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem approachAngle_pos (n : ℕ) : 0 < approachAngle n := by
  dsimp [approachAngle]
  positivity

private theorem approachAngle_le_one (n : ℕ) : approachAngle n ≤ 1 := by
  dsimp [approachAngle]
  apply div_le_one_of_le₀
  · have : 0 ≤ (n : ℝ) := by positivity
    linarith
  · positivity

private def approachPoint (n : ℕ) : ℂ := Complex.exp ((approachAngle n : ℂ) * Complex.I)

private theorem approachPoint_norm (n : ℕ) : ‖approachPoint n‖ = 1 := by
  simp [approachPoint, Complex.norm_exp, Complex.mul_re]

private theorem approachPoint_ne_one (n : ℕ) : approachPoint n ≠ 1 := by
  have hangle : approachAngle n < Real.pi :=
    (approachAngle_le_one n).trans_lt (by linarith [Real.pi_gt_three])
  have hpos : 0 < (approachPoint n).im := by
    simpa [approachPoint, Complex.exp_im, Complex.mul_im, Complex.mul_re] using
      Real.sin_pos_of_pos_of_lt_pi (approachAngle_pos n) hangle
  intro h
  rw [h, Complex.one_im] at hpos
  exact (lt_irrefl 0) hpos

private theorem approachPoint_tendsto : Tendsto approachPoint atTop (𝓝 1) := by
  have hθ : Tendsto approachAngle atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hC := (Complex.continuous_ofReal.tendsto 0).comp hθ
  have hI : Tendsto (fun n => (approachAngle n : ℂ) * Complex.I) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
      hC.mul (tendsto_const_nhds (x := Complex.I))
  unfold approachPoint
  simpa only [Function.comp_def, Complex.exp_zero] using
    (Complex.continuous_exp.tendsto (0 : ℂ)).comp hI

/-- Recover an identity at the base point by continuity of the *limit
function*; convergence of the physical sequence at z=1 is not required. -/
theorem circle_identity_from_off_base (F : ℂ → ℂ) (hf : ContinuousAt F 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → F z = 0) :
    ∀ z : ℂ, ‖z‖ = 1 → F z = 0 := by
  intro z hz
  by_cases h₁ : z = 1
  · subst z
    have h0 : Tendsto (F ∘ approachPoint) atTop (𝓝 0) := by
      have he : F ∘ approachPoint = fun _ => (0 : ℂ) :=
        funext fun n => h (approachPoint n) (approachPoint_norm n) (approachPoint_ne_one n)
      rw [he]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hf.tendsto.comp approachPoint_tendsto) h0
  · exact h z hz h₁

/-- C.2: exact sample powers pass to the physical observed regular limit
on the punctured circle, then extend analytically to the annulus. -/
theorem exact_powers_of_punctured_physical_limit {ρ : ℝ} (hρ : 0 < ρ)
    (G : ℂ → Mat) (c w : ℂ → Vec)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hc : ∀ i, AnalyticOnNhd ℂ (fun z => c z i) (annulus ρ))
    (hw : ∀ i, AnalyticOnNhd ℂ (fun z => w z i) (annulus ρ))
    (m : ℕ → PhysicalThree) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k)
    (hlim : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      Tendsto (fun k => (m k).endpoint z n) atTop
        (𝓝 (sample (c z) (w z) (G z) n))) :
    ∀ n : ℕ, (n = 2 ∨ n = 3) → ∀ z ∈ annulus ρ,
      sample (c z) (w z) (G z) n = sample (c z) (w z) (G z) 1 ^ n := by
  intro n hn
  let F : ℂ → ℂ := fun z => sample (c z) (w z) (G z) n - sample (c z) (w z) (G z) 1 ^ n
  have ha (t : ℕ) : AnalyticOnNhd ℂ (fun z => sample (c z) (w z) (G z) t) (annulus ρ) :=
    fun z hz => effective_sample_analyticAt G c w z (fun i j => hG i j z hz)
      (fun i => hc i z hz) (fun i => hw i z hz) t
  have hF : AnalyticOnNhd ℂ F (annulus ρ) :=
    fun z hz => (ha n z hz).sub ((ha 1 z hz).pow n)
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) : F z = 0 := by
    have h₁ := hlim z hz hne 1 (by omega) (by omega)
    have hN := hlim z hz hne n (by omega) (by omega)
    have hNorm : Tendsto (fun k => ‖(m k).endpoint z n - (m k).endpoint z 1 ^ n‖)
        atTop (𝓝 ‖F z‖) := (hN.sub (h₁.pow n)).norm
    have hB (k : ℕ) : ‖(m k).endpoint z n - (m k).endpoint z 1 ^ n‖ ≤ δ k := by
      apply le_trans _ (hdef k z hz)
      rcases hn with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hNorm hδ hB)
  have hfull := circle_identity_from_off_base F
    (hF 1 (circle_mem_annulus hρ (by norm_num))).continuousAt hcircle
  intro z hz
  exact sub_eq_zero.mp (annular_identity_from_circle hρ F hF hfull z hz)

/-- The physical Fourier conjugation symmetry persists at the base point
through analytic continuation. No pointwise physical limit there is used. -/
theorem conjugation_of_punctured_physical_limit {ρ : ℝ} (hρ : 0 < ρ)
    (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (annulus ρ)) (m : ℕ → PhysicalThree)
    (hlim : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
      Tendsto (fun k => (m k).endpoint z 1) atTop (𝓝 (p z))) :
    ∀ z : ℂ, ‖z‖ = 1 → p (star z) = star (p z) := by
  let F : ℂ → ℂ := fun z => p (star z) - star (p z)
  have hpAt : ContinuousAt p 1 := (hp 1 (circle_mem_annulus hρ (by norm_num))).continuousAt
  have h₁ : ContinuousAt (fun z => p (star z)) 1 := by
    have h : ContinuousAt p (star (1 : ℂ)) := by simpa using hpAt
    exact h.comp Complex.continuous_conj.continuousAt
  have h₂ : ContinuousAt (fun z => star (p z)) 1 :=
    Complex.continuous_conj.continuousAt.comp hpAt
  have hF : ContinuousAt F 1 := h₁.fun_sub h₂
  have hAway (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) : F z = 0 := by
    have hnorm : ‖star z‖ = 1 := by simpa using hz
    have hne' : star z ≠ 1 := by
      intro h
      have he := congrArg star h
      exact hne (by simpa using he)
    have hc : Tendsto (fun k => star ((m k).endpoint z 1)) atTop (𝓝 (star (p z))) :=
      (Complex.continuous_conj.tendsto _).comp (hlim z hz hne)
    have hP : Tendsto (fun k => star ((m k).endpoint z 1)) atTop (𝓝 (p (star z))) := by
      simpa only [physical_sample_conjugation _ _ _ hz] using hlim (star z) hnorm hne'
    exact sub_eq_zero.mpr (tendsto_nhds_unique hP hc)
  exact fun z hz => sub_eq_zero.mp (circle_identity_from_off_base F hF hAway z hz)

/-- Exact (C5) effective generator from the analytic limit pencil. -/
def schurGenerator (T C₀ : ℂ → Mat) (z : ℂ) : Mat := (T z)⁻¹ * C₀ z

/-- Exact (C5) observation; V is the limit of the normalized fast row v/D. -/
def schurObservation (V : ℂ → Vec) (z : ℂ) : Vec := fun j => 1 + V z j

/-- Exact (C5) entrance; U is the limit of u/D, and π₁,πS are the
limiting actual one-time preparation coordinates. -/
def schurEntrance (T : ℂ → Mat) (U : ℂ → Vec) (π₁ : ℂ) (πS : Vec) (z : ℂ) : Vec :=
  (T z)⁻¹ *ᵥ (fun j => πS j + U z j * π₁)

/-- Integer-time readout from the corrected generator and actual transformed preparation. -/
def schurEndpoint (T C₀ : ℂ → Mat) (U V : ℂ → Vec) (π₁ : ℂ) (πS : Vec)
    (z : ℂ) (n : ℕ) : ℂ :=
  sample (schurObservation V z) (schurEntrance T U π₁ πS z) (schurGenerator T C₀ z) n

private theorem inverse_entry_analyticAt (T : ℂ → Mat) (z : ℂ)
    (hT : ∀ i j, AnalyticAt ℂ (fun v => T v i j) z) (hd : (T z).det ≠ 0)
    (i j : Fin 2) : AnalyticAt ℂ (fun v => (T v)⁻¹ i j) z := by
  have hD : AnalyticAt ℂ (fun v => (T v).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((hT 0 0).mul (hT 1 1)).fun_sub ((hT 0 1).mul (hT 1 0))
  have hInv : AnalyticAt ℂ (fun v => (T v).det⁻¹) z := hD.inv hd
  have hAdj : AnalyticAt ℂ (fun v => (T v).adjugate i j) z := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
      exact hT 1 1
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_one,
        cons_val_fin_one, cons_val_zero]
      exact (hT 0 1).fun_neg
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one]
      exact (hT 1 0).fun_neg
    · simp only [Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one]
      exact hT 0 0
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hInv.mul hAdj

private theorem schur_generator_analyticAt (T C₀ : ℂ → Mat) (z : ℂ)
    (hT : ∀ i j, AnalyticAt ℂ (fun v => T v i j) z) (hd : (T z).det ≠ 0)
    (hC : ∀ i j, AnalyticAt ℂ (fun v => C₀ v i j) z) (i j : Fin 2) :
    AnalyticAt ℂ (fun v => schurGenerator T C₀ v i j) z := by
  simp only [schurGenerator, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _
    (fun k _ => (inverse_entry_analyticAt T z hT hd i k).mul (hC k j))

private theorem schur_entrance_analyticAt (T : ℂ → Mat) (U : ℂ → Vec)
    (π₁ : ℂ) (πS : Vec) (z : ℂ) (hT : ∀ i j, AnalyticAt ℂ (fun v => T v i j) z)
    (hd : (T z).det ≠ 0) (hU : ∀ i, AnalyticAt ℂ (fun v => U v i) z) (i : Fin 2) :
    AnalyticAt ℂ (fun v => schurEntrance T U π₁ πS v i) z := by
  simp only [schurEntrance, Matrix.mulVec_apply, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (inverse_entry_analyticAt T z hT hd i j).mul
    (analyticAt_const.add ((hU j).mul analyticAt_const))

/-- In the regular charts where pointwise convergence at 1 is actually
available, the limit there is 1 by physical probability mass. This lemma
is not used to fabricate convergence in the lost-mass chart. -/
theorem physical_regular_limit_at_one (m : ℕ → PhysicalThree) (p₁ : ℂ)
    (h : Tendsto (fun k => (m k).endpoint 1 1) atTop (𝓝 p₁)) : p₁ = 1 := by
  have he : (fun k => (m k).endpoint 1 1) = fun _ => (1 : ℂ) :=
    funext fun k => physical_sample_at_one (m k) 1
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The exact C.2 physical regular endpoint application, conditional on
actual punctured-circle (C5) limits and a nonnegative limiting readback at 1.
No convergence or tightness at 1 is presumed, and no Schur limit is asserted. -/
theorem physical_regular_schur_limit_impossible {ρ : ℝ} (hρ : 0 < ρ)
    (T C₀ : ℂ → Mat) (U V : ℂ → Vec) (π₁ : ℂ) (πS : Vec)
    (hT : ∀ i j, AnalyticOnNhd ℂ (fun z => T z i j) (annulus ρ))
    (hTd : ∀ z ∈ annulus ρ, (T z).det ≠ 0)
    (hC : ∀ i j, AnalyticOnNhd ℂ (fun z => C₀ z i j) (annulus ρ))
    (hU : ∀ i, AnalyticOnNhd ℂ (fun z => U z i) (annulus ρ))
    (hV : ∀ i, AnalyticOnNhd ℂ (fun z => V z i) (annulus ρ))
    (m : ℕ → PhysicalThree) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) (hpar : ∀ k, ((m k).endpoint (-1) 1).re ≤ -r)
    (hdef : ∀ k z, ‖z‖ = 1 → sampleDefect (m k) z ≤ δ k)
    (hlim : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      Tendsto (fun k => (m k).endpoint z n) atTop (𝓝 (schurEndpoint T C₀ U V π₁ πS z n)))
    (hpos : 0 ≤ (schurEndpoint T C₀ U V π₁ πS 1 1).re) : False := by
  let G := schurGenerator T C₀
  let c := schurObservation V
  let w := schurEntrance T U π₁ πS
  let p := fun z => sample (c z) (w z) (G z) 1
  have hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ) :=
    fun i j z hz => schur_generator_analyticAt T C₀ z (fun k l => hT k l z hz) (hTd z hz)
      (fun k l => hC k l z hz) i j
  have hc : ∀ i, AnalyticOnNhd ℂ (fun z => c z i) (annulus ρ) :=
    fun i z hz => analyticAt_const.add (hV i z hz)
  have hw : ∀ i, AnalyticOnNhd ℂ (fun z => w z i) (annulus ρ) :=
    fun i z hz => schur_entrance_analyticAt T U π₁ πS z (fun k l => hT k l z hz) (hTd z hz)
      (fun k => hU k z hz) i
  have hP := exact_powers_of_punctured_physical_limit hρ G c w hG hc hw m δ hδ hdef hlim
  have hp : AnalyticOnNhd ℂ p (annulus ρ) :=
    fun z hz => effective_sample_analyticAt G c w z (fun i j => hG i j z hz)
      (fun i => hc i z hz) (fun i => hw i z hz) 1
  have hconj := conjugation_of_punctured_physical_limit hρ p hp m
    (fun z hz hne => hlim z hz hne 1 (by omega) (by omega))
  have hpneg : (p (-1)).re < 0 := by
    have hN := hlim (-1) (by norm_num) (by norm_num) 1 (by omega) (by omega)
    have hle : (p (-1)).re ≤ -r :=
      le_of_tendsto' ((Complex.continuous_re.tendsto _).comp hN) hpar
    exact hle.trans_lt (neg_lt_zero.mpr hr)
  exact regular_two_state_negative_parity_impossible hρ G c w hG hc hw
    (hP 2 (Or.inl rfl)) (hP 3 (Or.inr rfl)) hconj hpos hpneg

end C153.RegularTwoState
