/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateC1

public import LeanPool.ThreeFourStateParity.ThreeState.AnalyticParityWinding

public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # C153 C.1 bounded-rate branch: actual analytic three-state endpoint -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset MeasureTheory
open scoped Topology Matrix.Norms.Operator BigOperators

namespace C153.BoundedPhysical
open C153.FiniteSampleCH C153.FiniteSampleResidual C153.ThreeStateC1
open C153.PhysicalTimeK C153.PMFFourierRecursion C153.AnnularLogLift

/-- Entries are continuous linear functionals with the actual operator norm. -/
def matrixEntry (i j : Fin 3) : MatThree →L[ℂ] ℂ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : MatThree →ₗ[ℂ] ℂ).toContinuousLinearMap

@[simp] theorem matrixEntry_apply (i j : Fin 3) (M : MatThree) :
    matrixEntry i j M = M i j := rfl

theorem matrix_as_scalar_singles (M : MatThree) :
    M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Matrix.single i j (1 : ℂ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

theorem continuous_of_entries {X : Type*} [TopologicalSpace X] (A : X → MatThree)
    (h : ∀ i j, Continuous fun x => A x i j) : Continuous A := by
  have hA : A = fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      A x i j • Matrix.single i j (1 : ℂ) := funext fun x => matrix_as_scalar_singles (A x)
  rw [hA]
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => (h i j).smul continuous_const))

theorem analyticAt_of_entries (A : ℂ → MatThree) (z : ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun x => A x i j) z) : AnalyticAt ℂ A z := by
  have hA : A = fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      A x i j • Matrix.single i j (1 : ℂ) := funext fun x => matrix_as_scalar_singles (A x)
  rw [hA]
  exact Finset.analyticAt_fun_sum _ (fun i _ => Finset.analyticAt_fun_sum _
    (fun j _ => (h i j).smul analyticAt_const))

theorem tilted_entry_analyticAt (m : PhysicalThree) {z : ℂ} (hz : z ≠ 0) (i j : Fin 3) :
    AnalyticAt ℂ (fun w => m.tilted w i j) z := by
  unfold Model.tilted
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro r _
  exact analyticAt_const.mul ((analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).zpow hz)

theorem physical_sample_analyticAt (m : PhysicalThree) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (fun w => m.endpoint w n) z := by
  have hA := analyticAt_of_entries m.tilted z (tilted_entry_analyticAt m hz)
  have hs : AnalyticAt ℂ (fun w => n • m.tilted w) z := by
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    exact (analyticAt_const (v := (n : ℂ))).fun_smul hA
  have hE : AnalyticAt ℂ (fun w => NormedSpace.exp (n • m.tilted w)) z :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (n • m.tilted z)).comp
      (f := fun w => n • m.tilted w) hs
  unfold Model.endpoint visible
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply AnalyticAt.mul _ analyticAt_const
  have he : AnalyticAt ℂ (fun w => matrixEntry i j (NormedSpace.exp (n • m.tilted w))) z :=
    ((matrixEntry i j).analyticAt _).comp hE
  simpa only [matrixEntry_apply] using he

/-- The physical mass at the unit character is the actual preparation mass,
not an independently normalized visible scalar. -/
theorem physical_sample_at_one (m : PhysicalThree) (n : ℕ) : m.endpoint 1 n = 1 := by
  rw [← physicalTimeLaw_fourier m n 1 (norm_one : ‖(1 : ℂ)‖ = 1)]
  simp [pmfFourier, _root_.one_zpow]

/-- Conjugation symmetry of the literal Fourier expectation of an
integer-displacement law. -/
theorem physical_sample_conjugation (m : PhysicalThree) (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    m.endpoint (star z) n = star (m.endpoint z n) := by
  have hc : ‖star z‖ = 1 := by simpa using hz
  rw [← physicalTimeLaw_fourier m n _ hc, ← physicalTimeLaw_fourier m n z hz]
  unfold pmfFourier
  change (∫ x : ℤ, (starRingEnd ℂ z) ^ x ∂(physicalTimeLaw m n).toMeasure) =
    (starRingEnd ℂ) (∫ x : ℤ, z ^ x ∂(physicalTimeLaw m n).toMeasure)
  rw [← integral_conj]
  simp_rw [map_zpow₀]

private theorem annulus_mem_ne_zero {ρ : ℝ} {z : ℂ} (hz : z ∈ annulus ρ) : z ≠ 0 := by
  intro e
  subst z
  exact (not_lt_of_ge (Real.exp_pos (-ρ)).le) (by simpa using hz.1)

private theorem logarithm_mem_strip {ρ : ℝ} {z : ℂ} (hz : z ∈ annulus ρ) :
    Complex.log z ∈ strip ρ := by
  change -ρ < (Complex.log z).re ∧ (Complex.log z).re < ρ
  rw [Complex.log_re]
  exact ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (annulus_mem_ne_zero hz))).mpr hz.1,
    (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (annulus_mem_ne_zero hz))).mpr hz.2⟩

/-- An analytic scalar identity on the full central circle extends to the
annulus. The accumulation points are explicit nonzero imaginary strip points
tending to zero, and principal log is used only to obtain a preimage. -/
theorem annular_identity_from_circle {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (annulus ρ)) (hcircle : ∀ z : ℂ, ‖z‖ = 1 → F z = 0) :
    ∀ z ∈ annulus ρ, F z = 0 := by
  let f : ℂ → ℂ := fun t => F (Complex.exp t)
  have ha : AnalyticOnNhd ℂ f (strip ρ) :=
    fun t ht => (hF _ (exp_mem_annulus ht)).comp analyticAt_id.cexp
  let v : ℕ → ℂ := fun n => Complex.I * (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)
  have vl : Tendsto v atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
    simpa only [v, Complex.ofReal_zero, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := Complex.I)).mul hc
  have hz (n : ℕ) : f (v n) = 0 := by
    apply hcircle
    rw [Complex.norm_exp]
    simp [v, Complex.mul_re]
  have vn (n : ℕ) : v n ≠ 0 := by
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : 0 < 1 / ((n : ℝ) + 1))))
  have hcl : (0 : ℂ) ∈ closure ({t | f t = 0} \ {(0 : ℂ)}) :=
    mem_closure_of_tendsto vl (Eventually.of_forall fun n => ⟨hz n, vn n⟩)
  have heq := ha.eqOn_zero_of_preconnected_of_mem_closure (strip_convex ρ).isPreconnected
    (zero_mem_strip hρ) hcl
  intro z hz'
  have hval : F (Complex.exp (Complex.log z)) = 0 := heq (logarithm_mem_strip hz')
  rwa [Complex.exp_log (annulus_mem_ne_zero hz')] at hval

/-- Actual two- and three-sample endpoint defect at a Fourier point. -/
def sampleDefect (m : PhysicalThree) (z : ℂ) : ℝ :=
  max ‖m.endpoint z 2 - m.endpoint z 1 ^ 2‖ ‖m.endpoint z 3 - m.endpoint z 1 ^ 3‖

theorem sampleDefect_eq_actual_fourier (m : PhysicalThree) {z : ℂ} (hz : ‖z‖ = 1) :
    sampleDefect m z =
      max ‖pmfFourier (physicalTimeLaw m 2) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 2‖
          ‖pmfFourier (physicalTimeLaw m 3) z - (pmfFourier (physicalTimeLaw m 1) z) ^ 3‖ := by
  simp only [sampleDefect, physicalTimeLaw_fourier _ _ _ hz]

/-- A genuine three-state prepare-once model cannot have identically exact
samples at orders 2 and 3 on the circle together with negative parity. -/
theorem physical_zero_defect_negative_parity_impossible (m : PhysicalThree)
    (hpar : (m.endpoint (-1) 1).re < 0)
    (hexact : ∀ z : ℂ, ‖z‖ = 1 → sampleDefect m z = 0) : False := by
  let G := m.tilted
  let p := fun z => m.endpoint z 1
  have hp : AnalyticOnNhd ℂ p (annulus 1) :=
    fun _ hz => physical_sample_analyticAt m (annulus_mem_ne_zero hz) 1
  have ha (n : ℕ) :
      AnalyticOnNhd ℂ (fun z => m.endpoint z n - p z ^ n) (annulus 1) := by
    intro z hz
    exact (physical_sample_analyticAt m (annulus_mem_ne_zero hz) n).sub ((hp z hz).pow n)
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) :
      m.endpoint z 2 = p z ^ 2 ∧ m.endpoint z 3 = p z ^ 3 := by
    have h₂ := le_max_left ‖m.endpoint z 2 - p z ^ 2‖ ‖m.endpoint z 3 - p z ^ 3‖
    have h₃ := le_max_right ‖m.endpoint z 2 - p z ^ 2‖ ‖m.endpoint z 3 - p z ^ 3‖
    change ‖m.endpoint z 2 - p z ^ 2‖ ≤ sampleDefect m z at h₂
    change ‖m.endpoint z 3 - p z ^ 3‖ ≤ sampleDefect m z at h₃
    rw [hexact z hz] at h₂ h₃
    exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp h₂), sub_eq_zero.mp (norm_le_zero_iff.mp h₃)⟩
  have h₂ := annular_identity_from_circle (ρ := 1) zero_lt_one _ (ha 2)
    (fun z hz => sub_eq_zero.mpr (hcircle z hz).1)
  have h₃ := annular_identity_from_circle (ρ := 1) zero_lt_one _ (ha 3)
    (fun z hz => sub_eq_zero.mpr (hcircle z hz).2)
  have hdet (z : ℂ) (hz : z ∈ annulus 1) :
      (Matrix.scalar (Fin 3) (p z) - NormedSpace.exp (G z)).det = 0 := by
    have h := physical_sample_residual_identity m z (p z)
    dsimp only at h
    change (Matrix.scalar (Fin 3) (m.endpoint z 1) - NormedSpace.exp (G z)).det = 0
    rw [h]
    have htwo : m.endpoint z 2 = p z ^ 2 := sub_eq_zero.mp (h₂ z hz)
    have hthree : m.endpoint z 3 = p z ^ 3 := sub_eq_zero.mp (h₃ z hz)
    simp [Finset.sum_range_succ, m.endpoint_zero, htwo, hthree, p]
  have hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus 1) :=
    fun i j _ hz => tilted_entry_analyticAt m (annulus_mem_ne_zero hz) i j
  have hpos : 0 ≤ (p 1).re := by
    dsimp only [p]
    rw [physical_sample_at_one]
    norm_num
  exact C153.C4.analytic_exp_eigenvalue_negative_parity_impossible zero_lt_one G p hG hp hdet
    (physical_sample_conjugation m 1) hpos hpar

end C153.BoundedPhysical
