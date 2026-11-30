/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41InputLog
public import LeanPool.C149.C003B.ConeBasics
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! C149/C003-B: finite-time spectral clipping of arbitrary PSD reference blocks.
The max below is scalar functional calculus, never a Loewner lattice max. -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.ClippedReference
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Scalar eigenvalue clipped from below at the exponential floor `exp (-b * T)`. -/
def clippedValue (b T x : ℝ) : ℝ := max x (Real.exp (-b*T))
/-- Negative logarithmic rate per unit time of a clipped eigenvalue. -/
def clippedRate (b T x : ℝ) : ℝ := -Real.log (clippedValue b T x) / T
/-- Reference block with the scalar exponential floor applied by continuous functional calculus. -/
def clippedBlock (A : Matrix H H ℂ) (b T : ℝ) : Matrix H H ℂ :=
  cfc (clippedValue b T) A
/-- Reference rate operator obtained by applying the clipped logarithmic rate to the block. -/
def clippedGenerator (A : Matrix H H ℂ) (b T : ℝ) : Matrix H H ℂ :=
  cfc (clippedRate b T) A

lemma clippedValue_pos (b T x : ℝ) : 0 < clippedValue b T x :=
  (Real.exp_pos _).trans_le (le_max_right _ _)

lemma clippedValue_le_one {b T x : ℝ} (hb : 0 ≤ b) (hT : 0 < T) (hx : x ≤ 1) :
    clippedValue b T x ≤ 1 := by
  exact max_le hx (Real.exp_le_one_iff.mpr (by nlinarith))

lemma clippedRate_bounds {b T x : ℝ} (hb : 0 ≤ b) (hT : 0 < T) (hx : x ≤ 1) :
    0 ≤ clippedRate b T x ∧ clippedRate b T x ≤ b := by
  have hp := clippedValue_pos b T x
  have hlog := Real.log_nonpos hp.le (clippedValue_le_one hb hT hx)
  have hlo : -b*T ≤ Real.log (clippedValue b T x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-b*T))
      (show Real.exp (-b*T) ≤ clippedValue b T x from le_max_right _ _)
  constructor
  · exact div_nonneg (neg_nonneg.mpr hlog) hT.le
  · apply (div_le_iff₀ hT).mpr
    linarith

lemma scalar_small_product {b T x : ℝ} (hb : 0 ≤ b) (hT : 0 < T)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x * clippedRate b T x ∧ x * clippedRate b T x ≤ 1/T := by
  have hr := clippedRate_bounds hb hT hx1
  constructor
  · exact mul_nonneg hx0 hr.1
  · have hz := clippedValue_pos b T x
    have hxz : x ≤ clippedValue b T x := le_max_left _ _
    have hlog : 0 ≤ -Real.log (clippedValue b T x) := by
      exact neg_nonneg.mpr (Real.log_nonpos hz.le (clippedValue_le_one hb hT hx1))
    have hneg := Real.neg_inv_le_log hz.le
    have hzprod : clippedValue b T x * (-Real.log (clippedValue b T x)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (neg_le_neg hneg) hz.le
      simpa only [neg_neg, mul_inv_cancel₀ hz.ne'] using h
    have hprod := (mul_le_mul_of_nonneg_right hxz hlog).trans hzprod
    rw [clippedRate, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hprod hT.le

lemma spectrum_bounds {A : Matrix H H ℂ} (hA : A.PosSemidef) (hA1 : A ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · exact spectrum_nonneg_of_nonneg hA.nonneg hx
  · exact (le_algebraMap_iff_spectrum_le hA.isHermitian.isSelfAdjoint).mp
      (by simpa using hA1) x hx

/-- Exact identity with the actual matrix logarithm of the positive clipped block. -/
theorem clippedGenerator_eq_log {A : Matrix H H ℂ} (hA : A.IsHermitian) (b T : ℝ) :
    clippedGenerator A b T = (-T⁻¹) • CFC.log (clippedBlock A b T) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn f
  rw [clippedGenerator, clippedBlock, CFC.log,
    ← cfc_comp' Real.log (clippedValue b T) A
      ((A.finite_real_spectrum.image _).continuousOn _) (hc _) hA.isSelfAdjoint,
    ← cfc_smul (-T⁻¹) (fun x => Real.log (clippedValue b T x)) A (hc _)]
  congr 1
  funext x
  simp only [clippedRate, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Zero reference eigenvalues are allowed; the floor makes its own block strictly positive. -/
theorem clippedBlock_strictlyPositive {A : Matrix H H ℂ} (hA : A.IsHermitian) (b T : ℝ) :
    IsStrictlyPositive (clippedBlock A b T) := by
  apply (cfc_isStrictlyPositive_iff _ A (A.finite_real_spectrum.continuousOn _)
    hA.isSelfAdjoint).mpr
  intro x hx
  exact clippedValue_pos b T x

/-- The exact finite-time generator has all ordinary spectral rates in [0,b]. -/
theorem clippedGenerator_bounds {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (hA1 : A ≤ 1) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T) :
    0 ≤ clippedGenerator A b T ∧ clippedGenerator A b T ≤ b • (1 : Matrix H H ℂ) := by
  constructor
  · exact cfc_nonneg fun x hx => (clippedRate_bounds hb hT (spectrum_bounds hA hA1 hx).2).1
  · have hh := cfc_le_algebraMap (clippedRate b T) b A
      (fun x hx => (clippedRate_bounds hb hT (spectrum_bounds hA hA1 hx).2).2)
      (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint
    change cfc (clippedRate b T) A ≤ b • (1 : Matrix H H ℂ)
    simpa only [Algebra.algebraMap_eq_smul_one] using hh

/-- The generator is uniformly bounded by its crossed preparation cap. -/
theorem norm_clippedGenerator_le {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (hA1 : A ≤ 1) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T) :
    ‖clippedGenerator A b T‖ ≤ b := by
  apply norm_cfc_le hb
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (clippedRate_bounds hb hT
    (spectrum_bounds hA hA1 hx).2).1]
  exact (clippedRate_bounds hb hT (spectrum_bounds hA hA1 hx).2).2

/-- The input block times its own capped logarithmic generator is O(1/T). -/
theorem norm_block_mul_clippedGenerator_le {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (hA1 : A ≤ 1) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T) :
    ‖A * clippedGenerator A b T‖ ≤ 1/T := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn f
  have heq : A * clippedGenerator A b T = cfc (fun x => x * clippedRate b T x) A := by
    change A * cfc (clippedRate b T) A = cfc (fun x => id x * clippedRate b T x) A
    rw [cfc_mul id (clippedRate b T) A (hc _) (hc _), cfc_id ℝ A hA.isHermitian.isSelfAdjoint]
  rw [heq]
  apply norm_cfc_le (div_nonneg zero_le_one hT.le)
  intro x hx
  obtain ⟨hx0,hx1⟩ := spectrum_bounds hA hA1 hx
  obtain ⟨hlo,hhi⟩ := scalar_small_product hb hT hx0 hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hlo] using hhi

/-- The spectral floor is below the additive floor, which is at most twice
it. These are pointwise scalar comparisons transported through the same CFC. -/
theorem clippedBlock_order_comparison {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (b T : ℝ) :
    A ≤ clippedBlock A b T ∧
    clippedBlock A b T ≤ A + Real.exp (-b*T) • (1 : Matrix H H ℂ) ∧
    A + Real.exp (-b*T) • (1 : Matrix H H ℂ) ≤ (2:ℝ) • clippedBlock A b T := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn f
  have hadd : cfc (fun x : ℝ => x + Real.exp (-b*T)) A =
      A + Real.exp (-b*T) • (1 : Matrix H H ℂ) := by
    change cfc (fun x : ℝ => id x + (fun _ : ℝ => Real.exp (-b*T)) x) A = _
    rw [cfc_add A id (fun _ => Real.exp (-b*T)) (hc _) (hc _),
      cfc_id ℝ A hA.isHermitian.isSelfAdjoint,
      cfc_const (Real.exp (-b*T)) A hA.isHermitian.isSelfAdjoint]
    rw [Algebra.algebraMap_eq_smul_one]
  constructor
  · have h := cfc_mono (a := A) (f := id) (g := clippedValue b T)
      (fun x hx => le_max_left _ _) (hc _) (hc _)
    change A ≤ cfc (clippedValue b T) A
    simpa only [cfc_id ℝ A hA.isHermitian.isSelfAdjoint] using h
  constructor
  · rw [← hadd]
    apply cfc_mono (hf := hc _) (hg := hc _)
    intro x hx
    exact max_le ((le_add_iff_nonneg_right _).mpr (Real.exp_nonneg _))
      ((le_add_iff_nonneg_left _).mpr (spectrum_nonneg_of_nonneg hA.nonneg hx))
  · rw [← hadd]
    change cfc (fun x : ℝ => x + Real.exp (-b*T)) A ≤ (2:ℝ) • cfc (clippedValue b T) A
    rw [← cfc_smul (2:ℝ) (clippedValue b T) A (hc _)]
    apply cfc_mono (hf := hc _) (hg := hc _)
    intro x hx
    dsimp [clippedValue, smul_eq_mul]
    have hx1 := le_max_left x (Real.exp (-b*T))
    have hx2 := le_max_right x (Real.exp (-b*T))
    linarith

/-- PSD trace-one normalization supplies tau≤I; it is not an extra physical
feasibility assumption. Faithfulness is unnecessary for this normalization. -/
theorem trace_one_le_identity {τ : Matrix H H ℂ} (hτ : τ.PosSemidef)
    (htr : C003B.PositiveTrace.rTr τ = 1) : τ ≤ 1 := by
  have h := C003B.ConeBasics.psd_le_trace_identity hτ
  change (1 - τ).PosSemidef
  simpa only [htr, Complex.ofReal_one, one_smul] using h

/-- A block commutes only with its own scalar-CFC generator. Cross-label
commutation is neither used nor asserted. -/
theorem block_commute_clippedGenerator {A : Matrix H H ℂ} (hA : A.IsHermitian)
    (b T : ℝ) : Commute A (clippedGenerator A b T) := by
  exact (hA.isSelfAdjoint.commute_cfc (Commute.refl A) (clippedRate b T)).symm

/-- Finite-time weighted compatibility error for arbitrary physical reference
blocks with fixed sum. The alpha/beta caps are crossed as in source 41.7. -/
theorem norm_cross_compatibility_le
    {A₀ A₁ τ : Matrix H H ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hsum : A₀ + A₁ = τ) (hτ1 : τ ≤ 1)
    {α β T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hT : 0 < T) :
    ‖clippedGenerator A₀ β T * τ * clippedGenerator A₁ α T‖ ≤ (α+β)/T := by
  have hA₀1 : A₀ ≤ 1 := by
    apply le_trans (b := τ) _ hτ1
    rw [← hsum]
    exact le_add_of_nonneg_right hA₁.nonneg
  have hA₁1 : A₁ ≤ 1 := by
    apply le_trans (b := τ) _ hτ1
    rw [← hsum]
    exact le_add_of_nonneg_left hA₀.nonneg
  let G₀ := clippedGenerator A₀ β T
  let G₁ := clippedGenerator A₁ α T
  have hG₀ : ‖G₀‖ ≤ β := norm_clippedGenerator_le hA₀ hA₀1 hβ hT
  have hG₁ : ‖G₁‖ ≤ α := norm_clippedGenerator_le hA₁ hA₁1 hα hT
  have hsmall₀ : ‖G₀*A₀‖ ≤ 1/T := by
    rw [← (block_commute_clippedGenerator hA₀.isHermitian β T).eq]
    exact norm_block_mul_clippedGenerator_le hA₀ hA₀1 hβ hT
  have hsmall₁ : ‖A₁*G₁‖ ≤ 1/T :=
    norm_block_mul_clippedGenerator_le hA₁ hA₁1 hα hT
  have hsplit : G₀*τ*G₁ = (G₀*A₀)*G₁ + G₀*(A₁*G₁) := by
    rw [← hsum, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  change ‖G₀*τ*G₁‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖(G₀*A₀)*G₁‖ + ‖G₀*(A₁*G₁)‖ := norm_add_le _ _
    _ ≤ (1/T)*α + β*(1/T) := by
      apply add_le_add
      · exact (norm_mul_le _ _).trans
          (mul_le_mul hsmall₀ hG₁ (norm_nonneg _) (div_nonneg zero_le_one hT.le))
      · exact (norm_mul_le _ _).trans
          (mul_le_mul hG₀ hsmall₁ (norm_nonneg _) hβ)
    _ = (α+β)/T := by ring

/-- The weighted compatibility error vanishes for arbitrary moving blocks.
No convergence of the blocks themselves is needed for this fact. -/
theorem cross_compatibility_tendsto_zero
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htime : Tendsto time atTop atTop) :
    Tendsto (fun k => clippedGenerator (A₀ k) β (time k) * τ *
      clippedGenerator (A₁ k) α (time k)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ k in atTop, ‖clippedGenerator (A₀ k) β (time k) * τ *
      clippedGenerator (A₁ k) α (time k)‖ ≤ (α+β)/time k := by
    filter_upwards [htime.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact norm_cross_compatibility_le (hA₀ k) (hA₁ k) (hsum k) hτ1 hα hβ hk
  have hc : Tendsto (fun k => (α+β)/time k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp htime).const_mul (α+β)
  simpa only [sub_zero] using squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hb hc

/-- Any convergent capped-generator subsequence is exactly tau-compatible.
The convergence premises are ordinary compactness outputs; compatibility is
proved from the finite-time physical block identity, not assumed. -/
theorem limit_compatible
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ G₀ G₁ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htime : Tendsto time atTop atTop)
    (hG₀ : Tendsto (fun k => clippedGenerator (A₀ k) β (time k)) atTop (𝓝 G₀))
    (hG₁ : Tendsto (fun k => clippedGenerator (A₁ k) α (time k)) atTop (𝓝 G₁)) :
    G₀ * τ * G₁ = 0 := by
  exact tendsto_nhds_unique ((hG₀.mul tendsto_const_nhds).mul hG₁)
    (cross_compatibility_tendsto_zero A₀ A₁ τ time hA₀ hA₁ hsum hτ1 hα hβ htime)

/-- Closed spectral caps pass to any compactness limit, including tied or
vanishing rates. There is no eigenbasis continuity assumption here. -/
theorem limit_bounds
    (A : ℕ → Matrix H H ℂ) (G : Matrix H H ℂ) (time : ℕ → ℝ)
    (hA : ∀ k, (A k).PosSemidef) (hA1 : ∀ k, A k ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (htime : Tendsto time atTop atTop)
    (hG : Tendsto (fun k => clippedGenerator (A k) b (time k)) atTop (𝓝 G)) :
    0 ≤ G ∧ G ≤ b • (1 : Matrix H H ℂ) := by
  apply isClosed_Icc.mem_of_tendsto hG
  filter_upwards [htime.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  exact clippedGenerator_bounds (hA k) (hA1 k) hb hk

/-- The finite-time estimate with physical normalization expressed literally
as the trace of the fixed helper. -/
theorem norm_cross_compatibility_le_of_trace_one
    {A₀ A₁ τ : Matrix H H ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hsum : A₀ + A₁ = τ) (htr : C003B.PositiveTrace.rTr τ = 1)
    {α β T : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hT : 0 < T) :
    ‖clippedGenerator A₀ β T * τ * clippedGenerator A₁ α T‖ ≤ (α+β)/T := by
  have hτ : τ.PosSemidef := hsum ▸ hA₀.add hA₁
  exact norm_cross_compatibility_le hA₀ hA₁ hsum (trace_one_le_identity hτ htr) hα hβ hT

end C149.ClippedReference
