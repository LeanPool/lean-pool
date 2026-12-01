/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149InfiniteInputUpper
public import LeanPool.C149.C149FaithfulProfileDomain
public import LeanPool.C149.C149ProductPhysicalLower
public import LeanPool.C149.C149RepeatedAllocationLower

/-! The genuine infinite-input budget endpoint at the fixed manuscript controls,
for every fixed N>0, with faithful and supported physical inputs. The upper is
input-independent. The lower inserts the same actual exact-input saturated
product witness at 2T into the larger budget. No exact-input infinity endpoint
is inferred from budget monotonicity or from pointwise finite-ratio limits. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.InfiniteInputBudget
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.ProductPhysicalLower C149.TwoEigenvalueGeometricWrapper
open C149.DRE41.PhysicalWitness C149.DRE41.FixedOutputUmegaki
open C149.DRE44.QubitPhysicalProfileLower C003B.QuantumEntropy

/-- An eventual super-saturation budget admits actual faithful exact-2T
physical witnesses whose unchanged noisy output converges to the plateau. -/
theorem faithful_budget_eventual_eps_witnesses
    (N : ℕ) (hN : 0 < N)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : ∀ᶠ T : ℝ in atTop, 2 * T ≤ x T) :
    ∀ eps : ℝ,0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ faithfulAdmissiblePairs (repeatedHelper N (4/5) (1/5)) .budget (x T),
        (3/2:ℝ)-eps≤noisyOutputValue (sigma0 T) (sigma1 T) P/T := by
  let : NeZero N := ⟨hN.ne'⟩
  have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := C149.RepeatedAllocationLower.repeatedHelper_trace_one hN
  have hy : Tendsto (fun T : ℝ => (2*T)/T) atTop (𝓝 (2:ℝ)) := by
    apply Tendsto.congr' (f₁ := fun _ : ℝ => (2:ℝ)) _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (mul_div_cancel_right₀ 2 hT.ne').symm
  obtain ⟨h,hh,hev,hout⟩ := exists_product_faithful_exact
    (repeatedHelper N (4/5) (1/5)) htau ht (1/2) 1 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sigma0 sigma1 hkappa hK hnoise (fun T => 2*T) hy
  have hout' : Tendsto (fun T => quantumRelEntropy
      (comparisonOutput (repeatedHelper N (4/5) (1/5))
        (repeatedHelper N (4/5) (1/5)) sigma0 sigma1 T)
      (productNoisyReference (repeatedHelper N (4/5) (1/5)) 2 1
        sigma0 sigma1 (h T) T)/T) atTop (𝓝 (3/2:ℝ)) := by
    convert hout using 1; norm_num
  intro eps heps
  have hlower := (tendsto_order.mp hout').1 ((3/2:ℝ)-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hx,hlower] with T he hxT hl
  obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    (repeatedHelper N (4/5) (1/5)) .exact _ _ he.2.1 he.2.2.1 (2*T) he.2.2.2.1
  have hbudget : P ∈ faithfulAdmissiblePairs (repeatedHelper N (4/5) (1/5)) .budget (x T) := by
    refine ⟨⟨hP.1.1,hP.1.2.1,?_⟩,hP.2⟩
    exact hP.1.2.2.le.trans (EReal.coe_le_coe_iff.mpr hxT)
  refine ⟨P,hbudget,?_⟩
  rw [noisyOutputValue,hPA,hPB]
  exact hl.le

/-- Both actual source budget variants reach the plateau whenever the
requested budget eventually dominates 2T; the input ratio need not converge. -/
theorem physical_budget_saturation_tendsto
    (N : ℕ) (hN : 0 < N)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : ∀ᶠ T : ℝ in atTop, 2 * T ≤ x T) :
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) .budget (x T)/T) atTop (𝓝 (3/2:ℝ)) ∧
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) .budget (x T)/T) atTop (𝓝 (3/2:ℝ)) := by
  let : NeZero N := ⟨hN.ne'⟩
  have htau := repeatedHelper_posDef N hN (4/5) (1/5) (by norm_num) (by norm_num)
  have ht := C149.RepeatedAllocationLower.repeatedHelper_trace_one hN
  have hb := (sourceNoise_outputValues_bddAbove _ htau ht (1/2) 1 2 kappa K
    hkappa sigma0 sigma1 hnoise .budget x).mono (fun _ h => h.1)
  have hl := faithful_budget_eventual_eps_witnesses N hN sigma0 sigma1 hkappa hK hnoise x hx
  have hu := InfiniteInputUpper.physical_profile_saturation_limsup N hN .budget
    sigma0 sigma1 hkappa hK hnoise x
  have hf := faithfulProfile_tendsto_of_witnesses_and_supported_limsup
    _ .budget x sigma0 sigma1 hb (3/2) hl hu
  refine ⟨hf,?_⟩
  have hlo : ((3/2:ℝ):EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) .budget (x T)/T:EReal)) atTop := by
    apply ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    filter_upwards [hl eps heps,hb,eventually_gt_atTop (0:ℝ)] with T hlow hbT hT
    obtain ⟨P,hP,hPL⟩ := hlow
    have hs := faithfulWitness_normalized_sandwich _ _ _ _ _ _ hT P hP hbT
    exact hPL.trans (hs.1.trans hs.2)
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hu)

/-- Source infinite-input budget endpoint at fixed helper dimension and
fixed controls. This is a genuine pathwise infinity theorem for both domains. -/
theorem physical_budget_infinite_input_tendsto
    (N : ℕ) (hN : 0 < N)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop atTop) :
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) .budget (x T)/T) atTop (𝓝 (3/2:ℝ)) ∧
    Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) .budget (x T)/T) atTop (𝓝 (3/2:ℝ)) := by
  apply physical_budget_saturation_tendsto N hN sigma0 sigma1 hkappa hK hnoise x
  filter_upwards [hx.eventually (eventually_ge_atTop (2:ℝ)),eventually_gt_atTop (0:ℝ)]
    with T hxT hT
  exact (le_div_iff₀ hT).mp hxT

end C149.InfiniteInputBudget
