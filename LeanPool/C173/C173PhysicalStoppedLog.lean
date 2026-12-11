/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StoppedNativeQV
public import LeanPool.C173.C173Call13StoppedLogCore
public import LeanPool.C173.C173PhysicalIncrement

/-! The exact native stopped-grid likelihood in the coordinates of Eq. (19). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace C173

variable {ι : Type*} [Fintype ι]

/-- The actual one-vector log factor in the predictable tilt. -/
def gaussianLogFactor (v : ℝ≥0) (c y : ι → ℝ) : ℝ :=
  ∑ i, (c i * y i - (v : ℝ) * (c i) ^ 2 / 2)

theorem weight_eq_exp_log (v : ℝ≥0) (c y : ι → ℝ) :
    Call01.weight v c y = ENNReal.ofReal (Real.exp (gaussianLogFactor v c y)) := by
  rw [gaussianLogFactor, Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _).symm

variable {Ω : Type*}

/-- The exact grid product is the exponential of the sum of its real log factors. -/
theorem gridWeight_eq_exp_log (r : Ω → ℝ≥0∞) (v : ℕ → ℝ≥0)
    (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ) (w : Ω) :
    Call01.gridWeight r v a Y n w =
      r w * ENNReal.ofReal
        (Real.exp (∑ j ∈ Finset.range n, gaussianLogFactor (v j) (a j w) (Y j w))) := by
  induction n with
  | zero => simp [Call01.gridWeight]
  | succ n ih =>
    change Call01.gridWeight r v a Y n w * Call01.weight (v n) (a n w) (Y n w) = _
    rw [ih, weight_eq_exp_log, Finset.sum_range_succ, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]

variable [MeasurableSpace Ω] {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- A physical cell of the harmonic path, using the actual integrated force. -/
def nativeHarmonicCell (path : GibbsQuarticPath P K 0 0 T)
    (t : ℕ → ℝ≥0) (w : Ω) (i : ι) (j : ℕ) : Call02.Step ℝ :=
  ⟨path.noise i (t (j + 1)) w - path.noise i (t j) w,
    ∫ s in (t j : ℝ)..(t (j + 1) : ℝ), quarticForce K 0 0 (path.state s w) i,
    (t (j + 1) : ℝ) - t j⟩

/-- The real exponent apart from the initial normalizer ratio. -/
def nativeStoppedLog (path : GibbsQuarticPath P K 0 0 T)
    (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  -(u * ∑ i, (path.state 0 w i) ^ 4) / (4 * T) +
    ∑ j ∈ Finset.range n, gaussianLogFactor (t (j + 1) - t j)
      (Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg w)
      (Call01.rawIncrement path (t j) (t (j + 1)) w)

/-- The length of the initial prefix of cells whose left endpoint is active. -/
def nativeStopPrefix (path : GibbsQuarticPath P K 0 0 T)
    (R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j ↦ w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg)).card

theorem nativeStopPrefix_eq (path : GibbsQuarticPath P K 0 0 T)
    {R τ : ℝ} {t : ℕ → ℝ≥0} {n k : ℕ} {w : Ω} (hk : k ≤ n)
    (h : ∀ j ≤ n, w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg ↔ j < k) :
    nativeStopPrefix path R τ t n w = k := by
  classical
  unfold nativeStopPrefix
  have he : (Finset.range n).filter
      (fun j ↦ w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg) = Finset.range k := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨fun ⟨hj, hj'⟩ ↦ (h j hj.le).1 hj', fun hj ↦
      ⟨hj.trans_le hk, (h j (hj.le.trans hk)).2 hj⟩⟩
  rw [he, Finset.card_range]

/-- The exact finite tilt with the actual Gibbs start uses the printed
normalizer ratio and real exponent. -/
theorem nativeStoppedWeight_eq_exp (path : GibbsQuarticPath P K 0 0 T)
    (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    Call01.gridWeight (Call11.initialWeight path u) (fun j ↦ t (j + 1) - t j)
        (fun j ↦ Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n w =
      ENNReal.ofReal ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (nativeStoppedLog path u R τ t n w)) := by
  rw [gridWeight_eq_exp_log, nativeStoppedLog, Real.exp_add, ← mul_assoc,
    ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  rfl

private theorem cells_eq_sum (f : ℕ → ℝ) (j n : ℕ) :
    Call13.cells f j n = ∑ i ∈ Finset.range n, f (j + i) := by
  induction n generalizing j with
  | zero => simp [Call13.cells]
  | succ n ih =>
    rw [Call13.cells, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, add_comm (f j : ℝ)]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ congrArg f (by omega))

/-- The native log, with the true state, Brownian increments and integrated
harmonic forces, equals the endpoint and bulk action plus the three grid errors. -/
theorem native_stopped_log_telescope (path : GibbsQuarticPath P K 0 0 T)
    (u R : ℝ) (hT : 0 < T) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t)
    (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = τ)
    (hmesh : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    ∀ᵐ w ∂P,
      let k := nativeStopPrefix path R τ t n w
      k ≤ n ∧
      radiusStop path R τ w ≤ (t k : ℝ) ∧ (t k : ℝ) - radiusStop path R τ w ≤ δ ∧
      8 * T * nativeStoppedLog path u R τ t n w =
        ∑ i, (-u * ((path.state 0 w i)^4 + (path.state (t k) w i)^4) +
          ∑ j ∈ Finset.range k,
            (Call13.limitingRow u T (path.state (t j) w i) (nativeHarmonicCell path t w i j) +
              Call13.errorRow u (Real.sqrt (2*T)) (path.state (t j) w i)
                (nativeHarmonicCell path t w i j))) := by
  let σ := Real.sqrt (2*T)
  have hσ : σ ^ 2 = 2*T := Real.sq_sqrt (by positivity)
  have hspos : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσi : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
  have hinc := ae_physical_increment_eq_noise_sub_force path.noise T K 0 0 path.shifted
    (H := τ) (path.pathwise τ hτ)
  filter_upwards [path.pathwise τ hτ, hinc] with w hw hi
  have hshift : ContinuousOn (path.shifted w) (Icc 0 τ) :=
    continuousOn_pi.2 fun i t' ht' ↦ (hw.2 t' ht' i).continuousAt.continuousWithinAt
  have hstate : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ) := hshift.add hw.1
  obtain ⟨k, hk, hactive, hf, hclose⟩ :=
    radius_stop_grid_prefix path hτ.le hδ w hstate ht h0 hend hmesh
  dsimp only
  rw [nativeStopPrefix_eq path hk hactive]
  refine ⟨hk, hf, hclose, ?_⟩
  have hx (i : ι) (j : ℕ) (hj : j < k) :
      path.state (t (j + 1)) w i = path.state (t j) w i +
        Call02.dx (nativeHarmonicCell path t w i j) σ := by
    have htj : (t (j + 1) : ℝ) ≤ τ := by
      rw [← hend]
      exact_mod_cast ht ((Nat.succ_le_of_lt hj).trans hk)
    have hjorder : (t j : ℝ) ≤ t (j + 1) := by exact_mod_cast ht (Nat.le_succ j)
    have he := congrFun (hi (t j).coe_nonneg hjorder htj).2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.toNNReal_coe] at he
    have hint := (hi (t j).coe_nonneg hjorder htj).1
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj] at he
    change path.state (t (j + 1)) w i - path.state (t j) w i =
      Call02.dx (nativeHarmonicCell path t w i j) σ at he
    linarith only [he]
  let θ j := Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg w
  let E (i : ι) (j : ℕ) :=
    θ j i * (nativeHarmonicCell path t w i j).dw -
       (nativeHarmonicCell path t w i j).dt * (θ j i) ^ 2 / 2
  have hlogrow (j : ℕ) :
      gaussianLogFactor (t (j + 1) - t j) (θ j)
        (Call01.rawIncrement path (t j) (t (j + 1)) w) = ∑ i, E i j := by
    have htj : t j ≤ t (j + 1) := ht (Nat.le_succ j)
    simp only [gaussianLogFactor, E, nativeHarmonicCell, Call01.rawIncrement, NNReal.coe_sub htj]
  have hE0 (i : ι) (j : ℕ) (hj : j < n) (hjk : ¬ j < k) : E i j = 0 := by
    have hno : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg :=
      fun hm ↦ hjk ((hactive j hj.le).mp hm)
    simp [E, θ, Call11.stoppedHeight, hno]
  have hrows (i : ι) (j : ℕ) (hj : j < k) :
      8 * T * E i j =
        Call02.gridRow u σ (path.state (t j) w i) (nativeHarmonicCell path t w i j) := by
    have hm := (hactive j (hj.le.trans hk)).mpr hj
    simp only [E, θ, Call11.stoppedHeight, ite_eq_left hm, div_eq_mul_inv]
    simpa only [σ, neg_mul, div_eq_mul_inv, one_mul] using
      (Call13.scaled_gaussian_log_row u T σ σ⁻¹ (1 / 2) (path.state (t j) w i)
        (nativeHarmonicCell path t w i j) hσ hσi (by norm_num))
  have sumcut (i : ι) : (∑ j ∈ Finset.range n, E i j) = ∑ j ∈ Finset.range k, E i j :=
    (Finset.sum_subset (Finset.range_mono hk) (fun j hj hjk ↦
      hE0 i j (Finset.mem_range.mp hj) (fun h ↦ hjk (Finset.mem_range.mpr h)))).symm
  have hinit : 8 * T * (-(u * ∑ i, (path.state 0 w i)^4) / (4*T)) =
      ∑ i, -2 * u * (path.state 0 w i)^4 := by
    rw [← Finset.mul_sum]
    field_simp [hT.ne']
    ring
  have hseparate : 8 * T * nativeStoppedLog path u R τ t n w =
      ∑ i, (-2 * u * (path.state 0 w i)^4 + ∑ j ∈ Finset.range k, 8 * T * E i j) := by
    change 8 * T * (-(u * ∑ i, (path.state 0 w i)^4) / (4*T) +
      ∑ j ∈ Finset.range n, gaussianLogFactor (t (j+1) - t j) (θ j)
        (Call01.rawIncrement path (t j) (t (j+1)) w)) = _
    simp_rw [hlogrow]
    rw [mul_add, hinit, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sumcut, Finset.mul_sum]
  rw [hseparate]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrid : (∑ j ∈ Finset.range k, 8 * T * E i j) =
      ∑ j ∈ Finset.range k,
        Call02.gridRow u σ (path.state (t j) w i) (nativeHarmonicCell path t w i j) :=
    Finset.sum_congr rfl fun j hj ↦ hrows i j (Finset.mem_range.mp hj)
  rw [hgrid]
  simpa only [cells_eq_sum, Nat.zero_add, h0] using
    (Call13.physical_prefix_telescope u T σ hσ (fun j ↦ path.state (t j) w i)
      (nativeHarmonicCell path t w i) k (hx i))

end C173
