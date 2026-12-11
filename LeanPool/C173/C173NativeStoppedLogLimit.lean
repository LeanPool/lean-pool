/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedRemainder
public import LeanPool.C173.C173LikelihoodSubsequence

/-! # Almost-everywhere convergence of the native stopped likelihood -/

@[expose] public section

open Filter MeasureTheory Set Finset ProbabilityTheory
open scoped NNReal Topology

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The exact stopped physical log on a deterministic grid is almost
everywhere measurable under the native harmonic reference measure. -/
theorem nativeStoppedLog_aemeasurable (path : GibbsQuarticPath P K 0 0 T)
    (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    AEMeasurable (nativeStoppedLog path u R τ t n) P := by
  have h0 (i : ι) : Measurable (fun w ↦ path.state 0 w i) :=
    (measurable_pi_apply i).comp ((path.adapted 0 le_rfl).mono (path.past_le 0 le_rfl) le_rfl)
  have hH (j : ℕ) (i : ι) :
      Measurable (fun w ↦ Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg w i) :=
    (measurable_pi_apply i).comp
      ((Call11.measurable_stoppedHeight path (t j).coe_nonneg).mono
        (path.past_le _ (t j).coe_nonneg) le_rfl)
  have hB (j : ℕ) (i : ι) : AEMeasurable (path.noise i (t j)) P :=
    ((path.brownian i).hasLaw_eval (t j)).aemeasurable
  unfold nativeStoppedLog
  refine ((aemeasurable_const.mul (univ.aemeasurable_fun_sum fun i _ ↦
    (h0 i).aemeasurable.pow_const 4)).neg.div_const _).add ?_
  refine (range n).aemeasurable_fun_sum fun j _ ↦ univ.aemeasurable_fun_sum fun i _ ↦ ?_
  exact ((hH j i).aemeasurable.mul ((hB (j + 1) i).sub (hB j i))).sub
    ((aemeasurable_const.mul ((hH j i).aemeasurable.pow_const 2)).div_const _)

/-- The exact continuum exponent in the stopped version of the homogeneous
path likelihood. Its normalizer is kept separate. -/
def nativeStoppedAction (path : GibbsQuarticPath P K 0 0 T)
    (u R τ : ℝ) (w : Ω) : ℝ :=
  (∑ i, nativeStoppedActionCoord path u R τ w i) / (8*T)

/-- For the native harmonic path and the actual first radius stop, the
relative grid log-likelihood converges in measure to the exact physical
continuum action. No density normalization or law change is used here. -/
theorem native_stopped_log_tendstoInMeasure [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R)
    {τ : ℝ} (hτ : 0 < τ) {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ nativeStoppedLog path u R τ (t a) (n a)) atTop
      (nativeStoppedAction path u R τ) := by
  let U (i : ι) (a : ℕ) (w : Ω) :=
    ∑ j ∈ range (n a), (nativeHarmonicCell path (t a) w i j).dw^2
  let Q (i : ι) (a : ℕ) (w : Ω) :=
    Call12.rawQV path i (t a)
      (fun j ↦ stoppedQuadraticWeight path R τ (t a j) (t a j).coe_nonneg i) (n a) w
  have hU (i : ι) : TendstoInMeasure P (U i) atTop (fun _ ↦ τ) :=
    nativeNoiseEnergy_tendsto path hT i ht h0 hend hδ hm hlim
  have hQ (i : ι) : TendstoInMeasure P (Q i) atTop (fun _ ↦ 0) := by
    apply stopped_native_qv_tendsto path hT i hR (fun a ↦ (ht a).monotoneOn _) _ hδ hm hlim
    intro a
    rw [hend, h0, sub_zero]
  let f : ι ⊕ ι → ℕ → Ω → ℝ := Sum.elim U Q
  let g : ι ⊕ ι → Ω → ℝ := Sum.elim (fun _ _ ↦ τ) (fun _ _ ↦ 0)
  have hf (i : ι ⊕ ι) : TendstoInMeasure P (f i) atTop (g i) := by
    cases i with
    | inl i => exact hU i
    | inr i => exact hQ i
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun a ↦
    (nativeStoppedLog_aemeasurable path u R τ (t a) (n a)).aestronglyMeasurable)]
  intro q hq
  obtain ⟨r, hr, hconv⟩ :=
    finite_likelihood_subsequence (univ : Finset (ι ⊕ ι)) (fun i _ ↦ hf i) q hq
  let a (m : ℕ) := q (r m)
  have ha := (hq.comp hr).tendsto_atTop
  have hU' : ∀ᵐ w ∂P, ∀ i, Tendsto (fun m ↦ U i (a m) w) atTop (𝓝 τ) :=
    ae_all_iff.mpr fun i ↦ hconv (Sum.inl i) (Finset.mem_univ _)
  have hQ' : ∀ᵐ w ∂P, ∀ i, Tendsto (fun m ↦ Q i (a m) w) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i ↦ hconv (Sum.inr i) (Finset.mem_univ _)
  have hlog := ae_all_iff.mpr (fun m : ℕ ↦
    native_stopped_log_telescope path u R hT hτ (hδ m) (ht m) (h0 m) (hend m) (hm m))
  refine ⟨r, hr, ?_⟩
  filter_upwards [path.pathwise τ hτ, ae_native_grid_displacement path hτ, hU', hQ', hlog]
    with w hw hdx hu hqv hl
  have hshift : ContinuousOn (path.shifted w) (Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ) := hshift.add hw.1
  let σ := Real.sqrt (2*T)
  let k (m : ℕ) := nativeStopPrefix path R τ (t (a m)) (n (a m)) w
  let cell (i : ι) (m : ℕ) := nativeHarmonicCell path (t (a m)) w i
  let residue (i : ι) (m : ℕ) :=
    ∑ j ∈ range (k m), gridRemainderRow u σ (path.state (t (a m) j) w i) (cell i m j)
  have hRes (i : ι) : Tendsto (residue i) atTop (𝓝 0) := by
    apply native_stopped_remainder_tendsto path u R hτ.le w i hc
      (fun m ↦ ht (a m)) (fun m ↦ h0 (a m)) (fun m ↦ hend (a m)) (fun m ↦ hδ (a m))
      (fun m ↦ hm (a m)) (hlim.comp ha)
    · intro m j hj
      refine hdx (ht (a m) (Nat.le_succ j)) ?_ i
      rw [← hend (a m)]
      exact_mod_cast ht (a m) hj
    · exact ((tendsto_order.1 (hu i)).2 (τ+1) (by linarith)).mono (fun _ h ↦ h.le)
  let bulk (i : ι) (m : ℕ) := nativeGridBulkCoord path u (t (a m)) (k m) w i
  have hBulk (i : ι) : Tendsto (bulk i) atTop (𝓝 (nativeStoppedActionCoord path u R τ w i)) :=
    nativeGridBulkCoord_tendsto path u R hτ.le w hc i
      (fun m ↦ ht (a m)) (fun m ↦ h0 (a m)) (fun m ↦ hend (a m)) (fun m ↦ hδ (a m))
      (fun m ↦ hm (a m)) (hlim.comp ha)
  have hsum := tendsto_finsetSum Finset.univ fun (i : ι) _ ↦
    ((hBulk i).add ((tendsto_const_nhds (x := 6*u*σ^2)).mul (hqv i))).add (hRes i)
  have hEq (m : ℕ) :
      (∑ i, (bulk i m + (6*u*σ^2) * Q i (a m) w + residue i m)) =
        8*T * nativeStoppedLog path u R τ (t (a m)) (n (a m)) w := by
    rw [(hl (a m)).2.2.2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQprefix := stopped_rawQV_eq_prefix path (R := R) hτ.le w i hc (ht (a m)) (h0 (a m))
      (hend (a m)) (hδ (a m)) (hm (a m))
    change Q i (a m) w = _ at hQprefix
    rw [hQprefix]
    simp only [bulk, nativeGridBulkCoord, errorRow_eq_centered_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, residue, cell, σ, k]
    ring
  simpa only [hEq, mul_zero, add_zero, nativeStoppedAction, mul_div_cancel_left₀ _
      (show 8*T ≠ 0 by positivity)] using hsum.div_const (8*T)

end
end C173
