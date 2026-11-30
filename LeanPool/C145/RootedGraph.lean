/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C145.C145PaperActualResponse
public import LeanPool.C145.C145RootedResidue
public import LeanPool.C145.C145RootPulse
public import LeanPool.C145.RootedContraction
public import LeanPool.C145.RootedTransfer

/-! Universal identification for signed coordinate sources on up to six vertices. -/

@[expose] public section
noncomputable section

open Matrix C145.WeightedGraph C145.CyclicSpectral C145.ActualResponse
open C145.GraphSpectralRealization C145.UncalibratedSmallH2 C145.ObservedKernelRecovery
open scoped BigOperators Topology ContDiff

namespace C145.RootedSix

theorem aligned_tensor_equality {m : ℕ}
    (μ : ℝ) (rates : Fin m → ℝ) (hRates : Function.Injective rates)
    (hPos : ∀ i, 0 < rates i)
    (Q0 Q1 : Fin (m + 1) → Fin (m + 1) → ℝ)
    (a : Fin (m + 1) → ℝ) (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hQ0 : C145PhysicalFrame.ColumnOrthonormal Q0)
    (hQ1 : C145PhysicalFrame.ColumnOrthonormal Q1)
    (ha : ∀ i, a i ≠ 0)
    (hG0 : ∀ v, Q0 v 0 = c) (hG1 : ∀ v, Q1 v 0 = c)
    (r0 r1 : Fin (m + 1))
    (ha0 : ∀ i, a i = σ * Q0 r0 i) (ha1 : ∀ i, a i = σ * Q1 r1 i)
    (hm : m ≤ 5)
    (hH : C145.H2.SamePositive (C145.H2.fullRates μ rates)
      (C145PhysicalFrame.T Q0 a) (C145PhysicalFrame.T Q1 a)) :
    C145PhysicalFrame.C Q0 = C145PhysicalFrame.C Q1 := by
  obtain ⟨R, ⟨hSym, hAdmissible, hDiff, _, hTrace⟩, _⟩ :=
    (C145.H2.physical_pair_H2_counting_trace_residue
      μ rates hRates hPos Q0 Q1 a c hQ0 hQ1 ha hG0 hG1).mp hH
  have hContraction := residue_root_contraction Q0 Q1 hQ0 hQ1 a σ hσ r0 r1
    ha0 ha1 (C145.H2.Res rates R) hDiff
  have hZero := C145.H2.rooted_trace_residue_eq_zero a rates hRates
    (fun j => ha j.succ) hm R hSym hAdmissible hContraction hTrace
  rw [hZero, C145.H2.res_zero] at hDiff
  have hZeroExtension : C145.H2.groundZero (0 : C145.H2.Tensor m) = 0 := by
    funext i j k
    refine Fin.cases ?_ (fun x => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun y => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun z => ?_) k <;> rfl
  rw [hZeroExtension] at hDiff
  have hTensor := (sub_eq_zero.mp hDiff).symm
  funext i j k
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ha i) (ha j)) (ha k))
  have hEntry := congrArg (fun U : C145.H2.Tensor (m + 1) => U i j k) hTensor
  simpa only [C145PhysicalFrame.T] using hEntry

theorem ordinary_jets_determine_rooted_graph {m n : ℕ} {T : ℝ}
    (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
    (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
    (hn0 : ∀ v u, 0 ≤ W0 v u) (hn1 : ∀ v u, 0 ≤ W1 v u)
    (hc0 : (supportGraph W0 hs0).Connected) (hc1 : (supportGraph W1 hs1).Connected)
    (b0 : State m) (b1 : State n)
    (hcyc0 : KrylovCyclic (generator μ W0) b0)
    (hcyc1 : KrylovCyclic (generator μ W1) b1)
    (hm : m ≤ 5)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r0 : Fin (m + 1))
    (hr0 : ∀ v, b0 v = if v = r0 then σ else 0)
    (hnorm1 : (∑ v, b1 v ^ 2) = 1)
    (R0 : Input T → Path m T) (R1 : Input T → Path n T)
    (hR0 : IsGraphResponse hT μ W0 b0 R0) (hR1 : IsGraphResponse hT μ W1 b1 R1)
    (hC0 : ContDiffAt ℝ 2 R0 0) (hC1 : ContDiffAt ℝ 2 R1 0)
    (hFirst : ∀ (g : ℝ → ℝ) (hg : SmoothTemporalTest T g),
      rawFirst b0 R0 (restrictInput T g hg.1.continuous) (endTime T hT) =
      rawFirst b1 R1 (restrictInput T g hg.1.continuous) (endTime T hT))
    (hMixed : ∀ (g h : ℝ → ℝ) (hg : SmoothTemporalTest T g) (hh : SmoothTemporalTest T h),
      rawMixed b0 R0 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
          (endTime T hT) =
      rawMixed b1 R1 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
          (endTime T hT)) :
    m = n ∧ ∃ π : Fin (m + 1) ≃ Fin (n + 1),
      (∀ v u, generator μ W1 (π v) (π u) = generator μ W0 v u) ∧
      (∀ v, b1 (π v) = b0 v) ∧
      (∀ v u, laplacian W1 (π v) (π u) = laplacian W0 v u) := by
  classical
  obtain ⟨S0⟩ := connected_cyclic_graph_has_oriented_spectral_realization
    μ hμ W0 hs0 hn0 hc0 b0 hcyc0
  obtain ⟨S1⟩ := connected_cyclic_graph_has_oriented_spectral_realization
    μ hμ W1 hs1 hn1 hc1 b1 hcyc1
  have hObserved := C145.ObservedKernelRecovery.ordinary_C2_jets_recover_observed_time_kernels
    hT S0.Q S0.rates b0 S1.Q S1.rates b1 S0.orthonormal S1.orthonormal
    R0 R1 (S0.actualResponse hT R0 hR0) (S1.actualResponse hT R1 hR1)
    hC0 hC1 hFirst hMixed
  have hDelays := C145.TimeKernelContinuation.observed_time_kernels_determine_all_nonnegative_delays
    hT S0.Q S0.rates b0 S1.Q S1.rates b1 hObserved.1 hObserved.2
  have hPos {N : ℕ} (rs : Fin (N + 1) → ℝ) (hZero : rs 0 = μ)
      (hRest : ∀ i : Fin N, μ < rs i.succ) (i : Fin (N + 1)) : 0 < rs i := by
    refine Fin.cases ?_ (fun j => lt_trans hμ (hRest j)) i
    simpa only [hZero] using hμ
  obtain ⟨hH1, hB, hH2⟩ := transfer_data_of_delay S0.Q S1.Q S0.rates b0 S1.rates b1
    (hPos S0.rates S0.ground_rate S0.higher) (hPos S1.rates S1.ground_rate S1.higher)
    hDelays.1 hDelays.2
  have hCube := C145.Pulse.sum_cube_eq_of_coincidentPulse_eq S0.Q S1.Q
    S0.rates b0 S1.rates b1 S0.orthonormal S1.orthonormal hB
  have hRootNorm : (∑ v, b0 v ^ 2) = 1 := by
    simp only [hr0, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases hσ with hσ | hσ <;> norm_num [hσ]
  have hCube0 := (C145.Pulse.sum_cube_eq_sign_iff_signed_coordinate b0 hRootNorm σ hσ).mpr
    ⟨r0, hr0⟩
  obtain ⟨r1, hr1⟩ := (C145.Pulse.sum_cube_eq_sign_iff_signed_coordinate b1 hnorm1 σ hσ).mp
    (hCube.symm.trans hCube0)
  let a0 := C145.Pulse.modalOverlap S0.Q b0
  let a1 := C145.Pulse.modalOverlap S1.Q b1
  obtain ⟨e, hSize, heGround, heRates, heOverlaps, hConstant, _⟩ :=
    C145.Pulse.actual_signed_ground_calibration μ S0.c S1.c hμ S0.Q S1.Q
      S0.rates b0 a0 S1.rates b1 a1 S0.orthonormal S1.orthonormal S0.ground S1.ground
      S0.simple S1.simple S0.ground_rate S1.ground_rate S0.higher S1.higher
      S0.positive_overlap S1.positive_overlap (fun _ => rfl) (fun _ => rfl) hH1 hB
  subst n
  let Q1e := columnReindex S1.Q e
  let rates : Fin m → ℝ := fun i => S0.rates i.succ
  have hQ1e := columnReindex_columnOrthonormal S1.Q e S1.orthonormal
  have hG1e (v : Fin (m + 1)) : Q1e v 0 = S0.c := by
    change S1.Q v (e 0) = S0.c
    rw [heGround, S1.ground, ← hConstant]
  have hRates : Function.Injective rates := fun _ _ hij => Fin.succ_inj.mp (S0.simple hij)
  have hRatesPos (i : Fin m) : 0 < rates i := lt_trans hμ (S0.higher i)
  have hFull := fullRates_eq_own μ S0.rates S0.ground_rate
  have hA : (fun i => a1 (e i)) = a0 := funext heOverlaps
  have hReindexedTensor : C145PhysicalFrame.T Q1e a0 =
      (fun i j k => C145PhysicalFrame.T S1.Q a1 (e i) (e j) (e k)) := by
    funext i j k
    simpa only [Q1e, hA] using tensor_columnReindex S1.Q a1 e i j k
  have hHAligned : C145.H2.SamePositive (C145.H2.fullRates μ rates)
      (C145PhysicalFrame.T S0.Q a0) (C145PhysicalFrame.T Q1e a0) := by
    intro s t hs ht
    rw [hFull]
    have hAligned := H_modal_reindex S1.rates (C145PhysicalFrame.T S1.Q a1) e s t
    rw [funext heRates, ← hReindexedTensor] at hAligned
    exact (hH2 s t hs ht).trans hAligned.symm
  have hRoot0 (i : Fin (m + 1)) : a0 i = σ * S0.Q r0 i :=
    modalOverlap_of_root S0.Q b0 σ r0 hr0 i
  have hRoot1 (i : Fin (m + 1)) : a0 i = σ * Q1e r1 i := by
    rw [← heOverlaps i]
    exact modalOverlap_of_root S1.Q b1 σ r1 hr1 (e i)
  have hTensor := aligned_tensor_equality μ rates hRates hRatesPos S0.Q Q1e
    a0 S0.c σ hσ S0.orthonormal hQ1e (fun i => ne_of_gt (S0.positive_overlap i))
    S0.ground hG1e r0 r1 hRoot0 hRoot1 hm hHAligned
  obtain ⟨π, _, _, hGenerator, hPort, hLaplacian⟩ :=
    C145CoordinatePermutation.cubic_equality_spectral_transport
      S0.Q Q1e S0.orthonormal hQ1e hTensor S0.rates a0 μ
  have hGeneratorReindex (v u : Fin (m + 1)) :
      C145CoordinatePermutation.spectralGenerator S1.rates S1.Q v u =
        C145CoordinatePermutation.spectralGenerator S0.rates Q1e v u := by
    unfold C145CoordinatePermutation.spectralGenerator
    congr 1
    simpa only [heRates, Q1e, columnReindex] using
      (e.sum_comp (fun i => S1.rates i * S1.Q v i * S1.Q u i)).symm
  have hPortReindex (v : Fin (m + 1)) :
      b1 v = C145CoordinatePermutation.spectralPort a0 Q1e v := by
    calc
      b1 v = ∑ i, a1 i * S1.Q v i := by
        simpa only [a1, C145.Pulse.modalOverlap, mul_comm] using
          (C145CoordinatePermutation.frame_reconstruction S1.Q S1.orthonormal b1 v).symm
      _ = ∑ i, a1 (e i) * S1.Q v (e i) :=
        (e.sum_comp (fun i => a1 i * S1.Q v i)).symm
      _ = C145CoordinatePermutation.spectralPort a0 Q1e v := by
        simp only [C145CoordinatePermutation.spectralPort, Q1e, columnReindex]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun a => a * S1.Q v (e i)) (heOverlaps i)
  refine ⟨rfl, π, ?_, ?_, ?_⟩
  · intro v u
    rw [← S1.original_generator, ← S0.original_generator, hGeneratorReindex]
    exact hGenerator v u
  · intro v
    rw [hPortReindex, hPort]
    simpa only [C145CoordinatePermutation.spectralPort, a0, C145.Pulse.modalOverlap,
      mul_comm] using C145CoordinatePermutation.frame_reconstruction S0.Q S0.orthonormal b0 v
  · intro v u
    rw [← S1.original_laplacian, ← S0.original_laplacian]
    simpa only [C145CoordinatePermutation.decayLaplacian, hGeneratorReindex] using
      hLaplacian v u

end C145.RootedSix

end
