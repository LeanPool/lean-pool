/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringCenteredGaussianSeat
import LeanPool.C173.C173NativeSpringNativePairReadback

/-! # Finite compactly supported OU probes on the original observation law -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace C173.Call47

open C173.SpringBridge
open C173.Pathwise C173.RootDensity

/-- All finitely many actual three-date bridge probes and any retained
original observation dates belong to the same original Gaussian sample.
The proof is a continuous linear map of the actual physical date vector
and does not draw an auxiliary Gaussian law. -/
theorem nativeProfile_bridge_augment {Ω I J : Type*} [MeasurableSpace Ω]
    [Finite J] [Finite I] {P : Measure Ω} (α : ℝ) (t : J → ℝ) (Y : J → Ω → ℝ)
    (a b c : I → J) (hG : HasGaussianLaw (fun w j ↦ Y j w) P) :
    HasGaussianLaw (fun w (j : I ⊕ J) ↦
      Sum.elim (fun i ↦ measuredBrightBridge α t Y (a i) (b i) (c i) w)
        (fun j ↦ Y j w) j) P := by
  let : Fintype J := Fintype.ofFinite J
  let : Fintype I := Fintype.ofFinite I
  let L : (J → ℝ) →L[ℝ] ((I ⊕ J) → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim (fun i ↦ brightBridgeLinear α t (a i) (b i) (c i))
      ContinuousLinearMap.proj)
  have h := hG.map_fun L
  apply h.congr
  filter_upwards with w
  ext j
  rcases j with i | j
  · rfl
  · rfl

/-- Centered covariance seating for an arbitrary finite family of the
same measured original OU bridge probes and original path samples.
Individual probe cross-covariances have the exact compactly supported
bridge kernel, and separated probe intervals are mutually orthogonal. -/
theorem nativeProfile_bridge_native_gaussian_block {Ω ι I J : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : NNReal} (hH : 0 < H)
    (d : J → Horizon (H : ℝ)) (a b c : I → J)
    (hab : ∀ i, (d (a i) : ℝ) ≤ d (b i)) (hbc : ∀ i, (d (b i) : ℝ) ≤ d (c i)) :
    let t (j : J) := (d j : ℝ)
    let Y (j : J) (w : Ω) := C173.Call34.observe (path.stateSegment H w) (d j)
    let U (i : I) := measuredBrightBridge α t Y (a i) (b i) (c i)
    let X (w : Ω) : EuclideanSpace ℝ (I ⊕ J) :=
      WithLp.toLp 2 (Sum.elim (fun i ↦ U i w) (fun j ↦ Y j w))
    let C := Matrix.of (fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P])
    C.PosSemidef ∧ HasLaw X (multivariateGaussian 0 C) P ∧
      (∀ i j, C (Sum.inl i) (Sum.inr j) =
        brightBridgeCovariance α T (t (a i)) (t (b i)) (t (c i)) (t j)) ∧
      ∀ i j, t (c i) ≤ t (a j) → C (Sum.inl i) (Sum.inl j) = 0 := by
  let t (j : J) := (d j : ℝ)
  let Y (j : J) (w : Ω) := C173.Call34.observe (path.stateSegment H w) (d j)
  let U (i : I) := measuredBrightBridge α t Y (a i) (b i) (c i)
  let X (w : Ω) : EuclideanSpace ℝ (I ⊕ J) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ U i w) (fun j ↦ Y j w))
  let C := Matrix.of (fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P])
  obtain ⟨hG, hCov⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have hY (j : J) : MemLp (Y j) 2 P := (hG.eval j).memLp_two
  have hMean (j : J) : ∫ w, Y j w ∂P = 0 :=
    actual_bright_finite_window_mean_zero G h16 hα hκ hT path hind hH d j
  have hGa := nativeProfile_bridge_augment α t Y a b c hG
  have hX : HasGaussianLaw X P :=
    hGa.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ⊕ J ↦ ℝ)).symm
  have h0 (i : I ⊕ J) : ∫ w, X w i ∂P = 0 := by
    rcases i with i | j
    · change (∫ w, U i w ∂P) = 0
      exact measured_bright_bridge_mean_zero α t Y (a i) (b i) (c i) (fun j ↦ (hY
        j).integrable (by norm_num)) hMean
    · exact hMean j
  obtain ⟨hPSD, hLaw⟩ := actual_centered_gaussian_covariance_seat X hX h0
  refine ⟨hPSD, hLaw, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · change cov[U i, Y j; P] = _
    exact measured_bright_bridge_covariance α T t Y (a i) (b i) (c i) j hY hCov
  · change cov[U i, U j; P] = 0
    exact measured_bright_bridge_pair_orthogonal α T t Y (a i) (b i) (c i) (a j) (b j) (c j)
      hY hCov (hab i) (hbc i) hij (hab j) (hbc j)

end C173.Call47
