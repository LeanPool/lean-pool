/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierDiagonalDepth
public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer
public import LeanPool.BeurlingHelson.FourierStandardizedStateProducts

/-! # Robust base signal and phase estimates by depth -/

@[expose] public section
namespace FourierBank
noncomputable section
namespace FourierRobustDepth
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierConcreteGates FourierMaskList
open FourierDiagonalDepth FourierDiagonalCapacity FourierDiagonalCovariance FourierDiagonalMixture
    FourierDiagonalProducts FourierStandardizedHistory
open FourierSmoothSelfCharge FourierSmoothGate FourierListCompression FourierListTermination
    FourierMassDrop FourierActualScan
open FourierHitCover WeakVarianceCore WeakMeasureCore StrongEntropySelector
    FourierStrongComposition FourierStandardizedStateProducts
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
theorem robust_depth_base_signal_good (M c : ℝ) (d : ℕ) (hM : 1 ≤ M) (hc : 0 < c)
    (hc1 : c ≤ 1 / 10 ^ 6)
    (hd : d ≤ diagonalDepth M) (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base) (x : ℝ) :
    3/4≤‖rawSignal ν θ base x‖ ∧ ‖rawSignal ν θ base x‖≤2 := by
  have hlam := (diagonalLambda_pos M c hM hc).le
  have h := std_raw_nearunit ν θ M (diagonalLambda M c) (depthClip M d) ω
    (by linarith) hlam (depthClip_nonneg M d hM) hω (by linarith) hν hθm hθ hne _ B.witness x
  have hs := diagonal_lam_small M c hM hc.le hc1
  have he := depthClip_le_one M d hM hd
  have H := abs_le.mp h
  have hh : diagonalLambda M c*(1+depthClip M d)≤2*diagonalLambda M c := by
      nlinarith [mul_nonneg hlam (sub_nonneg.mpr he)]
  change 3/4≤‖maskedFourier ν θ (fun y=>(base y:ℂ)) x‖ ∧ ‖maskedFourier ν θ (fun y=>(base y:ℂ)) x‖≤2
  constructor
  · by_contra! hn
    nlinarith [norm_nonneg (maskedFourier ν θ (fun y=>(base y:ℂ)) x)]
  · by_contra! hn
    nlinarith [norm_nonneg (maskedFourier ν θ (fun y=>(base y:ℂ)) x)]

theorem robust_depth_base_phase_exists (M c : ℝ) (d : ℕ) (hM : 1 ≤ M) (hc : 0 < c)
    (hc1 : c ≤ 1 / 10 ^ 6)
    (hd : d ≤ diagonalDepth M) (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hneUnit : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base) :
    ∃ p : ℝ→ℝ,UniformContinuous p ∧
      (∀ x,rawSignal ν θ base x=(‖rawSignal ν θ base x‖:ℂ)*phaseExp (p x)) ∧
      (∀ x,3/4≤‖rawSignal ν θ base x‖) ∧ (∀ x,‖rawSignal ν θ base x‖≤2) := by
  have hgood (x : ℝ):=robust_depth_base_signal_good ν M c d hM hc hc1 hd hν θ hθm hθ ω hω hω1
      hneUnit base B x
  have hUC : UniformContinuous (rawSignal ν θ base):=maskedFourier_uniformContinuous ν θ _
    hθm (Complex.measurable_ofReal.comp B.measurable) hθ
    (fun x=>by rw [Complex.norm_real,Real.norm_of_nonneg (B.bounds x).1];exact (B.bounds x).2)
  have hne (x : ℝ):rawSignal ν θ base x≠0:=norm_pos_iff.mp
      ((by norm_num : (0:ℝ)<3/4).trans_le (hgood x).1)
  obtain ⟨p,hp,harg⟩:=continuous_argument_real (rawSignal ν θ base) hUC.continuous hne
  have hpUC:=uniform_nonzero_signal_phase p (rawSignal ν θ base) hp hUC (3/4) (by norm_num)
    (fun x=>(hgood x).1) harg
  refine ⟨p,hpUC,?_,fun x=>(hgood x).1,fun x=>(hgood x).2.trans (by norm_num)⟩
  intro x
  have hden : (‖rawSignal ν θ base x‖:ℂ)≠0:=by exact_mod_cast (norm_pos_iff.mpr (hne x)).ne'
  have H := (eq_div_iff hden).mp (harg x)
  change phaseExp (p x)*(‖rawSignal ν θ base x‖:ℂ)=rawSignal ν θ base x at H
  simpa only [mul_comm] using H.symm

end FourierRobustDepth

end
end FourierBank
