/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierRobustDepth
public import LeanPool.BeurlingHelson.FourierRobustGrouped
public import LeanPool.BeurlingHelson.FourierDiagonalDepth
public import LeanPool.BeurlingHelson.FourierDiagonalInduction
public import LeanPool.BeurlingHelson.FourierStandardizedTerminal
public import LeanPool.BeurlingHelson.FourierTerminalGrouped
public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer

/-! # Robust depth induction for positive measures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierRobustInduction
open MeasureTheory FourierDiagonalDepth FourierDiagonalCapacity FourierMaskList
open FourierMeasureTransfer FourierMeasureGates FourierHitCover FourierConcreteGates
open FourierStandardizedTerminal FourierTerminalGrouped FourierStandardizedHistory
open FourierTerminalCover FourierMassDrop FourierListCompression FourierSmoothSelfCharge
    FourierSmoothGate FourierActualScan FourierListTermination
open FourierExactSeriesTransfer FourierDiagonalInduction FourierRobustDepth FourierRobustGrouped
    FourierGlobalDefect

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem robust_actual_depth_bound (M c : ℝ) (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hν : ν.real Set.univ ≤ M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (n d : ℕ) (hd : d + n = diagonalDepth M)
    (base : ℝ → ℝ) (B : DepthBase ν M c d base)
    (q : ℝ → ℝ) (hq : UniformContinuous q)
    (harg : ∀ x, rawSignal ν θ base x = (‖rawSignal ν θ base x‖ : ℂ) * phaseExp (q x)) :
    ∀ t,phaseDefect q t≤depthValue M c n :=
  actual_depth_bound_of_nearunit ν M c hM hc hc1 hν θ hθm hθ ω hω hω1 hne hcmp
    n d hd base B q hq harg

theorem robust_positive_measure_global (M : ℝ) (hM : 1 ≤ M)
    (hMass : ν Set.univ ≤ ENNReal.ofReal M)
    (θ : ℝ → ℂ) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (p : ℝ → ℝ) (hp : Continuous p)
    (hphase : ∀ x, phaseExp (p x) = maskedFourier ν θ (fun _ => 1) x /
      (‖maskedFourier ν θ (fun _ => 1) x‖ : ℂ)) :
    BddAbove (Set.range (phaseDefect p)) ∧
    Real.log (2+globalDefect p)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let c : ℝ:=1/10^6
  have hc : 0<c:=by norm_num [c]
  have hc1 : c≤1/10^6:=le_rfl
  have hν : ν.real Set.univ≤M := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal (show 0≤M by linarith)] using ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hMass
  have hbase := depth_base_zero ν M c hν
  have hg := robust_depth_base_signal_good ν M c 0 hM hc hc1 (Nat.zero_le _) hν θ hθm hθ ω hω hω1
      hne (fun _=>1) hbase
  have harg (x : ℝ) : rawSignal ν θ (fun _=>1) x =
      (‖rawSignal ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x) := by
    change maskedFourier ν θ (fun _=>1) x =
      (‖maskedFourier ν θ (fun _=>1) x‖:ℂ)*phaseExp (p x)
    have hn : (‖maskedFourier ν θ (fun _=>1) x‖:ℂ)≠0 := by
      have hh := abs_le.mp (hne x)
      exact_mod_cast (show ‖maskedFourier ν θ (fun _=>1) x‖≠0 by linarith)
    rw [hphase]
    field_simp
  have hu := maskedFourier_uniformContinuous ν θ (fun _=>1) hθm measurable_const hθ (by intro;simp)
  have hpUC := uniform_nonzero_signal_phase p _ hp hu (3/4) (by norm_num)
    (fun x=>by change 3/4≤‖rawSignal ν θ (fun _=>1) x‖;exact (hg x).1) hphase
  have H:=robust_actual_depth_bound ν M c hM hc hc1 hν θ hθm hθ ω hω hω1 hne hcmp
    (diagonalDepth M) 0 (by simp) (fun _=>1) hbase p hpUC harg
  have Hrec:=diagonal_recursion_m8 M c (8*Real.pi) hM hc (by positivity [Real.pi_pos])
    (depthValue M c) le_rfl (depthValue_nonneg M c hM) (fun _=>le_rfl)
  have hD := bounded_range p _ H
  exact ⟨hD,(log_global_of_pointwise p hpUC _ H).trans Hrec⟩

end FourierRobustInduction

end
end FourierBank
