/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
public import LeanPool.C182DirectionalRank.C182FiniteTagTrace.PhysicalTrace
import LeanPool.C182DirectionalRank.C182FiniteTagBudget.ActualBudget
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182Ceiling.Main
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C182 original, Pass B2 §3 universal ceiling used for the upper bound
of Theorem 1(i), on the literal full marked spatial law and round aperture.
No dependence or independence premise is needed for this upper bound. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal CStarAlgebra ComplexOrder

namespace C182FiniteTag
open C182TriadOp C182Infinite
open C182Joint (Config)

/-- Actual full-probe universal volume-times-radius ceiling, exactly the
upper side of the printed dependent-visible rate. It also applies with no
visible dependence. The no-line sharper ceiling and lower bound are separate. -/
theorem actual_round_universal_excess_upper_Thm1_i
    {D m k : ℕ} (a : ℝ) (_ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (_nonempty : ∀ i, (Ω i).Nonempty)
    (_null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        0 ≤ commonMaskedExcess P ∧
        commonMaskedExcess P ≤ C * R^(D+3) := by
  classical
  dsimp only
  let S : Finset (Fin m) := Finset.univ
  let A : Set (Site (D+2)) := Metric.ball 0 a
  let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ:=volume)).ne
  have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have ab : Bornology.IsBounded A := Metric.isBounded_ball
  have meas : ∀ i, MeasurableSet (Ω i) := fun i => (op i).measurableSet
  have sep : Pairwise fun i j => Disjoint (Ω i) (Ω j) := by
    intro i j hij
    obtain ⟨δ,hδ,hs⟩ := separation hij
    exact disjoint_left.mpr fun x hx hy => hδ.not_ge (by simpa only [dist_self] using hs x hx x hy)
  have hd : 0<D+2 := by omega
  obtain ⟨κ,hκ,hfloor⟩ :=
    actual_normalized_native_floor hd Ω A meas bound sep hA ma ab
  let L : ℝ := 4*(1+κ)
  let M : ℝ := (2*(Fintype.card (S × S):ℝ)^2 / (2*Real.pi)^(D+2)) *
    (volume.real A * (probeMeasure S Ω).real univ)
  have hL : 0≤L := by dsimp only [L]; positivity
  have hM : 0≤M :=
    mul_nonneg (div_nonneg (by positivity) (by positivity))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨L*M,mul_nonneg hL hM,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R R1
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let B := actualNormalizedB u unit S Ω A bound hA R
  have rpos : 0<R := zero_lt_one.trans_le R1
  let β := Real.exp (-κ*R)
  have βpos : 0<β := Real.exp_pos _
  have β1 : β≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hκ.le) rpos.le)
  have βspec : ∀ x ∈ spectrum ℝ B, β≤x := (hfloor R R1 S u unit).2.2
  have loss : 4*(1-Real.log β) ≤ L*R := by
    rw [show Real.log β = -κ*R from Real.log_exp _]
    dsimp only [L]
    nlinarith only [R1]
  have hX : ‖X‖<1 := actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab rpos u unit
  have hK : 0≤K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖<1 := by
    change ‖X.adjoint.comp X‖<1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hB : IsSelfAdjoint B := ((actualTagBlocks S Ω).normalizedGram_strict K hK hKn).isSelfAdjoint
  obtain ⟨I,e,_⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=H2 (probeMeasure S Ω))
  obtain ⟨P,hP,hMasks,hTrace⟩ :=
    actual_common_masked_logDefect_trace hd u unit S Ω A meas bound sep hA ma ab R rpos e
  obtain ⟨_,hHS,hCost⟩ :=
    actual_normalized_native_hs_budget hd u unit S Ω A meas bound sep hA ma ab R rpos e
  have H : (hsEnergy e (B-1)).toReal ≤ M * R^(D+2) := by
    refine hCost.trans_eq ?_
    dsimp only [M,physicalTraceBudget]
    rw [div_pow]
    ring
  have traceE : regularizedTrace e B = commonMaskedExcess P :=
    (regularizedTrace_eq_summable_diagonal e B hB
      (fun x hx => βpos.trans_le (βspec x hx)) hHS).2.trans (hTrace e).2
  refine ⟨P,hP,hMasks,?_,?_⟩
  · rw [←traceE]
    exact ENNReal.toReal_nonneg
  rw [←traceE]
  calc
    _ ≤ 4*(1-Real.log β)*(hsEnergy e (B-1)).toReal :=
      C182Ceiling.regularizedTrace_log_floor e B βpos β1 βspec hHS
    _ ≤ (L*R)*(hsEnergy e (B-1)).toReal :=
      mul_le_mul_of_nonneg_right loss ENNReal.toReal_nonneg
    _ ≤ (L*R)*(M*R^(D+2)) :=
      mul_le_mul_of_nonneg_left H (mul_nonneg hL rpos.le)
    _ = _ := by rw [show D+3=(D+2)+1 by omega,pow_succ]; ring

end C182FiniteTag
