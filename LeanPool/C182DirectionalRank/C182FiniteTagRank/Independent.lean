/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagCap.ActualFloor
public import LeanPool.C182DirectionalRank.C182FiniteTagTrace.PhysicalTrace
import LeanPool.C182DirectionalRank.C182FiniteTagBudget.ActualBudget
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import LeanPool.C182DirectionalRank.C182Ceiling.Main
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! C182 original, Pass B2 Theorem 1(ii) on the literal full selected marked
spatial law and round aperture; no supplied determinant, spectral, or trace premise. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal CStarAlgebra ComplexOrder

namespace C182FiniteTag
open C182TriadOp C182Infinite
open C182Joint (Config)

/-- Directional-rank converse, exact standalone second alternative of the
printed Theorem 1. The full native marked spatial law supplies all masks.
No claim about the separate dependent-visible alternative. -/
theorem actual_round_visible_independent_Thm1_ii
    {D m k : ℕ} (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (Ω : Fin m → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (_nonempty : ∀ i, (Ω i).Nonempty)
    (_null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (ind : ∀ x v : Site (D+2), ‖v‖=1 →
      LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x v => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        0 ≤ commonMaskedExcess P ∧
        commonMaskedExcess P ≤ C * R^(D+2) * Real.log R := by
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
  obtain ⟨b,hb,hfloor⟩ :=
    actual_visible_independent_round_polynomial_floor a ha u unit S Ω meas bound sep ind
  let b' : ℝ := min b 1
  have bpos : 0<b' := lt_min hb zero_lt_one
  have b1 : b'≤1 := min_le_right _ _
  let n : ℕ := 3*(D+2)
  let L : ℝ := 4*((1-Real.log b')/Real.log 2+(n:ℝ))
  let M : ℝ := (2*(Fintype.card (S × S):ℝ)^2 / (2*Real.pi)^(D+2)) *
    (volume.real A * (probeMeasure S Ω).real univ)
  have log2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogb : 0≤1-Real.log b' :=
    sub_nonneg.mpr ((Real.log_nonpos bpos.le b1).trans zero_le_one)
  have hL : 0≤L :=
    mul_nonneg (by norm_num) (add_nonneg (div_nonneg hlogb log2.le) (Nat.cast_nonneg _))
  have hM : 0≤M :=
    mul_nonneg (div_nonneg (by positivity) (by positivity))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨L*M,mul_nonneg hL hM,?_⟩
  filter_upwards [hfloor,eventually_ge_atTop (2:ℝ)] with R hf hR
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let B := actualNormalizedB u unit S Ω A bound hA R
  have R1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans hR
  have rpos : 0<R := zero_lt_one.trans_le R1
  have hlog := Real.log_le_log (show (0:ℝ)<2 from by norm_num) hR
  have logR : 0≤Real.log R := log2.le.trans hlog
  let β := b'/R^n
  have powR : 0<R^n := pow_pos rpos _
  have βpos : 0<β := div_pos bpos powR
  have β1 : β≤1 := by
    apply (div_le_iff₀ powR).mpr
    rw [one_mul]
    exact b1.trans (one_le_pow₀ R1)
  have βspec : ∀ x ∈ spectrum ℝ B, β≤x := by
    intro x hx
    exact (div_le_div_of_nonneg_right (min_le_left b 1) powR.le).trans (hf x hx)
  have logβ : Real.log β = Real.log b' - (n:ℝ)*Real.log R := by
    dsimp only [β]
    rw [Real.log_div bpos.ne' powR.ne',Real.log_pow]
  have hscale : 1-Real.log b' ≤ ((1-Real.log b')/Real.log 2)*Real.log R := by
    calc
      _ = ((1-Real.log b')/Real.log 2)*Real.log 2 := by field_simp [log2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hlogb log2.le)
  have loss : 4*(1-Real.log β) ≤ L*Real.log R := by
    calc
      _ = 4*((1-Real.log b')+(n:ℝ)*Real.log R) := by rw [logβ]; ring
      _ ≤ 4*(((1-Real.log b')/Real.log 2)*Real.log R+(n:ℝ)*Real.log R) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hscale _) (by norm_num)
      _ = _ := by dsimp [L]; ring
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
    _ ≤ (L*Real.log R)*(hsEnergy e (B-1)).toReal :=
      mul_le_mul_of_nonneg_right loss ENNReal.toReal_nonneg
    _ ≤ (L*Real.log R)*(M*R^(D+2)) :=
      mul_le_mul_of_nonneg_left H (mul_nonneg hL logR)
    _ = _ := by ring

end C182FiniteTag
