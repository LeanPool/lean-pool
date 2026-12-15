/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.Concentration
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Simultaneous moment estimates from quadratic concentration

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251.
This is the finite-matrix assembly of G07, including the diagonal remainder `P_e - 1`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set MeasureTheory Filter
open scoped Topology ContDiff

/-- The measure and local quadratic-zero hypotheses for one regular closed-edge coordinate.
Source: §2.3, lines 243–251; these are exactly the hypotheses of G07 on `[0,1]`.
All data are supplied explicitly; no existence or concentration estimate is a field.
-/
structure QuadraticMomentData (Z : ℝ → ℝ) where
  /-- Measure used to integrate the local kernels. -/
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  /-- Finite set of sample points supporting the construction. -/
  samples : Finset ℝ
  nonempty : samples.Nonempty
  interior : ∀ p ∈ samples, p ∈ Ioo (0 : ℝ) 1
  continuous : ContinuousOn Z (Icc 0 1)
  nonnegative : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Z x
  zeros : ∀ x ∈ Icc (0 : ℝ) 1, Z x = 0 ↔ x ∈ samples
  local_density : ∀ p ∈ samples, ∃ (U : Set ℝ) (ρ : ℝ → ℝ),
    IsOpen U ∧ p ∈ U ∧ U ⊆ Ioo 0 1 ∧ ContDiffOn ℝ 2 Z U ∧
    deriv Z p = 0 ∧ 0 < deriv (deriv Z) p ∧
    ContinuousOn ρ U ∧ (∀ x ∈ U, 0 ≤ ρ x) ∧ 0 < ρ p ∧
    measure.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- The unnormalized row mass in a regular edge coordinate, source §2.3, line 249. -/
def QuadraticMomentData.mass {Z : ℝ → ℝ} (D : QuadraticMomentData Z) (T : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, (1 + T * Z x)⁻¹ ∂D.measure

/-- The unnormalized sampler moment, source §2.3, lines 245–249.
This formula is total in `T`; estimates below concern only a positive tail. -/
def QuadraticMomentData.moment {Z : ℝ → ℝ} (D : QuadraticMomentData Z)
    (P : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, P x / (1 + T * Z x) ∂D.measure

/-- All rows and columns satisfy the mass and Kronecker-remainder bounds on one tail.

Source: §2.3, lines 243–251; DAG `G07_ConcentrationMoments`.
Proof: apply G07 separately to each row. For entry `(e,b)`, apply its multiplier
estimate to `P e b - δ(e,b)`, which vanishes at every sample. Integrability of the
remainder and of the mass gives integrability of the sampler by addition. Integral
linearity identifies the remainder integral with the moment minus `δ` times the
mass. Finally intersect the finitely many row and entry tails. In particular no
sampler is assumed to be constant on an edge, even on the diagonal.
-/
theorem concentration_moments {I : Type*} [Finite I] [DecidableEq I]
    (Z : I → ℝ → ℝ) (D : ∀ e, QuadraticMomentData (Z e))
    (P : I → I → ℝ → ℝ)
    (hcont : ∀ e b, ContinuousOn (P e b) (Icc 0 1))
    (hsmooth : ∀ e b, ∀ p ∈ (D e).samples,
      ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 (P e b) U)
    (hvalue : ∀ e b, ∀ p ∈ (D e).samples, P e b p = if e = b then 1 else 0) :
    ∃ (c : I → ℝ) (C : Matrix I I ℝ),
      (∀ e, 0 < c e) ∧
      ∀ᶠ T : ℝ in atTop,
        (∀ e, c e / Real.sqrt T ≤ (D e).mass T) ∧
        (∀ e b, |(D e).moment (P e b) T -
            (if e = b then 1 else 0) * (D e).mass T| ≤ C e b * Real.log T / T) := by
  classical
  have hrow (e : I) := by
    have : IsFiniteMeasure (D e).measure := (D e).finite
    exact quadraticZeroConcentration 0 1 (by norm_num) (D e).measure
      (D e).samples (D e).nonempty (D e).interior (Z e) (D e).continuous
      (D e).nonnegative (D e).zeros (D e).local_density
  choose c upper threshold hc hupper hthreshold hmass using fun e ↦ (hrow e).2.1
  have hentry (e b : I) : ∃ K : ℝ, ∀ᶠ T : ℝ in atTop,
      |(D e).moment (P e b) T - (if e = b then 1 else 0) * (D e).mass T| ≤
        K * Real.log T / T := by
    let δ : ℝ := if e = b then 1 else 0
    let Q : ℝ → ℝ := fun x ↦ P e b x - δ
    have hQc : ContinuousOn Q (Icc 0 1) := (hcont e b).sub continuousOn_const
    have hQs : ∀ p ∈ (D e).samples,
        ∃ U : Set ℝ, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 Q U := by
      intro p hp
      obtain ⟨U, hU, hpU, hP⟩ := hsmooth e b p hp
      exact ⟨U, hU, hpU, hP.sub contDiffOn_const⟩
    have hQv : ∀ p ∈ (D e).samples, Q p = 0 := by
      intro p hp
      simp only [Q, hvalue e b p hp, δ, sub_self]
    obtain ⟨hint, K, T₀, hK, hT₀, hbound⟩ := (hrow e).2.2 Q hQc hQs hQv
    refine ⟨K, ?_⟩
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hTpos : 0 ≤ T := le_trans (by norm_num) (hT₀.trans hT)
    have hM := (hrow e).1 T hTpos
    have hQ := (hint T hTpos).1
    have hP : IntegrableOn (fun x ↦ P e b x / (1 + T * Z e x))
        (Icc 0 1) (D e).measure := by
      convert hQ.add (hM.const_mul δ) using 1
      funext x
      dsimp [Q]
      simp only [div_eq_mul_inv, sub_mul, sub_add_cancel]
    have heq : (D e).moment (P e b) T - δ * (D e).mass T =
        ∫ x in Icc (0 : ℝ) 1, Q x / (1 + T * Z e x) ∂(D e).measure := by
      rw [QuadraticMomentData.moment, QuadraticMomentData.mass,
        ← integral_const_mul, ← integral_sub hP (hM.const_mul δ)]
      congr 1
      funext x
      simp only [Q, div_eq_mul_inv, sub_mul]
    rw [show (if e = b then (1 : ℝ) else 0) = δ from rfl, heq]
    exact (hbound T hT).2
  choose C hC using hentry
  refine ⟨c, C, hc, ?_⟩
  have hmassTail : ∀ᶠ T : ℝ in atTop, ∀ e, c e / Real.sqrt T ≤ (D e).mass T := by
    apply eventually_all.mpr
    intro e
    filter_upwards [eventually_ge_atTop (threshold e)] with T hT
    exact (hmass e T hT).1
  have hentryTail := eventually_all.mpr (fun e ↦ eventually_all.mpr (hC e))
  filter_upwards [hmassTail, hentryTail] with T hm he
  exact ⟨hm, he⟩

end Hilbert16
