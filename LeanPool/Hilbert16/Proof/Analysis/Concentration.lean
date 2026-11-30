/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Order.Compact
public import LeanPool.Hilbert16.Proof.Analysis.LocalTaylorBounds
public import LeanPool.Hilbert16.Proof.Analysis.QuadraticComparisonMass
public import LeanPool.Hilbert16.Proof.Analysis.QuadraticComparisonError

/-!
# Concentration at finitely many quadratic zeros

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, the proof of
`lem:melnikov`, lines 243–251; DAG node `G07_Concentration`. See also
`coord/PROOF_ROUTE.md`, Section 2, item 3.

This is the analytic estimate in a regular coordinate on a compact edge. The host
application must supply that coordinate, the finite measure, and its local density
identities. Only neighborhoods of the samples require a density; the measure may
have atoms elsewhere, including at the endpoints. The source has one or two samples;
the estimate holds for any nonempty finite set of samples.
-/

@[expose] public section

namespace Hilbert16

open Set MeasureTheory

/-- Quadratic-zero concentration and the error from a multiplier vanishing at every sample.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251;
DAG node `G07_Concentration`. This expands the source's localization and square-root
rescaling argument, as specified in `coord/PROOF_ROUTE.md`, Section 2, item 3.

The first conclusion gives integrability for all nonnegative `T`. The second gives
positive constants bounding the mass above and below by multiples of `1 / sqrt T`.
These constants depend on the fixed measure and `Z`, and are chosen independently
of a multiplier `Q`. The last conclusion gives integrability and both the absolute
integral and signed integral error bounds for each admissible `Q`. Its constants
may depend on `Q`. All logarithmic bounds start at a threshold at least `2`.

The open neighborhoods in `hlocal` make `deriv Z` and `deriv (deriv Z)` ordinary
derivatives at each sample. The density identity uses the restriction of Lebesgue
measure to that neighborhood. Thus no global measurability or regularity of the
chosen density outside its neighborhood is required. In particular, there is no
assumption about smoothness or boundedness of a density near the edge endpoints.

Proof:

1. For `T ≥ 0`, the denominator is at least one on `[a,b]`. The mass integrand,
   and for continuous `Q` its signed and absolute multiplier integrands, are
   continuous on this compact interval. They are integrable for the finite measure
   `μ` by `G07_CompactContinuousIntegrable`. Their restrictions to measurable
   subsets are integrable as well.

2. Apply `G07_LocalTaylorBounds` at each sample, initially with multiplier zero.
   Choose positive radii `δ_p` so that the closed sample intervals lie in their
   density neighborhoods and in `(a,b)`, and are pairwise disjoint. This is possible
   because the sample set is finite and its points are distinct. On the open interval
   `I_p = (p-δ_p,p+δ_p)` there are positive constants `α_p, β_p, m_p, M_p` with
   `α_p (x-p)^2 ≤ Z(x) ≤ β_p (x-p)^2` and `m_p ≤ ρ_p(x) ≤ M_p`.
   Indeed Taylor expansion has leading coefficient `Z''(p)/2 > 0`; continuity
   gives the positive density bounds. The local measure identity restricts to `I_p`.

3. The complement `K = [a,b] \ ⋃ p ∈ P, I_p` is compact and has no zero of `Z`.
   By `G07_CompactPositiveLowerBound`, choose `z₀ > 0` such that `Z ≥ z₀` on `K`.
   This also controls the original endpoints; no endpoint density bound is needed.

4. By `G07_DensityIntegral` and `G07_SetIntegralMono`, the mass on `I_p` lies
   between the Lebesgue integrals of `m_p / (1 + β_p T (x-p)^2)` and
   `M_p / (1 + α_p T (x-p)^2)`. Translate by `p` and use
   `G07_QuadraticKernelBounds`. The upper bound is
   `(M_p * π / sqrt α_p) / sqrt T`; when `δ_p * sqrt T ≥ 1`, the lower bound is
   `(2 * m_p / (1 + β_p)) / sqrt T`. Changing open to closed integration intervals
   here only changes Lebesgue-null endpoints, after the density conversion.

5. The mass on `K` is between zero and `μ(K).toReal / (T * z₀)` for `T > 0`.
   Repeatedly use `G07_SetIntegralUnion` on the finite disjoint partition by `K`
   and the sample intervals. Take `T₀ ≥ 2` and `T₀ ≥ δ_p^(-2)` for every sample.
   For `T ≥ T₀`, use `1/T ≤ 1/sqrt T` to obtain the upper constant
   `C = Σ p ∈ P, M_p * π / sqrt α_p + μ(K).toReal / z₀`.
   Choose any sample `p₀` and take `c = 2 * m_p₀ / (1 + β_p₀) > 0`.
   Nonnegativity on the other pieces gives the lower bound. `C` is positive
   because `P` is nonempty and every local upper constant is positive.

6. Fix `Q`. Shrink the sample neighborhoods inside its open C¹ neighborhoods and
   apply `G07_LocalTaylorBounds` again. Bounded derivatives and `Q(p) = 0` give
   `|Q(x)| ≤ H_p |x-p|` with `H_p ≥ 0`. Retain the quadratic and density bounds
   on the smaller disjoint intervals, and recompute the positive bound `z₀` on
   their compact complement. These choices may depend on `Q`; the already obtained
   mass constants do not change.

7. Convert each local absolute multiplier integral to Lebesgue measure and bound
   it above by `M_p H_p` times the integral of `|u| / (1 + α_p T u^2)` over
   `(-δ_p,δ_p)`. The kernel lemma evaluates this integral as
   `log (1 + α_p T δ_p^2) / (α_p T)`. For `T ≥ 2`, it is at most
   `B_p * log T / T`, where
   `B_p = (1 + log (1 + α_p δ_p^2) / log 2) / α_p > 0`.
   Put `D_p = M_p H_p B_p`. No odd cancellation or sign assumption on `Q` is used.

8. On the complement the absolute multiplier integral is at most `A_Q / T`,
   with `A_Q = (∫ x in K, |Q(x)| ∂μ) / z₀ ≥ 0`. This number is finite by compact
   integrability and restriction. For `T ≥ 2`, it is at most
   `(A_Q / log 2) * log T / T`. Sum over the disjoint partition and choose
   `K_Q = 1 + Σ p ∈ P, D_p + A_Q / log 2 > 0` and `T_Q = 2`.
   The absolute integral bound follows; `G07_IntegralAbsoluteBound` gives the
   signed integral bound because the denominator is positive.

9. For the source application, off-diagonal multipliers vanish at all row samples.
   On the diagonal apply the error estimate to `P_e - 1`, which also vanishes at
   every sample, including both points of a two-sample edge. Thus the diagonal
   entry is the mass plus this error. The geometric and ODE verification of these
   hypotheses remains with `G04_EdgeSamples`, `G06_MelnikovVariation`, and their
   assembly in `G08_FullRank`.
-/
theorem quadraticZeroConcentration (a b : ℝ) (hab : a < b)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (P : Finset ℝ) (hP : P.Nonempty) (hPinterior : ∀ p ∈ P, p ∈ Ioo a b)
    (Z : ℝ → ℝ) (hZcont : ContinuousOn Z (Icc a b))
    (hZnonneg : ∀ x ∈ Icc a b, 0 ≤ Z x)
    (hZzeros : ∀ x ∈ Icc a b, Z x = 0 ↔ x ∈ P)
    (hlocal : ∀ p ∈ P, ∃ (U : Set ℝ) (ρ : ℝ → ℝ),
      IsOpen U ∧ p ∈ U ∧ U ⊆ Ioo a b ∧ ContDiffOn ℝ 2 Z U ∧
      deriv Z p = 0 ∧ 0 < deriv (deriv Z) p ∧
      ContinuousOn ρ U ∧ (∀ x ∈ U, 0 ≤ ρ x) ∧ 0 < ρ p ∧
      μ.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    (∀ T : ℝ, 0 ≤ T → IntegrableOn (fun x ↦ (1 + T * Z x)⁻¹) (Icc a b) μ) ∧
      (∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          c / Real.sqrt T ≤ ∫ x in Icc a b, (1 + T * Z x)⁻¹ ∂μ ∧
          (∫ x in Icc a b, (1 + T * Z x)⁻¹ ∂μ) ≤ C / Real.sqrt T) ∧
      (∀ Q : ℝ → ℝ, ContinuousOn Q (Icc a b) →
        (∀ p ∈ P, ∃ V : Set ℝ, IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ 1 Q V) →
        (∀ p ∈ P, Q p = 0) →
        (∀ T : ℝ, 0 ≤ T →
          IntegrableOn (fun x ↦ Q x / (1 + T * Z x)) (Icc a b) μ ∧
          IntegrableOn (fun x ↦ |Q x| / (1 + T * Z x)) (Icc a b) μ) ∧
        ∃ K T₁ : ℝ, 0 < K ∧ 2 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
          (∫ x in Icc a b, |Q x| / (1 + T * Z x) ∂μ) ≤ K * Real.log T / T ∧
          |∫ x in Icc a b, Q x / (1 + T * Z x) ∂μ| ≤ K * Real.log T / T) := by
  have hden (T : ℝ) (hT : 0 ≤ T) (x : ℝ) (hx : x ∈ Icc a b) :
      0 < 1 + T * Z x := by
    have := mul_nonneg hT (hZnonneg x hx)
    linarith
  have hdencont (T : ℝ) : ContinuousOn (fun x ↦ 1 + T * Z x) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul hZcont)
  have hint (T : ℝ) (hT : 0 ≤ T) :
      IntegrableOn (fun x ↦ (1 + T * Z x)⁻¹) (Icc a b) μ :=
    ((hdencont T).inv₀ (fun x hx ↦ (hden T hT x hx).ne')).integrableOn_compact
      isCompact_Icc
  refine ⟨hint, ?_, ?_⟩
  · apply quadraticComparisonMass a b hab μ P hP hPinterior Z hZcont hZnonneg hZzeros
    intro p hp
    rcases hlocal p hp with
      ⟨U, ρ, hU, hpU, hUab, hZU, hdZ, hddZ, hρ, hρnonneg, hρpos, hμ⟩
    have hpab : p ∈ Icc a b := Ioo_subset_Icc_self (hPinterior p hp)
    rcases localTaylorBounds p U hU hpU Z (fun _ ↦ 0) ρ hZU contDiffOn_const hρ
        ((hZzeros p hpab).mpr hp) hdZ hddZ rfl hρpos 1 (by norm_num) with
      ⟨δ, α, β, m, M, H, hδ, hδcap, hα, hβ, hm, hM, hH, hsub, hbds⟩
    refine ⟨U, ρ, δ, α, β, m, M, hδ, hα, hβ, hm, hM, hU, hsub, hUab, hρ, hμ, ?_⟩
    intro x hx
    rcases hbds x hx with ⟨hlo, hhi, hρlo, hρhi, hzero⟩
    exact ⟨hlo, hhi, hρlo, hρhi⟩
  · intro Q hQcont hQsmooth hQzero
    have hQint (T : ℝ) (hT : 0 ≤ T) :
        IntegrableOn (fun x ↦ Q x / (1 + T * Z x)) (Icc a b) μ ∧
        IntegrableOn (fun x ↦ |Q x| / (1 + T * Z x)) (Icc a b) μ := by
      constructor
      · exact (hQcont.div (hdencont T)
          (fun x hx ↦ (hden T hT x hx).ne')).integrableOn_compact isCompact_Icc
      · exact (hQcont.abs.div (hdencont T)
          (fun x hx ↦ (hden T hT x hx).ne')).integrableOn_compact isCompact_Icc
    refine ⟨hQint, ?_⟩
    have herr : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
        (∫ x in Icc a b, |Q x| / (1 + T * Z x) ∂μ) ≤ K * Real.log T / T := by
      apply quadraticComparisonError a b hab μ P Z Q hZcont hQcont hZnonneg hZzeros
      intro p hp
      rcases hlocal p hp with
        ⟨U, ρ, hU, hpU, hUab, hZU, hdZ, hddZ, hρ, hρnonneg, hρpos, hμ⟩
      rcases hQsmooth p hp with ⟨V, hV, hpV, hQV⟩
      have hpab : p ∈ Icc a b := Ioo_subset_Icc_self (hPinterior p hp)
      rcases localTaylorBounds p (U ∩ V) (hU.inter hV) ⟨hpU, hpV⟩ Z Q ρ
          (hZU.mono inter_subset_left) (hQV.mono inter_subset_right)
          (hρ.mono inter_subset_left) ((hZzeros p hpab).mpr hp) hdZ hddZ
          (hQzero p hp) hρpos 1 (by norm_num) with
        ⟨δ, α, β, m, M, H, hδ, hδcap, hα, hβ, hm, hM, hH, hsub, hbds⟩
      refine ⟨U, ρ, δ, α, M, H, hδ, hα, hM, hH, hU,
        hsub.trans inter_subset_left, hUab, hρ, hμ, ?_⟩
      intro x hx
      rcases hbds x hx with ⟨hlo, hhi, hρlo, hρhi, hQbd⟩
      exact ⟨hlo, hm.le.trans hρlo, hρhi, hQbd⟩
    rcases herr with ⟨K, hK, hbound⟩
    refine ⟨K, 2, hK, le_rfl, ?_⟩
    intro T hT
    refine ⟨hbound T hT, ?_⟩
    have hTnonneg : 0 ≤ T := le_trans (by norm_num) hT
    calc
      |∫ x in Icc a b, Q x / (1 + T * Z x) ∂μ| ≤
          ∫ x in Icc a b, |Q x / (1 + T * Z x)| ∂μ :=
        abs_integral_le_integral_abs
      _ = ∫ x in Icc a b, |Q x| / (1 + T * Z x) ∂μ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        simp only [abs_div, abs_of_pos (hden T hTnonneg x hx)]
      _ ≤ K * Real.log T / T := hbound T hT

end Hilbert16
