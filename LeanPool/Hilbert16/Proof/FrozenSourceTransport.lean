/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.WeightCoordinate
public import LeanPool.Hilbert16.Proof.UniformLegalTube
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import LeanPool.Hilbert16.Proof.AnalyticFamily.AnalyticRectangle
public import LeanPool.Hilbert16.Proof.Analysis.AnalyticSamplingWeightLimit

/-!
# Frozen source transport

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 307–319,
and `coord/PROOF_ROUTE.md`, Section 3, item 2. DAG node: `C03_FrozenSourceTransport`.

The frequency list and `T` are fixed before choosing the integer `m`. The same threshold
and error constant work for every frequency and every larger `m`. The three source labels
are an application with `k = 3`; their values may coincide. A single frequency uses `k = 1`.

`WeightCoordinate.weight` is the existing pointwise weight, so no second definition is
introduced. For a positive base its real power with exponent `-(m : ℝ)` equals the
reciprocal of the natural power by `Real.rpow_neg` and `Real.rpow_natCast`.
The inverse WORD below is separate data, evaluated on the actual moving image.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- Sampling the source family at `-r*T/m` produces the exponential transport in `C¹`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1 lines 53–78 and
§3.2 lines 311–319. DAG node: `C03_FrozenSourceTransport`.

The base `B` is the actual zero-parameter forward evaluator. It is not replaced by the
separately stored short base, which agrees only on the closed tube. This matters for
singleton tubes: equality there alone would not identify their ambient derivatives.
The theorem needs no positive root count and permits `k = 0`, singleton tubes and empty
words. Negative or zero frequencies and arbitrary fixed real `T` are also permitted.
Every derivative is the ordinary derivative on an open neighborhood, including at the
endpoints. The four bounds express the max-of-value-and-derivative `C¹` norm without
introducing a function-space norm. Regularity is asserted separately, so a default value
of the total `deriv` operation cannot stand in for differentiability.

The common open set `U` supplies analytic forward evaluations and positive derivatives.
The supplied inverse retains its original budget and is legal on the moving image of
`I`; no compact self-map condition or inverse exponent-product assumption is inserted.
No uniformity in unbounded frequencies, `T`, or iteration depth is asserted.

Proof, following the nine steps of the DAG:

1. The forward family is a fixed finite list. Restrict its analytic coefficient germs
   to one parameter interval about zero lying inside the family radius. Apply
   `C09_UniformLegalTube` to this one-word inventory, the compact input `I` and no extra
   inequalities. Identify its raw prefixes with the given evaluators by list induction.
   Its one-dimensional parameter can be written as `Fin 1 → ℝ`; pull back by the linear
   map sending a real parameter to the constant one-coordinate function. Obtain `ε > 0`
   and a positive open interval `U` containing `I`, with jointly analytic evaluation
   `W(ξ,x)` and strictly positive prefixes for `|ξ| < ε`, shrinking `ε` below the radius.

2. Apply the existing generic node `C07_UniformC2TaylorRemainder` with a singleton index
   family, compact `I`, open `U` and `s = ε/2`. It gives analytic `B,V` and `A ≥ 0` such
   that `R_ξ = W_ξ - B - ξ*V` satisfies `|∂x^j R_ξ| ≤ A*ξ²` for `j = 0,1,2`, uniformly
   on `I` for `|ξ| ≤ s`. Joint analyticity supplies continuous mixed derivatives through
   total order four. Thus the spatial derivatives of the Taylor error are justified;
   no derivative of a merely pointwise big-O assertion is taken.

3. An atom at a positive input has derivative `c*ν*x^(ν-1) > 0`. The power derivative
   and chain rules show that every forward word has positive derivative on the legal
   neighborhood, with derivative one for the empty word. Compactness gives positive
   lower bounds `B ≥ β` and `B' ≥ δ` on `I`. Analyticity gives continuity of
   `B,B',B'',V,V',V''`, hence finite absolute upper bounds. These upper bounds can also
   follow from `G07_CompactPositiveLowerBound` applied to `1/(1+|f|)` for each function.
   The quotient rule bounds `g = V/B` and `g' = V'/B - V*B'/B²`.

4. For one frequency set `α = r*T` and `ξ_m = -α/m`. For all sufficiently large positive
   integers `m`, `|α|/m ≤ s < radius`. Step 2 gives
   `B_m = B - α*V/m + R_m`, with `|∂x^j R_m| ≤ A*α²/m²` for `j = 0,1,2`.
   At this admissible parameter the original forward and inverse lists have length at
   most `n`, the forward exponent product is one, and all legality and inverse-left
   assertions follow from the `AnalyticFamily` fields. If `y = B_m(x)`, that inverse
   identity also gives inverse membership in `I` and the inverse-right identity at `y`.
   The open neighborhood in step 1 gives the stronger forward legality on `U`.

5. Set `Δ_m = B_m-B`, `e_m = R_m/B`, `q_m = Δ_m/B = -α*g/m+e_m` and
   `p_m = Δ_m'/B'`. The quotient rule gives
   `e_m' = R_m'/B - R_m*B'/B²` and
   `p_m' = Δ_m''/B' - Δ_m'*B''/(B')²`.
   Consequently there are fixed nonnegative `E,Q,P` bounding both values and first
   derivatives by `E/m²`, `Q/m` and `P/m`, respectively. Here the second spatial
   derivative in step 2 is essential. Increase the threshold so `|q_m|,|p_m| ≤ 1/2`.
   Then `B_m/B = 1+q_m` and `B_m'/B' = 1+p_m` have positive lower bound `1/2`.

6. For `|u| ≤ 1/2`, put `h(u) = log(1+u)` and `l(u) = h(u)-u`. Their derivatives are
   `h'(u) = 1/(1+u)` and `l'(u) = -u/(1+u)`. On the segment from zero to `u` these are
   bounded by `2` and `2*|u|`. The real mean value theorem, reversing endpoints when
   `u < 0`, yields `|h(u)| ≤ 2*|u|` and `|l(u)| ≤ 2*u²`. At zero both are immediate.
   For spatial functions, the exact derivatives are
   `(l(q))' = -q*q'/(1+q)` and `(h(p))' = p'/(1+p)`.

7. Every weight factor is positive. The log product and natural-power identities give
   `L_m = log Z_m = -m*log(B_m/B) + log(B'/B_m')`
   `                 = -m*log(1+q_m) - log(1+p_m)`.
   For real powers, first use `rpow_neg` and `rpow_natCast` on the positive bases.
   With `f = α*g`, the exact difference is
   `L_m-f = -m*e_m - m*l(q_m) - h(p_m)`.
   Steps 5 and 6 bound its value and derivative by `K/m`, where
   `K = E + 2*Q² + 2*P`. The positive sign in `f` comes from the negative sample `-α/m`.

8. Bound the fixed `f,f'` on `I`. Step 7 bounds `L_m,f` in one interval `[-H,H]`.
   The exponential mean value bound gives `|exp L_m-exp f| ≤ exp(H)*K/m`.
   Positivity gives `Z_m = exp L_m`, and the chain rule gives
   `Z_m'-(exp f)' = exp(L_m)*(L_m'-f') + (exp L_m-exp f)*f'`.
   This is bounded by `exp(H)*K*(1+sup_I|f'|)/m`. Increase `C` to dominate these constants
   and `K`. On `U`, analyticity and positive denominators also give the asserted `C¹`
   regularity of the ratio and its logarithm. Since `C/m → 0`, the four pointwise uniform
   estimates imply uniform convergence of both functions and their ordinary derivatives.

9. Apply steps 4–8 to the finite index set. Take the maximum of their thresholds and
   constants, adjoining `1` and `0` respectively. All larger `m` satisfy every assertion
   for every index. Repeated frequency values do not identify their labels. For `k=0`,
   take threshold one and constant zero; only the common base neighborhood remains.
   This permits one finite choice of `m` after fixing `T`, before the weight coordinate
   or the outer parameter is selected.
-/
theorem frozen_source_transport {n b M k : ℕ} (F : AnalyticFamily n b M)
    (frequency : Fin k → ℝ) (T : ℝ) :
    let I := Icc F.lower F.upper
    let B := (F.forward.word 0).eval
    let g := fun x ↦ F.forward.firstVariation x / B x
    let parameter := fun (i : Fin k) (m : ℕ) ↦ -frequency i * T / (m : ℝ)
    let word := fun (i : Fin k) (m : ℕ) ↦ F.forward.word (parameter i m)
    let inverseWord := fun (i : Fin k) (m : ℕ) ↦ F.inverse.word (parameter i m)
    let sampled := fun (i : Fin k) (m : ℕ) ↦ (word i m).eval
    let ratio := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦
      WeightCoordinate.weight m (sampled i m) x / WeightCoordinate.weight m B x
    let logRatio := fun (i : Fin k) (m : ℕ) (x : ℝ) ↦ Real.log (ratio i m x)
    let phase := fun (i : Fin k) (x : ℝ) ↦ frequency i * T * g x
    ∃ U : Set ℝ, IsOpen U ∧ I ⊆ U ∧ U ⊆ Ioi 0 ∧
      AnalyticOnNhd ℝ B U ∧ AnalyticOnNhd ℝ F.forward.firstVariation U ∧
      (∀ x ∈ U, 0 < B x ∧ 0 < deriv B x) ∧
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        (∀ m : ℕ, m₀ ≤ m → ∀ i : Fin k,
          |parameter i m| < F.radius ∧
          (word i m).length ≤ n ∧ (inverseWord i m).length ≤ n ∧
          (word i m).exponentProduct = 1 ∧
          (word i m).LegalOn U ∧ (inverseWord i m).LegalOn (sampled i m '' I) ∧
          (∀ x ∈ I, (inverseWord i m).eval (sampled i m x) = x) ∧
          (∀ y ∈ sampled i m '' I, sampled i m ((inverseWord i m).eval y) = y) ∧
          MapsTo (inverseWord i m).eval (sampled i m '' I) I ∧
          AnalyticOnNhd ℝ (sampled i m) U ∧
          (∀ x ∈ U, 0 < sampled i m x ∧ 0 < deriv (sampled i m) x) ∧
          ContDiffOn ℝ 1 (ratio i m) U ∧ ContDiffOn ℝ 1 (logRatio i m) U ∧
          (∀ x ∈ I,
            |logRatio i m x - phase i x| ≤ C / (m : ℝ) ∧
            |deriv (logRatio i m) x - deriv (phase i) x| ≤ C / (m : ℝ) ∧
            |ratio i m x - Real.exp (phase i x)| ≤ C / (m : ℝ) ∧
            |deriv (ratio i m) x - deriv (fun y ↦ Real.exp (phase i y)) x| ≤
              C / (m : ℝ))) ∧
        (∀ i : Fin k,
          TendstoUniformlyOn (fun m : ℕ ↦ ratio i m)
            (fun x ↦ Real.exp (phase i x)) Filter.atTop I ∧
          TendstoUniformlyOn (fun m : ℕ ↦ deriv (ratio i m))
            (deriv (fun x ↦ Real.exp (phase i x))) Filter.atTop I ∧
          TendstoUniformlyOn (fun m : ℕ ↦ logRatio i m) (phase i) Filter.atTop I ∧
          TendstoUniformlyOn (fun m : ℕ ↦ deriv (logRatio i m))
            (deriv (phase i)) Filter.atTop I) := by
  dsimp only
  have hzero : (0 : ℝ) ∈ Icc (-F.radius) F.radius :=
    ⟨neg_nonpos.mpr F.radius_pos.le, F.radius_pos.le⟩
  have hcoeff : F.forward.AnalyticOn {0} := by
    intro s hs
    have hh := F.forward_analytic s hs
    exact ⟨hh.1.mono (singleton_subset_iff.mpr hzero),
      hh.2.1.mono (singleton_subset_iff.mpr hzero),
      hh.2.2.mono (singleton_subset_iff.mpr hzero)⟩
  obtain ⟨r, hr, hradius, U, hU, hIU, hUpos, hH, hlegal⟩ :=
    PositiveWordFamily.analytic_legal_rectangle F.forward (Icc F.lower F.upper)
      isCompact_Icc hcoeff
      (F.forward_legal 0 (by simpa using F.radius_pos.le)) F.radius F.radius_pos
  obtain ⟨hB, hV, m₀, hm₀, C, hC, hestimate, hlimit⟩ :=
    analytic_sampling_weight_limit k
      (fun z : ℝ × ℝ ↦ (F.forward.word z.1).eval z.2)
      (Icc F.lower F.upper) U r isCompact_Icc hU hIU hr hH
      (fun t ht ↦ (hlegal t ht).2) frequency T
  refine ⟨U, hU, hIU, hUpos, hB, hV, ?_, m₀, hm₀, C, hC, ?_, hlimit⟩
  · exact (hlegal 0 (by simpa using hr)).2
  · intro m hm i
    obtain ⟨hparam, hratio, hlog, hbnd⟩ := hestimate m hm i
    have hp : |(-frequency i * T / (m : ℝ))| ≤ F.radius :=
      (hparam.trans hradius).le
    refine ⟨hparam.trans hradius, ?_, ?_, F.forward_product _ hp,
      (hlegal _ hparam).1, F.inverse_legal _ hp, F.inverse_left _ hp, ?_, ?_,
      ?_, (hlegal _ hparam).2, hratio, hlog, hbnd⟩
    · simpa [PositiveWordFamily.word] using F.forward_length
    · simpa [PositiveWordFamily.word] using F.inverse_length
    · rintro y ⟨x, hx, rfl⟩
      rw [F.inverse_left _ hp x hx]
    · rintro y ⟨x, hx, rfl⟩
      simpa only [F.inverse_left _ hp x hx] using hx
    · intro x hx
      exact (hH (-frequency i * T / (m : ℝ), x)
        ⟨abs_lt.mp hparam, hx⟩).comp (analyticAt_const.prod analyticAt_id)

end Hilbert16
