/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FrozenTemplateSampledSumLimit
public import LeanPool.Hilbert16.Proof.FoldingPreouterCoordinateLimit
public import LeanPool.Hilbert16.Proof.FoldingCoordinateRegularity

/-! # Freeze the source samples and weight coordinate
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2–3.3, lines 311–350.
Node: `C07_FrozenTemplatePreouterApproximation`.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- The m and L limits approximate the explicit phase before choosing the outer exponent h.

Source: §3.2–3.3, lines 311–350. The intermediate function S is the literal finite sum
of exponentials of the coordinate logarithmic derivative times the prefix first fields.
All prefix increments are summed, including the unregistered first-block return. The
registration excludes that return from the outer sum and adds no third-block return.

Proof:
1. Apply frozen_source_transport with the three fixed frequencies 1,theta,-1 and T.
   On a nondegenerate interval the short base and the zero-parameter evaluator agree.
   Both are analytic on an open neighborhood. The identity theorem extends equality
   across the endpoints; thus their first two derivatives and pointwise weights agree
   there as well. The three ratios v_r/w consequently converge in C¹ to exp(r*T*V/B).
2. For every registered prefix form q_i=sum_s delta_s*(v_r/w). Finitely many fixed
   increments preserve uniform value and derivative convergence. Their limiting q_i
   and their derivatives are bounded on I. The mean value bound for exp on a common
   bounded range and the formula (exp q_i)'=exp(q_i)*q_i' imply C¹ convergence of the
   finite weighted exponential sum. Absolute values of outer coefficients control
   errors; signs and zero coefficients are immaterial. Telescoping each constant-label
   block, or RegisteredPath.registered_path, identifies the limiting sum with psi(Tg):
   the first block gives beta_i*exp(Tg), the middle gives delta*exp(theta*Tg), and the
   last adds gamma_i*exp(-Tg). The factor exp(2*a*ell-delta) supplies the constant part
   in psi. Reindex k=1,...,N by Fin N. Choose m≥1 so this error is less than ε/2 and
   all three sample parameters are strictly inside A.radius. AnalyticFamily's length,
   legality, inverse and product fields then give InputWords for these literal samples.
3. With m fixed, weight_coordinate gives chi'/chi=P_L/w and P_L→1 in C¹ as L→∞.
   The exponent in S is P_L*q_i. Apply the same bounded-range exponential estimate,
   now with q_i fixed, to make both errors less than ε/2 by a positive L. Choose strict
   bounds for both stages before summing them, so their sum e is nonnegative and <ε.
   The coordinate is analytic near I, above one and has positive derivative. The mean
   value theorem gives strict monotonicity, and the intermediate value theorem and
   monotonicity identify its image with its closed endpoint interval. Analyticity gives
   the stated C² germs, including at endpoints. Triangle inequalities give both bounds.

The choices remain sequential m then L; no h or selected root occurs in this theorem.
-/
theorem frozen_template_preouter_approximation
    (n bBudget M N : ℕ) (A : AnalyticFamily n bBudget M)
    (a γ : ℝ) (α b : Fin N → ℝ) (ell : ℕ) (theta : ℚ) (T : ℝ)
    (hN : 1 ≤ N) (ha : 0 < a) (hb : ∀ i, 0 < b i)
    (hI : A.lower < A.upper) (hell : 0 < ell) (htheta : 0 < theta) (hT : 0 < T) :
    let oneIndexed := fun (c : Fin N → ℝ) (k : ℕ) ↦
      if k = 0 then 0 else if hk : k - 1 < N then c ⟨k - 1, hk⟩ else 0
    let freq := fun r : Fin 3 ↦ if r = 0 then (1 : ℝ) else
      if r = 1 then (theta : ℝ) else -1
    let ψ := fun u : ℝ ↦
      γ + (∑ i : Fin N, α i * Real.exp (-b i * Real.exp (-(ell : ℝ)) * Real.exp u)) -
      Real.exp (2 * a * (ell : ℝ) - 2 * a * (Real.exp ((theta : ℝ) * u) - 1) /
        (theta : ℝ)) *
        (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp (ell : ℝ) * Real.exp (-u)))
    let δ : ℝ := -2 * a / theta
    let factor : ℝ := Real.exp (2 * a * (ell : ℝ) - δ)
    let outer := fun i : ℕ ↦ if i = 0 then γ else if i ≤ N then oneIndexed α i else
      if i = N + 1 then -γ * factor else -oneIndexed α (i - (N + 1)) * factor
    let data : ℕ → FoldingBudget.Data := fun m ↦
      { base := A.base
        baseInv := A.baseInverse
        source := fun r ↦ A.forward.word (-freq r * T / (m : ℝ))
        sourceInv := fun r ↦ A.inverse.word (-freq r * T / (m : ℝ))
        beta := oneIndexed (fun i ↦ -b i * Real.exp (-(ell : ℝ)))
        gamma := oneIndexed (fun i ↦ -b i * Real.exp (ell : ℝ))
        middle := δ
        outer := outer }
    let I := Icc A.lower A.upper
    let f := fun x ↦ ψ (T * (A.forward.firstVariation x / A.base.eval x))
    ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, 1 ≤ m ∧ (∀ r : Fin 3, |(-freq r * T / (m : ℝ))| < A.radius) ∧
      let d := data m
      FoldingBudget.InputWords d I n bBudget ∧
      ∃ L : ℝ, 0 < L ∧
      let χ := FoldingBudget.coordinate d m L
      let J := χ '' I
      StrictMonoOn χ I ∧ J = Icc (χ A.lower) (χ A.upper) ∧
      (∀ x ∈ I, 1 < χ x ∧ 0 < deriv χ x ∧ ContDiffAt ℝ 2 χ x) ∧
      let S := fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
        d.outer i * Real.exp (deriv χ x / χ x *
          (((FoldingBudget.steps d N).take (FoldingBudget.registration N i)).map
            (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum)
      ∃ e : ℝ, 0 ≤ e ∧ e < ε ∧ ∀ x ∈ I,
        |S x - f x| ≤ e ∧ |deriv S x - deriv f x| ≤ e := by
  intro oneIndexed freq ψ δ factor outer data I f ε hε
  let R := fun (m : ℕ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
    (data m).outer i * Real.exp
      ((((FoldingBudget.steps (data m) N).take (FoldingBudget.registration N i)).map
        (fun s ↦ s.2 * WeightCoordinate.weight m ((data m).source s.1).eval x)).sum /
          WeightCoordinate.weight m (data m).base.eval x)
  have hR := frozen_template_sampled_sum_limit n bBudget M N A a γ α b ell theta T
    hN ha hb hI hell htheta hT
  change TendstoUniformlyOn R f Filter.atTop I ∧
    TendstoUniformlyOn (fun m ↦ deriv (R m)) (deriv f) Filter.atTop I at hR
  have hε4 : 0 < ε / 4 := by positivity
  have hRv := Metric.tendstoUniformlyOn_iff.mp hR.1 (ε / 4) hε4
  have hRd := Metric.tendstoUniformlyOn_iff.mp hR.2 (ε / 4) hε4
  obtain ⟨U, _, _, _, _, _, _, m₀, hm₀, C, _, hsample, _⟩ :=
    frozen_source_transport A freq T
  obtain ⟨m, hm, hmval, hmder⟩ :=
    ((Filter.eventually_ge_atTop m₀).and (hRv.and hRd)).exists
  have hparam : ∀ r : Fin 3, |(-freq r * T / (m : ℝ))| < A.radius :=
    fun r ↦ (hsample m hm r).1
  have hwords : FoldingBudget.InputWords (data m) I n bBudget := by
    refine ⟨A.base_length, A.baseInverse_length, A.base_legal, A.baseInverse_legal,
      A.baseInverse_left, A.base_product, ?_⟩
    intro r
    have hp := (hparam r).le
    refine ⟨?_, ?_, A.forward_legal _ hp, A.inverse_legal _ hp,
      A.inverse_left _ hp, A.forward_product _ hp⟩
    · change (A.forward.word _).length ≤ n
      simpa only [PositiveWordFamily.word, List.length_map] using A.forward_length
    · change (A.inverse.word _).length ≤ n
      simpa only [PositiveWordFamily.word, List.length_map] using A.inverse_length
  refine ⟨m, hm₀.trans hm, hparam, hwords, ?_⟩
  let S := fun (L : ℝ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
    (data m).outer i * Real.exp
      (deriv (FoldingBudget.coordinate (data m) m L) x /
        FoldingBudget.coordinate (data m) m L x *
        (((FoldingBudget.steps (data m) N).take (FoldingBudget.registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m ((data m).source s.1).eval x)).sum)
  have hS := FoldingBudget.preouter_coordinate_limit (data m) N m A.lower A.upper
    A.lower_pos A.lower_le_upper A.base_legal (fun r ↦ (hwords.2.2.2.2.2.2 r).2.2.1)
  change TendstoUniformlyOn S (R m) Filter.atTop I ∧
    TendstoUniformlyOn (fun L ↦ deriv (S L)) (deriv (R m)) Filter.atTop I at hS
  have hSv := Metric.tendstoUniformlyOn_iff.mp hS.1 (ε / 4) hε4
  have hSd := Metric.tendstoUniformlyOn_iff.mp hS.2 (ε / 4) hε4
  obtain ⟨L, hL, hLval, hLder⟩ :=
    ((Filter.eventually_gt_atTop (0 : ℝ)).and (hSv.and hSd)).exists
  have hcoord := FoldingBudget.coordinate_regular (data m) m L A.lower A.upper
    hL A.lower_pos A.lower_le_upper A.base_legal
  refine ⟨L, hL, hcoord.1, hcoord.2.1, hcoord.2.2, ε / 2, by positivity, by linarith, ?_⟩
  intro x hx
  have hdistance (u v : ℝ) (h : dist v u < ε / 4) : |u - v| < ε / 4 := by
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have hv1 : |S L x - R m x| < ε / 4 := hdistance _ _ (hLval x hx)
  have hv2 : |R m x - f x| < ε / 4 := hdistance _ _ (hmval x hx)
  have hd1 : |deriv (S L) x - deriv (R m) x| < ε / 4 := hdistance _ _ (hLder x hx)
  have hd2 : |deriv (R m) x - deriv f x| < ε / 4 := hdistance _ _ (hmder x hx)
  constructor
  · change |S L x - f x| ≤ ε / 2
    linarith [abs_sub_le (S L x) (R m x) (f x)]
  · change |deriv (S L) x - deriv f x| ≤ ε / 2
    linarith [abs_sub_le (deriv (S L) x) (deriv (R m) x) (deriv f x)]

end Hilbert16
