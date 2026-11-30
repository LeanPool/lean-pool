/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FrozenTemplatePhase
public import LeanPool.Hilbert16.Proof.FrozenTemplatePreouterApproximation
public import LeanPool.Hilbert16.Proof.FoldingOuterApproximation

/-!
# Sequential approximation of the frozen template

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2–3.3, lines 311–355.
Node: `C07_FrozenTemplateApproximation`.

This is the analytic approximation part of `C07_FrozenTemplateRealization`, independent
of any selected zeros. All maps are the original word constructions. The regularity and
error estimates concern ambient derivatives on the closed interval.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- Freeze m, L and finally a threshold for h to approximate the explicit source phase.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, lines 311–355;
`coord/PROOF_ROUTE.md`, Section 3, items 2–3. Node: `C07_FrozenTemplateApproximation`.

Proof:

1. The legal word family gives an analytic zero-parameter map and first variation near
   I. The stored base has a positive analytic evaluator on its open legal domain. Thus
   their quotient and its composition with the explicit entire phase are analytic near
   I, proving the C¹ neighborhood assertion. On the nondegenerate I the stored base
   equals the zero-parameter map. Analytic uniqueness on a small connected neighborhood
   at each endpoint extends this equality to germs; in the interior it already holds
   on a neighborhood. Their ambient derivatives and weights therefore agree on I.

2. For the fixed frequencies 1, theta, -1, source transport makes the three ratios
   a_r = (B_r^(-m)/B_r')/(B^(-m)/B') converge in C¹ to exp(r*T*V/B).
   For each registered state form exp(sum_r c_r*a_r), with the actual signed outer
   coefficient. The finite sums converge in C¹: use the product rule and the mean
   value bound for exp on a common bounded interval, also bounding the derivatives of
   the fixed limiting functions on I. Registered-path phase enumeration identifies
   the limiting sum with the displayed f. The one-indexed lists agree with Fin N sums
   under k ↦ k+1; exp(s+t)=exp(s)*exp(t) and delta=-2*a/theta identify the middle and
   last blocks. Choose m≥1 making the error below ε/3 and putting every sample strictly
   inside the radius. The family fields supply InputWords for these samples.

3. With m fixed the weight-coordinate theorem gives χ'/χ=P_L/w, χ'>0 and χ>1 on I,
   where P_L→1 in C¹. Replace the exponents from step 2 by P_L*sum_r c_r*a_r.
   The same finite-sum exponential estimate converges to the sum of step 2. Choose
   L>0 making this error below ε/3. The legal coordinate word is analytic near I.
   Its positive derivative gives strict monotonicity; continuity and the intermediate
   value theorem identify χ(I) with the interval between endpoint images.

4. Fix m,L. Extend the three source/inverse pairs and the coordinate/inverse pair
   to analytic charts on a common open neighborhood of I. The inverse word identities
   extend from I by analytic uniqueness. Apply finite path regularity to the actual
   Q=2N+2 step list. It supplies analytic direct and inverse prefixes, pairwise word
   representations on their moving images, and uniform C² Taylor estimates on J.
   Exact power flows and registered-path differentiation identify each first field
   as -G_j, and its conjugate as -Gtilde_j. Thus
   C_(j,h)=id-Gtilde_j/h+O_C²(h⁻²). Restrict the common source to an open neighborhood
   of J above one; its targets remain the actual images. Retain internal legality
   inside every conjugate and every reverse path. Registration omits the first return
   only; it retains the identity initial state and does not add a third-block return.
   Legal word derivatives are strictly positive. The prefix/inverse word products
   represent every pairwise transition on the corresponding actual target.

5. Apply outer-weight C¹ convergence to these finitely many registered states and
   first fields on J. Set the finitely many sequence values below the regularity
   threshold equal to the identity to satisfy the all-h C² hypothesis; sufficiently
   large values are the unchanged actual states. The limit of the i-th weight is
   exp(Gtilde_i/z). Its pullback exponent equals (χ'/χ)*G_i=P_L*sum_r c_ir*a_r,
   exactly the expression from step 3. Sum with the fixed outer coefficients and
   precompose by χ. The value and derivative errors grow by at most the finite
   coefficient sum times max(1,sup_I |χ'|). Select h₀≥1 so their error is below ε/3
   for every h≥h₀, while 1/h meets every path threshold. Equality on the open source
   identifies the chart derivatives with raw state derivatives, so the approximant
   is literally ChainVariation.weightSum. Positive values and derivatives of the
   analytic charts make this finite sum C¹ on the common source. The sum of the
   three nonnegative error bounds is one e<ε for both required errors.

All choices are sequential; none depends on a selected zero or on a uniform bound over
m,L or the recursion depth. Zero outer coefficients and repeated visits cause no problem.
-/
theorem frozen_template_approximation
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
    (∃ V : Set ℝ, IsOpen V ∧ I ⊆ V ∧ ContDiffOn ℝ 1 f V) ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, 1 ≤ m ∧ (∀ r : Fin 3, |(-freq r * T / (m : ℝ))| < A.radius) ∧
      let d := data m
      FoldingBudget.InputWords d I n bBudget ∧
      ∃ L : ℝ, 0 < L ∧
      let χ := FoldingBudget.coordinate d m L
      let J := χ '' I
      StrictMonoOn χ I ∧ J = Icc (χ A.lower) (χ A.upper) ∧
      (∀ x ∈ I, 1 < χ x ∧ 0 < deriv χ x ∧ ContDiffAt ℝ 2 χ x) ∧
      ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
        ∃ U : Set ℝ, ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
          IsOpen U ∧ J ⊆ U ∧ U ⊆ Ioi 1 ∧
          (∀ i ≤ 2 * N + 1, (F i).source = U ∧ (F i).target ⊆ Ioi 0) ∧
          (∀ i ≤ 2 * N + 1,
            AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
            AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target) ∧
          (∀ i ≤ 2 * N + 1,
            ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
            ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target) ∧
          (∀ i ≤ 2 * N + 1, ∀ z ∈ U, 0 < deriv (fun x ↦ F i x) z) ∧
          (∀ i ≤ 2 * N + 1, EqOn (fun z ↦ F i z)
            (FoldingBudget.state d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i)) U) ∧
          (∀ i ≤ 2 * N + 1, EqOn (fun z ↦ (F i).symm z)
            (FoldingBudget.stateInv d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i))
            (F i).target) ∧
          EqOn (fun z ↦ F 0 z) id U ∧
          (∀ j ≤ 2 * N + 2, ∀ z ∈ U,
            FoldingBudget.LegalSteps d m (h : ℝ)⁻¹ ((FoldingBudget.steps d N).take j)
              (FoldingBudget.coordinateInv d m L z) ∧
            FoldingBudget.LegalSteps d m (h : ℝ)⁻¹
              (ExactPowerFlows.reverseIncrements ((FoldingBudget.steps d N).take j))
              (FoldingBudget.runSteps d m (h : ℝ)⁻¹ ((FoldingBudget.steps d N).take j)
                (FoldingBudget.coordinateInv d m L z))) ∧
          (∀ i ≤ 2 * N + 1, ∀ j ≤ 2 * N + 1,
            ∃ W Z : PositiveWord,
              W.LegalOn ((F j).target) ∧ Z.LegalOn ((F i).target) ∧
              EqOn W.eval (fun z ↦ F i ((F j).symm z)) (F j).target ∧
              EqOn Z.eval (fun z ↦ F j ((F i).symm z)) (F i).target) ∧
          let Qh := ChainVariation.weightSum h (2 * N + 1) d.outer F
          ContDiffOn ℝ 1 Qh U ∧
          (∃ e : ℝ, 0 ≤ e ∧ e < ε ∧ ∀ x ∈ I,
            |Qh (χ x) - f x| ≤ e ∧
            |deriv (fun y ↦ Qh (χ y)) x - deriv f x| ≤ e) := by
  intro oneIndexed freq ψ δ factor outer data I f
  refine ⟨frozen_template_phase_regular A a γ α b ell theta T, ?_⟩
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨m, hm, hsamples, hwords, L, hL, hmono, himage, hcoordinate,
    e₁, he₁, he₁ε, happrox₁⟩ :=
    frozen_template_preouter_approximation n bBudget M N A a γ α b ell theta T
      hN ha hb hI hell htheta hT (ε / 2) hhalf
  refine ⟨m, hm, hsamples, hwords, L, hL, hmono, himage, hcoordinate, ?_⟩
  obtain ⟨h₀, hh₀, htail⟩ :=
    folding_outer_approximation (data m) N n bBudget m hm L A.lower A.upper hL
      A.lower_pos hI hwords hmono himage hcoordinate (ε / 2) hhalf
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh
  obtain ⟨U, F, hU, hJU, hUpos, hdomains, hanalytic, hsmooth, hderiv,
    hstate, hinverse, hzero, hsteps, htransitions, hQ, e₂, he₂, he₂ε, happrox₂⟩ := htail h hh
  refine ⟨U, F, hU, hJU, hUpos, hdomains, hanalytic, hsmooth, hderiv,
    hstate, hinverse, hzero, hsteps, htransitions, hQ,
    e₂ + e₁, add_nonneg he₂ he₁, by linarith, ?_⟩
  intro x hx
  obtain ⟨hv₁, hd₁⟩ := happrox₁ x hx
  obtain ⟨hv₂, hd₂⟩ := happrox₂ x hx
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add hv₂ hv₁),
    (abs_sub_le _ _ _).trans (add_le_add hd₂ hd₁)⟩

end Hilbert16
