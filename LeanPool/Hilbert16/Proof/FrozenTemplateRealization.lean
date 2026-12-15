/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FrozenSourceTransport
public import LeanPool.Hilbert16.Proof.RegisteredPath
public import LeanPool.Hilbert16.Proof.FinitePathRegularity
public import LeanPool.Hilbert16.Proof.Analysis.OuterWeightC1Limit
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import LeanPool.Hilbert16.Proof.FrozenTemplateApproximation
public import LeanPool.Hilbert16.Proof.Analysis.SimpleZerosInCoordinates

/-!
# Realizing a template after fixing its translation, frequency and dilation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2–3.3, lines 311–355.
Node: `C07_FrozenTemplateRealization`.

This is the remaining analytic assembly in outer transport. The selected simple roots of
the already dilated phase are inputs. All later parameters, actual path data, chart domains
and error bounds are outputs. Local formulas agree with the consumer's existing definitions;
the module does not import that consumer and introduces no duplicate global definitions.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- Freeze `m`, then `L`, then a threshold for all later `h`, realizing one fixed template.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, lines 311–355;
`coord/PROOF_ROUTE.md`, Section 3, items 2–3. Node: `C07_FrozenTemplateRealization`.

The input roots concern the explicit function `f`, not a hypothetical limit. The list of
registered visits, source words, inverse words, coordinate and outer sum are the actual
existing `FoldingBudget` and `ChainVariation` constructions. The returned fields spell out
the consumer's path interface, avoiding an import of `Paper.OuterTransport`. Inverse domains
are moving images; no compact interval is assumed invariant. The error bound controls the
ambient derivative of the pullback, and all `R*M` roots use the same finite parameters.

Natural-language proof:

1. The positive legal word family gives analytic base, variation and source maps on
   neighborhoods of the compact interval. The stored short base agrees with the family
   at parameter zero. On a nondegenerate interval their analytic germs agree near every
   point, also at endpoints by analytic uniqueness. Thus their values and derivatives
   agree where needed. Apply finite simple-zero stability to the selected roots of `f`;
   it gives disjoint interior root brackets and a positive tolerance. Use a smaller
   tolerance than both this and the requested `ε`. With no selected roots use any
   positive stability tolerance.

2. Fixing `theta,T`, apply `C03_FrozenSourceTransport` to the three labels `1,theta,-1`.
   With `B_r=W_(-r*T/m)` and `w=B^(-m)/B'`, the ratios
   `a_r=(B_r^(-m)/B_r')/w` tend to `exp(r*T*V/B)` in C¹. For each registered state c,
   form `exp(sum_r c_r*a_r)` and sum with its fixed signed outer coefficient. Finite
   sums, the product rule and the bounded-range mean value estimate for exp show C¹
   convergence of this sum to `f`. Expanding the source coefficients gives exactly
   the displayed phase. Choose `m≥1` so its error is less than one third of the chosen
   tolerance and all three samples lie strictly inside the family radius. The family
   fields give `InputWords` for the supplied representations at those samples.

3. At this fixed m, use `C04_WeightCoordinate`: `χ'/χ=P_L/w`, `χ'>0`, `χ(I)⊂(1,∞)`
   and `P_L→1` in C¹. Replace each exponent from step 2 by
   `P_L*sum_r c_r*a_r`. The same finite-sum exponential estimate gives convergence
   back to step 2. Choose a finite `L>0` with error below the second third. The coordinate
   is analytic near the input tube and strictly increasing; continuity identifies its
   image with the interval between its endpoint images. Its derivative is positive
   and it has the stated C² germs.

4. At fixed m,L construct analytic charts for the three legal source words and the
   coordinate, using their strictly positive derivatives and actual supplied inverses.
   Extend the representation identities off the closed interval by analytic uniqueness.
   Apply `C07_FinitePathRegularity` to the exact Q=2N+2 path and its prefixes, inverses
   and pairwise transitions. Together with `C05_ExactPowerFlows` and `C06_RegisteredPath`
   this gives the first field `-G_j`, its transported field `-Gtilde_j`, and a common
   C² remainder `C_(j,h)=id-Gtilde_j/h+O(h⁻²)` on J. Prefix legality includes the
   intermediate values inside each conjugate. Restrict to a smaller open neighborhood
   of J lying above one, and restrict each registered state chart to that source.
   Its target is its actual image. The forward and inverse representation identities,
   analyticity, positive derivatives and transition words give all returned chart fields.
   The empty prefix is the identity; the third block has no return step.

5. Apply `C07_OuterWeightC1Limit` to the finite registered family. For the finitely many
   small h outside the regularity range, use the identity as the test sequence value;
   the test sequence agrees with every actual registered state for all sufficiently
   large h, so this changes no final path or weight. Sum the C¹ error with the fixed
   outer coefficients. The limiting exponent pulled back by χ equals
   `(χ'/χ)*G_j = P_L*sum_r c_r*a_r`, so the limit is the sum in step 3. At fixed χ,
   precomposition multiplies the C¹ bound by at most `max(1,sup_I |χ'|)`. The finite
   coefficient sum and this finite bound may depend on m,L. Choose one integer h₀≥1
   making the last error smaller than the remaining third, and also `1/h` smaller
   than every path regularity threshold for all h≥h₀. Pointwise equality of the charts
   and raw states on an open set identifies their ambient derivatives, so the sum is
   literally the existing `ChainVariation.weightSum`.

6. The triangle inequality gives a common value and derivative bound `e<ε` for
   `Qh∘χ-f`, also smaller than the stability tolerance. Finite simple-zero stability
   gives distinct simple zeros x in the chosen brackets. Their images χ(x) are distinct
   and interior to J by strict monotonicity. The chain rule gives
   `Qh'(χ(x))=(Qh∘χ)'(x)/χ'(x)≠0`, hence the asserted `R*M` simple zeros.
   Positivity of chart values and derivatives makes each summand C¹ on the open source,
   so their finite sum is C¹ there. For `R*M=0` the zero conclusions are vacuous.
   All choices are sequential: T is an input, then m, then L, then h₀, and every h≥h₀
   works. No uniform estimate in changing m,L or in the recursion depth is needed.
-/
theorem frozen_template_realization
    (n bBudget M N R : ℕ) (A : AnalyticFamily n bBudget M)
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
    (∃ z : Fin (R * M) → ℝ, Function.Injective z ∧
      ∀ i, z i ∈ Ioo A.lower A.upper ∧ f (z i) = 0 ∧ deriv f (z i) ≠ 0) →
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
            |deriv (fun y ↦ Qh (χ y)) x - deriv f x| ≤ e) ∧
          (∃ z : Fin (R * M) → ℝ, Function.Injective z ∧
            ∀ i, z i ∈ Ioo (χ A.lower) (χ A.upper) ∧
              Qh (z i) = 0 ∧ deriv Qh (z i) ≠ 0) := by
  intro oneIndexed freq ψ δ factor outer data I f hroots ε hε
  obtain ⟨hf, happrox⟩ := frozen_template_approximation n bBudget M N A a γ α b
    ell theta T hN ha hb hI hell htheta hT
  obtain ⟨p, hpinj, hp⟩ := hroots
  obtain ⟨tol, htol, hstable⟩ := simpleZerosInCoordinates A.lower A.upper hI f hf
    (R * M) p hpinj (fun i ↦ (hp i).1) (fun i ↦ (hp i).2.1)
    (fun i ↦ (hp i).2.2)
  obtain ⟨m, hm, hsamples, hwords, L, hL, hmono, himage, hχ, h₀, hh₀, hrest⟩ :=
    happrox (min ε tol) (lt_min hε htol)
  refine ⟨m, hm, hsamples, hwords, L, hL, hmono, himage, hχ, h₀, hh₀, ?_⟩
  intro h hh
  obtain ⟨U, F, hU, hJU, hUpos, hsource, hana, hcd, hpos, he, hei, hF0,
    hsteps, htrans, hQ, e, he0, hemin, hbound⟩ := hrest h hh
  refine ⟨U, F, hU, hJU, hUpos, hsource, hana, hcd, hpos, he, hei, hF0,
    hsteps, htrans, hQ, ⟨e, he0, (lt_min_iff.mp hemin).1, hbound⟩, ?_⟩
  apply hstable (FoldingBudget.coordinate (data m) m L)
    (ChainVariation.weightSum h (2 * N + 1) (data m).outer F) hmono
  · intro x hx
    exact ((hχ x hx).2.2).of_le (by norm_num)
  · intro x hx
    exact hQ.contDiffAt (hU.mem_nhds (hJU (mem_image_of_mem _ hx)))
  · exact ⟨e, (lt_min_iff.mp hemin).2, hbound⟩

end Hilbert16
