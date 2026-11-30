/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FoldingRawOuterApproximation
public import LeanPool.Hilbert16.Proof.PositiveWord.ChartChain

/-! # The outer exponent limit for a fixed registered path
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–355.
Node: `C07_FoldingOuterApproximation`.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- With the words and coordinate fixed, the actual chart weight sums approach the
exponential prefix-field sum in C¹ after pullback to the original compact interval.

Source: §3.3, lines 330–355; coord/PROOF_ROUTE.md Section 3 item 3.
This result does not assume source sampling, a special coefficient pattern, or roots.
It retains the actual charts and all legality conditions needed by the compiler.

Proof:
1. Extend the given legal source and inverse word pairs and the coordinate pair to
   analytic inverse charts around the nondegenerate compact interval. Use inverse
   charts on the actual image, not a compact self-map condition. Apply finite_path_regularity
   to steps d N. Exact power flows give the prefix parameter derivative -G_j, where
   G_j is the sum of delta_s*weight(m,B_r). Conjugation by chi gives the derivative
   -Gtilde_j, with Gtilde_j(chi(x))=chi'(x)*G_j(x). Taylor's theorem on the fixed
   compact J gives a common C² remainder bound A/h² for all registered states.
2. Apply registered_charts and the common finite-path tube, shrinking to an open
   neighborhood U of J above one. Their equal raw formulas agree on this source and
   on their actual targets. Legal word derivatives are positive; composing the inverse
   word of state j and the word of state i gives every pairwise transition, with the
   reverse composition giving its inverse. The tube guarantees legality on each moving
   image. Keep every direct and reverse prefix assertion, including unregistered ones.
3. Apply outer_weight_c1_limit to these finitely many raw registered states. For the
   finitely many indices h below the regularity threshold replace the map by identity;
   above it use the actual map. This satisfies its all-h smoothness hypothesis without
   changing the tail. Its limit is exp(Gtilde_j/z). Sum with the fixed coefficients
   d.outer i. Uniform errors are multiplied by sum_i |d.outer i|; adjoining 1 handles
   all-zero coefficients. Pullback by chi multiplies derivative errors by at most a
   finite bound for |chi'| on I. The exponent identity in step 1 identifies the exact
   pullback limit with S, including its ambient derivative at endpoints.
4. Select h₀ beyond every finite path and convergence threshold so the resulting
   common nonnegative bound is <ε for every h≥h₀. Equality of raw state and chart
   maps on open U gives equality of their derivatives. Positivity of z, chart values
   and derivatives and analytic differentiation show that the literal weightSum is
   C¹ on U. This yields the asserted raw chart fields and the two error bounds.

No uniformity in m,L,data or recursion depth is asserted. The third block has no return.
-/
theorem folding_outer_approximation
    (d : FoldingBudget.Data) (N n bBudget m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hI : lower < upper)
    (hwords : FoldingBudget.InputWords d (Icc lower upper) n bBudget)
    (hmono : StrictMonoOn (FoldingBudget.coordinate d m L) (Icc lower upper))
    (himage : FoldingBudget.coordinate d m L '' Icc lower upper =
      Icc (FoldingBudget.coordinate d m L lower) (FoldingBudget.coordinate d m L upper))
    (hcoordinate : ∀ x ∈ Icc lower upper,
      1 < FoldingBudget.coordinate d m L x ∧
      0 < deriv (FoldingBudget.coordinate d m L) x ∧
      ContDiffAt ℝ 2 (FoldingBudget.coordinate d m L) x) :
    let I := Icc lower upper
    let χ := FoldingBudget.coordinate d m L
    let J := χ '' I
    let S := fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
      d.outer i * Real.exp (deriv χ x / χ x *
        (((FoldingBudget.steps d N).take (FoldingBudget.registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval x)).sum)
    ∀ ε : ℝ, 0 < ε →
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
            |Qh (χ x) - S x| ≤ e ∧
            |deriv (fun y ↦ Qh (χ y)) x - deriv S x| ≤ e) := by
  intro I χ J S ε hε
  obtain ⟨a, ha, hraw⟩ := folding_raw_outer_approximation d N n bBudget m hm
    L lower upper hL hlower hI hwords hmono himage hcoordinate ε hε
  obtain ⟨b, hb, hcharts⟩ := FoldingBudget.registered_transition_charts d N n bBudget m hm
    L lower upper hL hlower hI hwords
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro h hh
  obtain ⟨U, hU, hJU, hUpos, F, hF, hzero, hsteps, hnext⟩ :=
    hcharts h ((le_max_right a b).trans hh)
  obtain ⟨hderiv, hpairs⟩ := PositiveWord.chart_chain_words (2 * N + 1) U hU
    (fun z hz ↦ show (0 : ℝ) < z from lt_trans zero_lt_one (hUpos hz)) F
    (fun i hi ↦ (hF i hi).1) hzero (by
      intro i hi
      exact ⟨_, _, hnext i hi⟩)
  let Qh := ChainVariation.weightSum h (2 * N + 1) d.outer F
  let C := fun i : ℕ ↦
    FoldingBudget.state d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i)
  let Q := fun z : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
    d.outer i * Real.rpow (C i z) (-(h : ℝ)) /
      (Real.rpow z (-(h : ℝ)) * deriv (C i) z)
  have hQ : ContDiffOn ℝ 1 Qh U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro i hi
    have hi' : i ≤ 2 * N + 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hFi : ContDiffAt ℝ 2 (fun x ↦ F i x) z :=
      ((hF i hi').2.2.2.2.1 z hz).contDiffAt (hU.mem_nhds hz)
    have hzpos : 0 < z := lt_trans zero_lt_one (hUpos hz)
    have hFpos : 0 < F i z := (hF i hi').2.1 ((F i).map_source (by
      rwa [(hF i hi').1]))
    have hnum : ContDiffAt ℝ 1
        (fun y ↦ d.outer i * Real.rpow (F i y) (-(h : ℝ))) z :=
      contDiffAt_const.mul
        ((Real.contDiffAt_rpow_const_of_ne hFpos.ne').comp z (hFi.of_le (by norm_num)))
    have hden := (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := -(h : ℝ))
      hzpos.ne').mul (hFi.derivWithin (m := 1) (by norm_num))
    exact hnum.div hden (mul_ne_zero
      (Real.rpow_pos_of_pos hzpos _).ne' (hderiv i hi' z hz).ne')
  have hEqQ : EqOn Qh Q U := by
    intro z hz
    change (∑ i ∈ Finset.range (2 * N + 1 + 1),
      d.outer i * Real.rpow (F i z) (-(h : ℝ)) /
        (Real.rpow z (-(h : ℝ)) * deriv (fun x ↦ F i x) z)) = _
    change (∑ i ∈ Finset.range (2 * N + 2), _) = _
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * N + 1 := by
      have := Finset.mem_range.mp hi
      omega
    have he : EqOn (fun z ↦ F i z) (C i) U := (hF i hi').2.2.2.2.2.2.1
    have hv : F i z = C i z := he hz
    rw [hv, he.deriv hU hz]
  obtain ⟨e, he, heε, herror⟩ := hraw h ((le_max_left a b).trans hh)
  refine ⟨U, F, hU, hJU, hUpos,
    (fun i hi ↦ ⟨(hF i hi).1, (hF i hi).2.1⟩),
    (fun i hi ↦ ⟨(hF i hi).2.2.1, (hF i hi).2.2.2.1⟩),
    (fun i hi ↦ ⟨(hF i hi).2.2.2.2.1, (hF i hi).2.2.2.2.2.1⟩),
    hderiv, (fun i hi ↦ (hF i hi).2.2.2.2.2.2.1),
    (fun i hi ↦ (hF i hi).2.2.2.2.2.2.2),
    hzero, hsteps, hpairs, hQ, e, he, heε, ?_⟩
  intro x hx
  have hxJ : χ x ∈ J := ⟨x, hx, rfl⟩
  have heq : (fun y ↦ Qh (χ y)) =ᶠ[nhds x] (fun y ↦ Q (χ y)) := by
    have hχ : ContinuousAt χ x := (hcoordinate x hx).2.2.continuousAt
    filter_upwards [hχ.preimage_mem_nhds (hU.mem_nhds (hJU hxJ))] with y hy
    exact hEqQ hy
  have hv : Qh (χ x) = Q (χ x) := hEqQ (hJU hxJ)
  change |Qh (χ x) - S x| ≤ e ∧
    |deriv (fun y ↦ Qh (χ y)) x - deriv S x| ≤ e
  rw [hv, heq.deriv_eq]
  exact herror x hx

end Hilbert16
