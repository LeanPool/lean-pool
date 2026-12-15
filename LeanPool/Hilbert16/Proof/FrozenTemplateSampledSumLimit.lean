/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.FrozenSourceTransport
public import LeanPool.Hilbert16.Proof.RegisteredPath
public import LeanPool.Hilbert16.Proof.AnalyticFamily.BaseGermEquality
public import LeanPool.Hilbert16.Proof.Analysis.UniformC1Operations
public import LeanPool.Hilbert16.Proof.RegisteredPathExponentialSum

/-! # The sampled finite exponential sum before choosing a coordinate
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2–3.3,
lines 311–348. The only varying parameter here is the positive integer m.
-/

@[expose] public section

namespace Hilbert16
open Set
open scoped BigOperators

/-- The normalized sampled prefix sum converges to the literal template phase in C¹.

Source: §3.2–3.3, lines 311–348; coord/PROOF_ROUTE.md Section 3 items 2–3.
Proof:
1. Apply frozen_source_transport with the three displayed frequencies. Its ratio uses
   the zero-parameter forward evaluator. Apply analytic_family_base_germ on the strict
   interval to replace that evaluator by the stored short base in a neighborhood of
   every point of I. Eventual equality also identifies its derivatives and weights;
   hence it identifies the ratios and their ambient derivatives at the endpoints.
2. For each registered prefix, distribute division by the positive base weight across
   the finite sum. Each resulting term is a fixed increment times a source weight ratio.
   The ratios converge uniformly along with their derivatives to exp(freq r*T*g).
   Finite addition and scalar multiplication preserve those two uniform limits. The
   limiting prefix functions and their derivatives are continuous, hence bounded on I.
3. Eventually all prefix exponents lie in one bounded interval [-H,H]. The mean value
   theorem bounds the difference of exponentials by exp(H) times the exponent error.
   Differentiate each exponential. Its derivative error is the sum of its value times
   the exponent-derivative error and its value-error times the limiting derivative.
   The fixed derivative bound proves uniform derivative convergence. Sum the finitely
   many errors multiplied by absolute values of the outer coefficients.
4. Group each prefix by its three labels and apply RegisteredPath.registered_path.
   The first block telescopes to beta k, the unregistered return cancels it, and the
   last block contributes gamma k with the unchanged middle component delta. Reindex
   k=1,...,N by Fin N. Use exp(u+v)=exp(u)*exp(v) and
   (2*a*ell-delta)+delta*exp(theta*u)
     = 2*a*ell-2*a*(exp(theta*u)-1)/theta.
   This identifies the limiting finite sum with f globally, so their derivatives
   agree as well. Negative or zero outer coefficients require no additional premise.
No L, h, chart, or selected root is involved in this limit.
-/
theorem frozen_template_sampled_sum_limit
    (n bBudget M N : ℕ) (A : AnalyticFamily n bBudget M)
    (a γ : ℝ) (α b : Fin N → ℝ) (ell : ℕ) (theta : ℚ) (T : ℝ)
    (hN : 1 ≤ N) (_ha : 0 < a) (_hb : ∀ i, 0 < b i)
    (hI : A.lower < A.upper) (_hell : 0 < ell) (htheta : 0 < theta) (_hT : 0 < T) :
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
    let R := fun (m : ℕ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
      (data m).outer i * Real.exp
        ((((FoldingBudget.steps (data m) N).take (FoldingBudget.registration N i)).map
          (fun s ↦ s.2 * WeightCoordinate.weight m ((data m).source s.1).eval x)).sum /
            WeightCoordinate.weight m (data m).base.eval x)
    TendstoUniformlyOn R f Filter.atTop I ∧
      TendstoUniformlyOn (fun m ↦ deriv (R m)) (deriv f) Filter.atTop I := by
  intro oneIndexed freq ψ δ factor outer data I f R
  let B := (A.forward.word 0).eval
  let g := fun x ↦ A.forward.firstVariation x / B x
  let q := fun (r : Fin 3) (m : ℕ) (x : ℝ) ↦
    WeightCoordinate.weight m ((data m).source r).eval x / WeightCoordinate.weight m B x
  let e := fun (r : Fin 3) (x : ℝ) ↦ Real.exp (freq r * T * g x)
  obtain ⟨U, hU, hIU, -, hB, hV, hBpos, m₀, -, C, -, hsample, hlim⟩ :=
    frozen_source_transport A freq T
  have hg : ContDiffOn ℝ 1 g U :=
    hV.contDiffOn_of_completeSpace.div hB.contDiffOn_of_completeSpace
      (fun x hx ↦ ne_of_gt (hBpos x hx).1)
  have he (r : Fin 3) : ContDiffOn ℝ 1 (e r) U :=
    (contDiffOn_const.mul hg).exp
  have hq (r : Fin 3) : UniformC1On (q r) (e r) Filter.atTop I := by
    refine ⟨fun x hx ↦ ((he r).contDiffAt (hU.mem_nhds (hIU hx))).differentiableAt
      (by norm_num), ((he r).continuousOn_deriv_of_isOpen hU le_rfl).mono hIU,
      ?_, (hlim r).1, (hlim r).2.1⟩
    filter_upwards [Filter.eventually_ge_atTop m₀] with m hm x hx
    have hr := (hsample m hm r).2.2.2.2.2.2.2.2.2.2.2.1
    exact (hr.contDiffAt (hU.mem_nhds (hIU hx))).differentiableAt (by norm_num)
  let path := FoldingBudget.steps (data 0) N
  let pre := fun i ↦ path.take (FoldingBudget.registration N i)
  let R₀ := fun (m : ℕ) (x : ℝ) ↦ ∑ i ∈ Finset.range (2 * N + 2),
    outer i * Real.exp (((pre i).map (fun s ↦ s.2 * q s.1 m x)).sum)
  let f₀ := fun x : ℝ ↦ ∑ i ∈ Finset.range (2 * N + 2),
    outer i * Real.exp (((pre i).map (fun s ↦ s.2 * e s.1 x)).sum)
  have hsum : UniformC1On R₀ f₀ Filter.atTop I := by
    apply UniformC1On.sum
    intro i hi
    apply UniformC1On.const_mul
    apply UniformC1On.exp isCompact_Icc
    apply UniformC1On.list_sum
    intro s hs
    exact (hq s.1).const_mul s.2
  have hphase : f₀ = fun x ↦ ψ (T * g x) := by
    funext x
    have hθ : (0 : ℝ) < theta := by exact_mod_cast htheta
    have hp := RegisteredPath.registered_exponential_sum N hN (theta : ℝ) hθ
      (data 0).beta (data 0).gamma (oneIndexed α)
      (fun k ↦ -oneIndexed α k * factor) δ γ (-γ * factor) (T * g x)
    change (∑ i ∈ Finset.range (2 * N + 2), outer i * Real.exp
      (((pre i).map (fun s ↦ s.2 * Real.exp (freq s.1 * (T * g x)))).sum)) = _ at hp
    change (∑ i ∈ Finset.range (2 * N + 2), outer i * Real.exp
      (((pre i).map (fun s ↦ s.2 * Real.exp (freq s.1 * T * g x))).sum)) = _
    simp_rw [mul_assoc] at ⊢
    rw [hp]
    have hone (c : Fin N → ℝ) (k : ℕ) (hk : k < N) :
        oneIndexed c (k + 1) = c ⟨k, hk⟩ := by simp [oneIndexed, hk]
    have hfirst : (∑ k ∈ Finset.range N,
        oneIndexed α (k + 1) * Real.exp ((data 0).beta (k + 1) * Real.exp (T * g x))) =
        ∑ j : Fin N, α j * Real.exp (-b j * Real.exp (-(ell : ℝ)) * Real.exp (T * g x)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp [data, hone, k.isLt]
    have hlast : (∑ k ∈ Finset.range N,
        -oneIndexed α (k + 1) * factor * Real.exp
          (δ * Real.exp ((theta : ℝ) * (T * g x)) +
            (data 0).gamma (k + 1) * Real.exp (-(T * g x)))) =
        -(factor * Real.exp (δ * Real.exp ((theta : ℝ) * (T * g x)))) *
          ∑ j : Fin N, α j * Real.exp
            (-b j * Real.exp (ell : ℝ) * Real.exp (-(T * g x))) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [data]
      rw [hone α k k.isLt,
        hone (fun i ↦ -b i * Real.exp (ell : ℝ)) k k.isLt, Real.exp_add]
      ring
    rw [hfirst, hlast]
    have hfactor : factor * Real.exp (δ * Real.exp ((theta : ℝ) * (T * g x))) =
        Real.exp (2 * a * (ell : ℝ) -
          2 * a * (Real.exp ((theta : ℝ) * (T * g x)) - 1) / (theta : ℝ)) := by
      dsimp only [factor]
      rw [← Real.exp_add]
      congr 1
      dsimp [δ]
      ring
    dsimp only [ψ]
    rw [mul_assoc (-γ) factor _, hfactor]
    ring
  have hbase := analytic_family_base_germ A hI
  have hR (m : ℕ) (x : ℝ) (hx : x ∈ I) : R₀ m =ᶠ[nhds x] R m := by
    have hb := hbase x hx
    filter_upwards [hb, hb.deriv] with y hy hdy
    have hdiv (l : List (Fin 3 × ℝ)) :
        (l.map (fun s ↦ s.2 * q s.1 m y)).sum =
        (l.map (fun s ↦ s.2 * WeightCoordinate.weight m ((data m).source s.1).eval y)).sum /
          WeightCoordinate.weight m B y := by
      induction l with
      | nil => simp
      | cons s l ih => simp only [List.map_cons, List.sum_cons, ih, add_div, q]; ring
    change (∑ i ∈ Finset.range (2 * N + 2), _) = ∑ i ∈ Finset.range (2 * N + 2), _
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdiv]
    have hw : WeightCoordinate.weight m A.base.eval y = WeightCoordinate.weight m B y := by
      simp only [WeightCoordinate.weight, hy, hdy, B]
    simp only [data, hw, pre, path, FoldingBudget.steps, B]
  have hf (x : ℝ) (hx : x ∈ I) : f₀ =ᶠ[nhds x] f := by
    rw [hphase]
    filter_upwards [hbase x hx] with y hy
    change ψ (T * (A.forward.firstVariation y / B y)) =
      ψ (T * (A.forward.firstVariation y / A.base.eval y))
    rw [hy]
  constructor
  · exact (hsum.value.congr (Filter.Eventually.of_forall
      (fun m x hx ↦ (hR m x hx).eq_of_nhds))).congr_right
      (fun x hx ↦ (hf x hx).eq_of_nhds)
  · exact (hsum.derivative.congr (Filter.Eventually.of_forall
      (fun m x hx ↦ (hR m x hx).deriv_eq))).congr_right
      (fun x hx ↦ (hf x hx).deriv_eq)

end Hilbert16
