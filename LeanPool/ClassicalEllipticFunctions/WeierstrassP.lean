/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.ComputeDegree

/-!
# The derivatives of `℘` and its characterisation by its principal part

For a lattice `L = ℤω₁ + ℤω₂` (Mathlib's `PeriodPair`), Mathlib proves the differential equation
`℘'² = 4℘³ − g₂℘ − g₃`. This file derives the classical consequences for the higher derivatives
and characterises `℘` among periodic functions.

## Main results

* `deriv_deriv_derivWeierstrassP`: `℘''' = 12℘℘'` off the lattice;
* `derivPoly`, `natDegree_derivPoly`: the polynomials `P₀ = X`,
  `P_{n+1} = (6X² − g₂/2)P_n' + (4X³ − g₂X − g₃)P_n''`, of degree `n + 1` with leading
  coefficient `(2n + 1)!`;
* `iteratedDeriv_even_weierstrassP`, `iteratedDeriv_odd_weierstrassP`: `℘^{(2n)} = P_n(℘)` and
  `℘^{(2n+1)} = ℘' P_n'(℘)` off the lattice;
* `eqOn_weierstrassP_of_periodic`: a function with the periods `ω₁`, `ω₂`, holomorphic off the
  lattice, with `f z − 1/z² → 0` as `z → 0`, is `℘` off the lattice (Liouville).

## Implementation notes

The identity `℘'' = 6℘² − g₂/2` is proved here as a private lemma: Tau Ceti proves it as
`PeriodPair.deriv_derivWeierstrassP` (`TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`),
but that module imports Tau Ceti's `PeriodPair.weierstrassZeta`, which clashes with the
`PeriodPair.weierstrassZeta` of the `Chudnovsky` project imported by this project.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex PeriodPair Filter Polynomial
open scoped Topology

variable (L : PeriodPair)

theorem isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

/-- The complement of a lattice is connected, the lattice being countable. -/
theorem isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).isPreconnected

private theorem hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := ((L.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
  (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt

/-- `℘'` does not vanish identically off the lattice: otherwise `℘` would be constant there,
against its double pole at `0`. -/
theorem not_eqOn_derivWeierstrassP_zero : ¬ Set.EqOn ℘'[L] 0 (L.lattice : Set ℂ)ᶜ := by
  intro h
  obtain ⟨a, ha⟩ := (isOpen_compl_lattice L).exists_is_const_of_deriv_eq_zero
    (isPreconnected_compl_lattice L) L.differentiableOn_weierstrassP
    (fun z hz => by rw [L.deriv_weierstrassP]; exact h hz)
  have h1 : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => a := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hz0
    exact ha z fun hzl => hz ⟨hzl, hz0⟩
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr h1] at h2
  classical
  rw [meromorphicOrderAt_const] at h2
  split_ifs at h2 <;> exact absurd h2 (by decide)

/-- `℘'' = 6℘² − g₂/2` off the lattice. Differentiating the differential equation gives
`2℘'(℘'' − 6℘² + g₂/2) = 0`; `℘'` does not vanish identically and the complement of the lattice
is connected. Tau Ceti's `PeriodPair.deriv_derivWeierstrassP` is the same identity; it is not
imported because of the `weierstrassZeta` clash with the `Chudnovsky` project. -/
private theorem deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hU := isOpen_compl_lattice L
  have hP : AnalyticOnNhd ℂ ℘[L] (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  have hP' : AnalyticOnNhd ℂ ℘'[L] (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_derivWeierstrassP
  set h : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hdef
  have hh : AnalyticOnNhd ℂ h (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    have := (hP' w hw).deriv
    have := hP w hw
    fun_prop
  have key : ∀ w ∉ L.lattice, ℘'[L] w * h w = 0 := by
    intro w hw
    have hev : (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)) =ᶠ[𝓝 w]
        fun _ => (0 : ℂ) := by
      filter_upwards [hU.mem_nhds hw] with x hx
      rw [L.derivWeierstrassP_sq x hx]; ring
    have hd := hev.deriv_eq
    have d1 := hasDerivAt_weierstrassP L hw
    have d2 := hasDerivAt_derivWeierstrassP L hw
    have d3 : HasDerivAt (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃))
        (2 * ℘'[L] w * deriv ℘'[L] w - (12 * ℘[L] w ^ 2 * ℘'[L] w - L.g₂ * ℘'[L] w)) w := by
      convert (d2.pow 2).sub ((((d1.pow 3).const_mul 4).sub (d1.const_mul L.g₂)).sub_const L.g₃)
        using 1
      norm_num
      ring
    rw [d3.deriv, deriv_const] at hd
    simp only [hdef]
    linear_combination hd / 2
  rcases (hP' z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact absurd (hP'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_lattice L) hz h0) (not_eqOn_derivWeierstrassP_zero L)
  · have hfreq : ∃ᶠ w in 𝓝[≠] z, h w = 0 := by
      refine Eventually.frequently ?_
      filter_upwards [hne, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
      exact (mul_eq_zero.1 (key w hwU)).resolve_left hw
    have := hh.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_compl_lattice L)
      hz hfreq hz
    simp only [hdef, Pi.zero_apply] at this
    exact sub_eq_zero.1 this

/-- `℘''' = 12℘℘'` off the lattice. -/
theorem deriv_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv ℘'[L]) z = 12 * ℘[L] z * ℘'[L] z := by
  have hev : deriv ℘'[L] =ᶠ[𝓝 z] fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2 := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw using
      deriv_derivWeierstrassP L hw
  rw [hev.deriv_eq]
  have d : HasDerivAt (fun w => 6 * ℘[L] w ^ 2 - L.g₂ / 2) (12 * ℘[L] z * ℘'[L] z) z := by
    convert (((hasDerivAt_weierstrassP L hz).pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1
    norm_num
    ring
  exact d.deriv

/-! ### The higher derivatives -/

/-- The polynomials `P₀ = X`, `P_{n+1} = (6X² − g₂/2) P_n' + (4X³ − g₂X − g₃) P_n''`, so that
`℘^{(2n)} = P_n(℘)` and `℘^{(2n+1)} = ℘' P_n'(℘)`. -/
noncomputable def derivPoly (g₂ g₃ : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (C 6 * X ^ 2 - C (g₂ / 2)) * derivative (derivPoly g₂ g₃ n) +
      (C 4 * X ^ 3 - C g₂ * X - C g₃) * derivative (derivative (derivPoly g₂ g₃ n))

/-- `P_n` has degree at most `n + 1`, and its coefficient of `X^{n+1}` is `(2n + 1)!`. -/
theorem derivPoly_natDegree_le_and_coeff (g₂ g₃ : ℂ) (n : ℕ) :
    (derivPoly g₂ g₃ n).natDegree ≤ n + 1 ∧
      (derivPoly g₂ g₃ n).coeff (n + 1) = (Nat.factorial (2 * n + 1) : ℂ) := by
  induction n with
  | zero => simp [derivPoly]
  | succ n ih =>
    obtain ⟨hd, hc⟩ := ih
    set P := derivPoly g₂ g₃ n with hP
    have hz : ∀ m, n + 1 < m → P.coeff m = 0 := fun m hm =>
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hm)
    have hd1 : (derivative P).natDegree ≤ n := by
      have := natDegree_derivative_le P; omega
    constructor
    · simp only [derivPoly, ← hP]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · refine (natDegree_mul_le).trans ?_
        have : (C (6 : ℂ) * X ^ 2 - C (g₂ / 2)).natDegree ≤ 2 := by compute_degree
        omega
      · rcases n with _ | k
        · have h0 : (derivative P).natDegree = 0 := by omega
          rw [derivative_of_natDegree_zero h0, mul_zero, natDegree_zero]; omega
        · refine (natDegree_mul_le).trans ?_
          have : (C (4 : ℂ) * X ^ 3 - C g₂ * X - C g₃).natDegree ≤ 3 := by compute_degree
          have := natDegree_derivative_le (derivative P)
          omega
    · simp only [derivPoly, ← hP]
      have e1 : (C (6 : ℂ) * X ^ 2 - C (g₂ / 2)) * derivative P =
          C 6 * (X ^ 2 * derivative P) - C (g₂ / 2) * derivative P := by ring
      have e2 : (C (4 : ℂ) * X ^ 3 - C g₂ * X - C g₃) * derivative (derivative P) =
          C 4 * (X ^ 3 * derivative (derivative P)) - C g₂ * (X ^ 1 * derivative (derivative P))
            - C g₃ * derivative (derivative P) := by ring
      rw [coeff_add, e1, e2]
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
      rw [hz (n + 1 + 1 + 1) (by omega), hz (n + 1 + 1 + 1 + 1) (by omega),
        hz (n + 1 + 1 - 1 + 1 + 1) (by omega)]
      rcases n with _ | k
      · simp only [hc]; norm_num [Nat.factorial]
      · simp only [show 2 ≤ k + 1 + 1 + 1 from by omega, show 3 ≤ k + 1 + 1 + 1 from by omega,
          ite_true, show k + 1 + 1 + 1 - 2 = k + 1 from by omega,
          show k + 1 + 1 + 1 - 3 + 1 + 1 = k + 1 + 1 from by omega, hc]
        have hf : ((2 * (k + 1 + 1) + 1).factorial : ℂ) =
            (2 * (k + 1) + 1 + 1 + 1) * ((2 * (k + 1) + 1 + 1) * (2 * (k + 1) + 1).factorial) := by
          rw [show 2 * (k + 1 + 1) + 1 = (2 * (k + 1) + 1) + 1 + 1 from by ring,
            Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        rw [hf]
        push_cast
        ring

/-- `P_n` has degree exactly `n + 1`. -/
theorem natDegree_derivPoly (g₂ g₃ : ℂ) (n : ℕ) : (derivPoly g₂ g₃ n).natDegree = n + 1 := by
  obtain ⟨hd, hc⟩ := derivPoly_natDegree_le_and_coeff g₂ g₃ n
  exact natDegree_eq_of_le_of_coeff_ne_zero hd (by
    rw [hc]; exact_mod_cast (Nat.factorial_pos _).ne')

/-- The leading coefficient of `P_n` is `(2n + 1)!`. -/
theorem leadingCoeff_derivPoly (g₂ g₃ : ℂ) (n : ℕ) :
    (derivPoly g₂ g₃ n).leadingCoeff = (Nat.factorial (2 * n + 1) : ℂ) := by
  rw [leadingCoeff, natDegree_derivPoly]
  exact (derivPoly_natDegree_le_and_coeff g₂ g₃ n).2

theorem iteratedDeriv_weierstrassP_aux (n : ℕ) :
    (∀ z ∉ L.lattice, iteratedDeriv (2 * n) ℘[L] z = (derivPoly L.g₂ L.g₃ n).eval (℘[L] z)) ∧
    (∀ z ∉ L.lattice, iteratedDeriv (2 * n + 1) ℘[L] z =
      ℘'[L] z * (derivative (derivPoly L.g₂ L.g₃ n)).eval (℘[L] z)) := by
  have hU := isOpen_compl_lattice L
  induction n with
  | zero =>
    refine ⟨fun z _ => by simp [derivPoly], fun z _ => by simp [derivPoly]⟩
  | succ n ih =>
    obtain ⟨-, h1⟩ := ih
    set Q := derivative (derivPoly L.g₂ L.g₃ n)
    have hev : ∀ z ∉ L.lattice, iteratedDeriv (2 * n + 1) ℘[L] =ᶠ[𝓝 z]
        fun w => ℘'[L] w * Q.eval (℘[L] w) := fun z hz => by
      filter_upwards [hU.mem_nhds hz] with w hw using h1 w hw
    have heven : ∀ z ∉ L.lattice,
        iteratedDeriv (2 * (n + 1)) ℘[L] z = (derivPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] z) := by
      intro z hz
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iteratedDeriv_succ, (hev z hz).deriv_eq]
      have d1 := hasDerivAt_weierstrassP L hz
      have d2 := hasDerivAt_derivWeierstrassP L hz
      have d : HasDerivAt (fun w => ℘'[L] w * Q.eval (℘[L] w))
          (deriv ℘'[L] z * Q.eval (℘[L] z) +
            ℘'[L] z * ((derivative Q).eval (℘[L] z) * ℘'[L] z)) z :=
        d2.mul ((Q.hasDerivAt (℘[L] z)).comp z d1)
      rw [d.deriv, deriv_derivWeierstrassP L hz]
      have hsq := L.derivWeierstrassP_sq z hz
      simp only [derivPoly, eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X]
      rw [show derivative (derivative (derivPoly L.g₂ L.g₃ n)) = derivative Q from rfl]
      linear_combination (eval (℘[L] z) (derivative Q)) * hsq
    refine ⟨heven, fun z hz => ?_⟩
    have hev2 : iteratedDeriv (2 * (n + 1)) ℘[L] =ᶠ[𝓝 z]
        fun w => (derivPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] w) := by
      filter_upwards [hU.mem_nhds hz] with w hw using heven w hw
    have d : HasDerivAt (fun w => (derivPoly L.g₂ L.g₃ (n + 1)).eval (℘[L] w))
        ((derivative (derivPoly L.g₂ L.g₃ (n + 1))).eval (℘[L] z) * ℘'[L] z) z :=
      (Polynomial.hasDerivAt _ _).comp z (hasDerivAt_weierstrassP L hz)
    rw [iteratedDeriv_succ, hev2.deriv_eq, d.deriv]
    ring

/-- `℘^{(2n)} = P_n(℘)` off the lattice. -/
theorem iteratedDeriv_even_weierstrassP (n : ℕ) {z : ℂ} (hz : z ∉ L.lattice) :
    iteratedDeriv (2 * n) ℘[L] z = (derivPoly L.g₂ L.g₃ n).eval (℘[L] z) :=
  (iteratedDeriv_weierstrassP_aux L n).1 z hz

/-- `℘^{(2n+1)} = ℘' P_n'(℘)` off the lattice. -/
theorem iteratedDeriv_odd_weierstrassP (n : ℕ) {z : ℂ} (hz : z ∉ L.lattice) :
    iteratedDeriv (2 * n + 1) ℘[L] z =
      ℘'[L] z * (derivative (derivPoly L.g₂ L.g₃ n)).eval (℘[L] z) :=
  (iteratedDeriv_weierstrassP_aux L n).2 z hz

/-- The derivative of order `2n` of `℘` is a polynomial of degree `n + 1` in `℘`, and the
derivative of order `2n + 1` is `℘'` times a polynomial of degree `n` in `℘`. -/
theorem exists_iteratedDeriv_weierstrassP (n : ℕ) :
    ∃ P : ℂ[X], P.natDegree = n + 1 ∧ (derivative P).natDegree = n ∧
      ∀ z ∉ L.lattice, iteratedDeriv (2 * n) ℘[L] z = P.eval (℘[L] z) ∧
        iteratedDeriv (2 * n + 1) ℘[L] z = ℘'[L] z * (derivative P).eval (℘[L] z) := by
  refine ⟨derivPoly L.g₂ L.g₃ n, natDegree_derivPoly _ _ n,
    by rw [natDegree_derivative, natDegree_derivPoly]; rfl,
    fun z hz => ⟨iteratedDeriv_even_weierstrassP L n hz, iteratedDeriv_odd_weierstrassP L n hz⟩⟩

/-! ### The characterisation of `℘` -/

theorem weierstrassP_sub_inv_sq (z : ℂ) : ℘[L] z - 1 / z ^ 2 = L.weierstrassPExcept 0 z := by
  have := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]; ring

/-- `℘(z) − 1/z²` is analytic at `0`, with the power series `Σ_{i ≥ 1} (i + 1) G_{i+2} zⁱ`
(the terms of odd order vanish, `G_eq_zero_of_odd`). -/
theorem hasFPowerSeriesAt_weierstrassP_sub_inv_sq :
    HasFPowerSeriesAt (fun z => ℘[L] z - 1 / z ^ 2)
      (FormalMultilinearSeries.ofScalars ℂ fun i : ℕ =>
        if i = 0 then 0 else (i + 1) * L.G (i + 2)) 0 := by
  have := L.hasFPowerSeriesAt_weierstrassPExcept 0
  simp only [weierstrassPExcept_zero, sumInvPow_zero] at this
  convert this using 1
  ext z
  exact weierstrassP_sub_inv_sq L z

theorem tendsto_weierstrassP_sub_inv_sq :
    Tendsto (fun z => ℘[L] z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have := (hasFPowerSeriesAt_weierstrassP_sub_inv_sq L).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  simpa only [L.weierstrassP_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, sub_zero] using this

/-- A function with the periods `ω₁`, `ω₂` has every period of the lattice. -/
theorem periodic_of_mem_lattice {α : Type*} {g : ℂ → α} (h₁ : g.Periodic L.ω₁)
    (h₂ : g.Periodic L.ω₂) {l : ℂ} (hl : l ∈ L.lattice) : g.Periodic l := by
  induction hl using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  | zero => exact fun z => by rw [add_zero]
  | add x y _ _ hx hy => exact hx.add_period hy
  | smul a x _ hx => exact hx.zsmul a

/-- A function with the periods `ω₁`, `ω₂` takes on the half-open parallelogram
`{aω₁ + bω₂ | 0 ≤ a, b < 1}` all its values. -/
theorem image_fundamentalDomain {α : Type*} (f : ℂ → α) (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) : f '' ZSpan.fundamentalDomain L.basis = Set.range f := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨ZSpan.fract L.basis z, ZSpan.fract_mem_fundamentalDomain _ z, ?_⟩
  have hm : (ZSpan.floor L.basis z : ℂ) ∈ L.lattice := by
    rw [L.lattice_eq_span_range_basis]; exact (ZSpan.floor L.basis z).property
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
  rw [ZSpan.fract_apply, ← hmn, sub_add_eq_sub_sub]
  rw [(h₂.int_mul n).sub_eq, (h₁.int_mul m).sub_eq]

/-- **`℘` is determined by its periods and its principal part.** A function with the periods
`ω₁`, `ω₂`, holomorphic off the lattice, with `f z − 1/z² → 0` as `z → 0`, is `℘` off the
lattice: `f − ℘` extends to a bounded entire function, constant by Liouville's theorem, and zero
at `0`. -/
theorem eqOn_weierstrassP_of_periodic {f : ℂ → ℂ} (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) (hd : ∀ z ∉ L.lattice, DifferentiableAt ℂ f z)
    (h0 : Tendsto (fun z => f z - 1 / z ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    Set.EqOn f ℘[L] (L.lattice : Set ℂ)ᶜ := by
  classical
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else f z - ℘[L] z with hg
  have hper : ∀ l ∈ L.lattice, g.Periodic l := by
    intro l hl z
    have hfl : f.Periodic l := periodic_of_mem_lattice L h₁ h₂ hl
    have hp : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := by
      constructor
      · intro h
        have := L.lattice.sub_mem h hl
        rwa [add_sub_cancel_right] at this
      · intro h
        exact L.lattice.add_mem h hl
    simp only [hg, hmem, hfl z, hp]
  have hdiff : ∀ z ∉ L.lattice, DifferentiableAt ℂ g z := by
    intro z hz
    have hev : g =ᶠ[𝓝 z] fun w => f w - ℘[L] w := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      have hw' : w ∉ L.lattice := hw
      simp only [hg, hw', ↓reduceIte]
    exact ((hd z hz).sub
      ((L.analyticOnNhd_weierstrassP z hz).differentiableAt)).congr_of_eventuallyEq hev
  have hg0 : g 0 = 0 := by simp only [hg, zero_mem, ↓reduceIte]
  have hc0 : ContinuousAt g 0 := by
    have hlim : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      have := h0.sub (tendsto_weierstrassP_sub_inv_sq L)
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw0 hw
      have hwl : w ∉ L.lattice := fun h => hw ⟨h, hw0⟩
      simp only [hg, hwl, ↓reduceIte]
      ring
    refine continuousWithinAt_compl_self.1 ?_
    rw [ContinuousWithinAt, hg0]
    exact hlim
  have hcl : ∀ l ∈ L.lattice, ContinuousAt g l := by
    intro l hl
    have e : g = fun w => g (w - l) := funext fun w => by
      have := hper l hl (w - l)
      rwa [sub_add_cancel] at this
    rw [e]
    exact ContinuousAt.comp_of_eq hc0 (by fun_prop) (sub_self l)
  have hdl : ∀ l ∈ L.lattice, DifferentiableAt ℂ g l := by
    intro l hl
    have hs := L.compl_lattice_sdiff_singleton_mem_nhds l
    have hon : DifferentiableOn ℂ g ((L.lattice : Set ℂ) \ {l})ᶜ := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
        ⟨?_, hcl l hl⟩
      intro w hw
      have hwl : w ∉ L.lattice := fun h => hw.1 ⟨h, hw.2⟩
      exact (hdiff w hwl).differentiableWithinAt
    exact hon.differentiableAt hs
  have hD : Differentiable ℂ g := fun z => by
    by_cases hz : z ∈ L.lattice
    · exact hdl z hz
    · exact hdiff z hz
  have hb : Bornology.IsBounded (Set.range g) := by
    rw [← image_fundamentalDomain L g (hper _ L.ω₁_mem_lattice) (hper _ L.ω₂_mem_lattice)]
    have hK : IsCompact (closure (ZSpan.fundamentalDomain L.basis)) :=
      (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
    exact (hK.image hD.continuous).isBounded.subset (Set.image_mono subset_closure)
  intro z hz
  have hz0 := hD.apply_eq_apply_of_bounded hb z 0
  rw [hg0] at hz0
  have hz' : z ∉ L.lattice := hz
  simp only [hg, hz', ↓reduceIte] at hz0
  exact sub_eq_zero.1 hz0

end LeanPool.ClassicalEllipticFunctions
