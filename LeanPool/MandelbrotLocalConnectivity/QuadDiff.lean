/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot
public import LeanPool.MandelbrotLocalConnectivity.Cylinder

/-! # Section 6 of the nearly-neutral paper [Jas26d]: Levin's differential

Lemmas 6.1 to 6.5 for `P_c(z) = z² + c`. Everything is for `d = 2`, which is all that MLC needs;
the paper has
`z^d + c`. For general `d` the push-forward is a sum over `d`-th roots of unity and its partial
fractions are
not a two-term computation, so the generalization is not free and is not done. Lemma 6.4 does not
mention `d`.

A differential is a rational function given by its partial fractions (`pf`); there is no abstract
theory of
quadratic differentials. The masses are integrals against Lebesgue measure on `ℂ`.

| paper | here |
|---|---|
| 6.1(a) | `Cycle.lemma_6_1_a` |
| 6.1(b) | `Cycle.lemma_6_1_b`, and `Cycle.sum_a_eq` for any continuation |
| 6.1(c) | `Cycle.lemma_6_1_c`, `Cycle.lemma_6_1_c_single` (`W = ∅`) |
| 6.2 | `Cycle.lemma_6_2`, `Cycle.lemma_6_2_single`, `Levin.integral_theta` (any number of cycles) |
| 6.3 | `Levin.lemma_6_3` for (6.3), `Levin.lemma_6_3_single` for (6.4) |
| 6.4 | `lemma_6_4` |
| 6.5 | `lemma_6_5` |

Nothing is assumed from other papers. In 6.4 the extraction and all the convergence are proved. In
6.5 the
convergences `∫ ϑ_n → 0`, `QTilde_n → Q_*` and `ITilde_n → I` are hypotheses, as in the paper.
Instances of the hypotheses: `exists_instance` (6.1, 6.2), `branch_instance` (6.3).

Difference in proof, 6.1(c): instead of Liouville's theorem, the partial fractions are computed.
For one cycle
`P_* Q_B - Q_B = -(μ'/μ) / (z - c)` exactly (`Cycle.push_Q`). -/

@[expose] public section

open Set MeasureTheory Complex Filter Topology Function
open scoped ENNReal Real

namespace MLC.Quad

lemma f_eq (c z : ℂ) : f c z = z ^ 2 + c := rfl

/-! ## The data -/

/-- A finite union of cycles of `z² + c` with the data of an invariant differential. `σ` is the
action of
`P` on the poles `b i`, `a` solves the cyclic system of Lemma 6.1(a), the double coefficients `β`
are
constant on cycles, and the residues `β i * a i` have sum zero (by Lemma 6.1(b) this is
`β_B μ'/μ + β_W λ'/λ = 0`). `b_inj` contains the hypothesis `W ∩ B = ∅` of Lemma 6.2.
The paper has one or two cycles: `Cycle.levin` and `Cycle.levin₂` build those from cycles, with
every field
proved. -/
structure Levin (c : ℂ) (ι : Type) [Fintype ι] where
  /-- The successor permutation of the marked orbit points. -/
  σ : Equiv.Perm ι
  /-- The labeled orbit points supporting the quadratic differential. -/
  b : ι → ℂ
  /-- The coefficients of the simple-pole terms in Levin's differential. -/
  a : ι → ℂ
  /-- The orbit-invariant weights in the quadratic differential. -/
  β : ι → ℂ
  b_inj : Injective b
  b_ne : ∀ i, b i ≠ 0
  step : ∀ i, b (σ i) = f c (b i)
  a_eq : ∀ i, a i = 1 / b i + 2 * b i * a (σ i)
  β_inv : ∀ i, β (σ i) = β i
  res : ∑ i, β i * a i = 0

/--
A rational function given by its partial fractions: double coefficients `β i`, simple ones `β i *
a i`.
-/
noncomputable def pf {ι : Type} [Fintype ι] (b a β : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, β i * (1 / (z - b i) ^ 2 + a i / (z - b i))

/-- The preimage `√(z - c)` of `z`; the other one is `-rt c z`. -/
noncomputable def rt (c z : ℂ) : ℂ := (z - c) ^ (1 / 2 : ℂ)

lemma rt_sq (c z : ℂ) : rt c z ^ 2 = z - c := by
  simp [rt]

/--
`P_* q (z) = ∑ q(w) / P'(w)²` over the two preimages `w = ± rt c z` (see `push_eq`: any preimage
may be
used in place of `rt c z`). -/
noncomputable def push (c : ℂ) (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  q (rt c z) / (2 * rt c z) ^ 2 + q (-rt c z) / (2 * -rt c z) ^ 2

/-- Push-forward of a density: `∑ g(w) / |P'(w)|²` over the two preimages. -/
noncomputable def pushR (c : ℂ) (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  g (rt c z) / ‖2 * rt c z‖ ^ 2 + g (-rt c z) / ‖2 * -rt c z‖ ^ 2

lemma rt_cases {c z w : ℂ} (h : f c w = z) : rt c z = w ∨ rt c z = -w := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [rt_sq, ← h, f_eq]; ring

lemma push_eq {c z w : ℂ} (q : ℂ → ℂ) (h : f c w = z) :
    push c q z = q w / (2 * w) ^ 2 + q (-w) / (2 * -w) ^ 2 := by
  rcases rt_cases h with h | h <;> rw [push, h]
  rw [neg_neg, add_comm]

lemma pushR_eq {c z w : ℂ} (g : ℂ → ℝ) (h : f c w = z) :
    pushR c g z = g w / ‖2 * w‖ ^ 2 + g (-w) / ‖2 * -w‖ ^ 2 := by
  rcases rt_cases h with h | h <;> rw [pushR, h]
  rw [neg_neg, add_comm]

lemma push_term {c w b b' a a' : ℂ} (hw : w ≠ 0) (hb : b ≠ 0) (h1 : w - b ≠ 0) (h2 : w + b ≠ 0)
    (hb' : b' = b ^ 2 + c) (ha : a = 1 / b + 2 * b * a') :
    (1 / (w - b) ^ 2 + a / (w - b)) / (2 * w) ^ 2 + (1 / (-w - b) ^ 2 + a / (-w - b)) / (2 * -w) ^ 2
      = 1 / (w ^ 2 + c - b') ^ 2 + a' / (w ^ 2 + c - b') - a' / w ^ 2 := by
  have h3 : -w - b ≠ 0 := fun h => h2 (by linear_combination -h)
  have h4 : w ^ 2 + c - b' = (w - b) * (w + b) := by rw [hb']; ring
  have h5 : -w - b = -(w + b) := by ring
  rw [h4, ha, h5]
  field_simp
  ring

/-- The push-forward identity before the residue condition is used. -/
lemma push_pf {c : ℂ} {ι : Type} [Fintype ι] {b a β : ι → ℂ} (σ : Equiv.Perm ι)
    (b_ne : ∀ i, b i ≠ 0) (step : ∀ i, b (σ i) = f c (b i))
    (a_eq : ∀ i, a i = 1 / b i + 2 * b i * a (σ i)) (β_inv : ∀ i, β (σ i) = β i)
    {z : ℂ} (hz : z ≠ c) (hzb : ∀ i, z ≠ b i) :
    push c (pf b a β) z = pf b a β z - (∑ i, β i * a i) / (z - c) := by
  set w := rt c z with hw
  have hw2 : w ^ 2 = z - c := rt_sq c z
  have hw0 : w ≠ 0 := by
    intro h; apply hz; rw [h] at hw2; linear_combination -hw2
  have hzw : f c w = z := by rw [f_eq, hw2]; ring
  have hne : ∀ i, (w - b i) * (w + b i) ≠ 0 := by
    intro i h
    apply hzb (σ i); rw [step, f_eq]; linear_combination h - hw2
  rw [push_eq _ hzw]
  have e1 : pf b a β z = ∑ i, β i * (1 / (z - b (σ i)) ^ 2 + a (σ i) / (z - b (σ i))) := by
    rw [pf, ← Equiv.sum_comp σ]; simp_rw [β_inv]
  have e2 : ∑ i, β i * a i = ∑ i, β i * a (σ i) := by
    rw [← Equiv.sum_comp σ]; simp_rw [β_inv]
  rw [e1, e2, pf, pf, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := push_term (c := c) hw0 (b_ne i)
    (left_ne_zero_of_mul (hne i)) (right_ne_zero_of_mul (hne i))
    ((step i).trans (f_eq _ _)) (a_eq i)
  rw [hw2, sub_add_cancel] at this
  linear_combination β i * this

/-- Comparing coefficients at infinity: `∑ β (1 + a b) = 2 c ∑ β a`. -/
lemma sum_moment {c : ℂ} {ι : Type} [Fintype ι] {b a β : ι → ℂ} (σ : Equiv.Perm ι)
    (b_ne : ∀ i, b i ≠ 0) (step : ∀ i, b (σ i) = f c (b i))
    (a_eq : ∀ i, a i = 1 / b i + 2 * b i * a (σ i)) (β_inv : ∀ i, β (σ i) = β i) :
    ∑ i, β i * (1 + a i * b i) = 2 * c * ∑ i, β i * a i := by
  have e2 : ∑ i, β i * a i = ∑ i, β i * a (σ i) := by
    rw [← Equiv.sum_comp σ]; simp_rw [β_inv]
  have e3 : ∑ i, β i * (1 + a i * b i) = ∑ i, β i * (1 + a (σ i) * b (σ i)) := by
    rw [← Equiv.sum_comp σ]; simp_rw [β_inv]
  have e4 : ∑ i, β i * (1 + a i * b i) =
      2 * ∑ i, β i * (1 + a (σ i) * b (σ i)) - 2 * c * ∑ i, β i * a (σ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step, f_eq, a_eq i]
    field_simp [b_ne i]
    ring
  rw [← e3, ← e2] at e4
  linear_combination -e4

lemma pf_isBigO {ι : Type} [Fintype ι] {b a β : ι → ℂ} (h1 : ∑ i, β i * a i = 0)
    (h2 : ∑ i, β i * (1 + a i * b i) = 0) :
    pf b a β =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) := by
  have key : ∀ i, (fun z : ℂ => β i * (1 / (z - b i) ^ 2 + a i / (z - b i))
      - β i * a i * (1 / z) - β i * (1 + a i * b i) * (1 / z ^ 2)) =O[Bornology.cobounded ℂ]
      fun z => ‖z‖ ^ (-3 : ℝ) := by
    intro i
    have hz : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 2 * ‖b i‖ + 1 ≤ ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop _
    refine Asymptotics.IsBigO.of_bound (‖β i‖ * (8 * ‖b i‖ + 4 * ‖b i‖ ^ 2 + 2 * ‖a i‖ * ‖b i‖ ^
        2)) ?_
    filter_upwards [hz] with z hz
    have hb := norm_nonneg (b i)
    have hz0 : 0 < ‖z‖ := by linarith
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hd : ‖z‖ / 2 ≤ ‖z - b i‖ := by
      have := norm_sub_norm_le z (b i); linarith
    have hd0 : 0 < ‖z - b i‖ := by linarith
    have n1 : z ≠ 0 := norm_pos_iff.1 hz0
    have n2 : z - b i ≠ 0 := norm_pos_iff.1 hd0
    have e : β i * (1 / (z - b i) ^ 2 + a i / (z - b i))
      - β i * a i * (1 / z) - β i * (1 + a i * b i) * (1 / z ^ 2) =
      β i * ((2 * b i / (z * (z - b i) ^ 2) - b i ^ 2 / (z ^ 2 * (z - b i) ^ 2))
        + a i * b i ^ 2 / (z ^ 2 * (z - b i))) := by
      field_simp
      ring
    rw [e, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
    gcongr
    have i1 : ‖2 * b i / (z * (z - b i) ^ 2)‖ ≤ 8 * ‖b i‖ * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by
          positivity) (by positivity)]
      have : (‖z‖ / 2) ^ 2 ≤ ‖z - b i‖ ^ 2 := by gcongr
      simp only [Complex.norm_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 8 * ‖b i‖ * ‖z‖)]
    have i2 : ‖b i ^ 2 / (z ^ 2 * (z - b i) ^ 2)‖ ≤ 4 * ‖b i‖ ^ 2 * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by
          positivity) (by positivity)]
      have : (‖z‖ / 2) ^ 2 ≤ ‖z - b i‖ ^ 2 := by gcongr
      have h3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * ‖b i‖ ^ 2 * ‖z‖ ^ 2),
        mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖b i‖ ^ 2)]
    have i3 : ‖a i * b i ^ 2 / (z ^ 2 * (z - b i))‖ ≤ 2 * ‖a i‖ * ‖b i‖ ^ 2 * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by
          positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * ‖a i‖ * ‖b i‖ ^ 2 * ‖z‖ ^ 2)]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add i1 i2) i3
      _ = _ := by ring
  have := Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ => key i
  refine this.congr_left fun z => ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2]
  simp [pf]

/-! ## Cycles -/

/-- A cycle of exact period `p`, indexed by `ℤ/p`. -/
structure Cycle (c : ℂ) (p : ℕ) [NeZero p] where
  /-- The points of the periodic orbit in dynamical order. -/
  b : ZMod p → ℂ
  inj : Injective b
  step : ∀ i, b (i + 1) = f c (b i)

lemma differentiable_f (c : ℂ) : Differentiable ℂ (f c) := by
  unfold f; fun_prop

lemma hasDerivAt_f (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have : HasDerivAt (fun x => x ^ 2 + c) _ z := ((hasDerivAt_id' z).fun_pow 2).add_const c
  convert! this using 1; simp

lemma hasDerivAt_iterate (c z : ℂ) (n : ℕ) :
    HasDerivAt (f c)^[n] (∏ k ∈ Finset.range n, 2 * (f c)^[k] z) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact (hasDerivAt_f c _).comp z ih

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- The multiplier `μ`. It is the derivative of the return map: `hasDerivAt_return`. -/
noncomputable def mult : ℂ := ∏ i, 2 * B.b i

lemma iterate_b (i : ZMod p) (k : ℕ) : (f c)^[k] (B.b i) = B.b (i + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← B.step]; push_cast; ring_nf

lemma prod_shift (g : ZMod p → ℂ) (i : ZMod p) :
    ∏ k ∈ Finset.range p, g (i + k) = ∏ j, g j := by
  rw [Finset.prod_range fun k => g (i + k)]
  refine Fintype.prod_bijective (fun k : Fin p => i + ((k : ℕ) : ZMod p)) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
  have := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at this
  exact Fin.ext this

lemma iterate_period (i : ZMod p) : (f c)^[p] (B.b i) = B.b i := by
  rw [B.iterate_b]; simp

lemma hasDerivAt_return (i : ZMod p) : HasDerivAt (f c)^[p] B.mult (B.b i) := by
  have := hasDerivAt_iterate c (B.b i) p
  simp_rw [B.iterate_b] at this
  rwa [prod_shift (fun j => 2 * B.b j) i] at this

lemma b_ne (h : B.mult ≠ 0) (i : ZMod p) : B.b i ≠ 0 := by
  intro h0
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, mul_zero]))

/-- The solution of the cyclic system, defined by (6.1). -/
noncomputable def a (i : ZMod p) : ℂ :=
  deriv (deriv (f c)^[p]) (B.b i) / deriv (f c)^[p] (B.b i) / (1 - B.mult)

lemma a_eq (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (i : ZMod p) :
    B.a i = 1 / B.b i + 2 * B.b i * B.a (i + 1) := by
  set F := (f c)^[p] with hF
  have dF : Differentiable ℂ F := (differentiable_f c).iterate p
  have dG : Differentiable ℂ (deriv F) := by
    have := (dF.contDiff (n := 2)).differentiable_deriv_two
    exact this
  have hcomm : ∀ z, deriv F (f c z) * (2 * z) = 2 * F z * deriv F z := by
    intro z
    have e : F ∘ f c = f c ∘ F := by rw [hF, ← Function.iterate_succ, Function.iterate_succ']
    have d1 := (dF (f c z)).hasDerivAt.comp z (hasDerivAt_f c z)
    have d2 := (hasDerivAt_f c (F z)).comp z (dF z).hasDerivAt
    rw [e] at d1
    exact d1.unique d2
  set z := B.b i
  have d1 : HasDerivAt (fun z => deriv F (f c z) * (2 * z)) _ z :=
    ((dG (f c z)).hasDerivAt.comp z (hasDerivAt_f c z)).mul ((hasDerivAt_id z).const_mul 2)
  have d2 : HasDerivAt (fun z => 2 * F z * deriv F z) _ z :=
    ((dF z).hasDerivAt.const_mul 2).mul (dG z).hasDerivAt
  rw [funext hcomm] at d1
  have key := d1.unique d2
  have m1 : deriv F z = B.mult := (B.hasDerivAt_return i).deriv
  have m2 : deriv F (f c z) = B.mult := by rw [← B.step]; exact (B.hasDerivAt_return _).deriv
  have m3 : F z = z := B.iterate_period i
  have hz : z ≠ 0 := B.b_ne h0 i
  have h1' : 1 - B.mult ≠ 0 := sub_ne_zero.2 h1.symm
  simp only [comp_apply] at key
  rw [m1, m2, m3] at key
  rw [a, a, B.step, ← hF, m2, m1]
  field_simp
  linear_combination -key / 2

/-- Uniqueness in Lemma 6.1(a). -/
lemma a_unique (h1 : B.mult ≠ 1) {x y : ZMod p → ℂ}
    (hx : ∀ i, x i = 1 / B.b i + 2 * B.b i * x (i + 1))
    (hy : ∀ i, y i = 1 / B.b i + 2 * B.b i * y (i + 1)) : x = y := by
  funext i
  have h : ∀ n : ℕ, x i - y i =
      (∏ k ∈ Finset.range n, 2 * B.b (i + k)) * (x (i + n) - y (i + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hx (i + n), hy (i + n), Finset.prod_range_succ]; push_cast; rw [add_assoc]; ring
  have := h p
  rw [prod_shift (fun j => 2 * B.b j) i, ← mult] at this
  simp only [CharP.cast_eq_zero, add_zero] at this
  have h2 : (1 - B.mult) * (x i - y i) = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1.symm))

/--
**Lemma 6.1(a)**, `d = 2`: the system `a i = 1/b i + P'(b i) a (i+1)` has a unique solution, and it
satisfies (6.1), `(1 - μ) a i = F''(b i) / F'(b i)` with `F = P^p`. -/
theorem lemma_6_1_a (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) :
    (∃! x : ZMod p → ℂ, ∀ i, x i = 1 / B.b i + 2 * B.b i * x (i + 1)) ∧
      ∀ x : ZMod p → ℂ,
        (∀ i, x i = 1 / B.b i + 2 * B.b i * x (i + 1)) →
          ∀ i,
            (1 - B.mult) * x i =
              deriv (deriv (f c)^[p]) (B.b i) / deriv (f c)^[p] (B.b i) :=
  by
  refine
    ⟨⟨B.a, B.a_eq h0 h1, fun y hy => B.a_unique h1 hy (B.a_eq h0 h1)⟩, fun x hx i => ?_⟩
  rw [B.a_unique h1 hx (B.a_eq h0 h1), a, mul_div_cancel₀ _ (sub_ne_zero.2 h1.symm)]

/-- A holomorphic continuation of the cycle to nearby parameters. -/
structure Continuation (γ : ℂ → ZMod p → ℂ) : Prop where
  base : γ c = B.b
  diff : ∀ i, AnalyticAt ℂ (fun c' => γ c' i) c
  step : ∀ᶠ c' in 𝓝 c, ∀ i, γ c' (i + 1) = f c' (γ c' i)

/-- **Lemma 6.1(b)**, first identity, for every holomorphic continuation of the cycle. -/
theorem sum_a_eq (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) {γ : ℂ → ZMod p → ℂ} (hγ : B.Continuation γ) :
    ∑ i, B.a i = deriv (fun c' => ∏ i, 2 * γ c' i) c / B.mult := by
  set b' : ZMod p → ℂ := fun i => deriv (fun c' => γ c' i) c
  have hb' : ∀ i, HasDerivAt (fun c' => γ c' i) (b' i) c :=
    fun i => (hγ.diff i).differentiableAt.hasDerivAt
  have hrec : ∀ i, b' (i + 1) = 2 * B.b i * b' i + 1 := by
    intro i
    have d1 : HasDerivAt (fun c' => γ c' i ^ 2 + c') (2 * γ c i * b' i + 1) c := by
      convert! ((hb' i).fun_pow 2).add (hasDerivAt_id' c) using 1; simp
    have e : (fun c' => γ c' (i + 1)) =ᶠ[𝓝 c] fun c' => γ c' i ^ 2 + c' :=
      hγ.step.mono fun c' h => h i
    have := (hb' (i + 1)).unique (d1.congr_of_eventuallyEq e)
    rw [this, hγ.base]
  have hμ : HasDerivAt (fun c' => ∏ i, 2 * γ c' i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, 2 * γ c j) • (2 * b' i)) c :=
    HasDerivAt.fun_finsetProd fun i _ => (hb' i).const_mul 2
  rw [hμ.deriv, Finset.sum_div]
  have e1 : ∀ i, (∏ j ∈ Finset.univ.erase i, 2 * γ c j) • (2 * b' i) / B.mult = b' i / B.b i := by
    intro i
    have : B.mult = (∏ j ∈ Finset.univ.erase i, 2 * B.b j) * (2 * B.b i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    have hb := B.b_ne h0 i
    rw [hγ.base, smul_eq_mul, div_eq_div_iff h0 hb, this]; ring
  simp_rw [e1]
  have shift : ∀ g : ZMod p → ℂ, ∑ i, g (i + 1) = ∑ i, g i :=
    fun g => Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) g
  have e2 : ∑ i, B.a i * b' i = ∑ i, b' i / B.b i + (∑ i, B.a i * b' i - ∑ i, B.a i) := by
    conv_rhs => rw [← shift fun i => B.a i * b' i, ← shift B.a]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrec, B.a_eq h0 h1 i]; ring
  linear_combination e2

/-- **Lemma 6.1(b)**, second identity. -/
theorem sum_b_mul_a (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) :
    ∑ i, B.b i * B.a i = -p + 2 * c * ∑ i, B.a i := by
  have := sum_moment (c := c) (β := fun _ => 1) (Equiv.addRight (1 : ZMod p)) (B.b_ne h0) B.step
    (B.a_eq h0 h1) fun _ => rfl
  simp only [one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] at this
  simp_rw [mul_comm (B.b _)]
  linear_combination this

lemma contDiff_iterate (n : ℕ) : ContDiff ℂ ⊤ fun u : ℂ × ℂ => (f u.1)^[n] u.2 := by
  induction n with
  | zero => simpa using contDiff_snd
  | succ n ih => simp_rw [Function.iterate_succ_apply', f_eq]; exact (ih.pow 2).add contDiff_fst

/-- The holomorphic continuation exists, by the implicit function theorem, and it is a cycle of the
same exact period. -/
theorem exists_continuation (h1 : B.mult ≠ 1) :
    ∃ γ, B.Continuation γ ∧ ∀ᶠ c' in 𝓝 c, Injective (γ c') := by
  set H : ℂ × ℂ → ℂ := fun u => (f u.1)^[p] u.2 - u.2
  have hH : ContDiff ℂ ⊤ H := (contDiff_iterate p).sub contDiff_snd
  have hH' : ContDiffAt ℂ ⊤ H (c, B.b 0) := hH.contDiffAt
  have hd : HasDerivAt (fun z => H (c, z)) (B.mult - 1) (B.b 0) :=
    (B.hasDerivAt_return 0).sub (hasDerivAt_id' _)
  have hd2 : HasFDerivAt (fun z => H (c, z)) (fderiv ℂ H (c, B.b 0) ∘L .inr ℂ ℂ ℂ) (B.b 0) :=
    (hH.differentiable (by simp) _).hasFDerivAt.comp (B.b 0) (hasFDerivAt_prodMk_right c (B.b 0))
  have hinv : (fderiv ℂ H (c, B.b 0) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hd2.unique hd.hasFDerivAt]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (B.mult - 1) (sub_ne_zero.2 h1)), ?_⟩
    ext; simp
  set ψ := hH'.implicitFunction (by simp) hinv
  have hψ0 : ψ c = B.b 0 := hH'.implicitFunction_apply_self (by simp) hinv
  have hψ : ∀ᶠ c' in 𝓝 c, (f c')^[p] (ψ c') = ψ c' := by
    filter_upwards [hH'.eventually_apply_implicitFunction (by simp) hinv] with c' h
    have e : H (c, B.b 0) = 0 := sub_eq_zero.2 (B.iterate_period 0)
    rw [e] at h
    exact sub_eq_zero.1 h
  have hψd : ContDiffAt ℂ ⊤ ψ c := hH'.contDiffAt_implicitFunction (by simp) hinv
  set γ : ℂ → ZMod p → ℂ := fun c' i => (f c')^[i.val] (ψ c')
  have hbase : γ c = B.b := by
    funext i
    simp only [γ, hψ0]
    rw [B.iterate_b]; simp
  have hdiff : ∀ i, AnalyticAt ℂ (fun c' => γ c' i) c := fun i => by
    have : ContDiffAt ℂ ⊤ (fun c' => γ c' i) c :=
      ContDiffAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[i.val] u.2) (f := fun c' => (c', ψ c')) c
        (contDiff_iterate i.val).contDiffAt (contDiffAt_id.prodMk hψd)
    exact this.analyticAt
  refine ⟨γ, ⟨hbase, hdiff, ?_⟩, ?_⟩
  · filter_upwards [hψ] with c' h i
    have e : ∀ n : ℕ, (f c')^[n] (ψ c') = (f c')^[n % p] (ψ c') := by
      intro n
      conv_lhs => rw [← Nat.mod_add_div n p, Function.iterate_add_apply]
      congr 1
      rw [Function.iterate_mul]
      exact Function.iterate_fixed h _
    simp only [γ]
    rw [← Function.iterate_succ_apply' (f c'), Nat.succ_eq_add_one, e (i.val + 1)]
    congr 2
    rw [← ZMod.val_natCast]; simp
  · have hne : ∀ i j, i ≠ j → ∀ᶠ c' in 𝓝 c, γ c' i ≠ γ c' j := fun i j hij => by
      have := ((hdiff i).continuousAt.sub (hdiff j).continuousAt).eventually_ne (y := 0)
        (by rw [Pi.sub_apply, hbase]; exact sub_ne_zero.2 (B.inj.ne hij))
      exact this.mono fun _ => sub_ne_zero.1
    have : ∀ᶠ c' in 𝓝 c, ∀ i j, i ≠ j → γ c' i ≠ γ c' j :=
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (hne i j)
    filter_upwards [this] with c' h i j hij
    by_contra hc
    exact h i j hc hij

open Classical in
/-- `μ'`, the derivative of the multiplier along a holomorphic continuation. One exists if `μ ≠ 1`
(`exists_continuation`), and every one gives the same value (`dmult_eq`). -/
noncomputable def dmult : ℂ :=
  if h : ∃ γ, B.Continuation γ then deriv (fun c' => ∏ i, 2 * h.choose c' i) c else 0

theorem dmult_eq (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) {γ : ℂ → ZMod p → ℂ}
    (hγ : B.Continuation γ) : B.dmult = deriv (fun c' => ∏ i, 2 * γ c' i) c :=
  by
  have h : ∃ γ, B.Continuation γ := ⟨γ, hγ⟩
  rw [dmult, dite_eq_left h, ← div_left_inj₀ h0, ← B.sum_a_eq h0 h1 h.choose_spec, ←
    B.sum_a_eq h0 h1 hγ]

/-- **Lemma 6.1(b)**, `d = 2`: `∑ a = μ'/μ` and `∑ b a = -p + 2 c ∑ a`. -/
theorem lemma_6_1_b (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) :
    ∑ i, B.a i = B.dmult / B.mult ∧ ∑ i, B.b i * B.a i = -p + 2 * c * ∑ i, B.a i := by
  obtain ⟨γ, hγ, -⟩ := B.exists_continuation h1
  exact ⟨by rw [B.dmult_eq h0 h1 hγ, B.sum_a_eq h0 h1 hγ], B.sum_b_mul_a h0 h1⟩

/-- Levin's differential of a cycle. -/
noncomputable def Q (z : ℂ) : ℂ := ∑ i, (1 / (z - B.b i) ^ 2 + B.a i / (z - B.b i))

lemma Q_eq (β z : ℂ) : β * B.Q z = pf B.b B.a (fun _ => β) z := by
  rw [Q, pf, Finset.mul_sum]

/--
For one cycle, `P_* Q_B - Q_B = -(μ'/μ) / (z - c)`: the derivative of the multiplier is exactly the
obstruction to invariance. -/
lemma push_Q (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) {z : ℂ} (hz : z ≠ c)
    (hzb : z ∉ range B.b) : push c B.Q z = B.Q z - B.dmult / B.mult / (z - c) :=
  by
  have :=
    push_pf (β := fun _ => 1) (Equiv.addRight (1 : ZMod p)) (B.b_ne h0) B.step
      (B.a_eq h0 h1) (fun _ => rfl) hz (fun i h => hzb ⟨i, h.symm⟩)
  have e : pf B.b B.a (fun _ => 1) = B.Q := funext fun z => by rw [← Q_eq, one_mul]
  simp only [e, one_mul] at this
  rw [this, (B.lemma_6_1_b h0 h1).1]

/-- The data of one cycle with `μ' = 0`. -/
noncomputable def levin (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (β : ℂ)
    (h : β * (B.dmult / B.mult) = 0) : Levin c (ZMod p) where
  σ := Equiv.addRight 1
  b := B.b
  a := B.a
  β := fun _ => β
  b_inj := B.inj
  b_ne := B.b_ne h0
  step := B.step
  a_eq := B.a_eq h0 h1
  β_inv := fun _ => rfl
  res := by rw [← Finset.mul_sum, (B.lemma_6_1_b h0 h1).1, h]

variable {q : ℕ} [NeZero q] (W : Cycle c q)

/-- The data of two disjoint cycles. -/
noncomputable def levin₂ (hB0 : B.mult ≠ 0) (hB1 : B.mult ≠ 1) (hW0 : W.mult ≠ 0) (hW1 : W.mult ≠ 1)
    (hd : Disjoint (range B.b) (range W.b)) (βB βW : ℂ)
    (h : βB * (B.dmult / B.mult) + βW * (W.dmult / W.mult) = 0) : Levin c (ZMod p ⊕ ZMod q) where
  σ := Equiv.sumCongr (Equiv.addRight 1) (Equiv.addRight 1)
  b := Sum.elim B.b W.b
  a := Sum.elim B.a W.a
  β := Sum.elim (fun _ => βB) fun _ => βW
  b_inj := B.inj.sumElim W.inj fun i j e => disjoint_left.1 hd ⟨i, rfl⟩ ⟨j, e.symm⟩
  b_ne := by rintro (i | i); exacts [B.b_ne hB0 i, W.b_ne hW0 i]
  step := by rintro (i | i); exacts [B.step i, W.step i]
  a_eq := by rintro (i | i); exacts [B.a_eq hB0 hB1 i, W.a_eq hW0 hW1 i]
  β_inv := by rintro (i | i) <;> rfl
  res := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    rw [(B.lemma_6_1_b hB0 hB1).1, (W.lemma_6_1_b hW0 hW1).1, h]

lemma isBigO_comb (hB0 : B.mult ≠ 0) (hB1 : B.mult ≠ 1) (hW0 : W.mult ≠ 0)
    (hW1 : W.mult ≠ 1) {βB βW : ℂ}
    (h : βB * (B.dmult / B.mult) + βW * (W.dmult / W.mult) = 0) :
    (fun z => βB * B.Q z + βW * W.Q z) =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) :=
  by
  have e :
    (fun z => βB * B.Q z + βW * W.Q z) =
      pf (Sum.elim B.b W.b) (Sum.elim B.a W.a) (Sum.elim (fun _ => βB) fun _ => βW) :=
    by funext z; rw [Q_eq, Q_eq]; simp [pf]
  have h1 : ∑ i, βB * B.a i + ∑ i, βW * W.a i = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, (B.lemma_6_1_b hB0 hB1).1,
      (W.lemma_6_1_b hW0 hW1).1, h]
  have h2 :=
    sum_moment (c := c) (β := fun _ => βB) (Equiv.addRight (1 : ZMod p)) (B.b_ne hB0) B.step
      (B.a_eq hB0 hB1) fun _ => rfl
  have h3 :=
    sum_moment (c := c) (β := fun _ => βW) (Equiv.addRight (1 : ZMod q)) (W.b_ne hW0) W.step
      (W.a_eq hW0 hW1) fun _ => rfl
  rw [e]
  refine pf_isBigO ?_ ?_ <;> simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  · exact h1
  · linear_combination h2 + h3 + 2 * c * h1

/--
**Lemma 6.1(c)**, `d = 2`: `Q = β_B Q_B + β_W Q_W` is `O(|z|⁻³)` at infinity and `P_* Q = Q` off
`c` and
the poles. As in the paper, `W` need not be disjoint from `B` here. -/
theorem lemma_6_1_c (hB0 : B.mult ≠ 0) (hB1 : B.mult ≠ 1) (hW0 : W.mult ≠ 0)
    (hW1 : W.mult ≠ 1) {βB βW : ℂ}
    (h : βB * (B.dmult / B.mult) + βW * (W.dmult / W.mult) = 0) :
    ((fun z => βB * B.Q z + βW * W.Q z) =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ)) ∧
      ∀ z,
        z ≠ c →
          z ∉ range B.b →
            z ∉ range W.b →
              push c (fun z => βB * B.Q z + βW * W.Q z) z = βB * B.Q z + βW * W.Q z :=
  by
  refine ⟨B.isBigO_comb W hB0 hB1 hW0 hW1 h, fun z hz hzB hzW => ?_⟩
  have e1 := B.push_Q hB0 hB1 hz hzB
  have e2 := W.push_Q hW0 hW1 hz hzW
  have e :
    push c (fun z => βB * B.Q z + βW * W.Q z) z = βB * push c B.Q z + βW * push c W.Q z :=
    by simp only [push]; ring
  rw [e, e1, e2]
  linear_combination -(1 / (z - c)) * h

/-- **Lemma 6.1(c)** for `W = ∅`. -/
theorem lemma_6_1_c_single (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) {β : ℂ}
    (h : β * (B.dmult / B.mult) = 0) :
    ((fun z => β * B.Q z) =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ)) ∧
    ∀ z, z ≠ c → z ∉ range B.b → push c (fun z => β * B.Q z) z = β * B.Q z := by
  have := B.lemma_6_1_c B h0 h1 h0 h1 (βB := β) (βW := 0) (by rw [h]; ring)
  simp only [zero_mul, add_zero] at this
  exact ⟨this.1, fun z hz hb => this.2 z hz hb hb⟩

end Cycle

/-! ## Change of variables for `z ↦ z² + c` -/

lemma null_re : volume {z : ℂ | z.re = 0} = 0 := by
  have : {z : ℂ | z.re = 0} = (LinearMap.ker Complex.reLm : Set ℂ) := by ext; simp
  rw [this]
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := h ▸ Submodule.mem_top
  simp at this

lemma null_im (c : ℂ) : volume {z : ℂ | (z - c).im = 0} = 0 := by
  have h0 : volume {z : ℂ | z.im = 0} = 0 := by
    have : {z : ℂ | z.im = 0} = (LinearMap.ker Complex.imLm : Set ℂ) := by ext; simp
    rw [this]
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have : (I : ℂ) ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at this
  exact (measurePreserving_sub_right volume c).quasiMeasurePreserving.preimage_null h0

lemma rt_re_pos {c z : ℂ} (h : (z - c).im ≠ 0) : 0 < (rt c z).re := by
  have h1 : z - c ∈ slitPlane := Or.inr h
  have h2 : z - c ≠ 0 := slitPlane_ne_zero h1
  have ha : -π < arg (z - c) ∧ arg (z - c) < π :=
    ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne (mem_slitPlane_iff_arg.1 h1).1⟩
  rw [rt, cpow_def_of_ne_zero h2, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have : (Complex.log (z - c) * (1 / 2)).im = arg (z - c) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
  rw [this]
  constructor <;> linarith [ha.1, ha.2]

/-- Change of variables for the push-forward of a density. -/
lemma integral_pushR {c : ℂ} {g : ℂ → ℝ} {S : Set ℂ} (hS : MeasurableSet S)
    (hg : IntegrableOn g (f c ⁻¹' S)) :
    IntegrableOn (pushR c g) S ∧ ∫ z in S, pushR c g z = ∫ z in f c ⁻¹' S, g z := by
  set H : Set ℂ := {w | 0 < w.re}
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_re
  have hT : MeasurableSet (f c ⁻¹' S) := (differentiable_f c).continuous.measurable hS
  set A := f c ⁻¹' S ∩ H
  have hA : MeasurableSet A := hT.inter hH
  have hinj : InjOn (f c) A := by
    intro x hx y hy h
    simp only [f_eq, add_left_inj] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact h
    · have h1 : 0 < x.re := hx.2
      have h2 : 0 < y.re := hy.2
      rw [h, neg_re] at h1; linarith
  have himg : f c '' A =ᵐ[volume] S := by
    refine ae_eq_set.2 ⟨by
      rw [sdiff_eq_empty.2 (image_subset_iff.2 inter_subset_left : f c '' A ⊆ S)]; simp, ?_⟩
    refine measure_mono_null (fun z hz => ?_) (null_im c)
    by_contra h
    have e : f c (rt c z) = z := by rw [f_eq, rt_sq]; ring
    exact hz.2 ⟨rt c z, ⟨by rw [mem_preimage, e]; exact hz.1, rt_re_pos h⟩, e⟩
  have hd : ∀ w ∈ A, HasFDerivWithinAt (f c)
      ((ContinuousLinearMap.toSpanSingleton ℂ (2 * w)).restrictScalars ℝ) A w :=
    fun w _ => ((hasDerivAt_f c w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  set A' : Set ℂ := Neg.neg ⁻¹' A with hAneg
  have hneg : A' ⊆ f c ⁻¹' S := by
    intro w hw
    have : -w ∈ f c ⁻¹' S := hw.1
    simpa [mem_preimage, f_eq] using this
  have hsplit : f c ⁻¹' S =ᵐ[volume] (A ∪ A' : Set ℂ) := by
    refine ae_eq_set.2 ⟨?_, by
      rw [sdiff_eq_empty.2 (union_subset inter_subset_left hneg : A ∪ A' ⊆ f c ⁻¹' S)]; simp⟩
    refine measure_mono_null (fun z hz => ?_) null_re
    by_contra h
    refine hz.2 ?_
    rcases lt_or_gt_of_ne h with h | h
    · right
      refine ⟨?_, ?_⟩
      · have := hz.1; simpa [mem_preimage, f_eq] using this
      · change 0 < (-z).re; rw [neg_re]; linarith
    · exact Or.inl ⟨hz.1, h⟩
  have hdisj : Disjoint A A' := by
    rw [disjoint_left]; intro z h1 h2
    have h1 : 0 < z.re := h1.2
    have h2 : 0 < (-z).re := h2.2
    rw [neg_re] at h2; linarith
  have mp : MeasurePreserving (Neg.neg : ℂ → ℂ) := Measure.measurePreserving_neg volume
  have me : MeasurableEmbedding (Neg.neg : ℂ → ℂ) := (MeasurableEquiv.neg ℂ).measurableEmbedding
  have hAA : Neg.neg ⁻¹' A' = A := by ext z; simp [hAneg]
  have hA' : MeasurableSet A' := measurable_neg hA
  have g1 : IntegrableOn g A := hg.mono_set inter_subset_left
  have g2 : IntegrableOn (fun w => g (-w)) A := by
    have : IntegrableOn g A' := hg.mono_set hneg
    have h := (mp.integrableOn_comp_preimage me (f := g) (s := A')).2 this
    rw [hAA] at h; exact h
  have g3 : ∫ w in A, g (-w) = ∫ w in A', g w := by
    have h := mp.setIntegral_preimage_emb me g A'
    rw [← h, hAA]
  have ptw : ∀ w ∈ A, |((ContinuousLinearMap.toSpanSingleton ℂ (2 * w)).restrictScalars ℝ).det| •
      pushR c g (f c w) = g w + g (-w) := by
    intro w hw
    have hw0 : 2 * w ≠ 0 := by
      intro h; have : 0 < w.re := hw.2
      rw [(mul_eq_zero.1 h).resolve_left two_ne_zero] at this; simp at this
    have : ‖2 * w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    rw [Cyl.abs_det_smulRight, pushR_eq g rfl, mul_neg, norm_neg, smul_eq_mul]
    field_simp
  constructor
  · rw [← integrableOn_congr_set_ae himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hA hd hinj]
    exact (g1.add g2).congr_fun (fun w hw => (ptw w hw).symm) hA
  · rw [← setIntegral_congr_set himg, integral_image_eq_integral_abs_det_fderiv_smul volume hA hd
      hinj, setIntegral_congr_fun hA ptw, integral_add g1 g2, g3, setIntegral_congr_set hsplit,
      setIntegral_union hdisj hA' g1 (hg.mono_set hneg)]

/-! ## Two radial integrals -/

lemma ball_volume_real : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
  simp [Measure.real, Complex.volume_ball]

lemma integrable_inv_norm (b : ℂ) (ρ : ℝ) :
    Integrable ((Metric.ball b ρ).indicator fun x => 1 / ‖x - b‖) :=
  by
  have h : Integrable (fun x : ℂ => (Iio ρ).indicator (fun y : ℝ => 1 / y) ‖x‖) :=
    by
    rw [integrable_fun_norm_addHaar volume (f := (Iio ρ).indicator fun y : ℝ => 1 / y)]
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 ρ) :=
      integrableOn_const (C := (1 : ℝ)) (by simp) (by simp)
    refine
      (((integrable_indicator_iff measurableSet_Ioo).2 this).integrableOn (s :=
            Ioi 0)).congr_fun
        (fun y hy => ?_) measurableSet_Ioi
    have hy : 0 < y := hy
    by_cases h : y < ρ
    · simp [h, hy, hy.ne']
    · simp [h]
  refine (h.comp_sub_right b).congr (.of_forall fun x => ?_)
  simp only [indicator, mem_Iio, Metric.mem_ball, dist_eq_norm]

lemma annulus (b : ℂ) {s ρ : ℝ} (hs : 0 < s) (hρ : s ≤ ρ) :
    IntegrableOn (fun x => 1 / ‖x - b‖ ^ 2) (Metric.ball b ρ \ Metric.ball b s) ∧
      ∫ x in Metric.ball b ρ \ Metric.ball b s, 1 / ‖x - b‖ ^ 2 =
        2 * π * Real.log (ρ / s) :=
  by
  set φ : ℝ → ℝ := (Ico s ρ).indicator fun y => 1 / y ^ 2
  have hm : MeasurableSet (Metric.ball b ρ \ Metric.ball b s) :=
    measurableSet_ball.diff measurableSet_ball
  have e :
    (Metric.ball b ρ \ Metric.ball b s).indicator (fun x => 1 / ‖x - b‖ ^ 2) = fun x =>
      φ ‖x - b‖ :=
    by
    funext x
    simp only [φ, indicator, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, mem_Ico, not_lt,
      and_comm]
  have e2 :
    ∀ y ∈ Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ ℂ - 1) • φ y = (Ico s ρ).indicator (fun y => 1 / y) y :=
    by
    intro y hy
    have hy : 0 < y := hy
    by_cases h : y ∈ Ico s ρ
    · simp only [φ, indicator_of_mem h, Complex.finrank_real_complex, smul_eq_mul,
        Nat.add_one_sub_one, pow_one];
      field_simp
    · simp only [φ, indicator_of_notMem h, smul_zero]
  have hsub : Ico s ρ ⊆ Ioi 0 := fun y hy => hs.trans_le hy.1
  have hint : IntegrableOn (fun y : ℝ => 1 / y) (Ico s ρ) :=
    by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
    exact continuousOn_const.div continuousOn_id fun y hy => (hs.trans_le hy.1).ne'
  have hφ : Integrable fun x : ℂ => φ ‖x‖ :=
    by
    rw [integrable_fun_norm_addHaar volume]
    refine IntegrableOn.congr_fun ?_ (fun y hy => (e2 y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ico).2 hint).integrableOn
  constructor
  · rw [← integrable_indicator_iff hm, e]; exact hφ.comp_sub_right b
  · rw [← integral_indicator hm, e, integral_sub_right_eq_self (fun x => φ ‖x‖) b,
      integral_fun_norm_addHaar volume, setIntegral_congr_fun measurableSet_Ioi e2,
      setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ←
      intervalIntegral.integral_of_le hρ, integral_one_div_of_pos hs (hs.trans_le hρ),
      ball_volume_real, Complex.finrank_real_complex]
    simp; ring

/-- Complements of finitely many shrinking balls exhaust the plane. -/
lemma aecover_balls {κ α : Type*} [Finite κ] {l : Filter α} (x : κ → ℂ) {r : κ → α → ℝ}
    (hr : ∀ k, Tendsto (r k) l (𝓝 0)) :
    AECover volume l fun t => (⋃ k, Metric.ball (x k) (r k t))ᶜ where
  ae_eventually_mem := by
    have : ∀ᵐ z : ℂ, z ∉ range x := (finite_range x).countable.ae_notMem volume
    filter_upwards [this] with z hz
    have : ∀ᶠ t in l, ∀ k, r k t < dist z (x k) := eventually_all.2 fun k =>
      (hr k).eventually_lt_const (dist_pos.2 fun h => hz ⟨k, h.symm⟩)
    filter_upwards [this] with t ht
    simp only [mem_compl_iff, mem_iUnion, not_exists, Metric.mem_ball, not_lt]
    exact fun k => (ht k).le
  measurableSet t := (MeasurableSet.iUnion fun _ => measurableSet_ball).compl

/-- The density `ϑ = P_*|Q| - |Q|`. -/
noncomputable def theta (c : ℂ) (q : ℂ → ℂ) (z : ℂ) : ℝ := pushR c (fun w => ‖q w‖) z - ‖q z‖

lemma measurable_pf {ι : Type} [Fintype ι] (b a β : ι → ℂ) : Measurable (pf b a β) := by
  unfold pf; fun_prop

namespace Levin
variable {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι)

/-- The differential. -/
noncomputable def Q : ℂ → ℂ := pf D.b D.a D.β

lemma measurable_Q : Measurable D.Q := measurable_pf _ _ _

lemma isBigO_Q : D.Q =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) := by
  refine pf_isBigO D.res ?_
  rw [sum_moment D.σ D.b_ne D.step D.a_eq D.β_inv, D.res, mul_zero]

lemma push_Q {z : ℂ} (hz : z ≠ c) (hzb : z ∉ range D.b) : push c D.Q z = D.Q z := by
  have := push_pf D.σ D.b_ne D.step D.a_eq D.β_inv hz (fun i h => hzb ⟨i, h.symm⟩)
  rw [Q, this, D.res]; simp

/-- Nonnegativity of `ϑ`: the triangle inequality for `Q = P_* Q`. -/
lemma theta_nonneg {z : ℂ} (hz : z ≠ c) (hzb : z ∉ range D.b) : 0 ≤ theta c D.Q z := by
  rw [theta, sub_nonneg]
  conv_lhs => rw [← D.push_Q hz hzb]
  rw [push, pushR]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_pow, le_refl]

lemma ae_good : ∀ᵐ z : ℂ, z ≠ c ∧ z ∉ range D.b :=
  ((countable_singleton c).ae_notMem volume).and ((finite_range D.b).countable.ae_notMem volume)

lemma theta_nonneg_ae : 0 ≤ᵐ[volume] theta c D.Q :=
  D.ae_good.mono fun _ h => D.theta_nonneg h.1 h.2

lemma b_ne_neg (i j : ι) : D.b i ≠ -D.b j := by
  intro h
  have : D.b (D.σ i) = D.b (D.σ j) := by rw [D.step, D.step, f_eq, f_eq, h]; ring
  rw [D.σ.injective (D.b_inj this)] at h
  exact D.b_ne j (self_eq_neg.1 h)

lemma exists_sep : ∃ ρ : ℝ, 0 < ρ ∧ (∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j)) ∧
    ∀ i j, 2 * ρ ≤ dist (D.b i) (-D.b j) := by
  have h2 : ∀ d : ℝ, 0 < d → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ ≤ d := fun d hd => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with ρ h
    linarith [h.2]
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
      h2 _ (dist_pos.2 (D.b_inj.ne hij))
  have e2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, 2 * ρ ≤ dist (D.b i) (-D.b j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => h2 _ (dist_pos.2 (D.b_ne_neg i j))
  obtain ⟨ρ, h1, h3, h4⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  exact ⟨ρ, h4, h1, h3⟩

/-- `|Q|` minus its singular part. -/
noncomputable def err (ρ : ℝ) (x : ℂ) : ℝ :=
  ‖D.Q x‖ - ∑ i, ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x

lemma integrable_err {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j)) :
    Integrable (D.err ρ) := by
  classical
  set T : ι → ℂ → ℂ := fun j x => D.β j * (1 / (x - D.b j) ^ 2 + D.a j / (x - D.b j))
  set M : ℝ := ∑ j, ‖D.β j‖ * (1 / ρ ^ 2 + ‖D.a j‖ / ρ)
  have hM : 0 ≤ M := by positivity
  have hT : ∀ j x, ρ ≤ ‖x - D.b j‖ → ‖T j x‖ ≤ ‖D.β j‖ * (1 / ρ ^ 2 + ‖D.a j‖ / ρ) := by
    intro j x hx
    rw [norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow, norm_one]
    gcongr
  obtain ⟨C, hC⟩ := D.isBigO_Q.bound
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : ℂ, R ≤ ‖x‖ → ‖D.Q x‖ ≤ C * ‖‖x‖ ^ (-3 : ℝ)‖ := by
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hC
    exact ⟨R + 1, fun x hx => hR (by simp; linarith)⟩
  set K' : ℝ := |C| * 8 + M * (1 + max R 1) ^ 3
  set K : ι → ℝ := fun i => ‖D.β i * D.a i‖ + M * ρ
  have hK : ∀ i, 0 ≤ K i := fun i => by positivity
  set G : ℂ → ℝ := fun x => ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b
      i‖) x
    + K' * (1 + ‖x‖) ^ (-3 : ℝ)
  have hG : Integrable G := by
    refine (integrable_finsetSum _ fun i _ => (integrable_inv_norm _ _).const_mul _).add ?_
    exact (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have hmeas : Measurable (D.err ρ) := by
    refine D.measurable_Q.norm.sub (Finset.measurable_sum _ fun i _ => ?_)
    exact (Measurable.indicator (by fun_prop) measurableSet_ball).const_mul _
  refine hG.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [D.ae_good] with x hx
  have hind : ∀ i, 0 ≤ (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
    fun i => indicator_nonneg (fun _ _ => by positivity) _
  have hx1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  by_cases h : ∃ i, x ∈ Metric.ball (D.b i) ρ
  · obtain ⟨i, hi⟩ := h
    have hxi : ‖x - D.b i‖ < ρ := mem_ball_iff_norm.1 hi
    have hx0 : 0 < ‖x - D.b i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx.2 ⟨i, h.symm⟩)
    have hfar : ∀ j, j ≠ i → ρ ≤ ‖x - D.b j‖ := by
      intro j hj
      have a1 := h1 j i hj
      have a2 := dist_triangle (D.b j) x (D.b i)
      rw [dist_comm (D.b j) x, dist_eq_norm x, dist_eq_norm x] at a2
      linarith
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x
        = ‖D.β i / (x - D.b i) ^ 2‖ := by
      rw [Finset.sum_eq_single i, indicator_of_mem hi, norm_div, norm_pow, mul_one_div]
      · intro j _ hj
        rw [indicator_of_notMem, mul_zero]
        rw [mem_ball_iff_norm]; exact not_lt.2 (hfar j hj)
      · simp
    have hQ : D.Q x - D.β i / (x - D.b i) ^ 2 = D.β i * D.a i / (x - D.b i) +
        ∑ j ∈ Finset.univ.erase i, T j x := by
      have : D.Q x = T i x + ∑ j ∈ Finset.univ.erase i, T j x :=
        (Finset.add_sum_erase _ (fun j => T j x) (Finset.mem_univ i)).symm
      rw [this]; simp only [T]; ring
    have hrest : ‖∑ j ∈ Finset.univ.erase i, T j x‖ ≤ M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
        hT j x (hfar j (Finset.ne_of_mem_erase hj))).trans ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => by positivity
    calc ‖D.err ρ x‖ = |‖D.Q x‖ - ‖D.β i / (x - D.b i) ^ 2‖| := by rw [err, hs, Real.norm_eq_abs]
      _ ≤ ‖D.Q x - D.β i / (x - D.b i) ^ 2‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖D.β i * D.a i‖ / ‖x - D.b i‖ + M := by
        rw [hQ]; exact (norm_add_le _ _).trans (by rw [norm_div]; gcongr)
      _ ≤ K i * (1 / ‖x - D.b i‖) := by
        have : M ≤ M * ρ / ‖x - D.b i‖ := by
          rw [le_div_iff₀ hx0]; gcongr
        simp only [K]; rw [mul_one_div, add_div]; gcongr
      _ = K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x := by
        rw [indicator_of_mem hi]
      _ ≤ ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
        Finset.single_le_sum (f := fun i => K i * (Metric.ball (D.b i) ρ).indicator
          (fun x => 1 / ‖x - D.b i‖) x) (fun j _ => mul_nonneg (hK j) (hind j)) (Finset.mem_univ i)
      _ ≤ G x := le_add_of_nonneg_right (by positivity)
  · push Not at h
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x =
        0 :=
      Finset.sum_eq_zero fun j _ => by rw [indicator_of_notMem (h j), mul_zero]
    have hfar : ∀ j, ρ ≤ ‖x - D.b j‖ := fun j => not_lt.1 fun h' => h j (mem_ball_iff_norm.2 h')
    have : ‖D.err ρ x‖ ≤ K' * (1 + ‖x‖) ^ (-3 : ℝ) := by
      rw [err, hs, sub_zero, norm_norm, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      by_cases hxR : max R 1 ≤ ‖x‖
      · have a1 := hR x ((le_max_left _ _).trans hxR)
        have a0 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hxR
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x),
          Real.rpow_natCast, Real.norm_of_nonneg (by positivity)] at a1
        have a2 : ‖D.Q x‖ * ‖x‖ ^ 3 ≤ |C| := by
          have : C * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 = C := by field_simp
          exact ((mul_le_mul_of_nonneg_right a1 (by positivity)).trans this.le).trans (le_abs_self
              C)
        have a3 : (1 + ‖x‖) ^ 3 ≤ 8 * ‖x‖ ^ 3 := by
          calc (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 := by gcongr; linarith
            _ = _ := by ring
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ ‖D.Q x‖ * (8 * ‖x‖ ^ 3) := by gcongr
          _ ≤ |C| * 8 := by linarith
          _ ≤ K' := le_add_of_nonneg_right (by positivity)
      · push Not at hxR
        have a1 : ‖D.Q x‖ ≤ M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT j x
            (hfar j))
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ M * (1 + max R 1) ^ 3 := by gcongr
          _ ≤ K' := le_add_of_nonneg_left (by positivity)
    refine this.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (hK i)
        (hind i)))

/-- Mass of `|Q|` off a set that is a small round ball near every pole. -/
lemma mass {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j))
    {A : Set ℂ} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i ≤ ρ)
    (h : ∀ i, Metric.ball (D.b i) ρ ∩ A = Metric.ball (D.b i) (s i)) :
    IntegrableOn (fun x => ‖D.Q x‖) Aᶜ ∧
      ∫ x in Aᶜ, ‖D.Q x‖ =
        (∫ x in Aᶜ, D.err ρ x) + ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / s i)) :=
  by
  have hint : IntegrableOn (D.err ρ) Aᶜ := (D.integrable_err hρ h1).integrableOn
  have hset :
    ∀ i, Aᶜ ∩ Metric.ball (D.b i) ρ = Metric.ball (D.b i) ρ \ Metric.ball (D.b i) (s i) :=
    by intro i; rw [← h i]; ext x; simp; tauto
  have hv :
    ∀ i,
      IntegrableOn
        (fun x =>
          ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x)
        Aᶜ :=
    by
    intro i
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_ball, IntegrableOn,
      Measure.restrict_restrict measurableSet_ball, inter_comm, hset]
    exact (annulus _ (hs i) (hs' i)).1
  have e :
    (fun x => ‖D.Q x‖) = fun x =>
      D.err ρ x +
        ∑ i, ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x :=
    by funext x; simp [err]
  rw [e]
  refine ⟨hint.add (integrable_finsetSum Finset.univ fun i _ => hv i), ?_⟩
  rw [integral_add hint (integrable_finsetSum Finset.univ fun i _ => hv i),
    integral_finsetSum Finset.univ fun i _ => hv i]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, setIntegral_indicator measurableSet_ball, hset,
    (annulus _ (hs i) (hs' i)).2]

end Levin

lemma inter_balls {κ : Type*} (x : κ → ℂ) (r : κ → ℝ) {ρ : ℝ} (k : κ) (hr : ∀ k', r k' ≤ ρ)
    (hsep : ∀ k', k' ≠ k → 2 * ρ ≤ dist (x k) (x k')) :
    Metric.ball (x k) ρ ∩ ⋃ k', Metric.ball (x k') (r k') = Metric.ball (x k) (r k) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Metric.mem_ball]
  constructor
  · rintro ⟨h1, k', h2⟩
    by_cases h : k' = k
    · exact h ▸ h2
    · have := dist_triangle_left (x k) (x k') z
      linarith [hsep k' h, hr k']
  · exact fun h => ⟨h.trans_le (hr k), k, h⟩

namespace Levin
variable {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι)

/-- Radius of a round ball about `b i` inside `P⁻¹` of the ball of radius `t` about `P (b i)`. -/
noncomputable def sm (i : ι) (t : ℝ) : ℝ := t / (2 * ‖D.b i‖ + t / (2 * ‖D.b i‖))
/-- Radius of a round ball about `b i` that contains the component of that preimage. -/
noncomputable def sp (i : ι) (t : ℝ) : ℝ := t / (2 * ‖D.b i‖ - t / ‖D.b i‖)
/-- The union of the balls of radius `t` about the poles; `Ω_t` in the paper is its complement. -/
noncomputable def Nt (t : ℝ) : Set ℂ := ⋃ i, Metric.ball (D.b i) t
/-- A set inside `P⁻¹(Nt t)`. -/
noncomputable def Am (t : ℝ) : Set ℂ := ⋃ i, Metric.ball (D.b i) (D.sm i t)
/--
A set that contains `P⁻¹(Nt t)`: balls about the poles `b i` and about their mirror images `-b i`.
-/
noncomputable def Ap (t : ℝ) : Set ℂ :=
  ⋃ k : ι ⊕ ι,
    Metric.ball (Sum.elim D.b (fun i => -D.b i) k)
      (Sum.elim (fun i => D.sp i t) (fun i => t / ‖D.b i‖) k)

lemma Am_subset {t : ℝ} (ht : 0 < t) : D.Am t ⊆ f c ⁻¹' D.Nt t := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨D.σ i, ?_⟩
  have hB : 0 < ‖D.b i‖ := norm_pos_iff.2 (D.b_ne i)
  rw [mem_ball_iff_norm] at hi ⊢
  have e : f c x - D.b (D.σ i) = (x - D.b i) * (x + D.b i) := by rw [D.step, f_eq, f_eq]; ring
  have h2 : ‖x + D.b i‖ ≤ 2 * ‖D.b i‖ + ‖x - D.b i‖ := by
    calc ‖x + D.b i‖ = ‖2 * D.b i + (x - D.b i)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by simp)
  have hs : D.sm i t ≤ t / (2 * ‖D.b i‖) := by
    unfold sm; gcongr; exact le_add_of_nonneg_right (by positivity)
  have hpos : 0 < 2 * ‖D.b i‖ + t / (2 * ‖D.b i‖) := by positivity
  rw [e, norm_mul]
  calc ‖x - D.b i‖ * ‖x + D.b i‖ ≤ ‖x - D.b i‖ * (2 * ‖D.b i‖ + t / (2 * ‖D.b i‖)) := by
        gcongr; exact h2.trans (by gcongr; exact hi.le.trans hs)
    _ < D.sm i t * (2 * ‖D.b i‖ + t / (2 * ‖D.b i‖)) := by gcongr
    _ = t := div_mul_cancel₀ _ hpos.ne'

lemma subset_Ap {t : ℝ} (h : ∀ i, t < ‖D.b i‖ ^ 2) : f c ⁻¹' D.Nt t ⊆ D.Ap t := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨i, rfl⟩ := D.σ.surjective j
  have hB : 0 < ‖D.b i‖ := norm_pos_iff.2 (D.b_ne i)
  rw [mem_ball_iff_norm] at hj
  have e : f c x - D.b (D.σ i) = (x - D.b i) * (x + D.b i) := by rw [D.step, f_eq, f_eq]; ring
  rw [e, norm_mul] at hj
  have h2 : 2 * ‖D.b i‖ ≤ ‖x - D.b i‖ + ‖x + D.b i‖ := by
    calc 2 * ‖D.b i‖ = ‖(x + D.b i) - (x - D.b i)‖ := by
          rw [show (x + D.b i) - (x - D.b i) = 2 * D.b i by ring, norm_mul, Complex.norm_ofNat]
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
  have htB : t / ‖D.b i‖ < ‖D.b i‖ := by rw [div_lt_iff₀ hB, ← sq]; exact h i
  have n1 := norm_nonneg (x - D.b i)
  have n2 := norm_nonneg (x + D.b i)
  rcases le_total ‖x - D.b i‖ ‖x + D.b i‖ with h3 | h3
  · refine mem_iUnion.2 ⟨Sum.inl i, ?_⟩
    have h4 : ‖D.b i‖ ≤ ‖x + D.b i‖ := by linarith
    have h5 : ‖x - D.b i‖ < t / ‖D.b i‖ := by
      rw [lt_div_iff₀ hB]; exact (mul_le_mul_of_nonneg_left h4 n1).trans_lt hj
    simp only [Sum.elim_inl, mem_ball_iff_norm]
    rw [sp, lt_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left (by linarith) n1).trans_lt hj
  · refine mem_iUnion.2 ⟨Sum.inr i, ?_⟩
    have h4 : ‖D.b i‖ ≤ ‖x - D.b i‖ := by linarith
    simp only [Sum.elim_inr, mem_ball_iff_norm, sub_neg_eq_add]
    rw [lt_div_iff₀ hB, mul_comm]
    exact (mul_le_mul_of_nonneg_right h4 n2).trans_lt hj

/-- **Lemma 6.2** for a finite union of cycles. -/
theorem integral_theta : Integrable (theta c D.Q) ∧
    ∫ z, theta c D.Q z = 2 * π * ∑ i, ‖D.β i‖ * Real.log ‖2 * D.b i‖ := by
  obtain ⟨ρ, hρ, h1, h2⟩ := D.exists_sep
  have hB : ∀ i, 0 < ‖D.b i‖ := fun i => norm_pos_iff.2 (D.b_ne i)
  -- limits of the radii
  have l0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lq : ∀ i, Tendsto (fun t => t / ‖D.b i‖) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa using l0.div_const ‖D.b i‖
  have lq2 : ∀ i, Tendsto (fun t => t / (2 * ‖D.b i‖)) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa using l0.div_const (2 * ‖D.b i‖)
  have dm : ∀ i, Tendsto (fun t => 2 * ‖D.b i‖ + t / (2 * ‖D.b i‖)) (𝓝[>] 0) (𝓝 (2 * ‖D.b i‖)) :=
    fun i => by simpa using (lq2 i).const_add (2 * ‖D.b i‖)
  have dp : ∀ i, Tendsto (fun t => 2 * ‖D.b i‖ - t / ‖D.b i‖) (𝓝[>] 0) (𝓝 (2 * ‖D.b i‖)) :=
    fun i => by simpa using (lq i).const_sub (2 * ‖D.b i‖)
  have h2B : ∀ i, 2 * ‖D.b i‖ ≠ 0 := fun i => by have := hB i; positivity
  have lm : ∀ i, Tendsto (D.sm i) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa [sm] using! l0.div (dm i) (h2B i)
  have lp : ∀ i, Tendsto (D.sp i) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa [sp] using! l0.div (dp i) (h2B i)
  -- the exhaustions
  have cN : AECover volume (𝓝[>] (0 : ℝ)) fun t => (D.Nt t)ᶜ := aecover_balls D.b fun _ => l0
  have cm : AECover volume (𝓝[>] (0 : ℝ)) fun t => (D.Am t)ᶜ := aecover_balls D.b lm
  have cp : AECover volume (𝓝[>] (0 : ℝ)) fun t => (D.Ap t)ᶜ :=
    aecover_balls (r := fun k t => Sum.elim (fun i => D.sp i t) (fun i => t / ‖D.b i‖) k)
      (Sum.elim D.b fun i => -D.b i) (by rintro (i | i); exacts [lp i, lq i])
  have he := D.integrable_err hρ h1
  have iN := cN.integral_tendsto_of_countably_generated he
  have im := cm.integral_tendsto_of_countably_generated he
  have ip := cp.integral_tendsto_of_countably_generated he
  -- the good range of `t`
  have good : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ ρ ∧ (∀ i, t < ‖D.b i‖ ^ 2) ∧ (∀ i, D.sm i t ≤ ρ) ∧
      (∀ i, D.sp i t ≤ ρ) ∧ (∀ i, t / ‖D.b i‖ ≤ ρ) := by
    refine (eventually_mem_nhdsWithin.mono fun _ h => h).and ((l0.eventually_le_const hρ).and
      ((eventually_all.2 fun i => l0.eventually_lt_const (pow_pos (hB i) 2)).and
      ((eventually_all.2 fun i => (lm i).eventually_le_const hρ).and
      ((eventually_all.2 fun i => (lp i).eventually_le_const hρ).and
      (eventually_all.2 fun i => (lq i).eventually_le_const hρ)))))
  have mg : Measurable fun x => ‖D.Q x‖ := D.measurable_Q.norm
  -- the three masses
  have MN : ∀ t, 0 < t → t ≤ ρ → IntegrableOn (fun x => ‖D.Q x‖) (D.Nt t)ᶜ ∧
      ∫ x in (D.Nt t)ᶜ, ‖D.Q x‖ = (∫ x in (D.Nt t)ᶜ, D.err ρ x) +
        ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / t)) := fun t h0 h =>
    D.mass hρ h1 (fun _ => h0) (fun _ => h)
      fun i => inter_balls D.b (fun _ => t) i (fun _ => h) fun j hj => h1 i j hj.symm
  have Mm : ∀ t, 0 < t → (∀ i, D.sm i t ≤ ρ) → IntegrableOn (fun x => ‖D.Q x‖) (D.Am t)ᶜ ∧
      ∫ x in (D.Am t)ᶜ, ‖D.Q x‖ = (∫ x in (D.Am t)ᶜ, D.err ρ x) +
        ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / D.sm i t)) := fun t h0 h =>
    D.mass hρ h1
      (fun i => by have := hB i; unfold sm; positivity) h
      fun i => inter_balls D.b (fun i => D.sm i t) i h fun j hj => h1 i j hj.symm
  have dpos : ∀ i t, t < ‖D.b i‖ ^ 2 → 0 < 2 * ‖D.b i‖ - t / ‖D.b i‖ := fun i t h => by
    have : t / ‖D.b i‖ < ‖D.b i‖ := by rw [div_lt_iff₀ (hB i), ← sq]; exact h
    linarith [hB i]
  have Mp : ∀ t, 0 < t → (∀ i, t < ‖D.b i‖ ^ 2) → (∀ i, D.sp i t ≤ ρ) → (∀ i, t / ‖D.b i‖ ≤ ρ) →
      IntegrableOn (fun x => ‖D.Q x‖) (D.Ap t)ᶜ ∧
      ∫ x in (D.Ap t)ᶜ, ‖D.Q x‖ = (∫ x in (D.Ap t)ᶜ, D.err ρ x) +
        ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / D.sp i t)) := fun t h0 hb h h' =>
    D.mass hρ h1 (fun i => div_pos h0 (dpos i t (hb i))) h
      fun i => inter_balls (Sum.elim D.b fun i => -D.b i)
        (fun k => Sum.elim (fun i => D.sp i t) (fun i => t / ‖D.b i‖) k) (Sum.inl i)
        (by rintro (j | j); exacts [h j, h' j])
        (by
          rintro (j | j) hj
          · exact h1 i j fun e => hj (by rw [e])
          · exact h2 i j)
  -- the integral of `ϑ` over the complement of small balls
  have Mθ : ∀ t, 0 < t → t ≤ ρ → (∀ i, D.sm i t ≤ ρ) → IntegrableOn (theta c D.Q) (D.Nt t)ᶜ ∧
      ∫ z in (D.Nt t)ᶜ, theta c D.Q z =
        (∫ z in (f c ⁻¹' D.Nt t)ᶜ, ‖D.Q z‖) - ∫ z in (D.Nt t)ᶜ, ‖D.Q z‖ := by
    intro t h0 ht hm
    have a1 : IntegrableOn (fun x => ‖D.Q x‖) (f c ⁻¹' (D.Nt t)ᶜ) :=
      (Mm t h0 hm).1.mono_set (compl_subset_compl.2 (D.Am_subset h0))
    obtain ⟨a2, a3⟩ := integral_pushR (cN.measurableSet t) a1
    exact ⟨a2.sub (MN t h0 ht).1, by
      rw [← preimage_compl, ← a3]; exact integral_sub a2 (MN t h0 ht).1⟩
  have lim : Tendsto (fun t => ∫ z in (D.Nt t)ᶜ, theta c D.Q z) (𝓝[>] 0)
      (𝓝 (2 * π * ∑ i, ‖D.β i‖ * Real.log ‖2 * D.b i‖)) := by
    have logd : ∀ {s t d : ℝ}, 0 < t → 0 < d → s = t / d →
        Real.log (ρ / s) - Real.log (ρ / t) = Real.log d := by
      intro s t d ht hd hs
      rw [← Real.log_div (by rw [hs]; positivity) (by positivity), hs]
      congr 1; field_simp
    have T : ∀ d : ι → ℝ → ℝ, (∀ i, Tendsto (d i) (𝓝[>] 0) (𝓝 (2 * ‖D.b i‖))) → ∀ A : ℝ → Set ℂ,
        Tendsto (fun t => ∫ x in (A t)ᶜ, D.err ρ x) (𝓝[>] 0) (𝓝 (∫ x, D.err ρ x)) →
        Tendsto (fun t => ((∫ x in (A t)ᶜ, D.err ρ x) - ∫ x in (D.Nt t)ᶜ, D.err ρ x) +
          2 * π * ∑ i, ‖D.β i‖ * Real.log (d i t)) (𝓝[>] 0)
          (𝓝 (2 * π * ∑ i, ‖D.β i‖ * Real.log ‖2 * D.b i‖)) := by
      intro d hd A hA
      have := (hA.sub iN).add ((tendsto_finsetSum Finset.univ fun i _ =>
        ((hd i).log (h2B i)).const_mul ‖D.β i‖).const_mul (2 * π))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (T _ dp D.Ap ip) (T _ dm D.Am im) ?_ ?_
    · filter_upwards [good] with t ⟨h0, ht, hb, hm, hp, hq⟩
      rw [(Mθ t h0 ht hm).2, (MN t h0 ht).2]
      have a := setIntegral_mono_set (Mm t h0 hm |>.1.mono_set
        (compl_subset_compl.2 (D.Am_subset h0))) (.of_forall fun x => norm_nonneg _)
        (Eventually.of_forall (compl_subset_compl.2 (D.subset_Ap hb)) : _ )
      rw [(Mp t h0 hb hp hq).2] at a
      have : ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / D.sp i t)) -
          ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / t)) =
          2 * π * ∑ i, ‖D.β i‖ * Real.log (2 * ‖D.b i‖ - t / ‖D.b i‖) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← logd h0 (dpos i t (hb i)) (s := D.sp i t) rfl]; ring
      linarith
    · filter_upwards [good] with t ⟨h0, ht, hb, hm, hp, hq⟩
      rw [(Mθ t h0 ht hm).2, (MN t h0 ht).2]
      have a := setIntegral_mono_set (Mm t h0 hm |>.1) (.of_forall fun x => norm_nonneg _)
        (Eventually.of_forall (compl_subset_compl.2 (D.Am_subset h0)) : _ )
      rw [(Mm t h0 hm).2] at a
      have : ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / D.sm i t)) -
          ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / t)) =
          2 * π * ∑ i, ‖D.β i‖ * Real.log (2 * ‖D.b i‖ + t / (2 * ‖D.b i‖)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← logd h0 (by have := hB i; positivity) (s := D.sm i t) rfl]; ring
      linarith
  -- pass to a sequence
  obtain ⟨t₀, ht₀, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 good
  have ht₀ : 0 < t₀ := ht₀
  set u : ℕ → ℝ := fun n => t₀ / (n + 1)
  have hu : ∀ n, u n ∈ Ioc 0 t₀ := fun n =>
    ⟨by positivity, div_le_self ht₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hut : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => (hu n).1⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t₀
    simpa [u, div_eq_mul_inv] using this
  have cu : AECover volume atTop fun n => (D.Nt (u n))ᶜ := aecover_balls D.b fun _ =>
    tendsto_nhds_of_tendsto_nhdsWithin hut
  have hfi : ∀ n, IntegrableOn (theta c D.Q) (D.Nt (u n))ᶜ := fun n => by
    obtain ⟨h0, ht, -, hm, -⟩ := hgood (hu n)
    exact (Mθ _ h0 ht hm).1
  exact ⟨cu.integrable_of_integral_tendsto_of_nonneg_ae _ hfi D.theta_nonneg_ae (lim.comp hut),
    cu.integral_eq_of_tendsto_of_nonneg_ae _ D.theta_nonneg_ae hfi (lim.comp hut)⟩

end Levin

namespace Cycle
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {q : ℕ} [NeZero q] (W : Cycle c q)

lemma log_mult (h0 : B.mult ≠ 0) : Real.log ‖B.mult‖ = ∑ i, Real.log ‖2 * B.b i‖ := by
  rw [mult, norm_prod, Real.log_prod fun i _ => ?_]
  exact norm_ne_zero_iff.2 (mul_ne_zero two_ne_zero (B.b_ne h0 i))

lemma levin₂_Q (hB0 : B.mult ≠ 0) (hB1 : B.mult ≠ 1) (hW0 : W.mult ≠ 0) (hW1 : W.mult ≠ 1)
    (hd : Disjoint (range B.b) (range W.b)) (βB βW : ℂ)
    (h : βB * (B.dmult / B.mult) + βW * (W.dmult / W.mult) = 0) :
    (B.levin₂ W hB0 hB1 hW0 hW1 hd βB βW h).Q = fun z => βB * B.Q z + βW * W.Q z := by
  funext z; rw [Q_eq, Q_eq]; simp [Levin.Q, levin₂, pf]

lemma levin_Q (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (β : ℂ) (h : β * (B.dmult / B.mult) = 0) :
    (B.levin h0 h1 β h).Q = fun z => β * B.Q z := by
  funext z; rw [Q_eq]; rfl

/-- **Lemma 6.2**, `d = 2`, two cycles: `ϑ ≥ 0`, `ϑ` is integrable, and `∫ ϑ` is given by (6.2). -/
theorem lemma_6_2 (hB0 : B.mult ≠ 0) (hB1 : B.mult ≠ 1) (hW0 : W.mult ≠ 0) (hW1 : W.mult ≠ 1)
    (hd : Disjoint (range B.b) (range W.b)) {βB βW : ℂ}
    (h : βB * (B.dmult / B.mult) + βW * (W.dmult / W.mult) = 0) :
    let Q := fun z => βB * B.Q z + βW * W.Q z
    (∀ z, z ≠ c → z ∉ range B.b → z ∉ range W.b → 0 ≤ theta c Q z) ∧ Integrable (theta c Q) ∧
      ∫ z, theta c Q z = 2 * π * (‖βB‖ * Real.log ‖B.mult‖ + ‖βW‖ * Real.log ‖W.mult‖) := by
  intro Q
  have e : (B.levin₂ W hB0 hB1 hW0 hW1 hd βB βW h).Q = Q := B.levin₂_Q W hB0 hB1 hW0 hW1 hd βB βW h
  have := (B.levin₂ W hB0 hB1 hW0 hW1 hd βB βW h).integral_theta
  rw [e] at this
  refine ⟨fun z hz hzB hzW => ?_, this.1, ?_⟩
  · rw [← e]
    refine Levin.theta_nonneg _ hz ?_
    rintro ⟨i | i, hi⟩
    exacts [hzB ⟨i, hi⟩, hzW ⟨i, hi⟩]
  · rw [this.2, B.log_mult hB0, W.log_mult hW0, Finset.mul_sum Finset.univ _ ‖βB‖,
      Finset.mul_sum Finset.univ _ ‖βW‖, Fintype.sum_sum_type]
    rfl

/-- **Lemma 6.2** for `W = ∅`. -/
theorem lemma_6_2_single (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) {β : ℂ}
    (h : β * (B.dmult / B.mult) = 0) :
    let Q := fun z => β * B.Q z
    (∀ z, z ≠ c → z ∉ range B.b → 0 ≤ theta c Q z) ∧ Integrable (theta c Q) ∧
      ∫ z, theta c Q z = 2 * π * (‖β‖ * Real.log ‖B.mult‖) := by
  intro Q
  have e : (B.levin h0 h1 β h).Q = Q := B.levin_Q h0 h1 β h
  have := (B.levin h0 h1 β h).integral_theta
  rw [e] at this
  refine ⟨fun z hz hzB => by rw [← e]; exact Levin.theta_nonneg _ hz hzB, this.1, ?_⟩
  rw [this.2, B.log_mult h0, Finset.mul_sum Finset.univ _ ‖β‖]; rfl

end Cycle

/-! ## Inverse branches and nodes -/

/-- A branch of `P^{-m}` on `V`: a continuous right inverse. -/
structure Branch (c : ℂ) (m : ℕ) (V : Set ℂ) (I : ℂ → ℂ) : Prop where
  cont : ContinuousOn I V
  right : ∀ z ∈ V, (f c)^[m] (I z) = z

/-- `V` contains no critical value of `P^m`. -/
def NoCritVal (c : ℂ) (m : ℕ) (V : Set ℂ) : Prop :=
  ∀ w, deriv (f c)^[m] w = 0 → (f c)^[m] w ∉ V

/-- The nodes at depth `j`: the sets `P^{m-j}(I_l(V))`, equal sets counted once. -/
def nodes {κ : Type} (c : ℂ) (m : ℕ) (I : κ → ℂ → ℂ) (V : Set ℂ) (j : ℕ) : Set (Set ℂ) :=
  range fun k => (f c)^[m - j] '' (I k '' V)

/--
Every point lies in at most `ν` nodes of depth less than `m`. The same set at two depths counts
twice, as
in the proof in the paper. -/
def Overlap {κ : Type} (c : ℂ) (m : ℕ) (I : κ → ℂ → ℂ) (V : Set ℂ) (ν : ℕ) : Prop :=
  ∀ z, ∑ j ∈ Finset.range m, {U ∈ nodes c m I V j | z ∈ U}.ncard ≤ ν

/-- `I^* q = q(I z) I'(z)²`. -/
noncomputable def pull (I : ℂ → ℂ) (q : ℂ → ℂ) (z : ℂ) : ℂ := q (I z) * deriv I z ^ 2

lemma differentiable_iterate (c : ℂ) (n : ℕ) : Differentiable ℂ (f c)^[n] :=
  (differentiable_f c).iterate n

lemma continuous_iterate (c : ℂ) (n : ℕ) : Continuous (f c)^[n] :=
  (differentiable_iterate c n).continuous

section
variable {c : ℂ} {m : ℕ} {V : Set ℂ} {I J : ℂ → ℂ}

lemma Branch.deriv_ne (hI : Branch c m V I) (hV : NoCritVal c m V) {z : ℂ} (hz : z ∈ V) :
    deriv (f c)^[m] (I z) ≠ 0 := fun h => hV _ h (by rw [hI.right z hz]; exact hz)

/-- Two branches that agree at one point agree. -/
lemma Branch.eqOn (hI : Branch c m V I) (hJ : Branch c m V J) (hV : NoCritVal c m V)
    (hc : IsPreconnected V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (h : I z₀ = J z₀) : EqOn I J V := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hc
  set S : Set V := {z | I z = J z}
  have cI : Continuous fun z : V => I z := continuousOn_iff_continuous_domRestrict.1 hI.cont
  have cJ : Continuous fun z : V => J z := continuousOn_iff_continuous_domRestrict.1 hJ.cont
  have h1 : IsClosed S := isClosed_eq cI cJ
  have h2 : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz : I z = J z := hz
    have hs : HasStrictDerivAt (f c)^[m] (deriv (f c)^[m] (I z)) (I z) :=
      ((differentiable_iterate c m).analyticAt (I z)).hasStrictDerivAt
    have hs' := hs.hasStrictFDerivAt_equiv (hI.deriv_ne hV z.property)
    set e := hs'.toOpenPartialHomeomorph _
    have he : e.source ∈ 𝓝 (I z) := e.open_source.mem_nhds hs'.mem_toOpenPartialHomeomorph_source
    filter_upwards [cI.continuousAt.preimage_mem_nhds he,
      cJ.continuousAt.preimage_mem_nhds (hz ▸ he)] with y h3 h4
    exact e.injOn h3 h4 ((hI.right y y.property).trans (hJ.right y y.property).symm)
  have := IsClopen.eq_univ ⟨h1, h2⟩ ⟨⟨z₀, hz₀⟩, h⟩
  intro z hz
  exact (this ▸ mem_univ _ : (⟨z, hz⟩ : V) ∈ S)

lemma Branch.disjoint (hI : Branch c m V I) (hJ : Branch c m V J) (hV : NoCritVal c m V)
    (hc : IsPreconnected V) (h : ∃ z ∈ V, I z ≠ J z) : Disjoint (I '' V) (J '' V) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  have : z' = z := by rw [← hI.right z hz, ← hJ.right z' hz', e]
  subst this
  obtain ⟨y, hy, hy'⟩ := h
  exact hy' (hI.eqOn hJ hV hc hz e.symm hy)

lemma Branch.hasDerivAt (hI : Branch c m V I) (hV : NoCritVal c m V) {z : ℂ} (hz : V ∈ 𝓝 z) :
    HasDerivAt I (deriv (f c)^[m] (I z))⁻¹ z :=
  HasDerivAt.of_local_left_inverse (hI.cont.continuousAt hz)
    (differentiable_iterate c m _).hasDerivAt (hI.deriv_ne hV (mem_of_mem_nhds hz))
    (Filter.mem_of_superset hz hI.right)

/-- The number of depths at which `z` is covered is at most the number of nodes. -/
lemma Overlap.card_le {κ : Type} [Finite κ] {I : κ → ℂ → ℂ} {ν : ℕ} (h : Overlap c m I V ν)
    (z : ℂ) [DecidablePred fun j => z ∈ ⋃₀ nodes c m I V j] :
    ((Finset.range m).filter fun j => z ∈ ⋃₀ nodes c m I V j).card ≤ ν := by
  refine le_trans ?_ (h z)
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · obtain ⟨U, hU, hz⟩ := hj
    have hf : {U ∈ nodes c m I V j | z ∈ U}.Finite := (finite_range _).subset (sep_subset _ _)
    exact (ncard_pos hf).2 ⟨U, hU, hz⟩
  · exact Nat.zero_le _

end

lemma continuousAt_term (b a β : ℂ) {x : ℂ} (h : x - b ≠ 0) :
    ContinuousAt (fun x => β * (1 / (x - b) ^ 2 + a / (x - b))) x := by
  have h1 : ContinuousAt (fun x : ℂ => x - b) x := by fun_prop
  exact continuousAt_const.mul ((continuousAt_const.div₀ (h1.pow 2) (pow_ne_zero 2 h)).add
    (continuousAt_const.div₀ h1 h))

lemma continuousOn_pf {ι : Type} [Fintype ι] {b a β : ι → ℂ} {K : Set ℂ} (hK : ∀ i, b i ∉ K) :
    ContinuousOn (pf b a β) K := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  unfold pf
  exact tendsto_finsetSum _ fun i _ =>
    continuousAt_term (b i) (a i) (β i) (sub_ne_zero.2 fun h => hK i (h ▸ hx))

namespace Levin
variable {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι)

lemma continuousOn_Q {K : Set ℂ} (hK : ∀ i, D.b i ∉ K) : ContinuousOn D.Q K :=
  continuousOn_pf hK

lemma integrableOn_Q {K : Set ℂ} (h : IsCompact K) (hK : ∀ i, D.b i ∉ K) :
    IntegrableOn (fun z => ‖D.Q z‖) K := ((D.continuousOn_Q hK).norm).integrableOn_compact h

lemma iterate_b (i : ι) (n : ℕ) : ∃ j, (f c)^[n] (D.b i) = D.b j := by
  induction n with
  | zero => exact ⟨i, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨D.σ j, by rw [Function.iterate_succ_apply', hj, D.step]⟩

lemma sum_theta_le {m ν : ℕ} {E : ℕ → Set ℂ} (hE : ∀ j < m, MeasurableSet (E j))
    (hν : ∀ z, ∑ j ∈ Finset.range m, (E j).indicator (fun _ => (1 : ℝ)) z ≤ ν) :
    ∑ j ∈ Finset.range m, ∫ z in E j, theta c D.Q z ≤ ν * ∫ z, theta c D.Q z := by
  have hi := D.integral_theta.1
  have e : ∑ j ∈ Finset.range m, ∫ z in E j, theta c D.Q z =
      ∫ z, ∑ j ∈ Finset.range m, (E j).indicator (theta c D.Q) z := by
    rw [integral_finsetSum _ fun j hj => hi.indicator (hE j (Finset.mem_range.1 hj))]
    exact Finset.sum_congr rfl fun j hj => (integral_indicator (hE j (Finset.mem_range.1 hj))).symm
  rw [e, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun j hj =>
    hi.indicator (hE j (Finset.mem_range.1 hj))) (hi.const_mul _) ?_
  filter_upwards [D.theta_nonneg_ae] with z hz
  have : ∑ j ∈ Finset.range m, (E j).indicator (theta c D.Q) z =
      (∑ j ∈ Finset.range m, (E j).indicator (fun _ => (1 : ℝ)) z) * theta c D.Q z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : z ∈ E j <;> simp [h]
  rw [this]
  exact mul_le_mul_of_nonneg_right (hν z) hz

lemma overlap_indicator {κ : Type} [Finite κ] {m ν : ℕ} {V : Set ℂ} {I : κ → ℂ → ℂ}
    (h : Overlap c m I V ν) (z : ℂ) :
    ∑ j ∈ Finset.range m, (⋃₀ nodes c m I V j).indicator (fun _ => (1 : ℝ)) z ≤ ν := by
  classical
  have := h.card_le z
  calc _ = (((Finset.range m).filter fun j => z ∈ ⋃₀ nodes c m I V j).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun j _ => by simp [indicator]
    _ ≤ ν := by exact_mod_cast this

/--
**Lemma 6.3, (6.3)**, `d = 2`. All masses are finite (first conjunct and `integral_theta`).
-/
theorem lemma_6_3 {κ : Type} [Fintype κ] {m : ℕ} {x₀ : ℂ} {r : ℝ}
    (hpole : ∀ i, D.b i ∉ Metric.closedBall x₀ r)
    (hcrit : NoCritVal c m (Metric.closedBall x₀ r)) {I : κ → ℂ → ℂ}
    (hI : ∀ k, Branch c m (Metric.closedBall x₀ r) (I k))
    (hdist : ∀ k l, k ≠ l → ∃ z ∈ Metric.closedBall x₀ r, I k z ≠ I l z) {ν : ℕ}
    (hν : Overlap c m I (Metric.closedBall x₀ r) ν) :
    (∀ k, IntegrableOn (fun z => ‖D.Q z‖) (I k '' Metric.closedBall x₀ r)) ∧
      ∑ k, ∫ z in I k '' Metric.closedBall x₀ r, ‖D.Q z‖ ≤
        (∫ z in Metric.closedBall x₀ r, ‖D.Q z‖) + ν * ∫ z, theta c D.Q z :=
  by
  set V := Metric.closedBall x₀ r
  have hVc : IsCompact V := isCompact_closedBall _ _
  have hVp : IsPreconnected V := (convex_closedBall _ _).isPreconnected
  set E : ℕ → Set ℂ := fun j => ⋃ k, (f c)^[m - j] '' (I k '' V)
  have hE' : ∀ j, E j = ⋃₀ nodes c m I V j := fun j => (sUnion_range _).symm
  have cE : ∀ j, IsCompact (E j) := fun j =>
    isCompact_iUnion fun k =>
      (hVc.image_of_continuousOn (hI k).cont).image (continuous_iterate c _)
  have cIk : ∀ k, IsCompact (I k '' V) := fun k => hVc.image_of_continuousOn (hI k).cont
  have pE : ∀ j ≤ m, ∀ i, D.b i ∉ E j :=
    by
    intro j hj i hi
    obtain ⟨k, _, ⟨z, hz, rfl⟩, e⟩ := mem_iUnion.1 hi
    obtain ⟨i', hi'⟩ := D.iterate_b i j
    have : (f c)^[j] (D.b i) = z := by
      rw [← e, ← Function.iterate_add_apply, Nat.add_sub_cancel' hj, (hI k).right z hz]
    exact hpole i' (by rw [← hi', this]; exact hz)
  have step :
    ∀ j < m,
      ∫ z in E (j + 1), ‖D.Q z‖ ≤ (∫ z in E j, ‖D.Q z‖) + ∫ z in E j, theta c D.Q z :=
    by
    intro j hj
    have hsub : E (j + 1) ⊆ f c ⁻¹' E j :=
      by
      intro x hx
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨k, y, hy, ?_⟩
      rw [← Function.iterate_succ_apply' (f c)]; congr 2; omega
    have hpre : IsCompact (f c ⁻¹' E j) :=
      by
      refine
        Metric.isCompact_of_isClosed_isBounded
          ((cE j).isClosed.preimage (differentiable_f c).continuous) ?_
      obtain ⟨R, hR⟩ := (cE j).isBounded.exists_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨R + ‖c‖ + 1, fun x hx => ?_⟩
      have h1 := hR _ hx
      have h2 : ‖x‖ ^ 2 ≤ R + ‖c‖ :=
        by
        rw [← norm_pow, show x ^ 2 = f c x - c by rw [f_eq]; ring]
        exact (norm_sub_le _ _).trans (by gcongr)
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    have ppre : ∀ i, D.b i ∉ f c ⁻¹' E j := fun i hi =>
      pE j hj.le (D.σ i) (by rw [D.step]; exact hi)
    have i1 := D.integrableOn_Q hpre ppre
    obtain ⟨a1, a2⟩ := integral_pushR (cE j).measurableSet i1
    have i2 := D.integrableOn_Q (cE j) (pE j hj.le)
    calc
      ∫ z in E (j + 1), ‖D.Q z‖ ≤ ∫ z in f c ⁻¹' E j, ‖D.Q z‖ :=
        setIntegral_mono_set i1 (.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall hsub)
      _ = (∫ z in E j, ‖D.Q z‖) + ∫ z in E j, theta c D.Q z :=
        by
        rw [← a2, ← integral_add i2 D.integral_theta.1.integrableOn]
        simp [theta]
  have tele :
    ∀ n ≤ m,
      ∫ z in E n, ‖D.Q z‖ ≤
        (∫ z in E 0, ‖D.Q z‖) + ∑ j ∈ Finset.range n, ∫ z in E j, theta c D.Q z :=
    by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [step n hn, ih (by omega)]
  have e0 : E 0 ⊆ V := by
    intro x hx
    obtain ⟨k, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    rw [Nat.sub_zero, (hI k).right z hz]; exact hz
  have em : E m = ⋃ k, I k '' V := by simp [E]
  have hpd : Pairwise (Disjoint on fun k => I k '' V) := fun k l hkl =>
    (hI k).disjoint (hI l) hcrit hVp (hdist k l hkl)
  have iIk : ∀ k, IntegrableOn (fun z => ‖D.Q z‖) (I k '' V) := fun k =>
    D.integrableOn_Q (cIk k) fun i hi => pE m le_rfl i (em ▸ mem_iUnion.2 ⟨k, hi⟩)
  refine ⟨iIk, ?_⟩
  rw [← integral_iUnion_fintype (fun k => (cIk k).measurableSet) hpd iIk, ← em]
  refine (tele m le_rfl).trans (add_le_add ?_ ?_)
  · exact
      setIntegral_mono_set (D.integrableOn_Q hVc hpole) (.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall e0)
  · refine D.sum_theta_le (fun j _ => (cE j).measurableSet) fun z => ?_
    simp_rw [hE']
    exact overlap_indicator hν z

end Levin

namespace Levin
variable {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι)

/-- One step of the telescoping sum: at a point `w ≠ 0` with `P w` not a pole. -/
lemma one_step {w e d : ℂ} (hw : w ≠ 0) (hp : f c w ∉ range D.b) (hd : d = 2 * w * e) :
    ‖D.Q (f c w) * d ^ 2 - D.Q w * e ^ 2‖ =
      ‖D.Q (f c w) * d ^ 2‖ - ‖D.Q w * e ^ 2‖ + ‖d‖ ^ 2 * theta c D.Q (f c w) := by
  have hc : f c w ≠ c := by rw [f_eq]; intro h; exact hw (by simpa using h)
  have h1 := D.push_Q hc hp
  rw [push_eq D.Q rfl] at h1
  have h2 := pushR_eq (c := c) (fun w => ‖D.Q w‖) (z := f c w) rfl
  have hw2 : (2 * w) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hw)
  have hn : ‖2 * w‖ ≠ 0 := norm_ne_zero_iff.2 (mul_ne_zero two_ne_zero hw)
  have e1 : D.Q (f c w) * d ^ 2 - D.Q w * e ^ 2 = D.Q (-w) * e ^ 2 := by
    rw [← h1, hd, show (2 * -w) ^ 2 = (2 * w) ^ 2 by ring]; field_simp; ring
  rw [e1, theta, h2, hd, mul_neg, norm_neg]
  simp only [norm_mul, norm_pow] at hn ⊢
  field_simp
  ring

/-- The integrand of (6.4). -/
noncomputable def defect (q : ℂ → ℂ) (I : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖pull I q z‖ + ‖q z - pull I q z‖ - ‖q z‖

lemma defect_nonneg (q : ℂ → ℂ) (I : ℂ → ℂ) (z : ℂ) : 0 ≤ defect q I z := by
  have := norm_add_le (pull I q z) (q z - pull I q z)
  rw [add_sub_cancel] at this
  unfold defect; linarith

/-- (6.4) holds pointwise, before integration. -/
lemma defect_le {m : ℕ} {V : Set ℂ} (hpole : ∀ i, D.b i ∉ V) (hcrit : NoCritVal c m V)
    {I : ℂ → ℂ} (hI : Branch c m V I) {z : ℂ} (hz : V ∈ 𝓝 z) :
    defect D.Q I z ≤
      ∑ j ∈ Finset.range m,
        ‖deriv ((f c)^[m - j] ∘ I) z‖ ^ 2 * theta c D.Q (((f c)^[m - j] ∘ I) z) :=
  by
  have hzV := mem_of_mem_nhds hz
  have dI := hI.hasDerivAt hcrit hz
  set J : ℕ → ℂ → ℂ := fun j => (f c)^[m - j] ∘ I
  have dJ : ∀ j, DifferentiableAt ℂ (J j) z := fun j =>
    (differentiable_iterate c _ _).comp z dI.differentiableAt
  have hJ : ∀ j < m, J j = f c ∘ J (j + 1) :=
    by
    intro j hj
    funext x
    simp only [J, comp_apply]
    rw [← Function.iterate_succ_apply' (f c)]; congr 2; omega
  have hd : ∀ j < m, deriv (J j) z = 2 * J (j + 1) z * deriv (J (j + 1)) z :=
    by
    intro j hj
    rw [hJ j hj]
    exact ((hasDerivAt_f c _).comp z (dJ (j + 1)).hasDerivAt).deriv
  have hpJ : ∀ j ≤ m, J j z ∉ range D.b :=
    by
    rintro j hj ⟨i, hi⟩
    obtain ⟨i', hi'⟩ := D.iterate_b i j
    have : (f c)^[j] (D.b i) = z := by
      rw [hi]; simp only [J, comp_apply]
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, hI.right z hzV]
    exact hpole i' (by rw [← hi', this]; exact hzV)
  have h0 : ∀ j < m, J (j + 1) z ≠ 0 := by
    intro j hj h
    refine hI.deriv_ne hcrit hzV ?_
    rw [(hasDerivAt_iterate c (I z) m).deriv]
    refine Finset.prod_eq_zero (i := m - (j + 1)) (Finset.mem_range.2 (by omega)) ?_
    have : (f c)^[m - (j + 1)] (I z) = 0 := h
    rw [this, mul_zero]
  set A : ℕ → ℂ := fun j => D.Q (J j z) * deriv (J j) z ^ 2
  have hA0 : A 0 = D.Q z :=
    by
    have e : J 0 =ᶠ[𝓝 z] id := by
      filter_upwards [hz] with x hx
      exact hI.right x hx
    simp only [A]
    rw [e.deriv_eq, e.eq_of_nhds]; simp
  have hAm : A m = pull I D.Q z := by simp [A, J, pull]
  have ind :
    ∀ n ≤ m,
      ‖A n‖ + ‖A 0 - A n‖ - ‖A 0‖ ≤
        ∑ j ∈ Finset.range n, ‖deriv (J j) z‖ ^ 2 * theta c D.Q (J j z) :=
    by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih := ih (by omega)
      have hJn : J n z = f c (J (n + 1) z) := by rw [hJ n hn]; rfl
      have st := D.one_step (h0 n hn) (by rw [← hJn]; exact hpJ n (by omega)) (hd n hn)
      rw [← hJn] at st
      have tri : ‖A 0 - A (n + 1)‖ ≤ ‖A 0 - A n‖ + ‖A n - A (n + 1)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have st' :
        ‖A n - A (n + 1)‖ =
          ‖A n‖ - ‖A (n + 1)‖ + ‖deriv (J n) z‖ ^ 2 * theta c D.Q (J n z) :=
        st
      rw [Finset.sum_range_succ]
      linarith
  have := ind m le_rfl
  rw [hA0, hAm] at this
  exact this

/--
**Lemma 6.3, (6.4)**, `d = 2`. The integrand is `defect`; it is nonnegative (`defect_nonneg`) and
integrable. The inequality already holds pointwise before integration (`defect_le`). -/
theorem lemma_6_3_single {m : ℕ} {x₀ : ℂ} {r : ℝ}
    (hpole : ∀ i, D.b i ∉ Metric.closedBall x₀ r)
    (hcrit : NoCritVal c m (Metric.closedBall x₀ r)) {I : ℂ → ℂ}
    (hI : Branch c m (Metric.closedBall x₀ r) I) {ν : ℕ}
    (hν : Overlap c m (fun _ : Unit => I) (Metric.closedBall x₀ r) ν) :
    IntegrableOn (defect D.Q I) (Metric.closedBall x₀ r) ∧
      ∫ z in Metric.closedBall x₀ r, defect D.Q I z ≤ ν * ∫ z, theta c D.Q z :=
  by
  set V := Metric.closedBall x₀ r
  set U := Metric.ball x₀ r
  have hUV : U ⊆ V := Metric.ball_subset_closedBall
  have hU : MeasurableSet U := measurableSet_ball
  have hn : ∀ z ∈ U, V ∈ 𝓝 z := fun z hz =>
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hUV
  have hae : V =ᵐ[volume] U :=
    by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 hUV]; simp⟩
    rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume x₀ r
  rw [integrableOn_congr_set_ae hae, setIntegral_congr_set hae]
  set J : ℕ → ℂ → ℂ := fun j => (f c)^[m - j] ∘ I
  have hJr : ∀ j ≤ m, ∀ z ∈ V, (f c)^[j] (J j z) = z := fun j hj z hz =>
    by
    simp only [J, comp_apply]
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, hI.right z hz]
  have dJ : ∀ j, ∀ z ∈ U, HasDerivAt (J j) (deriv (J j) z) z := fun j z hz =>
    ((differentiable_iterate c _ _).comp z
        (hI.hasDerivAt hcrit (hn z hz)).differentiableAt).hasDerivAt
  have hinj : ∀ j ≤ m, InjOn (J j) U := fun j hj x hx y hy h => by
    rw [← hJr j hj x (hUV hx), h, hJr j hj y (hUV hy)]
  have hfd :
    ∀ j,
      ∀ z ∈ U,
        HasFDerivWithinAt (J j)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (J j) z)).restrictScalars ℝ) U z :=
    fun j z hz => ((dJ j z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hθ := D.integral_theta.1
  have hint :
    ∀ j < m, IntegrableOn (fun z => ‖deriv (J j) z‖ ^ 2 * theta c D.Q (J j z)) U :=
    by
    intro j hj
    have :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU (hfd j)
            (hinj j hj.le) (theta c D.Q)).1
        hθ.integrableOn
    simpa only [Cyl.abs_det_smulRight, smul_eq_mul] using this
  have heq :
    ∀ j < m,
      ∫ z in U, ‖deriv (J j) z‖ ^ 2 * theta c D.Q (J j z) =
        ∫ z in J j '' U, theta c D.Q z :=
    by
    intro j hj
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU (hfd j) (hinj j hj.le)]
    simp only [Cyl.abs_det_smulRight, smul_eq_mul]
  have hsum :
    IntegrableOn (fun z => ∑ j ∈ Finset.range m, ‖deriv (J j) z‖ ^ 2 * theta c D.Q (J j z))
      U :=
    integrable_finsetSum _ fun j hj => hint j (Finset.mem_range.1 hj)
  have hle :
    ∀ z ∈ U,
      defect D.Q I z ≤ ∑ j ∈ Finset.range m, ‖deriv (J j) z‖ ^ 2 * theta c D.Q (J j z) :=
    fun z hz => D.defect_le hpole hcrit hI (hn z hz)
  have hmeas : AEStronglyMeasurable (defect D.Q I) (volume.restrict U) :=
    by
    have m1 : AEMeasurable I (volume.restrict U) := (hI.cont.mono hUV).aemeasurable hU
    have m2 : AEMeasurable (pull I D.Q) (volume.restrict U) :=
      (D.measurable_Q.comp_aemeasurable m1).mul
        ((measurable_deriv I).pow_const 2).aemeasurable
    exact
      ((m2.norm.add (D.measurable_Q.aemeasurable.sub m2).norm).sub
          D.measurable_Q.aemeasurable.norm).aestronglyMeasurable
  have hdi : IntegrableOn (defect D.Q I) U :=
    by
    refine hsum.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU] with z hz
    rw [Real.norm_of_nonneg (defect_nonneg _ _ _)]
    exact hle z hz
  refine ⟨hdi, (setIntegral_mono_on hdi hsum hU hle).trans ?_⟩
  rw [integral_finsetSum _ fun j hj => hint j (Finset.mem_range.1 hj),
    Finset.sum_congr rfl fun j hj => heq j (Finset.mem_range.1 hj)]
  refine D.sum_theta_le (fun j hj => ?_) fun z => ?_
  · exact
      hU.image_of_continuousOn_injOn
        (fun z hz => (dJ j z hz).continuousAt.continuousWithinAt) (hinj j hj.le)
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (overlap_indicator hν z)
    refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) z
    refine fun y hy => ⟨_, ⟨(), rfl⟩, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨I x, ⟨x, hUV hx, rfl⟩, rfl⟩

end Levin

open Levin

/-- Equality in the triangle inequality. -/
lemma ratio_of_defect {A q : ℂ} (hq : q ≠ 0) (h : ‖A‖ + ‖q - A‖ - ‖q‖ = 0) :
    A / q = (‖A / q‖ : ℝ) ∧ ‖A / q‖ ≤ 1 :=
  by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  have e : ‖A / q‖ + ‖1 - A / q‖ = 1 :=
    by
    have : 1 - A / q = (q - A) / q := by field_simp
    rw [this, norm_div, norm_div, ← add_div, div_eq_one_iff_eq hq'.ne']; linarith
  have h1 := re_le_norm (A / q)
  have h2 := re_le_norm (1 - A / q)
  rw [sub_re, one_re] at h2
  have h3 : (A / q).re = ‖A / q‖ := by linarith
  refine ⟨?_, by linarith [norm_nonneg (1 - A / q)]⟩
  exact
    Complex.ext (by simpa using h3)
      (by simpa using (Complex.nonneg_iff.1 (Complex.re_eq_norm.1 h3)).2.symm)

/-- A real-valued analytic germ is constant. -/
lemma eventually_const_of_real {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ y in 𝓝 x, (g y).im = 0) : ∀ᶠ y in 𝓝 x, g y = g x := by
  refine hg.eventually_constant_or_nhds_le_map_nhds.resolve_right fun hle => ?_
  have h1 : {w : ℂ | w.im = 0} ∈ 𝓝 (g x) := hle h
  have h2 : Tendsto (fun t : ℝ => g x + t * I) (𝓝[≠] 0) (𝓝 (g x)) := by
    have : Continuous fun t : ℝ => g x + t * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have h3 : (g x).im = 0 := h.self_of_nhds
  have ht : (g x + t * I).im = 0 := ht
  rw [add_im, h3, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
    zero_add] at ht
  exact ht0 ht

/-- The affine invariance of the masses, pointwise. -/
lemma defect_rescale (q : ℂ → ℂ) {a g : ℂ} (ha : a ≠ 0) {N : ℝ} (hN : 0 < N) {It : ℂ → ℂ} {x : ℂ}
    (h : DifferentiableAt ℂ It x) :
    defect (fun x => q (a * x + g) * a ^ 2 / N) It x =
      N⁻¹ * (‖a‖ ^ 2 * defect q (fun z => a * It ((z - g) / a) + g) (a * x + g)) := by
  have hA : (a * x + g - g) / a = x := by field_simp; ring
  have dK : deriv (fun z => a * It ((z - g) / a) + g) (a * x + g) = deriv It x := by
    have h1 : HasDerivAt (fun z : ℂ => (z - g) / a) (1 / a) (a * x + g) :=
      ((hasDerivAt_id' (a * x + g)).sub_const g).div_const a
    have h0 : HasDerivAt It (deriv It x) ((a * x + g - g) / a) := by rw [hA]; exact h.hasDerivAt
    have h3 : HasDerivAt (fun z => It ((z - g) / a)) (deriv It x * (1 / a)) (a * x + g) :=
      HasDerivAt.comp (h₂ := It) (h := fun z : ℂ => (z - g) / a) (a * x + g) h0 h1
    have h2 := (h3.const_mul a).add_const g
    rw [h2.deriv, one_div, mul_comm (deriv It x), ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have p1 : pull It (fun x => q (a * x + g) * a ^ 2 / N) x =
      pull (fun z => a * It ((z - g) / a) + g) q (a * x + g) * (a ^ 2 / N) := by
    simp only [pull, dK, hA]; ring
  have p2 : q (a * x + g) * a ^ 2 / N = q (a * x + g) * (a ^ 2 / N) := by ring
  have p3 : ‖a ^ 2 / (N : ℂ)‖ = N⁻¹ * ‖a‖ ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hN.le]; ring
  simp only [defect]
  rw [p1, p2, ← sub_mul, norm_mul, norm_mul, norm_mul, p3]; ring

lemma image_affine {a : ℂ} (ha : a ≠ 0) (g x₀ : ℂ) (r : ℝ) :
    (fun x => a * x + g) '' Metric.closedBall x₀ r = Metric.closedBall (a * x₀ + g) (‖a‖ * r) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  ext z
  simp only [mem_image, mem_closedBall_iff_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [show a * x + g - (a * x₀ + g) = a * (x - x₀) by ring, norm_mul]
    gcongr
  · intro hz
    refine ⟨(z - g) / a, ?_, by field_simp; ring⟩
    rw [show (z - g) / a - x₀ = (z - (a * x₀ + g)) / a by field_simp; ring, norm_div,
      div_le_iff₀ hn, mul_comm r]
    exact hz

/-- (6.4) in rescaled coordinates. -/
lemma Levin.rescaled {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι) {a g : ℂ} (ha : a ≠ 0)
    {N : ℝ} (hN : 1 ≤ N) {x₀ : ℂ} {r : ℝ} {V' : Set ℂ} (hV' : IsOpen V')
    (hVV : Metric.closedBall x₀ r ⊆ V') {m : ℕ} {It : ℂ → ℂ}
    (hItd : DifferentiableOn ℂ It V') (hbr : ∀ x ∈ V', (f c)^[m] (a * It x + g) = a * x + g)
    (hpole : ∀ i, D.b i ∉ Metric.closedBall (a * x₀ + g) (‖a‖ * r))
    (hcrit : NoCritVal c m (Metric.closedBall (a * x₀ + g) (‖a‖ * r))) {ν : ℕ}
    (hν :
      Overlap c m (fun _ : Unit => fun z => a * It ((z - g) / a) + g)
        (Metric.closedBall (a * x₀ + g) (‖a‖ * r)) ν) :
    IntegrableOn (defect (fun x => D.Q (a * x + g) * a ^ 2 / N) It) (Metric.ball x₀ r) ∧
      ∫ x in Metric.ball x₀ r, defect (fun x => D.Q (a * x + g) * a ^ 2 / N) It x ≤
        ν * ∫ z, theta c D.Q z :=
  by
  have hUV : Metric.ball x₀ r ⊆ Metric.closedBall x₀ r := Metric.ball_subset_closedBall
  have hNn : 0 < N := zero_lt_one.trans_le hN
  have hAi : ∀ x, (a * x + g - g) / a = x := fun x => by field_simp; ring
  have hAV := image_affine ha g x₀ r
  set K : ℂ → ℂ := fun z => a * It ((z - g) / a) + g
  have hKB : Branch c m (Metric.closedBall (a * x₀ + g) (‖a‖ * r)) K :=
    by
    rw [← hAV]
    constructor
    · have h1 :
        ContinuousOn (fun z => (z - g) / a)
          ((fun x => a * x + g) '' Metric.closedBall x₀ r) :=
        by fun_prop
      have h2 :
        MapsTo (fun z => (z - g) / a) ((fun x => a * x + g) '' Metric.closedBall x₀ r) V' :=
        by
        rintro _ ⟨x, hx, rfl⟩
        simp only [hAi]; exact hVV hx
      exact (continuousOn_const.mul (hItd.continuousOn.comp h1 h2)).add continuousOn_const
    · rintro _ ⟨x, hx, rfl⟩
      simp only [K, hAi]; exact hbr x (hVV hx)
  obtain ⟨i1, i2⟩ := D.lemma_6_3_single hpole hcrit hKB hν
  rw [← hAV] at i1 i2
  have hinj : InjOn (fun x => a * x + g) (Metric.closedBall x₀ r) := fun x _ y _ h => by
    simpa [ha] using h
  have hfd :
    ∀ x ∈ Metric.closedBall x₀ r,
      HasFDerivWithinAt (fun x => a * x + g)
        ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)
        (Metric.closedBall x₀ r) x :=
    fun x _ =>
    by
    have : HasDerivAt (fun x => a * x + g) (a * 1) x :=
      ((hasDerivAt_id' x).const_mul a).add_const g
    rw [mul_one] at this
    exact (this.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hVm : MeasurableSet (Metric.closedBall x₀ r) := measurableSet_closedBall
  have hdef :
    ∀ x ∈ Metric.ball x₀ r,
      defect (fun x => D.Q (a * x + g) * a ^ 2 / N) It x =
        N⁻¹ * (‖a‖ ^ 2 * defect D.Q K (a * x + g)) :=
    fun x hx =>
    defect_rescale D.Q ha hNn (hItd.differentiableAt (hV'.mem_nhds (hVV (hUV hx))))
  have i3 :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hVm hfd hinj _).1 i1
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVm hfd hinj] at i2
  simp only [Cyl.abs_det_smulRight, smul_eq_mul] at i2 i3
  have hpos : 0 ≤ ∫ x in Metric.closedBall x₀ r, ‖a‖ ^ 2 * defect D.Q K (a * x + g) :=
    integral_nonneg fun x => mul_nonneg (by positivity) (defect_nonneg _ _ _)
  have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  refine
    ⟨IntegrableOn.congr_fun ((i3.mono_set hUV).const_mul N⁻¹) (fun x hx => (hdef x hx).symm)
        measurableSet_ball,
      ?_⟩
  calc
    ∫ x in Metric.ball x₀ r, defect (fun x => D.Q (a * x + g) * a ^ 2 / N) It x =
        N⁻¹ * ∫ x in Metric.ball x₀ r, ‖a‖ ^ 2 * defect D.Q K (a * x + g) :=
      by rw [setIntegral_congr_fun measurableSet_ball hdef, integral_const_mul]
    _ ≤ N⁻¹ * ∫ x in Metric.closedBall x₀ r, ‖a‖ ^ 2 * defect D.Q K (a * x + g) :=
      by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNn.le)
      exact
        setIntegral_mono_set i3
          (.of_forall fun x => mul_nonneg (by positivity) (defect_nonneg _ _ _))
          (Eventually.of_forall hUV)
    _ ≤ 1 * ∫ x in Metric.closedBall x₀ r, ‖a‖ ^ 2 * defect D.Q K (a * x + g) := by gcongr
    _ ≤ _ := by rw [one_mul]; exact i2

/-- **Lemma 6.5**, `d = 2`. `Ψ_n(x) = α n * x + γ n`; `It n` is the branch on `V'` of the inverse of
`Ψ_n⁻¹ ∘ P^{m n} ∘ Ψ_n`; `J` is its limit, called `I` in the paper. Hypotheses, all of them in the
paper's
statement: `∫ ϑ_n → 0`; the convergence `QTilde_n → Q_*` off the closed discrete set `E`, with
`Q_*` holomorphic
there and not zero (that is the conclusion of `lemma_6_4`; the cycles must be shown to satisfy its
bounds); the
hypotheses of Lemma 6.3 on `Ψ_n(V)` with one `ν`; the convergence `It → J`. Weaker than in the
paper: `J` may
be constant, the `E_n` need not be as in Lemma 6.4, and `It → J` is only locally uniform on `V'`.
`r > 0` is needed: on a one-point disk the conclusion could fail. -/
theorem lemma_6_5 {ι : ℕ → Type} [∀ n, Fintype (ι n)] {c : ℕ → ℂ} (D : ∀ n, Levin (c n) (ι n))
    (hϑ : Tendsto (fun n => ∫ z, theta (c n) (D n).Q z) atTop (𝓝 0))
    {α γ : ℕ → ℂ} (hα : ∀ n, α n ≠ 0) {N : ℕ → ℝ} (hN : ∀ n, 1 ≤ N n)
    {E : Set ℂ} (hE : IsClosed E) (hEd : IsDiscrete E)
    {Qs : ℂ → ℂ} (hQd : DifferentiableOn ℂ Qs Eᶜ) (hQ0 : ∃ x ∉ E, Qs x ≠ 0)
    (hQ : TendstoLocallyUniformlyOn (fun n x => (D n).Q (α n * x + γ n) * α n ^ 2 / N n)
        Qs atTop Eᶜ)
    {x₀ : ℂ} {r : ℝ} (hr : 0 < r) (hVE : Disjoint (Metric.closedBall x₀ r) E)
    {V' : Set ℂ} (hV' : IsOpen V') (hVV : Metric.closedBall x₀ r ⊆ V')
    {m : ℕ → ℕ} {It : ℕ → ℂ → ℂ} (hItd : ∀ n, DifferentiableOn ℂ (It n) V')
    (hbr : ∀ n, ∀ x ∈ V', (f (c n))^[m n] (α n * It n x + γ n) = α n * x + γ n)
    (hpole : ∀ n i, (D n).b i ∉ Metric.closedBall (α n * x₀ + γ n) (‖α n‖ * r))
    (hcrit : ∀ n, NoCritVal (c n) (m n) (Metric.closedBall (α n * x₀ + γ n) (‖α n‖ * r)))
    {ν : ℕ} (hν : ∀ n, Overlap (c n) (m n)
      (fun _ : Unit => fun z => α n * It n ((z - γ n) / α n) + γ n)
      (Metric.closedBall (α n * x₀ + γ n) (‖α n‖ * r)) ν)
    {J : ℂ → ℂ} (hJ : TendstoLocallyUniformlyOn It J atTop V')
    (hJE : Disjoint (J '' Metric.closedBall x₀ r) E) :
    ∃ k ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall x₀ r, pull J Qs x = k * Qs x := by
  set V := Metric.closedBall x₀ r
  set U := Metric.ball x₀ r
  have hUV : U ⊆ V := Metric.ball_subset_closedBall
  have hEo : IsOpen Eᶜ := hE.isOpen_compl
  have hJd : DifferentiableOn ℂ J V' := hJ.differentiableOn (.of_forall hItd) hV'
  have hVE' : ∀ x ∈ V, x ∈ Eᶜ := fun x hx h => disjoint_left.1 hVE hx h
  have hJE' : ∀ x ∈ V, J x ∈ Eᶜ := fun x hx h => disjoint_left.1 hJE ⟨x, hx, rfl⟩ h
  set Qt : ℕ → ℂ → ℂ := fun n x => (D n).Q (α n * x + γ n) * α n ^ 2 / N n
  have key : ∀ n, IntegrableOn (defect (Qt n) (It n)) U ∧
      ∫ x in U, defect (Qt n) (It n) x ≤ ν * ∫ z, theta (c n) (D n).Q z := fun n =>
    (D n).rescaled (hα n) (hN n) hV' hVV (hItd n) (hbr n) (hpole n) (hcrit n) (hν n)
  -- pointwise convergence of the integrands
  have hptw : ∀ x ∈ U, Tendsto (fun n => defect (Qt n) (It n) x) atTop (𝓝 (defect Qs J x)) := by
    intro x hx
    have hx' := hUV hx
    have t1 : Tendsto (fun n => It n x) atTop (𝓝 (J x)) := hJ.tendsto_at (hVV hx')
    have t2 : Tendsto (fun n => deriv (It n) x) atTop (𝓝 (deriv J x)) :=
      (hJ.deriv (.of_forall hItd) hV').tendsto_at (hVV hx')
    have t3 : Tendsto (fun n => Qt n x) atTop (𝓝 (Qs x)) := hQ.tendsto_at (hVE' x hx')
    have t4 : Tendsto (fun n => Qt n (It n x)) atTop (𝓝 (Qs (J x))) := by
      refine hQ.tendsto_comp (hQd.continuousOn _ (hJE' x hx')) (hJE' x hx') ?_
      exact tendsto_nhdsWithin_iff.2 ⟨t1, t1.eventually (hEo.mem_nhds (hJE' x hx'))⟩
    have t5 := t4.mul (t2.pow 2)
    exact (t5.norm.add (t3.sub t5).norm).sub t3.norm
  -- analyticity of the limits on `V`
  have aQ : AnalyticOnNhd ℂ Qs V := fun x hx =>
    (hQd.analyticOnNhd hEo) x (hVE' x hx)
  have aP : AnalyticOnNhd ℂ (pull J Qs) V := fun x hx => by
    have a1 : AnalyticAt ℂ J x := (hJd.analyticOnNhd hV') x (hVV hx)
    have a2 : AnalyticAt ℂ Qs (J x) := (hQd.analyticOnNhd hEo) _ (hJE' x hx)
    exact (a2.comp a1).mul (a1.deriv.pow 2)
  -- the limit defect vanishes
  have hzero : ∀ x ∈ U, defect Qs J x = 0 := by
    have hcont : ContinuousOn (defect Qs J) U := by
      have c1 := aQ.continuousOn.mono hUV
      have c2 := aP.continuousOn.mono hUV
      exact (c2.norm.add (c1.sub c2).norm).sub c1.norm
    have h1 : ∫⁻ x in U, ENNReal.ofReal (defect Qs J x) = 0 := by
      have hF := lintegral_liminf_le' (μ := volume.restrict U) (u := atTop)
        (f := fun n x => ENNReal.ofReal (defect (Qt n) (It n) x))
        fun n => (key n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have e1 : ∫⁻ x in U, liminf (fun n => ENNReal.ofReal (defect (Qt n) (It n) x)) atTop =
          ∫⁻ x in U, ENNReal.ofReal (defect Qs J x) := by
        refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hptw x hx)).liminf_eq
      have e2 : Tendsto (fun n => ∫⁻ x in U, ENNReal.ofReal (defect (Qt n) (It n) x)) atTop (𝓝 0)
          := by
        have l1 : Tendsto (fun n => ENNReal.ofReal (ν * ∫ z, theta (c n) (D n).Q z)) atTop (𝓝 0)
            := by
          have := (ENNReal.continuous_ofReal.tendsto _).comp (hϑ.const_mul (ν : ℝ))
          rwa [mul_zero, ENNReal.ofReal_zero] at this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l1 (fun _ => zero_le)
          fun n => ?_
        change ∫⁻ x in U, ENNReal.ofReal (defect (Qt n) (It n) x) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (key n).1 (.of_forall fun _ => defect_nonneg _ _
            _)]
        exact ENNReal.ofReal_le_ofReal (key n).2
      rw [e1, e2.liminf_eq] at hF
      exact le_antisymm hF zero_le
    have h2 : defect Qs J =ᵐ[volume.restrict U] fun _ => 0 := by
      have hm : AEMeasurable (fun x => ENNReal.ofReal (defect Qs J x)) (volume.restrict U) :=
        (hcont.aemeasurable measurableSet_ball).ennreal_ofReal
      filter_upwards [(lintegral_eq_zero_iff' hm).1 h1] with x hx
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) (defect_nonneg _ _ _)
    exact Measure.eqOn_open_of_ae_eq h2 Metric.isOpen_ball hcont continuousOn_const
  -- a point where the limit does not vanish
  have hU0 : x₀ ∈ U := Metric.mem_ball_self hr
  obtain ⟨x₁, hx₁, hq⟩ : ∃ x₁ ∈ U, Qs x₁ ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := hQ0
    have hcount : E.Countable := (HereditarilyLindelofSpace.isLindelof E).countable_of_isDiscrete
        hEd
    have hconn : IsPreconnected Eᶜ :=
      (hcount.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
    refine hy0 ((hQd.analyticOnNhd hEo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
      (hVE' x₀ (hUV hU0)) ?_ hy)
    filter_upwards [Metric.isOpen_ball.mem_nhds hU0] with x hx using h x hx
  have a1 := aQ x₁ (hUV hx₁)
  have a2 := aP x₁ (hUV hx₁)
  have hreal : ∀ᶠ y in 𝓝 x₁, (pull J Qs y / Qs y).im = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₁, a1.continuousAt.eventually_ne hq] with y hy hy0
    rw [(ratio_of_defect hy0 (hzero y hy)).1, ofReal_im]
  have hconst := eventually_const_of_real (a2.div a1 hq) hreal
  obtain ⟨k1, k2⟩ := ratio_of_defect hq (hzero x₁ hx₁)
  refine ⟨‖pull J Qs x₁ / Qs x₁‖, ⟨norm_nonneg _, k2⟩, ?_⟩
  have aR : AnalyticOnNhd ℂ (fun x => (‖pull J Qs x₁ / Qs x₁‖ : ℂ) * Qs x) V := fun x hx =>
    analyticAt_const.mul (aQ x hx)
  refine aP.eqOn_of_preconnected_of_eventuallyEq aR (convex_closedBall _ _).isPreconnected
    (hUV hx₁) ?_
  filter_upwards [hconst, a1.continuousAt.eventually_ne hq] with y hy hy0
  have : pull J Qs y / Qs y = pull J Qs x₁ / Qs x₁ := hy
  rw [← k1, ← this, div_mul_cancel₀ _ hy0]

/-! ## Lemma 6.4: compactness -/

/-- Constant Taylor coefficient at `0` of the summand with pole `e`. -/
noncomputable def tau0 (e w a : ℂ) : ℂ := w / e ^ 2 - a / e
/-- Linear Taylor coefficient at `0`. -/
noncomputable def tau1 (e w a : ℂ) : ℂ := 2 * w / e ^ 3 - a / e ^ 2
/-- The summand minus its affine Taylor part at `0`. -/
noncomputable def rem (e w a x : ℂ) : ℂ :=
  w / (x - e) ^ 2 + a / (x - e) - (tau0 e w a + tau1 e w a * x)

lemma rem_zero (e x : ℂ) : rem e 0 0 x = 0 := by simp [rem, tau0, tau1]

/-- The remainder is `O_R(|e|^{-3})`. -/
lemma norm_rem_le {e w a x : ℂ} {R C : ℝ} (hR : 0 < R) (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hx : ‖x‖ ≤ R)
    (he : 2 * R ≤ ‖e‖) : ‖rem e w a x‖ ≤ (8 * R + 2 * C * R ^ 2) / ‖e‖ ^ 3 := by
  have hC : 0 ≤ C := (norm_nonneg a).trans ha
  have he0 : 0 < ‖e‖ := by linarith
  have hd : ‖e‖ / 2 ≤ ‖x - e‖ := by
    have := norm_sub_norm_le e x; rw [norm_sub_rev] at this; linarith
  have hd0 : 0 < ‖x - e‖ := by linarith
  have n1 : e ≠ 0 := norm_pos_iff.1 he0
  have n2 : x - e ≠ 0 := norm_pos_iff.1 hd0
  have key : rem e w a x = w * (x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)) +
      a * (x ^ 2 / (e ^ 2 * (x - e))) := by
    unfold rem tau0 tau1; field_simp; ring
  have b1 : ‖x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)‖ ≤ 8 * R / ‖e‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 : ‖3 * e - 2 * x‖ ≤ 4 * ‖e‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]; linarith
    calc ‖x‖ ^ 2 * ‖3 * e - 2 * x‖ / (‖e‖ ^ 3 * ‖x - e‖ ^ 2)
        ≤ R ^ 2 * (4 * ‖e‖) / (‖e‖ ^ 3 * (‖e‖ / 2) ^ 2) := by gcongr
      _ = 8 * R * (2 * R) / (‖e‖ ^ 3 * ‖e‖) := by field_simp; ring
      _ ≤ 8 * R * ‖e‖ / (‖e‖ ^ 3 * ‖e‖) := by gcongr
      _ = 8 * R / ‖e‖ ^ 3 := by field_simp
  have b2 : ‖x ^ 2 / (e ^ 2 * (x - e))‖ ≤ 2 * R ^ 2 / ‖e‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    calc ‖x‖ ^ 2 / (‖e‖ ^ 2 * ‖x - e‖) ≤ R ^ 2 / (‖e‖ ^ 2 * (‖e‖ / 2)) := by gcongr
      _ = 2 * R ^ 2 / ‖e‖ ^ 3 := by field_simp
  rw [key]
  calc _ ≤ ‖w‖ * ‖x ^ 2 * (3 * e - 2 * x) / (e ^ 3 * (x - e) ^ 2)‖ +
        ‖a‖ * ‖x ^ 2 / (e ^ 2 * (x - e))‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ 1 * (8 * R / ‖e‖ ^ 3) + C * (2 * R ^ 2 / ‖e‖ ^ 3) := by gcongr
    _ = _ := by ring

/-- The pair of integer indices of a grid cell in the plane. -/
abbrev Cell := Fin 2 → ℤ

/-- center of a cell of the square grid of mesh `h` -/
noncomputable def ctr (h : ℝ) (k : Cell) : ℂ := ⟨h * k 0, h * k 1⟩

/-- The cell that contains `z`. -/
noncomputable def cell (h : ℝ) (z : ℂ) : Cell := ![round (z.re / h), round (z.im / h)]

lemma cell_zero (h : ℝ) : cell h 0 = 0 := by
  ext i; fin_cases i <;> simp [cell]

lemma norm_ctr_ge {h : ℝ} (hh : 0 < h) (k : Cell) : h * ‖k‖ ≤ ‖ctr h k‖ := by
  have : ∀ i, ‖k i‖ ≤ ‖ctr h k‖ / h := by
    intro i
    rw [le_div_iff₀ hh, mul_comm]
    fin_cases i
    · have := abs_re_le_norm (ctr h k)
      simpa [ctr, abs_mul, abs_of_pos hh, Int.norm_eq_abs] using this
    · have := abs_im_le_norm (ctr h k)
      simpa [ctr, abs_mul, abs_of_pos hh, Int.norm_eq_abs] using this
  have := (pi_norm_le_iff_of_nonneg (by positivity)).2 this
  rw [le_div_iff₀ hh] at this; linarith

lemma abs_sub_round_mul {h : ℝ} (hh : 0 < h) (t : ℝ) : |t - h * round (t / h)| ≤ h / 2 := by
  have h1 := abs_sub_round (t / h)
  have : t - h * round (t / h) = h * (t / h - round (t / h)) := by field_simp
  rw [this, abs_mul, abs_of_pos hh]; nlinarith

lemma dist_ctr_cell {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖z - ctr h (cell h z)‖ ≤ h := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_sub_round_mul hh z.re
  have h2 := abs_sub_round_mul hh z.im
  simp only [ctr, cell, sub_re, sub_im, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma summable_cell : Summable fun k : Cell => 1 / ‖k‖ ^ 3 := by
  have := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  refine this.congr fun k => ?_
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast,
    one_div]

/-- The data attached to a cell: is there a pole, where, and its two coefficients. -/
abbrev Datum := Bool × ℂ × ℂ × ℂ

/-- Admissible families of data. -/
structure Adm (h₀ h C : ℝ) (d : Cell → Datum) : Prop where
  loc : ∀ k, ‖(d k).2.1 - ctr h k‖ ≤ h
  w_le : ∀ k, ‖(d k).2.2.1‖ ≤ 1
  a_le : ∀ k, ‖(d k).2.2.2‖ ≤ C
  none : ∀ k, (d k).1 = false → (d k).2.2.1 = 0 ∧ (d k).2.2.2 = 0
  sep : ∀ k l, k ≠ l → (d k).1 = true → (d l).1 = true → h₀ ≤ ‖(d k).2.1 - (d l).2.1‖
  zero : (d 0).1 = true ∧ (d 0).2.1 = 0

/-- The remainder of the pole in cell `k`; the pole at `0` (cell `0`) is left out. -/
noncomputable def trm (d : Cell → Datum) (k : Cell) (x : ℂ) : ℂ :=
  if k = 0 then 0 else rem (d k).2.1 (d k).2.2.1 (d k).2.2.2 x

/-- The sum of the remainders. -/
noncomputable def S (d : Cell → Datum) (x : ℂ) : ℂ := ∑' k, trm d k x

/-- The pole set encoded by the data. -/
def poles (d : Cell → Datum) : Set ℂ := {z | ∃ k, (d k).1 = true ∧ (d k).2.1 = z}

section
variable {h₀ h C : ℝ} {d : Cell → Datum}

lemma Adm.C_nonneg (A : Adm h₀ h C d) : 0 ≤ C := (norm_nonneg _).trans (A.a_le 0)

lemma Adm.norm_ge (A : Adm h₀ h C d) {k : Cell} (hk : k ≠ 0) (hd : (d k).1 = true) :
    h₀ ≤ ‖(d k).2.1‖ := by
  have := A.sep k 0 hk hd A.zero.1
  rwa [A.zero.2, sub_zero] at this

lemma Adm.norm_loc (A : Adm h₀ h C d) (hh : 0 < h) (k : Cell) : h * ‖k‖ - h ≤ ‖(d k).2.1‖ := by
  have h1 := A.loc k
  have h2 := norm_ctr_ge hh k
  have h3 := norm_sub_norm_le (ctr h k) (d k).2.1
  rw [norm_sub_rev] at h3
  linarith

/-- Uniform bound of the far terms. -/
lemma Adm.trm_le (A : Adm h₀ h C d) (hh : 0 < h) {R : ℝ} (hR : 0 < R) {k : Cell}
    (hk : max 2 (4 * R / h) ≤ ‖k‖) {x : ℂ} (hx : ‖x‖ ≤ R) :
    ‖trm d k x‖ ≤ (8 * R + 2 * C * R ^ 2) * 8 / h ^ 3 * (1 / ‖k‖ ^ 3) :=
  by
  have hC := A.C_nonneg
  have k2 : 2 ≤ ‖k‖ := (le_max_left _ _).trans hk
  have k4 : 4 * R ≤ ‖k‖ * h := (div_le_iff₀ hh).1 ((le_max_right _ _).trans hk)
  have he := A.norm_loc hh k
  have he' : h * ‖k‖ / 2 ≤ ‖(d k).2.1‖ := by nlinarith
  have hk0 : 0 < h * ‖k‖ / 2 := by positivity
  unfold trm
  split_ifs with h0
  · rw [norm_zero]; positivity
  · refine (norm_rem_le hR (A.w_le k) (A.a_le k) hx (by linarith)).trans ?_
    calc
      (8 * R + 2 * C * R ^ 2) / ‖(d k).2.1‖ ^ 3 ≤
          (8 * R + 2 * C * R ^ 2) / (h * ‖k‖ / 2) ^ 3 :=
        by gcongr
      _ = _ := by field_simp; ring

lemma finite_near (M : ℝ) : {k : Cell | ‖k‖ < M}.Finite := by
  have : {k : Cell | ‖k‖ < M} ⊆ Metric.closedBall 0 M := fun k hk => by
    simpa using (show ‖k‖ < M from hk).le
  exact (isCompact_closedBall (0 : Cell) M).finite_of_discrete.subset this

/-- Continuity of one term in the data and the point. -/
lemma tendsto_trm {α : Type*} {l : Filter α} {D : α → Cell → Datum} {y : α → ℂ} {x : ℂ}
    (hh₀ : 0 < h₀) (A : Adm h₀ h C d) (hD : Tendsto D l (𝓝 d)) (hy : Tendsto y l (𝓝 x))
    (hDA : ∀ i, Adm h₀ h C (D i)) (hx : x = 0 ∨ x ∉ poles d) (k : Cell) :
    Tendsto (fun i => trm (D i) k (y i)) l (𝓝 (trm d k x)) := by
  unfold trm
  split_ifs with h0
  · exact tendsto_const_nhds
  have hk : Tendsto (fun i => D i k) l (𝓝 (d k)) := (tendsto_pi_nhds.1 hD) k
  have t1 : Tendsto (fun i => (D i k).1) l (𝓝 (d k).1) := (continuous_fst.tendsto _).comp hk
  have te : Tendsto (fun i => (D i k).2.1) l (𝓝 (d k).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hk
  have tw : Tendsto (fun i => (D i k).2.2.1) l (𝓝 (d k).2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hk
  have ta : Tendsto (fun i => (D i k).2.2.2) l (𝓝 (d k).2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hk
  cases hb : (d k).1
  · have ev : ∀ᶠ i in l, (D i k).1 = false := by
      have := t1.eventually (show {b | b = (d k).1} ∈ 𝓝 (d k).1 from by simp)
      filter_upwards [this] with i hi
      exact hi.trans hb
    rw [(A.none k hb).1, (A.none k hb).2, rem_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ev] with i hi
    rw [((hDA i).none k hi).1, ((hDA i).none k hi).2, rem_zero]
  · have e0 : (d k).2.1 ≠ 0 := norm_pos_iff.1 (hh₀.trans_le (A.norm_ge h0 hb))
    have xe : x - (d k).2.1 ≠ 0 := by
      rcases hx with rfl | hx
      · simpa using e0
      · exact sub_ne_zero.2 fun h => hx ⟨k, hb, h.symm⟩
    have s1 := hy.sub te
    exact ((tw.div (s1.pow 2) (pow_ne_zero 2 xe)).add (ta.div s1 xe)).sub
      (((tw.div (te.pow 2) (pow_ne_zero 2 e0)).sub (ta.div te e0)).add
        ((((tw.const_mul 2).div (te.pow 3) (pow_ne_zero 3 e0)).sub
          (ta.div (te.pow 2) (pow_ne_zero 2 e0))).mul hy))

/-- Continuity of the sum of the remainders in the data and the point. -/
lemma tendsto_S {α : Type*} {l : Filter α} {D : α → Cell → Datum} {y : α → ℂ} {x : ℂ}
    (hh₀ : 0 < h₀) (hh : 0 < h) (A : Adm h₀ h C d) (hD : Tendsto D l (𝓝 d)) (hy : Tendsto y l (𝓝 x))
    (hDA : ∀ i, Adm h₀ h C (D i)) (hx : x = 0 ∨ x ∉ poles d) :
    Tendsto (fun i => S (D i) (y i)) l (𝓝 (S d x)) := by
  classical
  set R := ‖x‖ + 1
  have hR : 0 < R := by positivity
  have hC := A.C_nonneg
  set M := max 2 (4 * R / h)
  set K := (8 * R + 2 * C * R ^ 2) * 8 / h ^ 3
  have hK : 0 ≤ K := by positivity
  have hF := finite_near M
  set bd : Cell → ℝ := fun k => K * (1 / ‖k‖ ^ 3) + if k ∈ hF.toFinset then ‖trm d k x‖ + 1 else 0
  have hsum : Summable bd := (summable_cell.mul_left K).add
    (summable_of_ne_finset_zero (s := hF.toFinset) fun k hk => ite_eq_right hk)
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => tendsto_trm hh₀ A hD hy hDA hx k) ?_
  have ev1 : ∀ᶠ i in l, ‖y i‖ ≤ R := hy.norm.eventually_le_const (by simp [R])
  have ev2 : ∀ᶠ i in l, ∀ k ∈ hF.toFinset, ‖trm (D i) k (y i)‖ ≤ ‖trm d k x‖ + 1 :=
    (Finset.eventually_all _).2 fun k _ =>
      (tendsto_trm hh₀ A hD hy hDA hx k).norm.eventually_le_const (by linarith)
  filter_upwards [ev1, ev2] with i h1 h2 k
  have hp : 0 ≤ K * (1 / ‖k‖ ^ 3) := by positivity
  by_cases hk : k ∈ hF.toFinset
  · simp only [bd, ite_eq_left hk]; linarith [h2 k hk]
  · simp only [bd, ite_eq_right hk, add_zero]
    refine (hDA i).trm_le hh hR ?_ h1
    exact not_lt.1 fun h' => hk (hF.mem_toFinset.2 h')

/-- Local structure of the sum: finitely many explicit terms plus a holomorphic function. -/
lemma S_split (hh : 0 < h) (A : Adm h₀ h C d) {R : ℝ} (hR : 0 < R) :
    ∃ (F : Finset Cell) (G : ℂ → ℂ),
      DifferentiableOn ℂ G (Metric.ball 0 R) ∧
        ∀ x ∈ Metric.ball (0 : ℂ) R, S d x = ∑ k ∈ F, trm d k x + G x :=
  by
  classical
  have hC := A.C_nonneg
  set M := max 2 (4 * R / h)
  set K := (8 * R + 2 * C * R ^ 2) * 8 / h ^ 3
  have hF := finite_near M
  have hs :
    Summable fun k : { k : Cell // k ∉ hF.toFinset } => K * (1 / ‖(k : Cell)‖ ^ 3) :=
    (summable_cell.mul_left K).subtype _
  have hb :
    ∀ (k : { k : Cell // k ∉ hF.toFinset }) (x : ℂ),
      x ∈ Metric.ball (0 : ℂ) R → ‖trm d k x‖ ≤ K * (1 / ‖(k : Cell)‖ ^ 3) :=
    fun k x hx =>
    A.trm_le hh hR (not_lt.1 fun h' => k.property (hF.mem_toFinset.2 h'))
      (by simpa using (mem_ball_zero_iff.1 hx).le)
  have hfar :
    ∀ (k : { k : Cell // k ∉ hF.toFinset }),
      DifferentiableOn ℂ (trm d k) (Metric.ball 0 R) :=
    by
    intro k x hx
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold trm
    split_ifs with h0
    · exact differentiableAt_const _
    · have hk : M ≤ ‖(k : Cell)‖ := not_lt.1 fun h' => k.property (hF.mem_toFinset.2 h')
      have k2 : 2 ≤ ‖(k : Cell)‖ := (le_max_left _ _).trans hk
      have k4 : 4 * R ≤ ‖(k : Cell)‖ * h := (div_le_iff₀ hh).1 ((le_max_right _ _).trans hk)
      have he := A.norm_loc hh k
      have hxR := mem_ball_zero_iff.1 hx
      have : x - (d k).2.1 ≠ 0 := by
        intro h'
        rw [sub_eq_zero] at h'
        rw [← h'] at he
        nlinarith
      unfold rem
      fun_prop (disch := simpa using this)
  refine
    ⟨hF.toFinset, fun x => ∑' k : { k : Cell // k ∉ hF.toFinset }, trm d k x,
      differentiableOn_tsum_of_summable_norm hs hfar Metric.isOpen_ball hb, fun x hx => ?_⟩
  have hsub : Summable fun k : { k : Cell // k ∉ hF.toFinset } => trm d k x :=
    Summable.of_norm_bounded hs fun k => hb k x hx
  have hall : Summable fun k => trm d k x := (Finset.summable_compl_iff hF.toFinset).1 hsub
  exact (hall.sum_add_tsum_subtype_compl hF.toFinset).symm

lemma trm_meromorphicAt (k : Cell) (x : ℂ) : MeromorphicAt (trm d k) x := by
  unfold trm rem; split_ifs <;> fun_prop

lemma trm_differentiableAt {k : Cell} {x : ℂ} (hh₀ : 0 < h₀) (A : Adm h₀ h C d)
    (hx : x = 0 ∨ x ∉ poles d) : DifferentiableAt ℂ (trm d k) x := by
  unfold trm
  split_ifs with h0
  · exact differentiableAt_const _
  cases hb : (d k).1
  · rw [(A.none k hb).1, (A.none k hb).2]
    simp only [rem_zero]; exact differentiableAt_const _
  · have e0 : (d k).2.1 ≠ 0 := norm_pos_iff.1 (hh₀.trans_le (A.norm_ge h0 hb))
    have xe : x - (d k).2.1 ≠ 0 := by
      rcases hx with rfl | hx
      · simpa using e0
      · exact sub_ne_zero.2 fun h => hx ⟨k, hb, h.symm⟩
    unfold rem
    fun_prop (disch := simpa using xe)

lemma S_meromorphicAt (hh : 0 < h) (A : Adm h₀ h C d) (x : ℂ) : MeromorphicAt (S d) x :=
  by
  obtain ⟨F, G, hG, e⟩ := S_split hh A (R := ‖x‖ + 1) (by positivity)
  have hx : Metric.ball (0 : ℂ) (‖x‖ + 1) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simp)
  have m1 : MeromorphicAt (fun x => ∑ k ∈ F, trm d k x + G x) x :=
    by
    refine MeromorphicAt.add ?_ (hG.analyticAt hx).meromorphicAt
    exact MeromorphicAt.fun_sum fun k _ => trm_meromorphicAt k x
  refine m1.congr ?_
  exact
    (eventually_nhdsWithin_of_eventually_nhds
      (by filter_upwards [hx] with y hy using (e y hy).symm))

lemma S_differentiableAt (hh₀ : 0 < h₀) (hh : 0 < h) (A : Adm h₀ h C d) {x : ℂ}
    (hx : x = 0 ∨ x ∉ poles d) : DifferentiableAt ℂ (S d) x :=
  by
  obtain ⟨F, G, hG, e⟩ := S_split hh A (R := ‖x‖ + 1) (by positivity)
  have hx' : Metric.ball (0 : ℂ) (‖x‖ + 1) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simp)
  have m1 : DifferentiableAt ℂ (fun x => ∑ k ∈ F, trm d k x + G x) x :=
    (DifferentiableAt.fun_sum fun k _ => trm_differentiableAt hh₀ A hx).add
      (hG.differentiableAt hx')
  exact m1.congr_of_eventuallyEq (by filter_upwards [hx'] with y hy using e y hy)

lemma poles_sep (A : Adm h₀ h C d) : (poles d).Pairwise fun x y => h₀ ≤ dist x y := by
  rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hne
  rw [dist_eq_norm]
  exact A.sep k l (fun h => hne (by rw [h])) hk hl

end

/--
Convergence of `E_n ∪ {∞}` to `E ∪ {∞}`, in the form used: in every disk each point of one set is
eventually close to a point of the other. -/
def ConvInf (En : ℕ → Set ℂ) (E : Set ℂ) : Prop :=
  ∀ R ε : ℝ,
    0 < ε →
      ∀ᶠ n in atTop,
        (∀ e ∈ En n, ‖e‖ ≤ R → ∃ e' ∈ E, ‖e - e'‖ < ε) ∧
          ∀ e ∈ E, ‖e‖ ≤ R → ∃ e' ∈ En n, ‖e - e'‖ < ε

section encode
variable {h₀ C : ℝ} {E : Finset ℂ} {w a : ℂ → ℂ}

open Classical in
/-- Encoding of a finite pole set by cells. -/
noncomputable def enc (h : ℝ) (E : Finset ℂ) (w a : ℂ → ℂ) (k : Cell) : Datum :=
  if H : ∃ e ∈ E, cell h e = k then (true, H.choose, w H.choose, a H.choose)
  else (false, ctr h k, 0, 0)

lemma cell_inj (hh₀ : 0 < h₀) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → h₀ ≤ ‖e - e'‖) {e e' : ℂ}
    (he : e ∈ E) (he' : e' ∈ E) (h : cell (h₀ / 4) e = cell (h₀ / 4) e') : e = e' := by
  by_contra hne
  have h1 := dist_ctr_cell (by positivity : 0 < h₀ / 4) e
  have h2 := dist_ctr_cell (by positivity : 0 < h₀ / 4) e'
  rw [← h, norm_sub_rev] at h2
  have h3 := hsep e he e' he' hne
  have h4 := norm_sub_le_norm_sub_add_norm_sub e (ctr (h₀ / 4) (cell (h₀ / 4) e)) e'
  linarith

lemma enc_cell (hh₀ : 0 < h₀) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → h₀ ≤ ‖e - e'‖) {e : ℂ}
    (he : e ∈ E) : enc (h₀ / 4) E w a (cell (h₀ / 4) e) = (true, e, w e, a e) := by
  have H : ∃ e' ∈ E, cell (h₀ / 4) e' = cell (h₀ / 4) e := ⟨e, he, rfl⟩
  have : H.choose = e := cell_inj hh₀ hsep H.choose_spec.1 he H.choose_spec.2
  rw [enc, dite_eq_left H, this]

lemma enc_cases (h : ℝ) (k : Cell) : (∃ e ∈ E, cell h e = k ∧ enc h E w a k = (true, e, w e, a e)) ∨
    enc h E w a k = (false, ctr h k, 0, 0) := by
  unfold enc
  split_ifs with H
  · exact Or.inl ⟨H.choose, H.choose_spec.1, H.choose_spec.2, rfl⟩
  · exact Or.inr rfl

lemma enc_adm (hh₀ : 0 < h₀) (h0 : (0 : ℂ) ∈ E)
    (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → h₀ ≤ ‖e - e'‖) (hw : ∀ e ∈ E, ‖w e‖ ≤ 1)
    (ha : ∀ e ∈ E, ‖a e‖ ≤ C) : Adm h₀ (h₀ / 4) C (enc (h₀ / 4) E w a) :=
  by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0 h0)
  constructor
  · intro k
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
      rw [h]
    · rw [← hk]; exact dist_ctr_cell (by positivity) e
    · simp only [sub_self, norm_zero]
      positivity
  · intro k
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
      rw [h]
    · exact hw e he
    · simp
  · intro k
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
      rw [h]
    · exact ha e he
    · simpa using hC
  · intro k
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
        rw [h] <;>
      simp
  · intro k l hkl
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
          rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) l with ⟨e', he', hl, h'⟩ |
            h' <;>
        rw [h, h'] <;>
      simp only [Bool.false_eq_true, false_imp_iff, imp_true_iff]
    exact fun _ _ => hsep e he e' he' fun h => hkl (by rw [← hk, ← hl, h])
  · have := enc_cell (w := w) (a := a) hh₀ hsep h0
    rw [cell_zero] at this
    rw [this]; exact ⟨rfl, rfl⟩

lemma enc_poles (hh₀ : 0 < h₀) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → h₀ ≤ ‖e - e'‖) :
    poles (enc (h₀ / 4) E w a) = E := by
  ext z
  constructor
  · rintro ⟨k, h1, h2⟩
    rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk, h⟩ | h <;>
      rw [h] at h1 h2
    · rw [← h2]; exact he
    · simp at h1
  · intro hz
    exact ⟨_, by rw [enc_cell hh₀ hsep hz], by rw [enc_cell hh₀ hsep hz]⟩

/-- The differential in terms of the encoding. -/
lemma sum_eq_S (hh₀ : 0 < h₀) (h0 : (0 : ℂ) ∈ E)
    (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → h₀ ≤ ‖e - e'‖) (x : ℂ) :
    ∑ e ∈ E, (w e / (x - e) ^ 2 + a e / (x - e)) =
      w 0 / x ^ 2 + a 0 / x + S (enc (h₀ / 4) E w a) x +
          ∑ e ∈ E.erase 0, tau0 e (w e) (a e) +
        (∑ e ∈ E.erase 0, tau1 e (w e) (a e)) * x :=
  by
  classical
  have hinj :
    ∀ e ∈ E.erase 0, ∀ e' ∈ E.erase 0, cell (h₀ / 4) e = cell (h₀ / 4) e' → e = e' :=
    fun e he e' he' h =>
    cell_inj hh₀ hsep (Finset.mem_of_mem_erase he) (Finset.mem_of_mem_erase he') h
  have hS : S (enc (h₀ / 4) E w a) x = ∑ e ∈ E.erase 0, rem e (w e) (a e) x :=
    by
    rw [S, tsum_eq_sum (s := (E.erase 0).image (cell (h₀ / 4))), Finset.sum_image hinj]
    · refine Finset.sum_congr rfl fun e he => ?_
      have he' := Finset.mem_of_mem_erase he
      have : cell (h₀ / 4) e ≠ 0 := fun h =>
        Finset.ne_of_mem_erase he (cell_inj hh₀ hsep he' h0 (by rw [h, cell_zero]))
      rw [trm, ite_eq_right this, enc_cell hh₀ hsep he']
    · intro k hk
      unfold trm
      split_ifs with hk0
      · rfl
      rcases enc_cases (E := E) (w := w) (a := a) (h₀ / 4) k with ⟨e, he, hk', h⟩ | h
      · refine absurd (Finset.mem_image.2 ⟨e, Finset.mem_erase.2 ⟨?_, he⟩, hk'⟩) hk
        rintro rfl; exact hk0 (by rw [← hk', cell_zero])
      · rw [h]; exact rem_zero _ _
  have e1 :
    ∑ e ∈ E.erase 0, (w e / (x - e) ^ 2 + a e / (x - e)) =
      ∑ e ∈ E.erase 0, rem e (w e) (a e) x + ∑ e ∈ E.erase 0, tau0 e (w e) (a e) +
        (∑ e ∈ E.erase 0, tau1 e (w e) (a e)) * x :=
    by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold rem; ring
  rw [hS, ← Finset.add_sum_erase E _ h0, e1, sub_zero]
  ring

end encode

/-- Limits of admissible data are admissible. -/
lemma Adm.limit {h₀ h C : ℝ} {D : ℕ → Cell → Datum} {d : Cell → Datum} (hD : Tendsto D atTop (𝓝 d))
    (hA : ∀ n, Adm h₀ h C (D n)) : Adm h₀ h C d := by
  have hk : ∀ k, Tendsto (fun i => D i k) atTop (𝓝 (d k)) := tendsto_pi_nhds.1 hD
  have te : ∀ k, Tendsto (fun i => (D i k).2.1) atTop (𝓝 (d k).2.1) := fun k =>
    ((continuous_fst.comp continuous_snd).tendsto _).comp (hk k)
  have tw : ∀ k, Tendsto (fun i => (D i k).2.2.1) atTop (𝓝 (d k).2.2.1) := fun k =>
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (hk k)
  have ta : ∀ k, Tendsto (fun i => (D i k).2.2.2) atTop (𝓝 (d k).2.2.2) := fun k =>
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (hk k)
  have tb : ∀ k, ∀ᶠ i in atTop, (D i k).1 = (d k).1 := fun k =>
    ((continuous_fst.tendsto _).comp (hk k)).eventually
      (show {b | b = (d k).1} ∈ 𝓝 (d k).1 from by simp)
  constructor
  · exact fun k => le_of_tendsto ((te k).sub_const _).norm (.of_forall fun n => (hA n).loc k)
  · exact fun k => le_of_tendsto (tw k).norm (.of_forall fun n => (hA n).w_le k)
  · exact fun k => le_of_tendsto (ta k).norm (.of_forall fun n => (hA n).a_le k)
  · intro k h
    have ev : ∀ᶠ i in atTop, (D i k).2.2.1 = 0 ∧ (D i k).2.2.2 = 0 := by
      filter_upwards [tb k] with i hi using (hA i).none k (hi.trans h)
    exact ⟨tendsto_nhds_unique_of_eventuallyEq (tw k) tendsto_const_nhds (ev.mono fun _ h => h.1),
      tendsto_nhds_unique_of_eventuallyEq (ta k) tendsto_const_nhds (ev.mono fun _ h => h.2)⟩
  · intro k l hkl h1 h2
    refine ge_of_tendsto ((te k).sub (te l)).norm ?_
    filter_upwards [tb k, tb l] with i hi hi' using (hA i).sep k l hkl (hi.trans h1) (hi'.trans h2)
  · obtain ⟨i, hi⟩ := (tb 0).exists
    refine ⟨hi.symm.trans (hA i).zero.1, ?_⟩
    exact tendsto_nhds_unique (te 0) (tendsto_const_nhds.congr fun n => ((hA n).zero.2).symm)

/-- Convergence of data gives convergence of pole sets. -/
lemma convInf_poles {h₀ h C : ℝ} (hh : 0 < h) {D : ℕ → Cell → Datum} {d : Cell → Datum}
    (hD : Tendsto D atTop (𝓝 d)) (hA : ∀ n, Adm h₀ h C (D n)) (A : Adm h₀ h C d) :
    ConvInf (fun n => poles (D n)) (poles d) :=
  by
  intro R ε hε
  have hk : ∀ k, Tendsto (fun i => D i k) atTop (𝓝 (d k)) := tendsto_pi_nhds.1 hD
  have hF := finite_near ((R + h) / h + 1)
  have near :
    ∀ {d' : Cell → Datum}, Adm h₀ h C d' → ∀ k, ‖(d' k).2.1‖ ≤ R → k ∈ hF.toFinset :=
    by
    intro d' A' k hk
    have := A'.norm_loc hh k
    rw [hF.mem_toFinset]
    have h2 : ‖k‖ ≤ (R + h) / h := by rw [le_div_iff₀ hh]; linarith
    exact h2.trans_lt (lt_add_one _)
  have ev :
    ∀ᶠ n in atTop, ∀ k ∈ hF.toFinset, (D n k).1 = (d k).1 ∧ ‖(D n k).2.1 - (d k).2.1‖ < ε :=
    by
    refine (Finset.eventually_all _).2 fun k _ => ?_
    refine
      (((continuous_fst.tendsto _).comp (hk k)).eventually
            (show {b | b = (d k).1} ∈ 𝓝 (d k).1 from by simp)).and
        ?_
    have te : Tendsto (fun i => (D i k).2.1) atTop (𝓝 (d k).2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp (hk k)
    have := (te.sub_const (d k).2.1).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const hε
  filter_upwards [ev] with n hn
  constructor
  · rintro _ ⟨k, h1, rfl⟩ hR
    have := hn k (near (hA n) k hR)
    exact ⟨_, ⟨k, this.1.symm.trans h1, rfl⟩, this.2⟩
  · rintro _ ⟨k, h1, rfl⟩ hR
    have := hn k (near A k hR)
    exact ⟨_, ⟨k, this.1.trans h1, rfl⟩, by rw [norm_sub_rev]; exact this.2⟩

/-- Extraction: the data, `1/N` and two bounded numbers converge along a subsequence. -/
lemma extract {h₀ h C : ℝ} {D : ℕ → Cell → Datum} (hA : ∀ n, Adm h₀ h C (D n)) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) {u v : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1)
    (hv : ∀ n, ‖v n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        ∃ d t' u' v',
          Tendsto (D ∘ φ) atTop (𝓝 d) ∧
            Tendsto (t ∘ φ) atTop (𝓝 t') ∧
              Tendsto (u ∘ φ) atTop (𝓝 u') ∧ Tendsto (v ∘ φ) atTop (𝓝 v') :=
  by
  set K : Set (Cell → Datum) :=
    Set.pi univ fun k =>
      univ ×ˢ
        (Metric.closedBall (ctr h k) h ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 C))
  have hK : IsCompact K :=
    isCompact_univ_pi fun k =>
      isCompact_univ.prod
        ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hK2 :=
    hK.prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)))
  obtain ⟨⟨d, t', u', v'⟩, -, φ, hφ, hl⟩ :=
    hK2.tendsto_subseq (x := fun n => (D n, t n, u n, v n)) fun n =>
      ⟨fun k _ =>
        ⟨mem_univ _, mem_closedBall_iff_norm.2 ((hA n).loc k),
          mem_closedBall_zero_iff.2 ((hA n).w_le k),
          mem_closedBall_zero_iff.2 ((hA n).a_le k)⟩,
        ht n, mem_closedBall_zero_iff.2 (hu n), mem_closedBall_zero_iff.2 (hv n)⟩
  exact
    ⟨φ, hφ, d, t', u', v', (continuous_fst.tendsto _).comp hl,
      ((continuous_fst.comp continuous_snd).tendsto _).comp hl,
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hl,
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hl⟩

/-- **Lemma 6.4**, with no hypotheses beyond the paper's (`C ≥ 1` is not needed). `N` and the
convergent
sequences are indexed after the extraction `φ`. Convergence of `E_n ∪ {∞}` is `ConvInf`;
`ConvInf.hausdorff`
gives the Hausdorff convergence on the sphere from it. `Q_*` is not zero off `E`. "Double pole" is
`meromorphicOrderAt = -2`. -/
theorem lemma_6_4 {h₀ C : ℝ} (hh₀ : 0 < h₀) {E : ℕ → Finset ℂ} {w a : ℕ → ℂ → ℂ}
    (h0 : ∀ n, (0 : ℂ) ∈ E n) (hsep : ∀ n, ∀ e ∈ E n, ∀ e' ∈ E n, e ≠ e' → h₀ ≤ ‖e - e'‖)
    (hw0 : ∀ n, w n 0 = 1) (hw : ∀ n, ∀ e ∈ E n, ‖w n e‖ ≤ 1) (ha : ∀ n, ∀ e ∈ E n, ‖a n e‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ N : ℕ → ℝ, (∀ n, 1 ≤ N n) ∧ ∃ Es : Set ℂ,
      IsClosed Es ∧ IsDiscrete Es ∧ ConvInf (fun n => (E (φ n) : Set ℂ)) Es ∧ ∃ Qs : ℂ → ℂ,
      (∀ x, MeromorphicAt Qs x) ∧ DifferentiableOn ℂ Qs Esᶜ ∧ (∃ x ∉ Es, Qs x ≠ 0) ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) (x : ℂ) => (∑ e ∈ E (φ n), (w (φ n) e / (x - e) ^ 2 +
        a (φ n) e / (x - e))) / (N n : ℂ)) Qs atTop Esᶜ ∧
      ((BddAbove (range N) ∧ meromorphicOrderAt Qs 0 = (-2 : ℤ)) ∨
        (Tendsto N atTop atTop ∧ ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ x, Qs x = A + B * x)) := by
  set h := h₀ / 4
  have hh : 0 < h := by positivity
  set D : ℕ → Cell → Datum := fun n => enc h (E n) (w n) (a n)
  have hDA : ∀ n, Adm h₀ h C (D n) := fun n => enc_adm hh₀ (h0 n) (hsep n) (hw n) (ha n)
  set T0 : ℕ → ℂ := fun n => ∑ e ∈ (E n).erase 0, tau0 e (w n e) (a n e)
  set T1 : ℕ → ℂ := fun n => ∑ e ∈ (E n).erase 0, tau1 e (w n e) (a n e)
  set N₀ : ℕ → ℝ := fun n => max 1 (max ‖T0 n‖ ‖T1 n‖)
  have hN1 : ∀ n, 1 ≤ N₀ n := fun n => le_max_left _ _
  have hN0 : ∀ n, 0 < N₀ n := fun n => zero_lt_one.trans_le (hN1 n)
  have nN : ∀ n (z : ℂ), ‖z / (N₀ n : ℂ)‖ = ‖z‖ / N₀ n := fun n z => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hN0 n).le]
  obtain ⟨φ, hφ, d, ν, A, B, lD, lν, lA, lB⟩ := extract hDA (t := fun n => (N₀ n)⁻¹)
    (fun n => ⟨(inv_pos.2 (hN0 n)).le, inv_le_one_of_one_le₀ (hN1 n)⟩)
    (u := fun n => T0 n / N₀ n) (v := fun n => T1 n / N₀ n)
    (fun n => by rw [nN, div_le_one (hN0 n)]; exact (le_max_left _ _).trans (le_max_right _ _))
    (fun n => by rw [nN, div_le_one (hN0 n)]; exact (le_max_right _ _).trans (le_max_right _ _))
  have hAd : Adm h₀ h C d := Adm.limit lD fun n => hDA _
  set a₀ : ℂ := (d 0).2.2.2
  have la : Tendsto (fun n => a (φ n) 0) atTop (𝓝 a₀) := by
    have l1 : Tendsto (fun n => (D (φ n) 0).2.2.2) atTop (𝓝 a₀) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp
        ((tendsto_pi_nhds.1 lD) 0)
    refine l1.congr fun n => ?_
    have := enc_cell (w := w (φ n)) (a := a (φ n)) hh₀ (hsep (φ n)) (h0 (φ n))
    rw [cell_zero] at this
    simp only [D, h]; rw [this]
  set Qs : ℂ → ℂ := fun x => ν * (1 / x ^ 2 + a₀ / x + S d x) + (A + B * x)
  have hzero : (0 : ℂ) ∈ poles d := ⟨0, hAd.zero.1, hAd.zero.2⟩
  have hcl : IsClosed (poles d) := Metric.isClosed_of_pairwise_le_dist hh₀ (poles_sep hAd)
  have hdis : IsDiscrete (poles d) := ⟨DiscreteTopology.of_forall_le_dist hh₀ fun x y hxy =>
    poles_sep hAd x.property y.property fun h => hxy (Subtype.ext h)⟩
  have hcount : (poles d).Countable := (HereditarilyLindelofSpace.isLindelof
      _).countable_of_isDiscrete hdis
  have hNc : ∀ n, ((N₀ (φ n) : ℂ))⁻¹ = (((N₀ (φ n))⁻¹ : ℝ) : ℂ) := fun n => by push_cast; rfl
  have lνC : Tendsto (fun n => ((N₀ (φ n) : ℂ))⁻¹) atTop (𝓝 (ν : ℂ)) := by
    simp_rw [hNc]; exact (continuous_ofReal.tendsto _).comp lν
  have hdiff : DifferentiableOn ℂ Qs (poles d)ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (h ▸ hzero)
    have := S_differentiableAt hh₀ hh hAd (Or.inr hx)
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [Qs]
    fun_prop (disch := simpa using hx0)
  have hS0 : AnalyticAt ℂ (S d) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hh₀] with x hx
    refine S_differentiableAt hh₀ hh hAd (or_iff_not_imp_left.2 fun h hx' => ?_)
    have := poles_sep hAd hx' hzero h
    exact absurd hx (not_lt.2 this)
  -- the limit does not vanish, and the dichotomy
  have hmain : (∃ x ∉ poles d, Qs x ≠ 0) ∧
      ((BddAbove (range (N₀ ∘ φ)) ∧ meromorphicOrderAt Qs 0 = (-2 : ℤ)) ∨
        (Tendsto (N₀ ∘ φ) atTop atTop ∧ ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ x, Qs x = A + B * x)) := by
    have hν0 : 0 ≤ ν := ge_of_tendsto lν (.of_forall fun n => (inv_pos.2 (hN0 _)).le)
    rcases hν0.eq_or_lt with hν | hν
    · -- `N → ∞`
      have hNt : Tendsto (N₀ ∘ φ) atTop atTop := by
        have l1 : Tendsto (fun n => (N₀ (φ n))⁻¹) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨by rw [hν]; exact lν, .of_forall fun n => inv_pos.2 (hN0 _)⟩
        have := tendsto_inv_nhdsGT_zero.comp l1
        refine this.congr fun n => ?_
        simp
      have hAB : max ‖A‖ ‖B‖ = 1 := by
        refine tendsto_nhds_unique (lA.norm.max lB.norm) (tendsto_const_nhds.congr' ?_)
        filter_upwards [hNt.eventually_gt_atTop 1] with n hn
        have hn : 1 < N₀ (φ n) := hn
        have e : N₀ (φ n) = max ‖T0 (φ n)‖ ‖T1 (φ n)‖ := by
          rcases max_choice 1 (max ‖T0 (φ n)‖ ‖T1 (φ n)‖) with h | h
          · exact absurd h hn.ne'
          · exact h
        simp only [comp_apply]
        rw [nN, nN, max_div_div_right (hN0 _).le, ← e, div_self (hN0 _).ne']
      have hAB' : A ≠ 0 ∨ B ≠ 0 := by
        by_contra! h
        rw [h.1, h.2] at hAB; simp at hAB
      have hQ : ∀ x, Qs x = A + B * x := fun x => by simp [Qs, ← hν]
      refine ⟨?_, Or.inr ⟨hNt, A, B, hAB', hQ⟩⟩
      have hc2 : (poles d ∪ {-A / B}).Countable := hcount.union (countable_singleton _)
      obtain ⟨x, hx⟩ : (poles d ∪ {-A / B})ᶜ.Nonempty :=
        (hc2.isPathConnected_compl_of_one_lt_rank (by simp)).nonempty
      simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
      refine ⟨x, hx.1, ?_⟩
      rw [hQ]
      intro h
      by_cases hB : B = 0
      · rw [hB, zero_mul, add_zero] at h
        rcases hAB' with h' | h'
        exacts [h' h, h' hB]
      · exact hx.2 (by rw [eq_div_iff hB]; linear_combination h)
    · -- `N` bounded
      have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
      set g : ℂ → ℂ := fun x => ν * (1 + a₀ * x + x ^ 2 * S d x) + x ^ 2 * (A + B * x)
      have hg : AnalyticAt ℂ g 0 := by simp only [g]; fun_prop
      have hg0 : g 0 ≠ 0 := by simpa [g] using hνC
      have hev : ∀ x, x ≠ 0 → Qs x = (x - 0) ^ (-2 : ℤ) • g x := fun x hx => by
        have : (x - 0) ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by rw [sub_zero, zpow_neg]; rfl
        rw [this, smul_eq_mul]; simp only [Qs, g]; field_simp
      have hmer : MeromorphicAt Qs 0 := by
        have := S_meromorphicAt hh hAd 0
        simp only [Qs]; fun_prop
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · have e1 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x ≠ 0 :=
          eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0)
        have e2 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ Metric.ball (0 : ℂ) h₀ :=
          eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hh₀)
        obtain ⟨x, h1, h2, h3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
        have h3 : x ≠ 0 := h3
        refine ⟨x, fun hx => ?_, ?_⟩
        · exact absurd h2 (not_lt.2 (poles_sep hAd hx hzero h3))
        · rw [hev x h3]
          exact smul_ne_zero (zpow_ne_zero _ (by simpa using h3)) h1
      · have : Tendsto (N₀ ∘ φ) atTop (𝓝 ν⁻¹) := (lν.inv₀ hν.ne').congr fun n => by simp
        exact this.bddAbove_range
      · exact (meromorphicOrderAt_eq_int_iff hmer).2
          ⟨g, hg, hg0, eventually_nhdsWithin_of_forall fun x hx => hev x hx⟩
  refine ⟨φ, hφ, N₀ ∘ φ, fun n => hN1 _, poles d, hcl, hdis, ?_, Qs, ?_, hdiff, hmain.1, ?_,
      hmain.2⟩
  · have := convInf_poles hh lD (fun n => hDA (φ n)) hAd
    have e : (fun n => (E (φ n) : Set ℂ)) = fun n => poles ((D ∘ φ) n) :=
      funext fun n => (enc_poles hh₀ (hsep (φ n))).symm
    rw [e]; exact this
  · intro x
    have := S_meromorphicAt hh hAd x
    simp only [Qs]; fun_prop
  · rw [hcl.isOpen_compl.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (h ▸ hzero)
    have ty : Tendsto (fun y : ℕ × ℂ => y.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have tn : Tendsto (fun y : ℕ × ℂ => y.1) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
    have t1 : Tendsto (fun y : ℕ × ℂ => Qs y.2) (atTop ×ˢ 𝓝 x) (𝓝 (Qs x)) :=
      ((hdiff.differentiableAt (hcl.isOpen_compl.mem_nhds hx)).continuousAt.tendsto).comp ty
    have tS : Tendsto (fun y : ℕ × ℂ => S (D (φ y.1)) y.2) (atTop ×ˢ 𝓝 x) (𝓝 (S d x)) :=
      tendsto_S hh₀ hh hAd (lD.comp tn) ty (fun i => hDA _) (Or.inr hx)
    have t2 : Tendsto (fun y : ℕ × ℂ => ((N₀ (φ y.1) : ℂ))⁻¹ * (1 / y.2 ^ 2 + a (φ y.1) 0 / y.2 +
        S (D (φ y.1)) y.2) + (T0 (φ y.1) / N₀ (φ y.1) + T1 (φ y.1) / N₀ (φ y.1) * y.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (Qs x)) :=
      ((lνC.comp tn).mul (((tendsto_const_nhds.div (ty.pow 2) (pow_ne_zero 2 hx0)).add
        ((la.comp tn).div ty hx0)).add tS)).add ((lA.comp tn).add ((lB.comp tn).mul ty))
    have t3 := (t1.prodMk_nhds t2).mono_right (nhds_le_uniformity (Qs x))
    refine t3.congr fun y => ?_
    refine Prod.ext rfl ?_
    simp only [comp_apply]
    rw [sum_eq_S hh₀ (h0 _) (hsep _), hw0]
    simp only [T0, T1, D, h, div_eq_mul_inv]
    ring

/-! ## Link between 6.2 and 6.4, and instances -/

/--
A rescaled Levin differential has the form required by Lemma 6.4: poles `(b i - g) / s`, double
coefficients `β i`, simple coefficients `β i * (s * a i)`. -/
lemma Levin.rescale_eq {c : ℂ} {ι : Type} [Fintype ι] (D : Levin c ι) {s : ℂ} (hs : s ≠ 0)
    (g x : ℂ) :
    D.Q (s * x + g) * s ^ 2 =
      ∑ i,
        (D.β i / (x - (D.b i - g) / s) ^ 2 + D.β i * (s * D.a i) / (x - (D.b i - g) / s)) :=
  by
  rw [Levin.Q, pf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : s * x + g - D.b i = s * (x - (D.b i - g) / s) := by field_simp; ring
  rw [e]
  by_cases h : x - (D.b i - g) / s = 0
  · simp [h]
  · field_simp

end MLC.Quad
