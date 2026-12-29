/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwentyFinal
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The sharp width drop at `C_* = 1019 / 250`

This file proves the first-row height drop in `paper/paper.tex` and the uniform width
test in `paper/paper.tex`, and draws the consequence for
minimum-height maximizers.

## The height drop

Write `λ = (q, β)` with `β` of height `r ≥ 1`, width `b ≤ q`, `q ≥ r + 1`, and `|β| = t`. With
`e = e_β e_q` and `F_z = ∑_k C(t,k) q^{\underline k} / z^{\overline k} E_k`, the Pieri evaluation
(`Lieb.sum_pieriCoeff_eq_pieriEval`) turns the immanant inequality into the positivity of
`⟨X, e (F_r - F_{-q}) e X⟩` on product tensors `X`. The proof follows `paper/paper.tex`:

* **matchings**: `⟨x ⊗ w, F_z (x ⊗ w)⟩ z^{\overline q} = Φ_z(x)`, a weighted sum of matching
  values `mVal` over partial injections, linked to `matchingSum`, `jmProd` and the
  Gelfand–Tsetlin content eigenvalues (`mPhi_eq_sum_eigenW`);
* **reduction to the span of the short vectors**: after a Gram–Schmidt rotation the short vectors
  live in `ℂ^q`; the long tensor splits by the set of slots with high colours, and each slice is
  `γ`-isotypic in `(ℂ^q)^{⊗ s}` with `γ ⊆ β` by iterated branching (`r1_nonneg`);
* **the Hodge duality** in dimension `q`: the partially transposed swap is an antisymmetrizer, so
  `(q-1)!^s Φ_z(a) = (-1)^q Φ_{1-z-s-q}(ã)` for the Hodge dual `ã` (`mPhi_hodge`), and `ã` is
  `γ^c`-isotypic, `γ^c` the complement of `γ` in the `q × s` rectangle, by the Schur-polynomial
  identity `s_γ(x') = s_{γ^c}(x)` (`centralProj_mulVec_dualTN`);
* **the worst even strip**: on each Pieri summand of the dual the eigenvalue of
  `F_r - F_{-q}` is nonnegative, by the sorted-column bound and the log-convexity of the ratios
  `R_i` (`strip_ineq`).

## The width test

`1019 r ≤ 250 q` implies the binomial test, by monotonicity in `b`, log-convexity, telescoping
bounds for `x log x`, the monotonicity of `f(a)` and
`1269^1269 · 2^2038 · 2288^2288 < 250^250 · 3307^3307`.

## Main results

* `Lieb.firstRow_height_drop_of_binomial_test`: the height drop under the binomial criterion
  in `paper/paper.tex`.
* `Lieb.binomial_test_of_sharp_width`: `1019 r ≤ 250 q` implies the binomial condition.
* `Lieb.sharp_width_drop_immanant_le`: the height drop at `C_* = 1019 / 250`.
* `Lieb.width_lt_sharp_of_minHeight_maximizer`: a minimum-height maximizer beating the permanent
  has `250 q < 1019 (h - 1)`.
-/

public section

open Equiv MonoidAlgebra Finset Matrix MvPolynomial

namespace Lieb

namespace SWD

section BinomialTest

open Real Finset

/-- `T(x) = x log x`. -/
@[expose] noncomputable def xlx (x : ℝ) : ℝ := x * Real.log x

theorem xlx_zero : xlx 0 = 0 := by simp [xlx]

/-- `log y + 1 ≤ T(y + 1) - T(y)` for `y > 0`. -/
theorem log_add_one_le_xlx_succ_sub {y : ℝ} (hy : 0 < y) :
    Real.log y + 1 ≤ xlx (y + 1) - xlx y := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < (y + 1) / y by positivity)
  rw [Real.log_div (by positivity) hy.ne'] at h
  have e : (1 - ((y + 1) / y)⁻¹) = 1 / (y + 1) := by field_simp; ring
  rw [e] at h
  have h2 : 1 ≤ (y + 1) * (Real.log (y + 1) - Real.log y) := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ y + 1)
    rwa [mul_one_div_cancel (by positivity)] at this
  unfold xlx
  nlinarith [h2]

/-- `T(y) - T(y - 1) ≤ log y + 1` for `y ≥ 1`. -/
theorem xlx_sub_xlx_pred_le {y : ℝ} (hy : 1 ≤ y) :
    xlx y - xlx (y - 1) ≤ Real.log y + 1 := by
  unfold xlx
  rcases eq_or_lt_of_le hy with h | h
  · subst h; simp
  · have hy1 : 0 < y - 1 := by linarith
    have hl := Real.log_le_sub_one_of_pos (show 0 < y / (y - 1) by positivity)
    rw [Real.log_div (by positivity) hy1.ne'] at hl
    have e : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
    rw [e] at hl
    have h2 : (y - 1) * (Real.log y - Real.log (y - 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hl hy1.le
      rwa [mul_one_div_cancel hy1.ne'] at this
    nlinarith [h2]

/-- `∑_{j < m} log (c + j) ≤ T(c + m) - T(c) - m` for `c > 0`. -/
theorem sum_log_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∑ j ∈ range m, Real.log (c + j) ≤ xlx (c + m) - xlx c - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := log_add_one_le_xlx_succ_sub (show 0 < c + m by positivity)
    push_cast
    rw [show c + ((m : ℝ) + 1) = c + m + 1 by ring]
    linarith

/-- `T(c + m) - T(c) - m ≤ ∑_{j < m} log (c + 1 + j)` for `c ≥ 0`. -/
theorem le_sum_log {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    xlx (c + m) - xlx c - m ≤ ∑ j ∈ range m, Real.log (c + 1 + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := xlx_sub_xlx_pred_le (show 1 ≤ c + m + 1 by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith)
    push_cast
    rw [show c + m + 1 - 1 = c + m by ring] at h
    rw [show c + ((m : ℝ) + 1) = c + m + 1 by ring, show c + 1 + (m : ℝ) = c + m + 1 by ring]
    linarith

theorem hasDerivAt_xlx_add (c : ℝ) {x : ℝ} (hx : 0 < c + x) :
    HasDerivAt (fun x => xlx (c + x)) (Real.log (c + x) + 1) x := by
  have h := (hasDerivAt_mul_log hx.ne').comp x ((hasDerivAt_id x).const_add c)
  simpa [xlx, Function.comp_def] using h

/-- `g(y) = T(y + 1) - T(y) - log y` is antitone on `(0, ∞)`: hence
`log y - log (y + m) ≤ (T(y + 1) - T(y)) - (T(y + m + 1) - T(y + m))`. -/
theorem log_sub_log_add_le {y m : ℝ} (hy : 0 < y) (hm : 0 ≤ m) :
    Real.log y - Real.log (y + m) ≤
      (xlx (y + 1) - xlx y) - (xlx (y + m + 1) - xlx (y + m)) := by
  set g : ℝ → ℝ := fun x => xlx (1 + x) - xlx (0 + x) - Real.log x with hg
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt g ((Real.log (1 + x) + 1) - (Real.log (0 + x) + 1) -
      x⁻¹) x := fun x hx =>
    ((hasDerivAt_xlx_add 1 (by linarith)).sub (hasDerivAt_xlx_add 0 (by linarith))).sub
      (Real.hasDerivAt_log hx.ne')
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      have hx : (0 : ℝ) < x := hx
      rw [(hd x hx).deriv, zero_add]
      have hl := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / x by positivity)
      rw [Real.log_div (by positivity) hx.ne'] at hl
      have e : (1 + x) / x - 1 = x⁻¹ := by field_simp; ring
      rw [e] at hl
      linarith
  have h := hanti hy (show (0 : ℝ) < y + m by linarith) (by linarith)
  simp only [hg, zero_add] at h
  rw [show 1 + y = y + 1 by ring, show 1 + (y + m) = y + m + 1 by ring] at h
  linarith

theorem sum_log_sub_log_le {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (n : ℕ) :
    ∑ j ∈ range n, (Real.log (c + j) - Real.log (c + j + m)) ≤
      (xlx (c + n) - xlx c) - (xlx (c + n + m) - xlx (c + m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := log_sub_log_add_le (show 0 < c + n by positivity) hm
    push_cast
    rw [show c + ((n : ℝ) + 1) = c + n + 1 by ring,
      show c + (n : ℝ) + 1 + m = c + n + m + 1 by ring]
    linarith

/-- The exponent `Ψ_q(x) = q f(x / q)` in `paper/paper.tex`, with
`f(a) = (1+a) log (1+a) - a log a + 2 log 2 - (3+a) log (3+a) + (2+a) log (2+a)`. -/
@[expose] noncomputable def psiW (q x : ℝ) : ℝ :=
  xlx (q + x) - xlx x + xlx (2 * q) - 2 * xlx q - xlx (3 * q + x) + xlx (2 * q + x)

theorem psiW_mono {q x y : ℝ} (hq : 0 < q) (hx : 0 < x) (hxy : x ≤ y) :
    psiW q x ≤ psiW q y := by
  have hmono : StrictMonoOn (psiW q) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · have hc : Continuous fun x => x * Real.log x := continuous_mul_log
      unfold psiW xlx
      fun_prop
    · intro z hz
      rw [interior_Ioi] at hz
      have hz : (0 : ℝ) < z := hz
      have h1 := hasDerivAt_xlx_add q (show 0 < q + z by linarith)
      have h2 := hasDerivAt_xlx_add 0 (show 0 < 0 + z by linarith)
      have h3 := hasDerivAt_xlx_add (3 * q) (show 0 < 3 * q + z by linarith)
      have h4 := hasDerivAt_xlx_add (2 * q) (show 0 < 2 * q + z by linarith)
      simp only [zero_add] at h2
      have hd : HasDerivAt (psiW q) ((Real.log (q + z) + 1) - (Real.log z + 1) -
          (Real.log (3 * q + z) + 1) + (Real.log (2 * q + z) + 1)) z := by
        have := ((((h1.sub h2).add_const (xlx (2 * q))).sub_const (2 * xlx q)).sub h3).add h4
        convert this using 1
        funext w
        simp only [psiW, Pi.sub_apply, Pi.add_apply]
      rw [hd.deriv]
      have hlt : Real.log (z * (3 * q + z)) < Real.log ((q + z) * (2 * q + z)) :=
        Real.log_lt_log (by positivity) (by nlinarith)
      rw [Real.log_mul hz.ne' (by positivity), Real.log_mul (by positivity) (by positivity)] at hlt
      linarith
  exact hmono.monotoneOn hx (lt_of_lt_of_le hx hxy) hxy

theorem xlx_mul {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    xlx (c * q) = c * q * Real.log c + c * q * Real.log q := by
  rw [xlx, Real.log_mul hc.ne' hq.ne']
  ring

/-- The numerical fact `f(250 / 1019) < 0`, from
`1269^1269 · 2^2038 · 2288^2288 < 250^250 · 3307^3307`. -/
theorem log_key :
    (1269 : ℝ) * Real.log 1269 + 2038 * Real.log 2 + 2288 * Real.log 2288 <
      250 * Real.log 250 + 3307 * Real.log 3307 := by
  have hN : (1269 : ℕ) ^ 1269 * 2 ^ 2038 * 2288 ^ 2288 < 250 ^ 250 * 3307 ^ 3307 :=
    by decide +kernel
  have hR : ((1269 : ℝ) ^ 1269 * 2 ^ 2038 * 2288 ^ 2288) < 250 ^ 250 * 3307 ^ 3307 := by
    exact_mod_cast hN
  have h := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem psiW_sharp_neg {q : ℝ} (hq : 0 < q) : psiW q (250 / 1019 * q) < 0 := by
  unfold psiW
  rw [show q + 250 / 1019 * q = 1269 / 1019 * q by ring,
    show 3 * q + 250 / 1019 * q = 3307 / 1019 * q by ring,
    show 2 * q + 250 / 1019 * q = 2288 / 1019 * q by ring,
    xlx_mul (by norm_num) hq, xlx_mul (by norm_num) hq, xlx_mul (by norm_num) hq,
    xlx_mul (by norm_num) hq, xlx_mul (by norm_num) hq, xlx,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have e : 1269 / 1019 * q * (Real.log 1269 - Real.log 1019) + 1269 / 1019 * q * Real.log q -
      (250 / 1019 * q * (Real.log 250 - Real.log 1019) + 250 / 1019 * q * Real.log q) +
      (2 * q * Real.log 2 + 2 * q * Real.log q) - 2 * (q * Real.log q) -
      (3307 / 1019 * q * (Real.log 3307 - Real.log 1019) + 3307 / 1019 * q * Real.log q) +
      (2288 / 1019 * q * (Real.log 2288 - Real.log 1019) + 2288 / 1019 * q * Real.log q) =
      q / 1019 * ((1269 * Real.log 1269 + 2038 * Real.log 2 + 2288 * Real.log 2288) -
        (250 * Real.log 250 + 3307 * Real.log 3307)) := by ring
  rw [e]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith [log_key])

/-- The consecutive ratio `ρ_j = (r + j)/(r + 2q + b - 2 - j) · (q + b - 2 - j)/(q - j)` of
the binomial test in `paper/paper.tex`. -/
@[expose] noncomputable def rhoB (r q b j : ℕ) : ℝ :=
  ((r : ℝ) + j) / ((r : ℝ) + 2 * q + b - 2 - j) * (((q : ℝ) + b - 2 - j) / ((q : ℝ) - j))

theorem rhoB_pos {r q b j : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q) (hj : j < b) :
    0 < rhoB r q b j := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hjb : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
  have hbq : (b : ℝ) ≤ q := by exact_mod_cast hb
  unfold rhoB
  have h1 : 0 < (r : ℝ) + j := by positivity
  have h2 : 0 < (r : ℝ) + 2 * q + b - 2 - j := by linarith
  have h3 : 0 < (q : ℝ) + b - 2 - j := by linarith
  have h4 : 0 < (q : ℝ) - j := by linarith
  positivity

/-- The ratio increases with the second row. -/
theorem rhoB_le_rhoB_self {r q b j : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q)
    (hj : j < b) : rhoB r q b j ≤ rhoB r q q j := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hjb : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
  have hbq : (b : ℝ) ≤ q := by exact_mod_cast hb
  unfold rhoB
  have h1 : 0 < (r : ℝ) + j := by positivity
  have h4 : 0 < (q : ℝ) - j := by linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hu : 0 ≤ (q : ℝ) + b - 2 - j := by linarith
  have key : ((q : ℝ) + b - 2 - j) * ((r : ℝ) + 2 * q + q - 2 - j) ≤
      ((q : ℝ) + q - 2 - j) * ((r : ℝ) + 2 * q + b - 2 - j) := by
    nlinarith [mul_nonneg hu (sub_nonneg.2 hbq), mul_nonneg (sub_nonneg.2 hbq) h1.le]
  have hpos : 0 ≤ ((r : ℝ) + j) * ((q : ℝ) - j) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hpos]

/-- At `b = q` the ratio increases with `j`. -/
theorem rhoB_self_le_succ {r q j : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hj : j + 1 < q) :
    rhoB r q q j ≤ rhoB r q q (j + 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hjq : (j : ℝ) + 2 ≤ q := by exact_mod_cast hj
  unfold rhoB
  push_cast
  have hA : ((r : ℝ) + j) / ((r : ℝ) + 2 * q + q - 2 - j) ≤
      ((r : ℝ) + (j + 1)) / ((r : ℝ) + 2 * q + q - 2 - (j + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hB : ((q : ℝ) + q - 2 - j) / ((q : ℝ) - j) ≤
      ((q : ℝ) + q - 2 - (j + 1)) / ((q : ℝ) - (j + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hA0 : 0 ≤ ((r : ℝ) + j) / ((r : ℝ) + 2 * q + q - 2 - j) := by
    apply div_nonneg <;> linarith
  have hB0 : 0 ≤ ((q : ℝ) + q - 2 - (j + 1)) / ((q : ℝ) - (j + 1)) := by
    apply div_nonneg <;> linarith
  exact mul_le_mul hA hB (by apply div_nonneg <;> linarith) (le_trans hA0 hA)

theorem rhoB_self_mono {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) {i j : ℕ} (hij : i ≤ j)
    (hj : j < q) : rhoB r q q i ≤ rhoB r q q j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (rhoB_self_le_succ hr hq hj)

/-- The product of the ratios is the binomial ratio `R_K` in `paper/paper.tex`. -/
theorem prod_rhoB_mul {r q b : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q) :
    ∀ K, K ≤ b → (∏ j ∈ range K, rhoB r q b j) *
      (((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ)) =
      (((r + K - 1).choose K : ℕ) : ℝ) * (((q + b - 2).choose K : ℕ) : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  intro K hK
  induction K with
  | zero => simp
  | succ K ih =>
    have ih := ih (by omega)
    have hKq : K < q := by omega
    set N := q + b - 2 with hN
    set M := s + 1 + 2 * q + b - 2 with hM
    have hNr : (N : ℝ) = (q : ℝ) + b - 2 := by
      rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
    have hMr : (M : ℝ) = ((s + 1 : ℕ) : ℝ) + 2 * q + b - 2 := by
      rw [hM, Nat.cast_sub (by omega)]; push_cast; ring
    have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
    have e1 : (((s + 1 + (K + 1) - 1).choose (K + 1) : ℕ) : ℝ) =
        ((s + 1 + K - 1).choose K : ℕ) * ((s + 1 : ℕ) + (K : ℝ)) / (K + 1) := by
      have h := Nat.add_one_mul_choose_eq (s + K) K
      rw [show s + 1 + (K + 1) - 1 = s + K + 1 by omega, show s + 1 + K - 1 = s + K by omega]
      rw [eq_div_iff hK1]
      have h' : ((s + K + 1 : ℕ) : ℝ) * ((s + K).choose K : ℕ) =
          ((s + K + 1).choose (K + 1) : ℕ) * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    have esucc : ∀ n : ℕ, K ≤ n → ((n.choose (K + 1) : ℕ) : ℝ) =
        (n.choose K : ℕ) * ((n : ℝ) - K) / (K + 1) := by
      intro n hn
      rw [eq_div_iff hK1]
      have h := Nat.choose_succ_right_eq n K
      have h' : ((n.choose (K + 1) : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) =
          (n.choose K : ℕ) * ((n - K : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub hn] at h'
      push_cast at h'
      linarith
    rw [prod_range_succ, e1, esucc q hKq.le, esucc M (by omega), esucc N (by omega)]
    set P := ∏ j ∈ range K, rhoB (s + 1) q b j
    have key : P * rhoB (s + 1) q b K * ((q.choose K : ℕ) * ((q : ℝ) - K) / (K + 1) *
        ((M.choose K : ℕ) * ((M : ℝ) - K) / (K + 1))) =
        (P * ((q.choose K : ℕ) * (M.choose K : ℕ))) *
          (rhoB (s + 1) q b K * ((q : ℝ) - K) * ((M : ℝ) - K) / (K + 1) / (K + 1)) := by ring
    rw [key, ih, hNr, hMr]
    unfold rhoB
    have hq1 : (q : ℝ) - K ≠ 0 := by
      have : (K : ℝ) < q := by exact_mod_cast hKq
      linarith
    have hm1 : ((s + 1 : ℕ) : ℝ) + 2 * q + b - 2 - K ≠ 0 := by
      have : (K : ℝ) < q := by exact_mod_cast hKq
      have : (0 : ℝ) ≤ b := b.cast_nonneg
      push_cast
      linarith
    field_simp

theorem prod_rhoB_self_lt_one {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hw : 1019 * r ≤ 250 * q) : ∏ j ∈ range q, rhoB r q q j < 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : ∀ j ∈ range q, 0 < rhoB r q q j := fun j hj =>
    rhoB_pos hr hq le_rfl (Finset.mem_range.1 hj)
  have hP : 0 < ∏ j ∈ range q, rhoB r q q j := Finset.prod_pos hpos
  rw [← Real.log_neg_iff hP, Real.log_prod (fun j hj => (hpos j hj).ne')]
  have hlog : ∀ j ∈ range q, Real.log (rhoB r q q j) =
      Real.log ((r : ℝ) + j) - Real.log ((r : ℝ) + 3 * q - 2 - j) +
        Real.log ((q : ℝ) + q - 2 - j) - Real.log ((q : ℝ) - j) := by
    intro j hj
    have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.1 hj
    unfold rhoB
    rw [Real.log_mul (by apply div_ne_zero <;> nlinarith) (by apply div_ne_zero <;> nlinarith),
      Real.log_div (by positivity) (by nlinarith), Real.log_div (by nlinarith) (by nlinarith)]
    ring_nf
  rw [Finset.sum_congr rfl hlog]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- reflections
  have refl : ∀ g : ℝ → ℝ, ∑ j ∈ range q, g ((q : ℝ) - 1 - j) = ∑ j ∈ range q, g j := by
    intro g
    rw [← Finset.sum_range_reflect (fun j : ℕ => g (j : ℝ)) q]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjq := Finset.mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hb : ∑ j ∈ range q, Real.log ((r : ℝ) + 3 * q - 2 - j) =
      ∑ j ∈ range q, Real.log ((q : ℝ) - 1 + j + (r + q)) := by
    rw [← refl (fun x => Real.log ((q : ℝ) - 1 + x + (r + q)))]
    exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hc : ∑ j ∈ range q, Real.log ((q : ℝ) + q - 2 - j) =
      ∑ j ∈ range q, Real.log ((q : ℝ) - 1 + j) := by
    rw [← refl (fun x => Real.log ((q : ℝ) - 1 + x))]
    exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hd : ∑ j ∈ range q, Real.log ((q : ℝ) - j) =
      ∑ j ∈ range q, Real.log (0 + 1 + j) := by
    rw [← refl (fun x => Real.log (0 + 1 + x))]
    exact Finset.sum_congr rfl fun j _ => by ring_nf
  rw [hb, hc, hd]
  have Sa := sum_log_le (show (0 : ℝ) < r by linarith) q
  have Sd := le_sum_log (le_refl (0 : ℝ)) q
  rw [xlx_zero, zero_add] at Sd
  have Sp := sum_log_sub_log_le (show (0 : ℝ) < q - 1 by linarith)
    (show (0 : ℝ) ≤ r + q by linarith) q
  rw [Finset.sum_sub_distrib] at Sp
  have q5 : (5 : ℝ) ≤ q := by
    have : (1019 : ℝ) * r ≤ 250 * q := by exact_mod_cast hw
    have h5 : 5 ≤ q := by omega
    exact_mod_cast h5
  have c1 : Real.log (2 * q - 1) + 1 ≤ xlx (2 * q) - xlx (2 * q - 1) := by
    have h := log_add_one_le_xlx_succ_sub (show (0 : ℝ) < 2 * q - 1 by linarith)
    rwa [show (2 : ℝ) * q - 1 + 1 = 2 * q by ring] at h
  have c2 : xlx q - xlx (q - 1) ≤ Real.log q + 1 :=
    xlx_sub_xlx_pred_le (show (1 : ℝ) ≤ q by linarith)
  have c3 : xlx (3 * q + r) - xlx (3 * q + r - 1) ≤ Real.log (3 * q + r) + 1 :=
    xlx_sub_xlx_pred_le (show (1 : ℝ) ≤ 3 * q + r by linarith)
  have c4 : Real.log (2 * q + r - 1) + 1 ≤ xlx (2 * q + r) - xlx (2 * q + r - 1) := by
    have h := log_add_one_le_xlx_succ_sub (show (0 : ℝ) < 2 * q + r - 1 by linarith)
    rwa [show (2 : ℝ) * q + r - 1 + 1 = 2 * q + r by ring] at h
  have lkey : Real.log q + Real.log (3 * q + r) ≤ Real.log (2 * q - 1) + Real.log (2 * q +
    r - 1) := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by nlinarith) (by nlinarith)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hmono := psiW_mono (show (0 : ℝ) < q by linarith) (show (0 : ℝ) < r by linarith)
    (show (r : ℝ) ≤ 250 / 1019 * q by
      have : (1019 : ℝ) * r ≤ 250 * q := by exact_mod_cast hw
      linarith)
  have hneg := psiW_sharp_neg (show (0 : ℝ) < q by linarith)
  unfold psiW at hmono hneg
  have e1 : (r : ℝ) + q = q + r := by ring
  have e2 : (q : ℝ) - 1 + q = 2 * q - 1 := by ring
  have e3 : 2 * (q : ℝ) - 1 + (r + q) = 3 * q + r - 1 := by ring
  have e4 : (q : ℝ) - 1 + (r + q) = 2 * q + r - 1 := by ring
  rw [e1] at Sa
  rw [e2, e3, e4] at Sp
  linarith

/-- **The uniform binomial width test**. For `r ≥ 1`, `b ≤ q` and
`1019 r ≤ 250 q`, we have `r + 1 ≤ q`, and the binomial criterion in `paper/paper.tex` holds at
`K = 2 ⌊b / 2⌋`. -/
theorem binomial_test_of_sharp_width (r q b : ℕ) (hr : 1 ≤ r) (hb : b ≤ q)
    (hw : 1019 * r ≤ 250 * q) :
    r + 1 ≤ q ∧ (2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2))) := by
  refine ⟨by omega, ?_⟩
  set K := 2 * (b / 2) with hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · exact Or.inl h0
  right
  have hq : 2 ≤ q := by omega
  have hKb : K ≤ b := by omega
  have hKq : K ≤ q := le_trans hKb hb
  have hlink := prod_rhoB_mul hr hq hb K hKb
  have hle1 : ∏ j ∈ range K, rhoB r q b j ≤ 1 := by
    have hstep : ∏ j ∈ range K, rhoB r q b j ≤ ∏ j ∈ range K, rhoB r q q j :=
      Finset.prod_le_prod₀ (fun j hj => (rhoB_pos hr hq hb (by
        have := Finset.mem_range.1 hj; omega)).le)
        (fun j hj => rhoB_le_rhoB_self hr hq hb (by have := Finset.mem_range.1 hj; omega))
    refine hstep.trans ?_
    have hq1 := prod_rhoB_self_lt_one hr hq hw
    have hposq : ∀ j, j < q → 0 < rhoB r q q j := fun j hj => rhoB_pos hr hq le_rfl hj
    by_cases hlast : rhoB r q q (K - 1) ≤ 1
    · refine Finset.prod_le_one₀ (fun j hj => (hposq j (by
        have := Finset.mem_range.1 hj; omega)).le) (fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      exact (rhoB_self_mono hr hq (by omega : j ≤ K - 1) (by omega)).trans hlast
    · replace hlast := not_le.1 hlast
      rw [← Finset.prod_range_mul_prod_Ico _ hKq] at hq1
      have hIco : 1 ≤ ∏ j ∈ Finset.Ico K q, rhoB r q q j := by
        have h := Finset.prod_le_prod₀ (s := Finset.Ico K q) (f := fun _ => (1 : ℝ))
          (g := fun j => rhoB r q q j) (fun _ _ => zero_le_one) (fun j hj => by
            have hj := Finset.mem_Ico.1 hj
            exact (hlast.trans_le (rhoB_self_mono hr hq (by omega) hj.2)).le)
        simpa using h
      have hP0 : 0 ≤ ∏ j ∈ range K, rhoB r q q j := Finset.prod_nonneg fun j hj =>
        (hposq j (by have := Finset.mem_range.1 hj; omega)).le
      nlinarith
  have hC : (0 : ℝ) ≤ ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    positivity
  have hfin : (((r + K - 1).choose K : ℕ) : ℝ) * (((q + b - 2).choose K : ℕ) : ℝ) ≤
      ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    rw [← hlink]
    exact mul_le_of_le_one_left hC hle1
  exact_mod_cast hfin

end BinomialTest

section Matchings

variable {ι : Type*} {q D : ℕ}

/-- A partial injection `ι ⇀ Fin q`, encoding a matching of left slots with right slots. -/
@[expose] def IsPInj (M : ι → Option (Fin q)) : Prop := ∀ l l' j, M l = some j → M l' = some j →
    l = l'

instance [Fintype ι] [DecidableEq ι] (M : ι → Option (Fin q)) : Decidable (IsPInj M) := by
  unfold IsPInj; infer_instance

/-- The matched left slots. -/
@[expose] def msupp [Fintype ι] (M : ι → Option (Fin q)) : Finset ι :=
    univ.filter fun l => (M l).isSome

theorem mem_msupp [Fintype ι] {M : ι → Option (Fin q)} {l : ι} :
    l ∈ msupp M ↔ (M l).isSome := by
  simp [msupp]

/-- The left index after the swaps of the matching `M`. -/
@[expose] def mLeft (M : ι → Option (Fin q)) (f : ι → Fin D) (g : Fin q → Fin D) : ι → Fin D :=
  fun l => (M l).elim (f l) g

/-- The right index after the swaps of the matching `M`. -/
@[expose] noncomputable def mRight [Fintype ι] (M : ι → Option (Fin q)) (f : ι →
    Fin D) (g : Fin q → Fin D) :
    Fin q → Fin D :=
  fun j => if h : ∃ l, M l = some j then f h.choose else g j

/-- The matching value `⟨x ⊗ w, π_M (x ⊗ w)⟩`. -/
@[expose] noncomputable def mVal [Fintype ι] [DecidableEq ι] (x : (ι → Fin D) → ℂ) (w : (Fin q →
    Fin D) → ℂ) (M : ι → Option (Fin q)) :
    ℂ :=
  ∑ f, ∑ g, star (x f) * star (w g) * (x (mLeft M f g) * w (mRight M f g))

theorem mLeft_of_some {M : ι → Option (Fin q)} {l : ι} {j : Fin q} (h : M l = some j)
    (f : ι → Fin D) (g : Fin q → Fin D) : mLeft M f g l = g j := by
  simp [mLeft, h]

theorem mLeft_of_none {M : ι → Option (Fin q)} {l : ι} (h : M l = none)
    (f : ι → Fin D) (g : Fin q → Fin D) : mLeft M f g l = f l := by
  simp [mLeft, h]

theorem mRight_of_some [Fintype ι] {M : ι → Option (Fin q)} (hM : IsPInj M) {l : ι} {j : Fin q}
    (h : M l = some j) (f : ι → Fin D) (g : Fin q → Fin D) : mRight M f g j = f l := by
  have he : ∃ l, M l = some j := ⟨l, h⟩
  simp only [mRight, dite_eq_left_of_eq_true (eq_true he)]
  rw [hM _ _ _ he.choose_spec h]

theorem mRight_of_not [Fintype ι] {M : ι → Option (Fin q)} {j : Fin q} (h : ∀ l, M l ≠ some j)
    (f : ι → Fin D) (g : Fin q → Fin D) : mRight M f g j = g j := by
  have he : ¬ ∃ l, M l = some j := fun ⟨l, hl⟩ => h l hl
  simp only [mRight, dite_eq_right_of_eq_false (eq_false he)]

/-- The weighted matching sum `Φ_z(x) = ∑_M (z + |M|)^{\overline{q - |M|}} ⟨x ⊗ w, π_M (x ⊗ w)⟩`. -/
@[expose] noncomputable def mPhi [Fintype ι] [DecidableEq ι] (x : (ι → Fin D) → ℂ) (w : (Fin q →
    Fin D) → ℂ) (z : ℂ) : ℂ :=
  ∑ M ∈ univ.filter (fun M : ι → Option (Fin q) => IsPInj M),
    (∏ i ∈ Ico (msupp M).card q, (z + i)) * mVal x w M

end Matchings

section MatchingLink

variable {N q D : ℕ}

/-- The matching of `matchPerm K h`. -/
@[expose] noncomputable def mOf (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) : Fin N →
    Option (Fin q) :=
  fun l => if hl : l ∈ K then some (h ((K.orderIsoOfFin rfl).symm ⟨l, hl⟩)) else none

theorem mOf_apply_emb (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) (i : Fin K.card) :
    mOf K h (K.orderEmbOfFin rfl i) = some (h i) := by
  have hm : K.orderEmbOfFin rfl i ∈ K := K.orderEmbOfFin_mem rfl i
  simp only [mOf, dite_eq_left_of_eq_true (eq_true hm)]
  congr
  rw [OrderIso.symm_apply_eq]
  rfl

theorem mOf_of_not_mem (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) {l : Fin N} (hl : l ∉ K) :
    mOf K h l = none := by
  simp [mOf, hl]

theorem mem_range_emb (K : Finset (Fin N)) {l : Fin N} (hl : l ∈ K) :
    ∃ i, K.orderEmbOfFin rfl i = l := by
  have : l ∈ Set.range (K.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hl
  exact this

theorem isPInj_mOf (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) : IsPInj (mOf K h) := by
  intro l l' j hl hl'
  by_cases hlK : l ∈ K
  · by_cases hlK' : l' ∈ K
    · obtain ⟨i, rfl⟩ := mem_range_emb K hlK
      obtain ⟨i', rfl⟩ := mem_range_emb K hlK'
      rw [mOf_apply_emb] at hl hl'
      have : i = i' := h.injective (Option.some_injective _ (hl.trans hl'.symm))
      rw [this]
    · rw [mOf_of_not_mem K h hlK'] at hl'; cases hl'
  · rw [mOf_of_not_mem K h hlK] at hl; cases hl

theorem msupp_mOf (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) : msupp (mOf K h) = K := by
  ext l
  simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hl : l ∈ K
  · simp [mOf, hl]
  · simp [mOf, hl]

/-- The action of `matchPerm K h` on index functions, in terms of the matching `mOf K h`. -/
theorem comp_matchPerm_castAdd (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q)
    (F : Fin (N + q) → Fin D) :
    (F ∘ matchPerm K h) ∘ Fin.castAdd q =
      mLeft (mOf K h) (F ∘ Fin.castAdd q) (F ∘ Fin.natAdd N) := by
  have hs := swapProd_spec (t := N) (p := q) (K.orderEmbOfFin rfl) h
    (K.orderEmbOfFin rfl).injective h.injective
  funext l
  by_cases hl : l ∈ K
  · obtain ⟨i, rfl⟩ := mem_range_emb K hl
    simp only [Function.comp_apply]
    rw [mLeft_of_some (mOf_apply_emb K h i)]
    simp only [Function.comp_apply]
    rw [show matchPerm K h = (List.ofFn fun i => swap (Fin.castAdd q (K.orderEmbOfFin rfl i))
      (Fin.natAdd N (h i))).prod from rfl, hs.2 i]
  · simp only [Function.comp_apply]
    rw [mLeft_of_none (mOf_of_not_mem K h hl)]
    simp only [Function.comp_apply]
    rw [show matchPerm K h = (List.ofFn fun i => swap (Fin.castAdd q (K.orderEmbOfFin rfl i))
      (Fin.natAdd N (h i))).prod from rfl,
      hs.1 l (fun i hi => hl (hi ▸ K.orderEmbOfFin_mem rfl i))]

theorem comp_matchPerm_natAdd (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q)
    (F : Fin (N + q) → Fin D) :
    (F ∘ matchPerm K h) ∘ Fin.natAdd N =
      mRight (mOf K h) (F ∘ Fin.castAdd q) (F ∘ Fin.natAdd N) := by
  have hs := swapProd_spec_right (t := N) (p := q) (K.orderEmbOfFin rfl) h
    (K.orderEmbOfFin rfl).injective h.injective
  funext j
  by_cases hj : ∃ i, h i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [Function.comp_apply]
    rw [mRight_of_some (isPInj_mOf K h) (mOf_apply_emb K h i)]
    simp only [Function.comp_apply]
    rw [show matchPerm K h = (List.ofFn fun i => swap (Fin.castAdd q (K.orderEmbOfFin rfl i))
      (Fin.natAdd N (h i))).prod from rfl, hs.2 i]
  · have hnot : ∀ l, mOf K h l ≠ some j := by
      intro l hl
      by_cases hlK : l ∈ K
      · obtain ⟨i, rfl⟩ := mem_range_emb K hlK
        rw [mOf_apply_emb] at hl
        exact hj ⟨i, Option.some_injective _ hl⟩
      · rw [mOf_of_not_mem K h hlK] at hl; cases hl
    simp only [Function.comp_apply]
    rw [mRight_of_not hnot]
    simp only [Function.comp_apply]
    rw [show matchPerm K h = (List.ofFn fun i => swap (Fin.castAdd q (K.orderEmbOfFin rfl i))
      (Fin.natAdd N (h i))).prod from rfl, hs.1 j (fun i hi => hj ⟨i, hi⟩)]

/-- The product tensor `x ⊗ w` on `Fin (N + q)`. -/
@[expose] def prodT (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) : (Fin (N + q) → Fin D) →
    ℂ :=
  fun F => x (F ∘ Fin.castAdd q) * w (F ∘ Fin.natAdd N)

theorem sum_append_eq {M : Type*} [AddCommMonoid M] (G : (Fin (N + q) → Fin D) → M) :
    ∑ F, G F = ∑ f : Fin N → Fin D, ∑ g : Fin q → Fin D, G (Fin.append f g) := by
  rw [← Fintype.sum_equiv (Fin.appendEquiv N q) (fun p => G (Fin.append p.1 p.2)) G
    (fun p => rfl), Fintype.sum_prod_type]

theorem append_comp_castAdd' (f : Fin N → Fin D) (g : Fin q → Fin D) :
    Fin.append f g ∘ Fin.castAdd q = f := funext fun i => Fin.append_left f g i

theorem append_comp_natAdd' (f : Fin N → Fin D) (g : Fin q → Fin D) :
    Fin.append f g ∘ Fin.natAdd N = g := funext fun i => Fin.append_right f g i

theorem dot_matchPerm_eq_mVal (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (K : Finset (Fin N)) (h : Fin K.card ↪ Fin q) :
    star (prodT x w) ⬝ᵥ (permTensorMat (matchPerm K h) *ᵥ prodT x w) = mVal x w (mOf K h) := by
  simp only [dotProduct, Pi.star_apply]
  simp_rw [permTensorMat_mulVec_apply]
  rw [sum_append_eq]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [prodT]
  rw [comp_matchPerm_castAdd, comp_matchPerm_natAdd]
  simp only [append_comp_castAdd', append_comp_natAdd', star_mul']


theorem card_msupp_le {M : Fin N → Option (Fin q)} (hM : IsPInj M) :
    (msupp M).card ≤ min N q := by
  refine le_min (by simpa using Finset.card_le_univ (msupp M)) ?_
  have hinj : Set.InjOn M (msupp M : Set (Fin N)) := by
    intro l hl l' hl' he
    simp only [msupp, Finset.coe_filter, Finset.mem_univ, true_and] at hl hl'
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
    exact hM _ _ _ hj (he ▸ hj)
  have hmaps : ∀ l ∈ msupp M, M l ∈ (univ : Finset (Fin q)).image some := by
    intro l hl
    simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
    simp [hj]
  have := Finset.card_le_card_of_injOn M hmaps hinj
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
  simpa using this

theorem sum_matchingSum_eq (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (k : ℕ) :
    star (prodT x w) ⬝ᵥ (tensorAction (matchingSum N q k) *ᵥ prodT x w) =
      ∑ M ∈ univ.filter (fun M : Fin N → Option (Fin q) => IsPInj M ∧ (msupp M).card = k),
        mVal x w M := by
  rw [matchingSum, map_sum]
  simp_rw [map_sum, Matrix.sum_mulVec, dotProduct_sum, tensorAction_single, one_smul,
    dot_matchPerm_eq_mVal]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => mOf a.1 a.2) ?_ ?_ ?_ (fun a _ => rfl)
  · rintro ⟨K, h⟩ hK
    simp only [Finset.mem_sigma, Finset.mem_powersetCard_univ] at hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨isPInj_mOf K h, by rw [msupp_mOf, hK.1]⟩
  · rintro ⟨K, h⟩ _ ⟨K', h'⟩ _ he
    simp only at he
    have hK : K = K' := by rw [← msupp_mOf K h, he, msupp_mOf]
    subst hK
    have hh : h = h' := by
      ext i
      have h1 := mOf_apply_emb K h i
      rw [he, mOf_apply_emb] at h1
      rw [Option.some_injective _ h1]
    subst hh
    rfl
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hsome : ∀ i : Fin (msupp M).card, (M ((msupp M).orderEmbOfFin rfl i)).isSome := by
      intro i
      have := (msupp M).orderEmbOfFin_mem rfl i
      simpa [msupp] using this
    let h : Fin (msupp M).card ↪ Fin q :=
      ⟨fun i => (M ((msupp M).orderEmbOfFin rfl i)).get (hsome i), by
        intro i i' he
        have e1 := Option.some_get (hsome i)
        have e2 := Option.some_get (hsome i')
        simp only at he
        rw [he] at e1
        exact ((msupp M).orderEmbOfFin rfl).injective (hM.1 _ _ _ e1.symm e2.symm)⟩
    refine ⟨⟨msupp M, h⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard_univ, Finset.mem_univ, and_true]
      exact hM.2
    · funext l
      by_cases hl : l ∈ msupp M
      · obtain ⟨i, rfl⟩ := mem_range_emb (msupp M) hl
        rw [mOf_apply_emb]
        exact Option.some_get (hsome i)
      · rw [mOf_of_not_mem _ _ hl]
        simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.not_isSome_iff_eq_none] at hl
        exact hl.symm

/-- A tensor of the right block is symmetric. -/
@[expose] def IsSymT (w : (Fin q → Fin D) → ℂ) : Prop := ∀ (τ : Perm (Fin q)) (g : Fin q →
    Fin D), w (g ∘ τ) = w g

theorem permTensorMat_lrPerm_one_mulVec_prodT (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (hw : IsSymT w) (τ : Perm (Fin q)) :
    permTensorMat (lrPerm (1 : Perm (Fin N)) τ) *ᵥ prodT x w = prodT x w := by
  funext F
  rw [permTensorMat_mulVec_apply]
  simp only [prodT]
  have h1 : (F ∘ lrPerm (1 : Perm (Fin N)) τ) ∘ Fin.castAdd q = F ∘ Fin.castAdd q := by
    funext l; simp
  have h2 : (F ∘ lrPerm (1 : Perm (Fin N)) τ) ∘ Fin.natAdd N = (F ∘ Fin.natAdd N) ∘ τ := by
    funext j; simp
  rw [h1, h2, hw]

theorem tensorAction_symIdemRight_mulVec_prodT (x : (Fin N → Fin D) → ℂ)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) :
    tensorAction (symIdemRight N q) *ᵥ prodT x w = prodT x w := by
  rw [symIdemRight_eq, map_smul, map_sum, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [tensorAction_single, one_smul, permTensorMat_lrPerm_one_mulVec_prodT x w hw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero q)), one_smul]

theorem tensorAction_symIdemRight_conjTranspose :
    (tensorAction (d := D) (symIdemRight N q))ᴴ = tensorAction (symIdemRight N q) := by
  rw [symIdemRight_eq, map_smul, map_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [tensorAction_single, one_smul, permTensorMat_conjTranspose, lrPerm_inv, inv_one]
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ fun τ => rfl

/-- `⟨x ⊗ w, e_q ∏_j (z + J_j) e_q (x ⊗ w)⟩ = Φ_z(x)` for symmetric `w`. -/
theorem dot_jmProd_eq_mPhi (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w)
    (z : ℂ) :
    star (prodT x w) ⬝ᵥ (tensorAction (jmProd N q z) *ᵥ prodT x w) = mPhi x w z := by
  have hX := tensorAction_symIdemRight_mulVec_prodT x w hw
  have hH := tensorAction_symIdemRight_conjTranspose (N := N) (q := q) (D := D)
  have hsand : ∀ y : MonoidAlgebra ℂ (Perm (Fin (N + q))),
      star (prodT x w) ⬝ᵥ (tensorAction (symIdemRight N q * y * symIdemRight N q) *ᵥ
        prodT x w) = star (prodT x w) ⬝ᵥ (tensorAction y *ᵥ prodT x w) := by
    intro y
    rw [map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _ hH, hX]
  rw [← hsand, symIdemRight_mul_jmProd_mul_symIdemRight, map_sum, Matrix.sum_mulVec,
    dotProduct_sum]
  simp_rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, hsand, matchingAvg, map_smul,
    Matrix.smul_mulVec, dotProduct_smul, sum_matchingSum_eq, smul_eq_mul]
  rw [mPhi, ← Finset.sum_fiberwise_of_maps_to (g := fun M => (msupp M).card)
    (t := Finset.range (min N q + 1)) (fun M hM => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (card_msupp_le hM)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N ∧ k ≤ q := by have := Finset.mem_range.1 hk; omega
  have hN : ((N.choose k * q.descFactorial k : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact mul_ne_zero (Nat.choose_pos hk'.1).ne'
      (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hk'.2))
  rw [Finset.filter_filter]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
  rw [hM.2]
  push_cast at hN ⊢
  rw [mul_assoc, ← mul_assoc (_ * _), mul_inv_cancel₀ hN, one_mul]

end MatchingLink

section Eigen

open scoped ComplexOrder

variable {N q D : ℕ}

theorem permTensorMat_lrPerm_mulVec_prodT (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (σ : Perm (Fin N)) :
    permTensorMat (lrPerm σ (1 : Perm (Fin q))) *ᵥ prodT x w = prodT (permTensorMat σ *ᵥ x) w := by
  funext F
  rw [permTensorMat_mulVec_apply]
  simp only [prodT]
  have h1 : (F ∘ lrPerm σ (1 : Perm (Fin q))) ∘ Fin.castAdd q = (F ∘ Fin.castAdd q) ∘ σ := by
    funext l; simp
  have h2 : (F ∘ lrPerm σ (1 : Perm (Fin q))) ∘ Fin.natAdd N = F ∘ Fin.natAdd N := by
    funext j; simp
  rw [h1, h2]
  congr 1
  simp [Matrix.mulVec, dotProduct, permTensorMat_apply]

theorem tensorAction_blockLeftAlg_mulVec_prodT (x : (Fin N → Fin D) → ℂ)
    (w : (Fin q → Fin D) → ℂ) (c : MonoidAlgebra ℂ (Perm (Fin N))) :
    tensorAction (blockLeftAlg (Nat.le_add_right N q) c) *ᵥ prodT x w =
      prodT (tensorAction c *ᵥ x) w := by
  induction c using MonoidAlgebra.induction_on with
  | of σ =>
    rw [show (MonoidAlgebra.of ℂ (Perm (Fin N)) σ) = single σ 1 from rfl]
    have : blockLeftAlg (Nat.le_add_right N q) (single σ (1 : ℂ)) =
        single (lrPerm σ (1 : Perm (Fin q))) 1 := by
      rw [← blockPerm_eq_lrPerm]
      simp [blockLeftAlg, blockHom_apply]
    rw [this, tensorAction_single, tensorAction_single, one_smul, one_smul,
      permTensorMat_lrPerm_mulVec_prodT]
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.add_mulVec, ha, hb, map_add, Matrix.add_mulVec]
    funext F; simp only [prodT, Pi.add_apply]; ring
  | smul r a ha =>
    rw [map_smul, map_smul, Matrix.smul_mulVec, ha, map_smul, Matrix.smul_mulVec]
    funext F; simp only [prodT, Pi.smul_apply, smul_eq_mul]; ring

theorem tensorAction_blockLeftAlg_centralIdempotent_conjTranspose (μ : Nat.Partition N) :
    (tensorAction (d := D) (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ)))ᴴ =
      tensorAction (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ)) := by
  rw [blockLeftAlg_centralIdempotent_eq, map_sum, Matrix.conjTranspose_sum]
  simp_rw [map_smul, Matrix.conjTranspose_smul, tensorAction_single, one_smul,
    permTensorMat_conjTranspose, lrPerm_inv, inv_one]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, star_mul', star_div₀, star_natCast, star_spechtChar, spechtChar_inv]

/-- The eigencomponent `m_{μν} = ⟨X, e_μ e_ν X⟩`. -/
@[expose] noncomputable def eigenW (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (μ : Nat.Partition N) (ν : Nat.Partition (N + q)) : ℂ :=
  star (prodT x w) ⬝ᵥ (tensorAction (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ) *
    centralIdempotent ν) *ᵥ prodT x w)

/-- **Eigendecomposition** of `Φ_z` (Gelfand–Tsetlin content eigenvalues). -/
theorem mPhi_eq_sum_eigenW (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w)
    (z : ℂ) :
    mPhi x w z = ∑ μ : Nat.Partition N, ∑ ν : Nat.Partition (N + q),
      skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) z *
        eigenW x w μ ν := by
  rw [← dot_jmProd_eq_mPhi x w hw z]
  have h1 : jmProd N q z = ∑ μ : Nat.Partition N, ∑ ν : Nat.Partition (N + q),
      jmProd N q z * (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ) *
        centralIdempotent ν) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, sum_centralIdempotent, map_one,
      one_mul, mul_one]
  rw [h1]
  simp_rw [jmProd_mul_centralIdempotent, map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, eigenW]

theorem eigenW_nonneg (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (μ : Nat.Partition N) (ν : Nat.Partition (N + q)) : 0 ≤ eigenW x w μ ν := by
  set P := tensorAction (d := D) (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ))
  set Q := tensorAction (d := D) (centralIdempotent ν)
  have hP : Pᴴ = P := tensorAction_blockLeftAlg_centralIdempotent_conjTranspose μ
  have hQ : Qᴴ = Q := centralProj_isHermitian ν
  have hPP : P * P = P := by rw [← map_mul, ← map_mul, centralIdempotent_mul_self]
  have hQQ : Q * Q = Q := by rw [← map_mul, centralIdempotent_mul_self]
  have hPQ : P * Q = Q * P := by rw [← map_mul, ← map_mul, centralIdempotent_mul_comm]
  have hE : P * Q = (P * Q)ᴴ * (P * Q) := by
    rw [Matrix.conjTranspose_mul, hP, hQ]
    calc P * Q = Q * Q * P := by rw [hQQ, hPQ]
      _ = Q * (Q * P) := by rw [mul_assoc]
      _ = Q * (P * P) * Q := by rw [← hPQ, hPP, mul_assoc]
      _ = Q * P * (P * Q) := by simp only [mul_assoc]
  unfold eigenW
  rw [map_mul]
  change 0 ≤ star (prodT x w) ⬝ᵥ ((P * Q) *ᵥ prodT x w)
  rw [hE]
  exact (Matrix.posSemidef_conjTranspose_mul_self (P * Q)).dotProduct_mulVec_nonneg _

theorem eigenW_eq_zero_of_not_le (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    {μ : Nat.Partition N} {ν : Nat.Partition (N + q)}
    (h : ¬ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) : eigenW x w μ ν = 0 := by
  have h2 := (jmPartial_mul_centralIdempotent (p := q) μ 0 q le_rfl ν).2
  rw [blockLeftAlg_refl] at h2
  have hz : blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ) * centralIdempotent ν =
    0 := by
    by_contra hne; exact h (h2 hne)
  simp [eigenW, hz]

theorem pieriIdem_mul_centralIdempotent_eq_zero (μ : Nat.Partition N) (ν : Nat.Partition (N + q))
    (h : ¬ IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)) :
    blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ) * symIdemRight N q *
      centralIdempotent ν = 0 := by
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun l v hv => ?_
  rw [mul_assoc]
  have h1 := centralIdempotent_mul_apply ν l ⟨v, hv⟩
  simp only at h1
  rw [h1]
  by_cases hνl : ν = l
  · subst hνl
    simp only [↓reduceIte, one_smul]
    have hz : spechtAct ν (blockLeftAlg (Nat.le_add_right N q) (centralIdempotent μ) *
        symIdemRight N q) = 0 := by
      refine spechtAct_eq_zero_of_trace_eq_zero ν _ (pieriIdem_mul_self μ) ?_
      rw [trace_centralIdempotent_mul_symIdemRight]
      simp [h]
    have := congrArg Subtype.val (LinearMap.congr_fun hz ⟨v, hv⟩)
    simpa using this
  · simp [hνl]

theorem eigenW_eq_zero_of_not_horiz (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (hw : IsSymT w) {μ : Nat.Partition N} {ν : Nat.Partition (N + q)}
    (h : ¬ IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)) :
    eigenW x w μ ν = 0 := by
  have hX := tensorAction_symIdemRight_mulVec_prodT x w hw
  unfold eigenW
  rw [← hX, Matrix.mulVec_mulVec, ← map_mul, mul_assoc, ← centralIdempotent_mul_comm,
    ← mul_assoc, pieriIdem_mul_centralIdempotent_eq_zero μ ν h]
  simp

theorem eigenW_eq_zero_of_lt_colLen (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    {μ : Nat.Partition N} {ν : Nat.Partition (N + q)}
    (h : D < (YoungDiagram.ofPartition ν).colLen 0) : eigenW x w μ ν = 0 := by
  have hz := centralProj_eq_zero_of_lt_colLen (d := D) ν h
  unfold eigenW
  rw [map_mul]
  change star (prodT x w) ⬝ᵥ ((_ * centralProj ν) *ᵥ prodT x w) = 0
  simp [hz]

theorem eigenW_eq_zero_of_proj (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    {μ : Nat.Partition N} (ν : Nat.Partition (N + q))
    (h : tensorAction (centralIdempotent μ) *ᵥ x = 0) : eigenW x w μ ν = 0 := by
  unfold eigenW
  rw [centralIdempotent_mul_comm, map_mul, ← Matrix.mulVec_mulVec,
    tensorAction_blockLeftAlg_mulVec_prodT, h]
  have : prodT (0 : (Fin N → Fin D) → ℂ) w = 0 := by funext F; simp [prodT]
  simp [this]

end Eigen

section LeviCivita

theorem difPos {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dite_eq_left_of_eq_true (eq_true hc)

theorem difNeg {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dite_eq_right_of_eq_false (eq_false hc)

/-- The sign of a self-map of `Fin m`, `0` if it is not a bijection. -/
@[expose] noncomputable def sgnC {m : ℕ} (G : Fin m → Fin m) : ℂ :=
  if h : Function.Bijective G then ((Perm.sign (Equiv.ofBijective G h) : ℤ) : ℂ) else 0

theorem sgnC_comp_perm {m : ℕ} (G : Fin m → Fin m) (π : Perm (Fin m)) :
    sgnC (G ∘ π) = ((Perm.sign π : ℤ) : ℂ) * sgnC G := by
  unfold sgnC
  by_cases h : Function.Bijective G
  · have h' : Function.Bijective (G ∘ π) := h.comp π.bijective
    rw [difPos h, difPos h']
    have : Equiv.ofBijective (G ∘ π) h' = π.trans (Equiv.ofBijective G h) := by
      ext x; rfl
    rw [this, show π.trans (Equiv.ofBijective G h) = (Equiv.ofBijective G h) * π from rfl,
      Perm.sign_mul]
    push_cast; ring
  · have h' : ¬ Function.Bijective (G ∘ π) := fun hb => h (by
      have := hb.comp π.symm.bijective
      simpa [Function.comp_assoc] using this)
    rw [difNeg h, difNeg h', mul_zero]

theorem sgnC_mul_self {m : ℕ} (G : Fin m → Fin m) :
    sgnC G * sgnC G = if Function.Bijective G then 1 else 0 := by
  unfold sgnC
  split_ifs with h
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  · simp

/-- The Levi-Civita symbol `ε(e, G) = sign (e, G_0, …, G_{m-1})`. -/
@[expose] noncomputable def epsLC {m : ℕ} (e : Fin (m + 1)) (G : Fin m → Fin (m + 1)) : ℂ :=
  sgnC (Fin.cons e G : Fin (m + 1) → Fin (m + 1))

theorem bijective_cons_iff {m : ℕ} (e : Fin (m + 1)) (G : Fin m → Fin (m + 1)) :
    Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1)) ↔
      e ∉ Set.range G ∧ Function.Injective G := by
  rw [← Finite.injective_iff_bijective, Fin.cons_injective_iff]

theorem epsLC_comp_perm {m : ℕ} (e : Fin (m + 1)) (G : Fin m → Fin (m + 1)) (π : Perm (Fin m)) :
    epsLC e (G ∘ π) = ((Perm.sign π : ℤ) : ℂ) * epsLC e G := by
  unfold epsLC
  have h : (Fin.cons e (G ∘ π) : Fin (m + 1) → Fin (m + 1)) =
      (Fin.cons e G : Fin (m + 1) → Fin (m + 1)) ∘ Perm.decomposeFin.symm (0, π) := by
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [Perm.decomposeFin_symm_apply_zero]
    · simp [Perm.decomposeFin_symm_apply_succ]
  rw [h, sgnC_comp_perm, Perm.decomposeFin.symm_sign]
  simp

theorem card_bijective_cons {m : ℕ} (e : Fin (m + 1)) :
    (univ.filter fun G : Fin m → Fin (m + 1) =>
      Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1))).card = m.factorial := by
  simp_rw [bijective_cons_iff]
  rw [← Fintype.card_subtype]
  have e1 : {G : Fin m → Fin (m + 1) // e ∉ Set.range G ∧ Function.Injective G} ≃
      (Fin m ↪ {x : Fin (m + 1) // x ≠ e}) :=
    { toFun := fun G => ⟨fun i => ⟨G.val i, fun h => G.property.1 ⟨i, h⟩⟩,
        fun i j h => G.property.2 (congrArg Subtype.val h)⟩
      invFun := fun f => ⟨fun i => (f i).val, fun ⟨i, h⟩ => (f i).property h,
        fun i j h => f.injective (Subtype.ext h)⟩
      left_inv := fun G => rfl
      right_inv := fun f => rfl }
  rw [Fintype.card_congr e1, Fintype.card_embedding_eq, Fintype.card_fin]
  have : Fintype.card {x : Fin (m + 1) // x ≠ e} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; simp
  rw [this, Nat.descFactorial_self]

/-- `∑_G ε(e, G) ε(e', G) = m! [e = e']`. -/
theorem sum_epsLC_mul_epsLC {m : ℕ} (e e' : Fin (m + 1)) :
    ∑ G : Fin m → Fin (m + 1), epsLC e G * epsLC e' G =
      if e = e' then (m.factorial : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp_rw [epsLC, sgnC_mul_self]
    rw [Finset.sum_boole, card_bijective_cons]
  · refine Finset.sum_eq_zero fun G _ => ?_
    unfold epsLC sgnC
    by_cases h1 : Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1))
    · by_cases h2 : Function.Bijective (Fin.cons e' G : Fin (m + 1) → Fin (m + 1))
      · exfalso
        obtain ⟨x, hx⟩ := h2.2 e
        refine Fin.cases (fun hx => h (by simpa using hx.symm)) (fun i hi => ?_) x hx
        exact ((bijective_cons_iff e G).1 h1).1 ⟨i, by simpa using hi⟩
      · rw [difNeg h2, mul_zero]
    · rw [difNeg h1, zero_mul]

theorem sum_fin_succ_fun {n : ℕ} {X : Type*} [Fintype X] {M : Type*}
    [AddCommMonoid M] (f : (Fin (n + 1) → X) → M) :
    ∑ G, f G = ∑ c : X, ∑ H : Fin n → X, f (Fin.cons c H) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ fun p => rfl).symm

/-- `ε₂(a, b, H) = sign (a, b, H)`. -/
@[expose] noncomputable def eps2 {n : ℕ} (a b : Fin (n + 2)) (H : Fin n → Fin (n + 2)) : ℂ :=
  sgnC (Fin.cons a (Fin.cons b H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2))

theorem eps2_swap {n : ℕ} (a b : Fin (n + 2)) (H : Fin n → Fin (n + 2)) :
    eps2 b a H = -eps2 a b H := by
  unfold eps2
  have h : (Fin.cons b (Fin.cons a H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2)) =
      (Fin.cons a (Fin.cons b H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2)) ∘
        swap 0 1 := by
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · have h1 : (swap (0 : Fin (n + 2)) 1) j.succ.succ = j.succ.succ :=
          swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            intro h; exact Fin.succ_ne_zero j (Fin.succ_injective _
              (h.trans Fin.succ_zero_eq_one.symm)))
        simp [h1]
  rw [h, sgnC_comp_perm, Perm.sign_swap (show (0 : Fin (n + 2)) ≠ 1 from by simp)]
  simp

theorem bijective_cons_cons_iff {n : ℕ} (a b : Fin (n + 2)) (H : Fin n → Fin (n + 2)) :
    Function.Bijective
        (Fin.cons a (Fin.cons b H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2)) ↔
      a ≠ b ∧ a ∉ Set.range H ∧ b ∉ Set.range H ∧ Function.Injective H := by
  rw [bijective_cons_iff, Fin.cons_injective_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 ⟨0, by simp [h]⟩, fun ⟨i, hi⟩ => h1 ⟨i.succ, by simp [hi]⟩, h2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h3, h4⟩
    rintro ⟨i, hi⟩
    refine Fin.cases (fun hi => h1 (by simpa using hi.symm)) (fun j hj => h2 ⟨j,
      by simpa using hj⟩) i hi

theorem sum_eps2_sq {n : ℕ} (a b : Fin (n + 2)) :
    ∑ H : Fin n → Fin (n + 2), eps2 a b H * eps2 a b H =
      if a = b then 0 else (n.factorial : ℂ) := by
  simp_rw [eps2, sgnC_mul_self, bijective_cons_cons_iff]
  split_ifs with hab
  · simp [hab]
  · rw [Finset.sum_boole]
    congr 1
    rw [← Fintype.card_subtype]
    have e1 : {H : Fin n → Fin (n + 2) //
        a ≠ b ∧ a ∉ Set.range H ∧ b ∉ Set.range H ∧ Function.Injective H} ≃
        (Fin n ↪ {x : Fin (n + 2) // x ≠ a ∧ x ≠ b}) :=
      { toFun := fun H => ⟨fun i => ⟨H.val i, fun h => H.property.2.1 ⟨i, h⟩,
          fun h => H.property.2.2.1 ⟨i, h⟩⟩,
          fun i j h => H.property.2.2.2 (congrArg Subtype.val h)⟩
        invFun := fun f => ⟨fun i => (f i).val, hab, fun ⟨i, h⟩ => (f i).property.1 h,
          fun ⟨i, h⟩ => (f i).property.2 h, fun i j h => f.injective (Subtype.ext h)⟩
        left_inv := fun H => rfl
        right_inv := fun f => rfl }
    rw [Fintype.card_congr e1, Fintype.card_embedding_eq, Fintype.card_fin]
    have : Fintype.card {x : Fin (n + 2) // x ≠ a ∧ x ≠ b} = n := by
      have h2 : Fintype.card {x : Fin (n + 2) // x ≠ a ∧ x ≠ b} =
          (univ.filter fun x : Fin (n + 2) => x ≠ a ∧ x ≠ b).card := Fintype.card_subtype _
      rw [h2]
      have h3 : (univ.filter fun x : Fin (n + 2) => x ≠ a ∧ x ≠ b) = univ \ {a, b} := by
        ext x; simp [not_or]
      rw [h3, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hab]
      omega
    rw [this, Nat.descFactorial_self]

theorem eps2_mul_eps2_eq_zero {n : ℕ} {a b a' b' : Fin (n + 2)} (H : Fin n → Fin (n + 2))
    (h : ¬ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a'))) : eps2 a b H * eps2 a' b' H = 0 := by
  unfold eps2 sgnC
  by_cases h1 : Function.Bijective
      (Fin.cons a (Fin.cons b H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2))
  · by_cases h2 : Function.Bijective
        (Fin.cons a' (Fin.cons b' H : Fin (n + 1) → Fin (n + 2)) : Fin (n + 2) → Fin (n + 2))
    · exfalso
      have h1' := (bijective_cons_cons_iff a b H).1 h1
      have h2' := (bijective_cons_cons_iff a' b' H).1 h2
      -- a' is not in the range of H, so it is a or b
      have ha' : a' = a ∨ a' = b := by
        obtain ⟨x, hx⟩ := h1.2 a'
        revert hx
        refine Fin.cases (fun hx => Or.inl (by simpa using hx.symm)) (fun i => ?_) x
        refine Fin.cases (fun hx => Or.inr (by simpa using hx.symm)) (fun j hj => ?_) i
        exact absurd ⟨j, by simpa using hj⟩ h2'.2.1
      have hb' : b' = a ∨ b' = b := by
        obtain ⟨x, hx⟩ := h1.2 b'
        revert hx
        refine Fin.cases (fun hx => Or.inl (by simpa using hx.symm)) (fun i => ?_) x
        refine Fin.cases (fun hx => Or.inr (by simpa using hx.symm)) (fun j hj => ?_) i
        exact absurd ⟨j, by simpa using hj⟩ h2'.2.2.1
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact h2'.1 rfl
      · exact h (Or.inl ⟨rfl, rfl⟩)
      · exact h (Or.inr ⟨rfl, rfl⟩)
      · exact h2'.1 rfl
    · rw [difNeg h2, mul_zero]
  · rw [difNeg h1, zero_mul]

/-- The two-slot kernel `κ(e, e', c, γ) = ∑_{G, G_0 = c} ε(e, G) ε(e', G[0 ↦ γ])`. -/
@[expose] noncomputable def kap {n : ℕ} (e e' c γ : Fin (n + 2)) : ℂ :=
  ∑ G : Fin (n + 1) → Fin (n + 2),
    (if G 0 = c then (1 : ℂ) else 0) * (epsLC e G * epsLC e' (Function.update G 0 γ))

theorem kap_eq {n : ℕ} (e e' c γ : Fin (n + 2)) :
    kap e e' c γ = (n.factorial : ℂ) *
      ((if e = e' ∧ c = γ ∧ e ≠ c then 1 else 0) - (if e = γ ∧ c = e' ∧ e ≠ c then 1 else 0)) := by
  unfold kap
  rw [sum_fin_succ_fun]
  simp only [Fin.cons_zero, Fin.update_cons_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte]
  change ∑ H, eps2 e c H * eps2 e' γ H = _
  by_cases hA : e = e' ∧ c = γ
  · obtain ⟨rfl, rfl⟩ := hA
    rw [sum_eps2_sq]
    by_cases hec : e = c
    · simp [hec]
    · simp [hec]
  · by_cases hB : e = γ ∧ c = e'
    · obtain ⟨h1, h2⟩ := hB
      subst h1; subst h2
      have hec : e ≠ c := fun h => hA ⟨h, h.symm⟩
      simp_rw [eps2_swap e c, mul_neg]
      rw [Finset.sum_neg_distrib, sum_eps2_sq]
      simp [hec]
    · rw [Finset.sum_eq_zero fun H _ => eps2_mul_eps2_eq_zero H (by tauto)]
      have h1 : ¬(e = e' ∧ c = γ ∧ e ≠ c) := fun h => hA ⟨h.1, h.2.1⟩
      have h2 : ¬(e = γ ∧ c = e' ∧ e ≠ c) := fun h => hB ⟨h.1, h.2.1⟩
      have e1 : (if e = e' ∧ c = γ ∧ e ≠ c then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      have e2 : (if e = γ ∧ c = e' ∧ e ≠ c then (1 : ℂ) else 0) = 0 := by
        split_ifs; rfl
      rw [e1, e2]
      simp

/-- **The two-slot Hodge identity**: `(n+1)! [c = e'] [e = γ] =
(n+1)! [e = e'] [c = γ] - (n+1) κ(e, e', c, γ)`. -/
theorem block_identity {n : ℕ} (e e' c γ : Fin (n + 2)) :
    ((n + 1).factorial : ℂ) * ((if c = e' then 1 else 0) * (if e = γ then 1 else 0)) =
      ((n + 1).factorial : ℂ) * ((if e = e' then 1 else 0) * (if c = γ then 1 else 0)) -
        ((n + 1 : ℕ) : ℂ) * kap e e' c γ := by
  rw [kap_eq, Nat.factorial_succ]
  push_cast
  by_cases h1 : c = e' <;> by_cases h2 : e = γ <;> by_cases h3 : e = e' <;> by_cases h4 : c = γ <;>
    by_cases h5 : e = c <;> simp_all

end LeviCivita


section MatchingSymmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q D : ℕ}

theorem sum_comp_perm {M : Type*} [AddCommMonoid M] (τ : Perm ι) (F : (ι → Fin D) → M) :
    ∑ f, F (f ∘ τ) = ∑ f, F f :=
  Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl _)) _ _ (fun f => by
    congr 1)

/-- Relabelling the left slots by `τ` with `x ∘ τ = ε x`, `|ε| = 1`, does not change `mVal`. -/
theorem mVal_comp_perm (x : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    {M : ι → Option (Fin q)} (hM : IsPInj M) (τ : Perm ι) (ε : ℂ) (hε : star ε * ε = 1)
    (hx : ∀ f, x (f ∘ τ) = ε * x f) : mVal x w (M ∘ τ) = mVal x w M := by
  have hM' : IsPInj (M ∘ τ) := fun l l' j h h' => τ.injective (hM _ _ _ h h')
  have hL : ∀ (f : ι → Fin D) (g : Fin q → Fin D), mLeft (M ∘ τ) (f ∘ τ) g = mLeft M f g ∘ τ := by
    intro f g; funext l; simp [mLeft]
  have hR : ∀ (f : ι → Fin D) (g : Fin q → Fin D), mRight (M ∘ τ) (f ∘ τ) g = mRight M f g := by
    intro f g; funext j
    by_cases hj : ∃ l, M l = some j
    · obtain ⟨l, hl⟩ := hj
      have hl' : (M ∘ τ) (τ.symm l) = some j := by simpa using hl
      rw [mRight_of_some hM' hl', mRight_of_some hM hl]
      simp
    · have h1 : ∀ l, (M ∘ τ) l ≠ some j := fun l h => hj ⟨τ l, h⟩
      have h2 : ∀ l, M l ≠ some j := fun l h => hj ⟨l, h⟩
      rw [mRight_of_not h1, mRight_of_not h2]
  unfold mVal
  rw [← sum_comp_perm τ]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [hL, hR, hx, hx, star_mul']
  calc star ε * star (x f) * star (w g) * (ε * x (mLeft M f g) * w (mRight M f g))
      = (star ε * ε) * (star (x f) * star (w g) * (x (mLeft M f g) * w (mRight M f g))) := by ring
    _ = _ := by rw [hε, one_mul]

/-- **Two matched slots in an antisymmetric pair vanish** against a symmetric right tensor. -/
theorem mVal_eq_zero_of_antisymm (x : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w)
    {M : ι → Option (Fin q)} (hM : IsPInj M) {x₁ x₂ : ι} (hne : x₁ ≠ x₂) {j₁ j₂ : Fin q}
    (h₁ : M x₁ = some j₁) (h₂ : M x₂ = some j₂)
    (hx : ∀ f, x (f ∘ swap x₁ x₂) = -x f) : mVal x w M = 0 := by
  have hj : j₁ ≠ j₂ := fun h => hne (hM _ _ _ h₁ (h ▸ h₂))
  have hL : ∀ (f : ι → Fin D) (g : Fin q → Fin D), mLeft M (f ∘ swap x₁ x₂) g = mLeft M f g := by
    intro f g; funext l
    simp only [mLeft, Function.comp_apply]
    rcases hl : M l with _ | j
    · have h1 : l ≠ x₁ := fun h => by rw [h, h₁] at hl; cases hl
      have h2 : l ≠ x₂ := fun h => by rw [h, h₂] at hl; cases hl
      simp [swap_apply_of_ne_of_ne h1 h2]
    · rfl
  have hR : ∀ (f : ι → Fin D) (g : Fin q → Fin D),
      mRight M (f ∘ swap x₁ x₂) g = mRight M f g ∘ swap j₁ j₂ := by
    intro f g; funext j
    simp only [Function.comp_apply]
    by_cases hj1 : j = j₁
    · subst hj1
      rw [swap_apply_left, mRight_of_some hM h₁, mRight_of_some hM h₂]
      simp
    · by_cases hj2 : j = j₂
      · subst hj2
        rw [swap_apply_right, mRight_of_some hM h₂, mRight_of_some hM h₁]
        simp
      · rw [swap_apply_of_ne_of_ne hj1 hj2]
        by_cases hex : ∃ l, M l = some j
        · obtain ⟨l, hl⟩ := hex
          have h1 : l ≠ x₁ := fun h => hj1 (by rw [h, h₁] at hl; exact
            (Option.some_injective _ hl).symm)
          have h2 : l ≠ x₂ := fun h => hj2 (by rw [h, h₂] at hl; exact
            (Option.some_injective _ hl).symm)
          rw [mRight_of_some hM hl, mRight_of_some hM hl]
          simp [swap_apply_of_ne_of_ne h1 h2]
        · have hn : ∀ l, M l ≠ some j := fun l h => hex ⟨l, h⟩
          rw [mRight_of_not hn, mRight_of_not hn]
  have key : mVal x w M = -mVal x w M := by
    unfold mVal
    conv_lhs => rw [← sum_comp_perm (swap x₁ x₂)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hL, hR, hx, hw]
    simp only [star_neg]
    ring
  have : (2 : ℂ) * mVal x w M = 0 := by linear_combination key
  simpa using this

end MatchingSymmetry

section SchurComplement

variable {d : ℕ}

/-- The rows of the complement of `γ` in the `d × s` rectangle, rotated by `180°`. -/
@[expose] def compRows (γ : YoungDiagram) (s d : ℕ) (i : ℕ) : ℕ :=
  if i < d then s - γ.rowLen (d - 1 - i) else 0

theorem compRows_antitone (γ : YoungDiagram) (s d : ℕ) : Antitone (compRows γ s d) := by
  intro i i' h
  unfold compRows
  by_cases hi' : i' < d
  · have hi : i < d := lt_of_le_of_lt h hi'
    rw [ite_eq_left hi, ite_eq_left hi']
    have : γ.rowLen (d - 1 - i) ≤ γ.rowLen (d - 1 - i') :=
      γ.rowLen_anti _ _ (by omega)
    omega
  · rw [ite_eq_right hi']; exact Nat.zero_le _

/-- The complement diagram `γ^c`, with rows `s - γ_{d-1-i}`. -/
@[expose] def compDiag (γ : YoungDiagram) (s d : ℕ) : YoungDiagram :=
  YoungAux.ofRowFun (compRows γ s d) (compRows_antitone γ s d) d (by simp [compRows])

theorem compDiag_rowLen (γ : YoungDiagram) (s d i : ℕ) :
    (compDiag γ s d).rowLen i = compRows γ s d i :=
  YoungAux.rowLen_ofRowFun _ _ _ _ i

end SchurComplement

section ComplementIdentity

variable {R : Type*} [CommRing R] {d : ℕ}

/-- `x'_e = ∏_{j ≠ e} x_j`. -/
@[expose] def xcomp (x : Fin d → R) : Fin d → R := fun e => ∏ j ∈ univ.erase e, x j

theorem mul_xcomp (x : Fin d → R) (i : Fin d) : x i * xcomp x i = ∏ j, x j :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

theorem det_alt_xcomp (γ : YoungDiagram) (s : ℕ) (hs : γ.rowLen 0 ≤ s) (x : Fin d → R) :
    (∏ i, x i ^ (s + d - 1)) * (alternantMatrix γ (xcomp x)).det =
      (∏ j : Fin d, (∏ i, x i) ^ (γ.rowLen j + (d - 1 - j))) *
        (Matrix.of fun i (j : Fin d) => x i ^ (s - γ.rowLen j + j)).det := by
  have hle : ∀ j : Fin d, γ.rowLen j + (d - 1 - j) ≤ s + d - 1 := by
    intro j
    have := γ.rowLen_anti 0 j (Nat.zero_le _)
    omega
  have h1 : Matrix.diagonal (fun i => x i ^ (s + d - 1)) * alternantMatrix γ (xcomp x) =
      (Matrix.of fun i (j : Fin d) => x i ^ (s - γ.rowLen j + j)) *
        Matrix.diagonal (fun j : Fin d => (∏ i, x i) ^ (γ.rowLen j + (d - 1 - j))) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [alternantMatrix, Matrix.of_apply]
    rw [← mul_xcomp x i, mul_pow]
    have : s + d - 1 = (s - γ.rowLen j + j) + (γ.rowLen j + (d - 1 - j)) := by
      have := hle j
      have := γ.rowLen_anti 0 j (Nat.zero_le _)
      omega
    rw [this, pow_add]
    ring
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at h2
  rw [h2, mul_comm]

theorem compDiag_colLen_le (γ : YoungDiagram) (s d : ℕ) : (compDiag γ s d).colLen 0 ≤ d := by
  rw [← YoungAux.rowLen_eq_zero_iff, compDiag_rowLen]
  simp [compRows]

theorem compDiag_bot (d : ℕ) : compDiag ⊥ 0 d = ⊥ :=
  YoungAux.ext_rowLen fun i => by
    rw [compDiag_rowLen, YoungAux.rowLen_bot]
    simp [compRows]

theorem of_pow_eq_submatrix (γ : YoungDiagram) (s : ℕ) {R : Type*} [CommRing R] (x : Fin d → R) :
    (Matrix.of fun i (j : Fin d) => x i ^ (s - γ.rowLen j + j)) =
      (alternantMatrix (compDiag γ s d) x).submatrix id Fin.revPerm := by
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id, alternantMatrix, compDiag_rowLen,
    compRows, Fin.revPerm_apply, Fin.val_rev]
  have hj := j.isLt
  rw [ite_eq_left (by omega), show d - 1 - (d - (↑j + 1)) = (j : ℕ) by omega]

/-- **The complement identity** `s_γ(x') = s_{γ^c}(x)`, `x'_e = ∏_{j ≠ e} x_j`. -/
theorem schurPoly_xcomp (γ : YoungDiagram) (s : ℕ) (hγ : γ.colLen 0 ≤ d) (hcard : γ.card = s)
    (x : Fin d → ℝ) : schurPoly γ (xcomp x) = schurPoly (compDiag γ s d) x := by
  set X : Fin d → MvPolynomial (Fin d) ℝ := MvPolynomial.X
  set P : MvPolynomial (Fin d) ℝ := ∏ i, X i
  have hsum : ∑ j : Fin d, γ.rowLen j = s := by
    rw [← hcard, YoungAux.card_eq_sum_rowLen γ hγ, Fin.sum_univ_eq_sum_range (fun i => γ.rowLen i)]
  have hs : γ.rowLen 0 ≤ s := by
    cases d with
    | zero => rw [(YoungAux.rowLen_eq_zero_iff γ 0).2 hγ]; exact Nat.zero_le _
    | succ d' =>
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j : Fin (d' + 1) => γ.rowLen j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (d' + 1)))
  have hprodpow : ∀ a : ℕ, ∏ i, X i ^ a = P ^ a := fun a => Finset.prod_pow _ _ _
  have hE1 := det_alt_xcomp γ s hs X
  have hE0 := det_alt_xcomp ⊥ 0 (by simp [YoungAux.rowLen_bot]) X
  rw [of_pow_eq_submatrix, Matrix.det_permute'] at hE1 hE0
  rw [compDiag_bot, alternantMatrix_bot, alternantMatrix_bot] at hE0
  rw [← schurPoly_mul_vandermonde γ hγ, ← schurPoly_mul_vandermonde _ (compDiag_colLen_le γ s d)]
    at hE1
  simp only [YoungAux.rowLen_bot, zero_add] at hE0
  rw [hprodpow] at hE1 hE0
  have hsplit : ∏ j : Fin d, P ^ (γ.rowLen j + (d - 1 - j)) = P ^ s * ∏ j : Fin d,
    P ^ (d - 1 - j) := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pow_add _ _ _
  rw [hsplit] at hE1
  set V' := (vandermondeRev (xcomp X)).det
  set V := (vandermondeRev X).det
  set Q0 := ∏ j : Fin d, P ^ (d - 1 - j)
  have hV : V ≠ 0 := by
    intro h
    have hb : (⊥ : YoungDiagram).colLen 0 ≤ d :=
      (YoungAux.rowLen_eq_zero_iff _ _).1 (YoungAux.rowLen_bot d)
    have hc := coeff_det_alternantMatrix (d := d) ⊥ ⊥ hb hb
    rw [alternantMatrix_bot] at hc
    change V.coeff _ = _ at hc
    rw [h] at hc
    simp at hc
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i
  have hσ : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤ)) :
      MvPolynomial (Fin d) ℝ) ≠ 0 := by
    have h2 : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤ)) :
        MvPolynomial (Fin d) ℝ) * (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤ)) :
        MvPolynomial (Fin d) ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    exact left_ne_zero_of_mul_eq_one h2
  have hV' : V' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hE0
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ hP)
      (mul_ne_zero hσ hV)) hE0.symm
  have key : P ^ (s + d - 1) * V' * (schurPoly γ (xcomp X) - schurPoly (compDiag γ s d) X) = 0 := by
    have hd0 : d = 0 → s = 0 := fun h => by subst h; simpa using hsum.symm
    have h2 : P ^ (s + d - 1) = P ^ s * P ^ (d - 1) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hE1 - P ^ s * schurPoly (compDiag γ s d) X * hE0 -
      V' * schurPoly (compDiag γ s d) X * h2
  have hne : P ^ (s + d - 1) * V' ≠ 0 := mul_ne_zero (pow_ne_zero _ hP) hV'
  have heq : schurPoly γ (xcomp X) = schurPoly (compDiag γ s d) X :=
    sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)
  have := congrArg (MvPolynomial.eval x) heq
  rw [map_schurPoly, map_schurPoly] at this
  convert this using 2
  · funext i; simp [xcomp, X]
  · funext i; simp [X]

end ComplementIdentity

section RestrictedIndependence

/-- **Linear independence of Schur polynomials with at most `d` rows**, against one more
Schur polynomial `s_G`. -/
theorem coeff_eq_zero_of_sum_schurPoly {N d : ℕ} (c : Nat.Partition N → ℝ) (G : YoungDiagram)
    (hG : G.colLen 0 ≤ d) (c0 : ℝ)
    (h : ∀ x : Fin d → ℝ, ∑ ν, c ν * schurPoly (YoungDiagram.ofPartition ν) x =
      c0 * schurPoly G x)
    (ν0 : Nat.Partition N) (hν0 : (YoungDiagram.ofPartition ν0).colLen 0 ≤ d)
    (hne : YoungDiagram.ofPartition ν0 ≠ G) : c ν0 = 0 := by
  set X : Fin d → MvPolynomial (Fin d) ℝ := MvPolynomial.X
  have hP : ∑ ν, C (c ν) * schurPoly (YoungDiagram.ofPartition ν) X = C c0 * schurPoly G X := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_mul, eval_C]
    have hs : ∀ μ : YoungDiagram, eval x (schurPoly μ X) = schurPoly μ x := fun μ => by
      have := map_schurPoly (eval x) μ X
      simpa [X] using this
    simp_rw [hs]
    exact h x
  have hA : ∑ ν ∈ univ.filter (fun ν : Nat.Partition N => (YoungDiagram.ofPartition ν).colLen 0 ≤
    d),
      C (c ν) * (alternantMatrix (YoungDiagram.ofPartition ν) X).det =
      C c0 * (alternantMatrix G X).det := by
    have := congrArg (· * (vandermondeRev X).det) hP
    simp only [Finset.sum_mul] at this
    rw [mul_assoc, schurPoly_mul_vandermonde G hG] at this
    rw [← this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hν
    · rw [mul_assoc, schurPoly_mul_vandermonde _ hν]
    · rw [schurPoly_zero_of_lt_colLen (by omega)]; simp
  have hc := congrArg
    (fun P : MvPolynomial (Fin d) ℝ => P.coeff
      (Finsupp.equivFunOnFinite.symm (shiftedRowLen (YoungDiagram.ofPartition ν0) d))) hA
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
  rw [coeff_det_alternantMatrix G _ hG hν0, ite_eq_right (fun h' => hne h'.symm), mul_zero,
    Finset.sum_eq_single ν0] at hc
  · rw [coeff_det_alternantMatrix _ _ hν0 hν0, ite_eq_left rfl, mul_one] at hc
    exact hc
  · intro ν hν hne'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    rw [coeff_det_alternantMatrix _ _ hν hν0,
      ite_eq_right (fun h => hne' (ofPartition_injective (n := N) h)), mul_zero]
  · intro h0
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ ν0, hν0⟩) h0

end RestrictedIndependence


section HodgeDual

variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}

/-- The kernel form `Θ(P) = ∑ a(e) ā(e') bar(w)(g) w(π_M(c, g)) P(e, e', c, g)`. -/
@[expose] noncomputable def thetaP (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (M : L → Option (Fin (n + 2)))
    (P : (L → Fin (n + 2)) → (L → Fin (n + 2)) → (L → Fin (n + 2)) → (Fin (n + 2) → Fin (n +
      2)) → ℂ) :
    ℂ :=
  ∑ e', ∑ g, ∑ e, ∑ c, a e * star (a e') * star (w g) * w (mRight M c g) * P e e' c g

theorem thetaP_sum {ι : Type*} (s : Finset ι) (a : (L → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (M : L → Option (Fin (n + 2)))
    (f : ι → (L → Fin (n + 2)) → (L → Fin (n + 2)) → (L → Fin (n + 2)) → (Fin (n + 2) → Fin (n +
      2)) → ℂ) :
    thetaP a w M (fun e e' c g => ∑ i ∈ s, f i e e' c g) = ∑ i ∈ s, thetaP a w M (f i) := by
  unfold thetaP
  simp_rw [Finset.mul_sum]
  conv_lhs => enter [2, e', 2, g, 2, e]; rw [Finset.sum_comm]
  conv_lhs => enter [2, e', 2, g]; rw [Finset.sum_comm]
  conv_lhs => enter [2, e']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The image of the matched right slot. -/
@[expose] def gam (M : L → Option (Fin (n + 2))) (g : Fin (n + 2) → Fin (n +
    2)) (l : L) : Fin (n + 2) :=
  (M l).elim 0 g

omit [Fintype L] [DecidableEq L] in
theorem mLeft_eq_ite (M : L → Option (Fin (n + 2))) (f : L → Fin (n + 2))
    (g : Fin (n + 2) → Fin (n + 2)) (l : L) :
    mLeft M f g l = if (M l).isSome then gam M g l else f l := by
  unfold mLeft gam
  cases M l <;> simp

/-- The kernel of the swaps. -/
@[expose] noncomputable def kerO (M : L → Option (Fin (n + 2))) (l : L) (e e' c γ : Fin (n +
    2)) : ℂ :=
  (if c = e' then 1 else 0) * (if e = (if (M l).isSome then γ else e') then 1 else 0)

theorem mVal_eq_thetaP (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (M : L → Option (Fin (n + 2))) :
    mVal a w M = thetaP a w M
      (fun e e' c g => ∏ l, kerO M l (e l) (e' l) (c l) (gam M g l)) := by
  unfold mVal thetaP
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun g _ => ?_
  have hprod : ∀ e c : L → Fin (n + 2), ∏ l, kerO M l (e l) (e' l) (c l) (gam M g l) =
      (if c = e' then 1 else 0) * (if e = mLeft M e' g then 1 else 0) := by
    intro e c
    simp only [kerO, Finset.prod_mul_distrib, Finset.prod_boole]
    congr 1
    · simp [funext_iff]
    · simp [funext_iff, mLeft_eq_ite]
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (mLeft M e' g)]
  · rw [Finset.sum_eq_single e']
    · simp only [↓reduceIte]; ring
    · intro c _ hc; simp [hc]
    · simp
  · intro e _ he
    exact Finset.sum_eq_zero fun c _ => by simp [he]
  · simp

/-- The Hodge dual `ã(F) = ∑_e ā(e) ∏_l ε(e_l, F_l)` on blocks of `n + 1` slots. -/
@[expose] noncomputable def dualT (a : (L → Fin (n + 2)) → ℂ) : (L × Fin (n + 1) → Fin (n + 2)) →
    ℂ :=
  fun F => ∑ e, star (a e) * ∏ l, epsLC (e l) (fun x => F (l, x))

/-- The dual matching, using the first slot of each block. -/
@[expose] def dualM (M : L → Option (Fin (n + 2))) : L × Fin (n + 1) → Option (Fin (n + 2)) :=
  fun ix => if ix.2 = 0 then M ix.1 else none

/-- The restriction of a matching to `I`. -/
@[expose] def restr (M : L → Option (Fin (n + 2))) (I : Finset L) : L → Option (Fin (n + 2)) :=
  fun l => if l ∈ I then M l else none

theorem star_epsLC {m : ℕ} (e : Fin (m + 1)) (G : Fin m → Fin (m + 1)) :
    star (epsLC e G) = epsLC e G := by
  unfold epsLC sgnC
  split_ifs <;> simp

theorem sum_blocks {m : ℕ} {X : Type*} [Fintype X] (h : L → (Fin m → X) → ℂ) :
    ∑ F : L × Fin m → X, ∏ l, h l (fun x => F (l, x)) = ∏ l, ∑ G : Fin m → X, h l G := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry L (Fin m) X) _ _ (fun F => rfl)

omit [Fintype L] in
theorem isPInj_dualM_restr {M : L → Option (Fin (n + 2))} (hM : IsPInj M) (I : Finset L) :
    IsPInj (dualM (restr M I)) := by
  rintro ⟨l, x⟩ ⟨l', x'⟩ j h h'
  simp only [dualM, restr] at h h'
  by_cases hx : x = 0
  · by_cases hx' : x' = 0
    · subst hx; subst hx'
      by_cases hl : l ∈ I <;> by_cases hl' : l' ∈ I <;> simp only [hl, hl', ite_true, ite_false,
        reduceCtorEq] at h h'
      rw [hM l l' j h h']
    · simp [hx'] at h'
  · simp [hx] at h

theorem mLeft_dualM_restr (M : L → Option (Fin (n + 2))) {I : Finset L} (hI : I ⊆ msupp M)
    (F : L × Fin (n + 1) → Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)) (l : L) :
    (fun x => mLeft (dualM (restr M I)) F g (l, x)) =
      if l ∈ I then Function.update (fun x => F (l, x)) 0 (gam M g l) else fun x => F (l, x) := by
  funext x
  simp only [mLeft, dualM, restr]
  by_cases hl : l ∈ I
  · have hs : (M l).isSome := by
      have := hI hl; simpa [msupp] using this
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
    by_cases hx : x = 0
    · subst hx; simp [hl, hj, gam]
    · simp [hl, hx]
  · simp [hl]

/-- The pinned value of the dual matching on the right slots. -/
@[expose] def cstar (M : L → Option (Fin (n + 2))) (I : Finset L) (F : L × Fin (n + 1) → Fin (n +
    2))
    (e' : L → Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)) : L → Fin (n + 2) :=
  fun l => if l ∈ I then F (l, 0) else if (M l).isSome then gam M g l else e' l

theorem mRight_dualM_restr {M : L → Option (Fin (n + 2))} (hM : IsPInj M) {I : Finset L}
    (F : L × Fin (n + 1) → Fin (n + 2)) (e' : L → Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)) :
    mRight (dualM (restr M I)) F g = mRight M (cstar M I F e' g) g := by
  funext j
  by_cases hj : ∃ l, M l = some j
  · obtain ⟨l, hl⟩ := hj
    rw [mRight_of_some hM hl]
    by_cases hlI : l ∈ I
    · have hd : dualM (restr M I) (l, 0) = some j := by simp [dualM, restr, hlI, hl]
      rw [mRight_of_some (isPInj_dualM_restr hM I) hd]
      simp [cstar, hlI]
    · have hnot : ∀ ix, dualM (restr M I) ix ≠ some j := by
        rintro ⟨l', x⟩ h
        simp only [dualM, restr] at h
        split_ifs at h with h1 h2
        · exact hlI (hM l' l j h hl ▸ h2)
      rw [mRight_of_not hnot]
      simp [cstar, hlI, hl, gam]
  · have hnot : ∀ ix, dualM (restr M I) ix ≠ some j := by
      rintro ⟨l', x⟩ h
      simp only [dualM, restr] at h
      split_ifs at h with h1 h2
      exact hj ⟨l', h⟩
    have hnot' : ∀ l, M l ≠ some j := fun l h => hj ⟨l, h⟩
    rw [mRight_of_not hnot, mRight_of_not hnot']

/-- The kernel of the dual matching restricted to `I`. -/
@[expose] noncomputable def kerD (M : L → Option (Fin (n + 2))) (I : Finset L) (l : L)
    (e e' c γ : Fin (n + 2)) : ℂ :=
  if l ∈ I then kap e e' c γ else
    ((n + 1).factorial : ℂ) * ((if e = e' then 1 else 0) *
      (if c = (if (M l).isSome then γ else e') then 1 else 0))

/-- `∏_l ε(e_l, F_l)`. -/
@[expose] noncomputable def psiE (e : L → Fin (n + 2)) (F : L × Fin (n + 1) → Fin (n + 2)) : ℂ :=
  ∏ l, epsLC (e l) (fun x => F (l, x))

omit [Fintype L] in
theorem kerD_eq_sum (M : L → Option (Fin (n + 2))) (I : Finset L) (l : L)
    (e e' c : Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)) :
    kerD M I l e e' c (gam M g l) = ∑ G : Fin (n + 1) → Fin (n + 2),
      epsLC e G * epsLC e' (if l ∈ I then Function.update G 0 (gam M g l) else G) *
        (if c = (if l ∈ I then G 0 else if (M l).isSome then gam M g l else e') then 1 else 0) := by
  unfold kerD
  by_cases hl : l ∈ I
  · simp only [hl, ↓reduceIte, kap]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hc : c = G 0
    · simp [hc]
    · simp [hc, Ne.symm hc]
  · simp only [hl, ↓reduceIte]
    simp_rw [← Finset.sum_mul, sum_epsLC_mul_epsLC]
    split_ifs <;> simp

theorem mVal_dual_eq_thetaP (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    {M : L → Option (Fin (n + 2))} (hM : IsPInj M) {I : Finset L} (hI : I ⊆ msupp M) :
    mVal (dualT a) w (dualM (restr M I)) = thetaP a w M
      (fun e e' c g => ∏ l, kerD M I l (e l) (e' l) (c l) (gam M g l)) := by
  have hterm : ∀ (F : L × Fin (n + 1) → Fin (n + 2)) (g : Fin (n + 2) → Fin (n + 2)),
      star (dualT a F) * star (w g) *
        (dualT a (mLeft (dualM (restr M I)) F g) * w (mRight (dualM (restr M I)) F g)) =
      ∑ e, ∑ e', ∑ c, a e * star (a e') * star (w g) * w (mRight M c g) *
        (psiE e F * psiE e' (mLeft (dualM (restr M I)) F g) *
          (if c = cstar M I F e' g then 1 else 0)) := by
    intro F g
    have h1 : star (dualT a F) = ∑ e, a e * psiE e F := by
      simp only [dualT, star_sum, star_mul', star_star, star_prod, star_epsLC, psiE]
    have h2 : dualT a (mLeft (dualM (restr M I)) F g) * w (mRight (dualM (restr M I)) F g) =
        ∑ e', ∑ c, star (a e') * psiE e' (mLeft (dualM (restr M I)) F g) *
          (w (mRight M c g) * (if c = cstar M I F e' g then 1 else 0)) := by
      simp only [dualT, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [mRight_dualM_restr hM F e' g, ← Finset.mul_sum]
      simp [psiE]
    rw [h1, h2, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  unfold mVal
  simp_rw [hterm]
  unfold thetaP
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, g]; rw [Finset.sum_comm]
  conv_lhs => enter [2, g, 2, e]; rw [Finset.sum_comm]
  conv_lhs => enter [2, g, 2, e, 2, e']; rw [Finset.sum_comm]
  conv_lhs => enter [2, g]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hblock : ∀ F : L × Fin (n + 1) → Fin (n + 2),
      psiE e F * psiE e' (mLeft (dualM (restr M I)) F g) *
        (if c = cstar M I F e' g then 1 else 0) =
      ∏ l, (fun (l : L) (G : Fin (n + 1) → Fin (n + 2)) =>
        epsLC (e l) G * epsLC (e' l) (if l ∈ I then Function.update G 0 (gam M g l) else G) *
          (if c l = (if l ∈ I then G 0 else if (M l).isSome then gam M g l else e' l) then 1
            else 0))
        l (fun x => F (l, x)) := by
    intro F
    simp only [psiE, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [mLeft_dualM_restr M hI F g l]
    · rw [Finset.prod_boole]
      simp only [funext_iff, cstar, Finset.mem_univ, true_implies]
  rw [Finset.sum_congr rfl fun F _ => hblock F]
  refine (sum_blocks (L := L) (fun (l : L) (G : Fin (n + 1) → Fin (n + 2)) =>
    epsLC (e l) G * epsLC (e' l) (if l ∈ I then Function.update G 0 (gam M g l) else G) *
      (if c l = (if l ∈ I then G 0 else if (M l).isSome then gam M g l else e' l) then 1
        else 0))).trans
    ?_
  exact Finset.prod_congr rfl fun l _ => (kerD_eq_sum M I l _ _ _ g).symm

theorem thetaP_mul (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (M : L → Option (Fin (n + 2))) (r : ℂ)
    (P : (L → Fin (n + 2)) → (L → Fin (n + 2)) → (L → Fin (n + 2)) → (Fin (n + 2) → Fin (n +
      2)) → ℂ) :
    thetaP a w M (fun e e' c g => r * P e e' c g) = r * thetaP a w M P := by
  unfold thetaP
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The Hodge identity for one matching**. -/
theorem mVal_hodge (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    {M : L → Option (Fin (n + 2))} (hM : IsPInj M) :
    ((n + 1).factorial : ℂ) ^ Fintype.card L * mVal a w M =
      ∑ I ∈ (msupp M).powerset, (-((n + 1 : ℕ) : ℂ)) ^ I.card *
        mVal (dualT a) w (dualM (restr M I)) := by
  rw [mVal_eq_thetaP, Finset.sum_congr rfl fun I hI =>
    by rw [mVal_dual_eq_thetaP a w hM (Finset.mem_powerset.1 hI)]]
  simp_rw [← thetaP_mul]
  rw [← thetaP_sum]
  congr 1
  funext e e' c g
  set S := msupp M
  set cf : ℂ := ((n + 1).factorial : ℂ)
  have hsplit : ∀ F : L → ℂ, ∏ l, F l = (∏ l ∈ S, F l) * ∏ l ∈ Sᶜ, F l := fun F =>
    (Finset.prod_mul_prod_compl S F).symm
  -- left side
  have hL : cf ^ Fintype.card L * ∏ l, kerO M l (e l) (e' l) (c l) (gam M g l) =
      (∏ l ∈ S, ((-((n + 1 : ℕ) : ℂ)) * kap (e l) (e' l) (c l) (gam M g l) +
        cf * ((if e l = e' l then 1 else 0) * (if c l = gam M g l then 1 else 0)))) *
      ∏ l ∈ Sᶜ, cf * ((if e l = e' l then 1 else 0) * (if c l = e' l then 1 else 0)) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun l hl => ?_
      have hs : (M l).isSome := by simpa [S, msupp] using hl
      have hb := block_identity (e l) (e' l) (c l) (gam M g l)
      simp only [kerO, hs, ↓reduceIte]
      rw [hb]; ring
    · refine Finset.prod_congr rfl fun l hl => ?_
      have hs : ¬ (M l).isSome := by simpa [S, msupp] using hl
      simp only [kerO, hs, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hL, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIS : I ⊆ S := Finset.mem_powerset.1 hI
  rw [hsplit, ← Finset.prod_sdiff hIS]
  have h1 : ∏ l ∈ I, kerD M I l (e l) (e' l) (c l) (gam M g l) =
      ∏ l ∈ I, kap (e l) (e' l) (c l) (gam M g l) :=
    Finset.prod_congr rfl fun l hl => by simp [kerD, hl]
  have h2 : ∏ l ∈ S \ I, kerD M I l (e l) (e' l) (c l) (gam M g l) =
      ∏ l ∈ S \ I, cf * ((if e l = e' l then 1 else 0) * (if c l = gam M g l then 1 else 0)) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlI : l ∉ I := (Finset.mem_sdiff.1 hl).2
    have hs : (M l).isSome := by simpa [S, msupp] using (Finset.mem_sdiff.1 hl).1
    simp [kerD, hlI, hs, cf]
  have h3 : ∏ l ∈ Sᶜ, kerD M I l (e l) (e' l) (c l) (gam M g l) =
      ∏ l ∈ Sᶜ, cf * ((if e l = e' l then 1 else 0) * (if c l = e' l then 1 else 0)) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hs : ¬ (M l).isSome := by simpa [S, msupp] using hl
    have hlI : l ∉ I := fun h => hs (by simpa [S, msupp] using hIS h)
    simp [kerD, hlI, hs, cf]
  rw [h1, h2, h3, Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The block shear `(l, x) ↦ (l, π_l x)`. -/
@[expose] def blockShear (π : L → Perm (Fin (n + 1))) : Perm (L × Fin (n + 1)) :=
  Equiv.prodShear (Equiv.refl L) π

theorem dualT_comp_blockShear (a : (L → Fin (n + 2)) → ℂ) (π : L → Perm (Fin (n + 1)))
    (F : L × Fin (n + 1) → Fin (n + 2)) :
    dualT a (F ∘ blockShear π) = (∏ l, ((Perm.sign (π l) : ℤ) : ℂ)) * dualT a F := by
  unfold dualT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : ∀ l, epsLC (e l) (fun x => (F ∘ blockShear π) (l, x)) =
      ((Perm.sign (π l) : ℤ) : ℂ) * epsLC (e l) (fun x => F (l, x)) := by
    intro l
    have : (fun x => (F ∘ blockShear π) (l, x)) = (fun x => F (l, x)) ∘ π l := by
      funext x; simp [blockShear, Equiv.prodShear_apply]
    rw [this, epsLC_comp_perm]
  simp_rw [h, Finset.prod_mul_distrib]
  ring

omit [DecidableEq L] in
theorem star_prod_sign_mul (π : L → Perm (Fin (n + 1))) :
    star (∏ l, ((Perm.sign (π l) : ℤ) : ℂ)) * (∏ l, ((Perm.sign (π l) : ℤ) : ℂ)) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l _ => ?_
  rcases Int.units_eq_one_or (Perm.sign (π l)) with h | h <;> simp [h]

/-- The block matching with matched sub-slots `χ`. -/
@[expose] def blockM (M : L → Option (Fin (n + 2))) (χ : L → Fin (n + 1)) :
    L × Fin (n + 1) → Option (Fin (n + 2)) :=
  fun ix => if ix.2 = χ ix.1 then M ix.1 else none

omit [Fintype L] [DecidableEq L] in
theorem blockM_comp_blockShear (M : L → Option (Fin (n + 2))) (χ : L → Fin (n + 1)) :
    blockM M χ ∘ blockShear (fun l => swap 0 (χ l)) = dualM M := by
  funext ⟨l, x⟩
  simp only [Function.comp_apply, blockShear, Equiv.prodShear_apply, Equiv.refl_apply, blockM,
    dualM]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (swap 0 (χ l)) h
    rwa [swap_apply_self, swap_apply_right] at this
  · rintro rfl; exact swap_apply_left _ _

theorem mVal_blockM (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    {M : L → Option (Fin (n + 2))} (hM : IsPInj M) (χ : L → Fin (n + 1)) :
    mVal (dualT a) w (blockM M χ) = mVal (dualT a) w (dualM M) := by
  have hB : IsPInj (blockM M χ) := by
    rintro ⟨l, x⟩ ⟨l', x'⟩ j h h'
    simp only [blockM] at h h'
    split_ifs at h h' with h1 h2
    obtain rfl := hM l l' j h h'
    rw [h1, h2]
  have key := mVal_comp_perm (dualT a) w hB (blockShear (fun l => swap (0 : Fin (n + 1)) (χ l)))
    (∏ l, ((Perm.sign (swap (0 : Fin (n + 1)) (χ l)) : ℤ) : ℂ)) (star_prod_sign_mul _)
    (dualT_comp_blockShear a (fun l => swap (0 : Fin (n + 1)) (χ l)))
  rw [blockM_comp_blockShear] at key
  exact key.symm

omit [Fintype L] in
theorem swap_eq_blockShear (l : L) (x x' : Fin (n + 1)) :
    swap (l, x) (l, x') = blockShear (Function.update (fun _ => (1 : Perm (Fin (n + 1)))) l
      (swap x x')) := by
  ext ⟨l', y⟩ : 1
  simp only [blockShear, Equiv.prodShear_apply, Equiv.refl_apply]
  by_cases hl : l' = l
  · subst hl
    simp only [Function.update_self]
    by_cases hy : y = x
    · subst hy; simp
    · by_cases hy' : y = x'
      · subst hy'; simp
      · rw [swap_apply_of_ne_of_ne (by simp [hy]) (by simp [hy']), swap_apply_of_ne_of_ne hy hy']
  · rw [swap_apply_of_ne_of_ne (by simp [hl]) (by simp [hl]), Function.update_of_ne hl]
    simp

theorem dualT_antisymm (a : (L → Fin (n + 2)) → ℂ) (l : L) {x x' : Fin (n + 1)} (hxx : x ≠ x')
    (F : L × Fin (n + 1) → Fin (n + 2)) :
    dualT a (F ∘ swap (l, x) (l, x')) = -dualT a F := by
  rw [swap_eq_blockShear, dualT_comp_blockShear]
  have : ∏ l', ((Perm.sign (Function.update (fun _ => (1 : Perm (Fin (n + 1)))) l
      (swap x x') l') : ℤ) : ℂ) = -1 := by
    rw [Finset.prod_eq_single l (fun l' _ hl' => by simp [Function.update_of_ne hl'])
      (by simp)]
    simp [Perm.sign_swap hxx]
  rw [this]; ring

/-- A matching of the dual slots hitting each block at most once. -/
@[expose] def BlockGood (M : L × Fin (n + 1) → Option (Fin (n + 2))) : Prop :=
  ∀ l x x', (M (l, x)).isSome → (M (l, x')).isSome → x = x'

instance (M : L × Fin (n + 1) → Option (Fin (n + 2))) : Decidable (BlockGood M) := by
  unfold BlockGood; infer_instance

theorem mVal_dualT_eq_zero_of_not_good (a : (L → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w)
    {M : L × Fin (n + 1) → Option (Fin (n + 2))} (hM : IsPInj M) (hg : ¬ BlockGood M) :
    mVal (dualT a) w M = 0 := by
  simp only [BlockGood, not_forall] at hg
  obtain ⟨l, x, x', h1, h2, hne⟩ := hg
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 h2
  exact mVal_eq_zero_of_antisymm _ w hw hM (by simp [hne]) hj hj'
    (fun F => dualT_antisymm a l hne F)

omit [Fintype L] [DecidableEq L] in
theorem isPInj_blockM {M : L → Option (Fin (n + 2))} (hM : IsPInj M) (χ : L → Fin (n + 1)) :
    IsPInj (blockM M χ) := by
  rintro ⟨l, x⟩ ⟨l', x'⟩ j h h'
  simp only [blockM] at h h'
  split_ifs at h h' with h1 h2
  obtain rfl := hM l l' j h h'
  rw [h1, h2]

omit [Fintype L] [DecidableEq L] in
theorem blockGood_blockM (M : L → Option (Fin (n + 2))) (χ : L → Fin (n + 1)) :
    BlockGood (blockM M χ) := by
  intro l x x' h1 h2
  simp only [blockM] at h1 h2
  split_ifs at h1 h2 with e1 e2 <;> simp_all

omit [DecidableEq L] in
theorem card_msupp_blockM (M : L → Option (Fin (n + 2))) (χ : L → Fin (n + 1)) :
    (msupp (blockM M χ)).card = (msupp M).card := by
  classical
  have key : ∀ l x, (blockM M χ (l, x)).isSome ↔ ((M l).isSome ∧ x = χ l) := by
    intro l x; simp only [blockM]; split_ifs with h <;> simp [h]
  have : msupp (blockM M χ) = (msupp M).image (fun l => (l, χ l)) := by
    ext ⟨l, x⟩
    rw [Finset.mem_image]
    simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨l, h, rfl, rfl⟩
    · rintro ⟨l', h, rfl, rfl⟩; exact ⟨h, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun l l' h => (Prod.mk.inj h).1)]

/-- **Regrouping of the dual matchings by blocks.** -/
theorem mPhi_dualT (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (hw : IsSymT w) (z : ℂ) :
    mPhi (dualT a) w z = ∑ M ∈ univ.filter (fun M : L → Option (Fin (n + 2)) => IsPInj M),
      (∏ i ∈ Ico (msupp M).card (n + 2), (z + i)) * (((n + 1 : ℕ) : ℂ) ^ (msupp M).card *
        mVal (dualT a) w (dualM M)) := by
  unfold mPhi
  rw [← Finset.sum_filter_add_sum_filter_not _ BlockGood]
  rw [Finset.sum_eq_zero (s := filter (fun M => ¬ BlockGood M) _) (fun M hM => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    rw [mVal_dualT_eq_zero_of_not_good a w hw hM.1 hM.2, mul_zero]), add_zero]
  have hval : ∀ M ∈ univ.filter (fun M : L → Option (Fin (n + 2)) => IsPInj M),
      (∏ i ∈ Ico (msupp M).card (n + 2), (z + i)) * (((n + 1 : ℕ) : ℂ) ^ (msupp M).card *
        mVal (dualT a) w (dualM M)) =
      ∑ χ ∈ univ.filter (fun χ : L → Fin (n + 1) => ∀ l, M l = none → χ l = 0),
        (∏ i ∈ Ico (msupp (blockM M χ)).card (n + 2), (z + i)) *
          mVal (dualT a) w (blockM M χ) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    simp_rw [card_msupp_blockM, mVal_blockM a w hM]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((univ.filter (fun χ : L → Fin (n + 1) => ∀ l, M l = none → χ l = 0)).card : ℂ)
        = ((n + 1 : ℕ) : ℂ) ^ (msupp M).card := by
      have hpi : univ.filter (fun χ : L → Fin (n + 1) => ∀ l, M l = none → χ l = 0) =
          Fintype.piFinset (fun l => univ.filter (fun x : Fin (n + 1) => M l = none → x = 0)) := by
        ext χ; simp [Fintype.mem_piFinset]
      have hl : ∀ l, (univ.filter (fun x : Fin (n + 1) => M l = none → x = 0)).card =
          if (M l).isSome then n + 1 else 1 := by
        intro l
        cases hM : M l with
        | none => simp [Finset.filter_eq']
        | some j => simp
      rw [hpi, Fintype.card_piFinset, Finset.prod_congr rfl (fun l _ => hl l), Finset.prod_ite,
        Finset.prod_const, Finset.prod_const_one, mul_one]
      simp [msupp]
    rw [hcard]; ring
  rw [Finset.sum_congr rfl hval, Finset.sum_sigma', Finset.filter_filter]
  refine (Finset.sum_bij (fun x _ => blockM x.1 x.2) ?_ ?_ ?_ (fun x _ => rfl)).symm
  · rintro ⟨M, χ⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨isPInj_blockM hx.1 χ, blockGood_blockM M χ⟩
  · rintro ⟨M, χ⟩ hx ⟨M₂, χ₂⟩ hx₂ he
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx₂ he
    have hpt : ∀ l, M l = M₂ l ∧ χ l = χ₂ l := by
      intro l
      cases hMl : M l with
      | some j =>
        have h1 : blockM M₂ χ₂ (l, χ l) = some j := by
          rw [← he]; simp [blockM, hMl]
        simp only [blockM] at h1
        split_ifs at h1 with h2
        exact ⟨h1.symm, h2⟩
      | none =>
        have hχ := hx.2 l hMl
        cases hM2 : M₂ l with
        | some j' =>
          have h1 : blockM M χ (l, χ₂ l) = some j' := by
            rw [he]; simp [blockM, hM2]
          simp [blockM, hMl] at h1
        | none => exact ⟨rfl, by rw [hχ, hx₂.2 l hM2]⟩
    have hM : M = M₂ := funext fun l => (hpt l).1
    have hχ : χ = χ₂ := funext fun l => (hpt l).2
    subst hM; subst hχ; rfl
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨hP, hG⟩ := hM
    let χ : L → Fin (n + 1) := fun l =>
      if h : ∃ x, (M (l, x)).isSome then h.choose else 0
    let M₀ : L → Option (Fin (n + 2)) := fun l =>
      if h : ∃ x, (M (l, x)).isSome then M (l, h.choose) else none
    have hblock : blockM M₀ χ = M := by
      funext ⟨l, x⟩
      simp only [blockM, M₀, χ]
      by_cases h : ∃ x, (M (l, x)).isSome
      · rw [difPos h, difPos h]
        split_ifs with hx
        · rw [hx]
        · have hs : ¬ (M (l, x)).isSome := fun hs => hx (hG l x _ hs h.choose_spec)
          simp only [Option.not_isSome_iff_eq_none] at hs
          exact hs.symm
      · rw [difNeg h, difNeg h]
        have : ¬ (M (l, x)).isSome := fun hs => h ⟨x, hs⟩
        simp at this
        split_ifs <;> simp [this]
    refine ⟨⟨M₀, χ⟩, ?_, hblock⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun l l' j h h' => ?_, fun l hl => ?_⟩
    · simp only [M₀] at h h'
      split_ifs at h h' with h1 h2
      exact congrArg Prod.fst (hP _ _ _ h h')
    · simp only [M₀] at hl
      simp only [χ]
      split_ifs at hl ⊢ with h1
      · exact absurd h1.choose_spec (by simp [hl])
      · rfl

/-- The extensions of `M'` on the free slots `A`. -/
@[expose] def extSet (M' : L → Option (Fin (n + 2))) (A : Finset L) : Finset (L →
    Option (Fin (n + 2))) :=
  univ.filter fun M => IsPInj M ∧ ∀ l ∉ A, M l = M' l

omit [DecidableEq L] in
theorem card_range_compl {M : L → Option (Fin (n + 2))} (hM : IsPInj M) :
    (univ.filter fun j : Fin (n + 2) => ∀ l, M l ≠ some j).card = n + 2 - (msupp M).card := by
  have himg : (univ.filter fun j : Fin (n + 2) => ¬ ∀ l, M l ≠ some j) =
      (msupp M).image (fun l => (M l).getD 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not,
      Finset.mem_image, msupp]
    constructor
    · rintro ⟨l, hl⟩; exact ⟨l, by simp [hl], by simp [hl]⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
      exact ⟨l, by simp [hj]⟩
  have hinj : Set.InjOn (fun l => (M l).getD 0) (msupp M : Set L) := by
    intro l hl l' hl' he
    simp only [msupp, Finset.coe_filter, Finset.mem_univ, true_and] at hl hl'
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hl'
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact hM _ _ _ hj hj'
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (n + 2)))) (fun j : Fin (n + 2) => ∀ l, M l ≠ some j)
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at h1
  omega

omit [DecidableEq L] in
theorem card_msupp_le_q {M : L → Option (Fin (n + 2))} (hM : IsPInj M) :
    (msupp M).card ≤ n + 2 := by
  have h := card_range_compl hM
  have h2 : (univ.filter fun j : Fin (n + 2) => ∀ l, M l ≠ some j).card ≤ n + 2 := by
    simpa using Finset.card_filter_le (univ : Finset (Fin (n + 2))) _
  clear h h2
  -- injectivity of M on its support into `Fin (n + 2)`
  have hinj : Set.InjOn (fun l => (M l).getD 0) (msupp M : Set L) := by
    intro l hl l' hl' he
    simp only [msupp, Finset.coe_filter, Finset.mem_univ, true_and] at hl hl'
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hl'
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact hM _ _ _ hj hj'
  have := Finset.card_le_card_of_injOn _ (fun l _ => Finset.mem_univ ((M l).getD 0)) hinj
  simp at this
  omega

theorem prod_ext_step (y : ℂ) (m : ℕ) :
    ∏ k ∈ range m, (y + k) + (m : ℂ) * ∏ k ∈ range (m - 1), (y + 1 + k) =
      ∏ k ∈ range m, (y + 1 + k) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    have : ∀ k : ℕ, y + ((k : ℂ) + 1) = y + 1 + k := fun k => by ring
    simp_rw [this]
    ring

/-- **Counting the extensions of a matching.** -/
theorem sum_extSet (z : ℂ) (A : Finset L) :
    ∀ M' : L → Option (Fin (n + 2)), IsPInj M' → (∀ l ∈ A, M' l = none) →
      ∑ M ∈ extSet M' A, ∏ i ∈ Ico (msupp M).card (n + 2), (z + i) =
        ∏ k ∈ range (n + 2 - (msupp M').card), (z + (msupp M').card + A.card + k) := by
  induction A using Finset.induction_on with
  | empty =>
    intro M' hM' _
    have : extSet M' ∅ = {M'} := by
      ext M
      simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, forall_const, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact funext h
      · rintro rfl; exact ⟨hM', fun _ => rfl⟩
    rw [this, Finset.sum_singleton, Finset.prod_Ico_eq_prod_range]
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    refine Finset.prod_congr rfl fun k _ => ?_
    push_cast; ring
  | insert a A ha ih =>
    intro M' hM' hA
    have hMa : M' a = none := hA a (Finset.mem_insert_self a A)
    have hA' : ∀ l ∈ A, M' l = none := fun l hl => hA l (Finset.mem_insert_of_mem hl)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M => M a = none)]
    -- unmatched `a`
    have h1 : (extSet M' (insert a A)).filter (fun M => M a = none) = extSet M' A := by
      ext M
      simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or]
      constructor
      · rintro ⟨⟨hP, hag⟩, hna⟩
        refine ⟨hP, fun l hl => ?_⟩
        by_cases hla : l = a
        · subst hla; rw [hna, hMa]
        · exact hag l ⟨hla, hl⟩
      · rintro ⟨hP, hag⟩
        exact ⟨⟨hP, fun l hl => hag l hl.2⟩, by rw [hag a ha, hMa]⟩
    rw [h1, ih M' hM' hA']
    -- matched `a`
    have h2 : ∑ M ∈ (extSet M' (insert a A)).filter (fun M => ¬ M a = none),
        ∏ i ∈ Ico (msupp M).card (n + 2), (z + i) =
        ∑ j ∈ univ.filter (fun j : Fin (n + 2) => ∀ l, M' l ≠ some j),
          ∑ M ∈ extSet (Function.update M' a (some j)) A,
            ∏ i ∈ Ico (msupp M).card (n + 2), (z + i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun M => (M a).getD 0)
        (t := univ.filter (fun j : Fin (n + 2) => ∀ l, M' l ≠ some j))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        ext M
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hj ⊢
        constructor
        · rintro ⟨⟨⟨hP, hag⟩, hna⟩, hg⟩
          refine ⟨hP, fun l hl => ?_⟩
          by_cases hla : l = a
          · subst hla
            obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hna
            rw [hj'] at hg ⊢
            simp only [Option.getD_some] at hg
            rw [hg, Function.update_self]
          · rw [Function.update_of_ne hla]; exact hag l ⟨hla, hl⟩
        · rintro ⟨hP, hag⟩
          have hMa' : M a = some j := by rw [hag a ha, Function.update_self]
          refine ⟨⟨⟨hP, fun l hl => ?_⟩, by rw [hMa']; simp⟩, by rw [hMa']; rfl⟩
          rw [hag l hl.2, Function.update_of_ne hl.1]
      · intro M hM
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hM ⊢
        obtain ⟨⟨hP, hag⟩, hna⟩ := hM
        obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hna
        rw [hj']
        intro l hl
        simp only [Option.getD_some] at hl ⊢
        by_cases hla : l = a
        · subst hla; rw [hMa] at hl; cases hl
        · by_cases hlA : l ∈ A
          · rw [hA' l hlA] at hl; cases hl
          · have := hag l ⟨hla, hlA⟩
            rw [← this] at hl
            exact hla (hP _ _ _ hl hj')
    rw [h2]
    have hfree : ∀ j ∈ univ.filter (fun j : Fin (n + 2) => ∀ l, M' l ≠ some j),
        ∑ M ∈ extSet (Function.update M' a (some j)) A, ∏ i ∈ Ico (msupp M).card (n + 2), (z + i)
        = ∏ k ∈ range (n + 2 - ((msupp M').card + 1)),
            (z + ((msupp M').card + 1 : ℕ) + A.card + k) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hP : IsPInj (Function.update M' a (some j)) := by
        intro l l' j' h h'
        by_cases hla : l = a
        · by_cases hla' : l' = a
          · rw [hla, hla']
          · subst hla
            rw [Function.update_self] at h
            rw [Function.update_of_ne hla'] at h'
            cases h; exact absurd h' (hj l')
        · rw [Function.update_of_ne hla] at h
          by_cases hla' : l' = a
          · subst hla'
            rw [Function.update_self] at h'
            cases h'; exact absurd h (hj l)
          · rw [Function.update_of_ne hla'] at h'
            exact hM' _ _ _ h h'
      have hcard : (msupp (Function.update M' a (some j))).card = (msupp M').card + 1 := by
        have : msupp (Function.update M' a (some j)) = insert a (msupp M') := by
          ext l
          by_cases hla : l = a
          · subst hla; simp [msupp]
          · simp [msupp, hla]
        rw [this, Finset.card_insert_of_notMem (by simp [msupp, hMa])]
      rw [ih _ hP (fun l hl => by
        have hla : l ≠ a := fun h => ha (by rw [← h]; exact hl)
        rw [Function.update_of_ne hla]; exact hA' l hl), hcard]
    rw [Finset.sum_congr rfl hfree, Finset.sum_const, card_range_compl hM', nsmul_eq_mul,
      Finset.card_insert_of_notMem ha]
    have hsub : n + 2 - ((msupp M').card + 1) = n + 2 - (msupp M').card - 1 := by omega
    rw [hsub]
    have key := prod_ext_step (z + (msupp M').card + A.card) (n + 2 - (msupp M').card)
    push_cast at key ⊢
    have e2 : ∏ k ∈ range (n + 2 - (msupp M').card - 1),
        (z + ((msupp M').card + 1 : ℂ) + A.card + k) =
        ∏ k ∈ range (n + 2 - (msupp M').card - 1), (z + (msupp M').card + A.card + 1 + k) :=
      Finset.prod_congr rfl fun k _ => by ring
    have e3 : ∏ k ∈ range (n + 2 - (msupp M').card),
        (z + (msupp M').card + ((A.card : ℂ) + 1) + k) =
        ∏ k ∈ range (n + 2 - (msupp M').card), (z + (msupp M').card + A.card + 1 + k) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [e2, e3, ← key]

omit [Fintype L] in
theorem isPInj_restr {M : L → Option (Fin (n + 2))} (hM : IsPInj M) (I : Finset L) :
    IsPInj (restr M I) := by
  intro l l' j h h'
  simp only [restr] at h h'
  split_ifs at h h'
  exact hM _ _ _ h h'

theorem msupp_restr (M : L → Option (Fin (n + 2))) {I : Finset L} (hI : I ⊆ msupp M) :
    msupp (restr M I) = I := by
  ext l
  rw [mem_msupp]
  by_cases hl : l ∈ I
  · have := mem_msupp.1 (hI hl)
    simp [restr, hl, this]
  · simp [restr, hl]

theorem mPhi_regroup (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (z : ℂ) :
    ((n + 1).factorial : ℂ) ^ Fintype.card L * mPhi a w z =
      ∑ M ∈ univ.filter (fun M : L → Option (Fin (n + 2)) => IsPInj M),
        (-((n + 1 : ℕ) : ℂ)) ^ (msupp M).card *
          (∏ k ∈ range (n + 2 - (msupp M).card), (z + Fintype.card L + k)) *
            mVal (dualT a) w (dualM M) := by
  unfold mPhi
  rw [Finset.mul_sum]
  have hL : ∀ M ∈ univ.filter (fun M : L → Option (Fin (n + 2)) => IsPInj M),
      ((n + 1).factorial : ℂ) ^ Fintype.card L *
        ((∏ i ∈ Ico (msupp M).card (n + 2), (z + i)) * mVal a w M) =
      ∑ I ∈ (msupp M).powerset, (∏ i ∈ Ico (msupp M).card (n + 2), (z + i)) *
        ((-((n + 1 : ℕ) : ℂ)) ^ I.card * mVal (dualT a) w (dualM (restr M I))) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    rw [mul_left_comm, mVal_hodge a w hM, Finset.mul_sum]
  have hR : ∀ M' ∈ univ.filter (fun M : L → Option (Fin (n + 2)) => IsPInj M),
      (-((n + 1 : ℕ) : ℂ)) ^ (msupp M').card *
          (∏ k ∈ range (n + 2 - (msupp M').card), (z + Fintype.card L + k)) *
            mVal (dualT a) w (dualM M') =
      ∑ M ∈ extSet M' (msupp M')ᶜ, (∏ i ∈ Ico (msupp M).card (n + 2), (z + i)) *
        ((-((n + 1 : ℕ) : ℂ)) ^ (msupp M').card * mVal (dualT a) w (dualM M')) := by
    intro M' hM'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM'
    rw [← Finset.sum_mul, sum_extSet z _ M' hM' (fun l hl => by
      simpa [msupp] using hl)]
    have hc : (msupp M')ᶜ.card = Fintype.card L - (msupp M').card := Finset.card_compl _
    have hle : (msupp M').card ≤ Fintype.card L := Finset.card_le_univ _
    have hprod : ∏ k ∈ range (n + 2 - (msupp M').card),
        (z + ((msupp M').card : ℂ) + ((msupp M')ᶜ.card : ℂ) + k) =
        ∏ k ∈ range (n + 2 - (msupp M').card), (z + Fintype.card L + k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hc, Nat.cast_sub hle]; ring
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨restr x.1 x.2, x.1⟩) (fun y _ => ⟨y.2, msupp y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨M, I⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, extSet,
      msupp_restr M hx.2]
    refine ⟨isPInj_restr hx.1 I, hx.1, fun l hl => ?_⟩
    simp only [Finset.mem_compl, not_not] at hl
    simp [restr, hl]
  · rintro ⟨M', M⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, extSet] at hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    refine ⟨hy.2.1, fun l hl => ?_⟩
    have h := hy.2.2 l (by simpa using hl)
    simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rw [h]; exact hl
  · rintro ⟨M, I⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hx
    simp only [msupp_restr M hx.2]
  · rintro ⟨M', M⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, extSet] at hy
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    funext l
    simp only [restr]
    split_ifs with hl
    · exact hy.2.2 l (by simpa using hl)
    · simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.not_isSome_iff_eq_none] at hl
      exact hl.symm
  · rintro ⟨M, I⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hx
    simp only [msupp_restr M hx.2]

/-- **The Hodge duality of the matching sums**: with `s = |L|`, `q = n + 2`,
`(q-1)!^s Φ_z(a) = (-1)^q Φ_{1 - z - s - q}(ã)`. -/
theorem mPhi_hodge (a : (L → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    (hw : IsSymT w) (z : ℂ) :
    ((n + 1).factorial : ℂ) ^ Fintype.card L * mPhi a w z =
      (-1) ^ (n + 2) * mPhi (dualT a) w (1 - z - Fintype.card L - (n + 2)) := by
  rw [mPhi_regroup, mPhi_dualT a w hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
  have hi := card_msupp_le_q hM
  set i := (msupp M).card
  rw [Finset.prod_Ico_eq_prod_range]
  have hrefl : ∏ k ∈ range (n + 2 - i), (1 - z - (Fintype.card L : ℂ) - (n + 2) + ((i +
    k : ℕ) : ℂ)) =
      (-1) ^ (n + 2 - i) * ∏ k ∈ range (n + 2 - i), (z + Fintype.card L + k) := by
    have h1 : ∏ k ∈ range (n + 2 - i), (1 - z - (Fintype.card L : ℂ) - (n + 2) + ((i +
      k : ℕ) : ℂ)) =
        ∏ k ∈ range (n + 2 - i), ((-1) * (z + Fintype.card L + ((n + 2 - i - 1 - k : ℕ) : ℂ))) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_range_reflect (fun k : ℕ => z + Fintype.card L + k)]
  rw [hrefl]
  have hpow : ((-1 : ℂ)) ^ (n + 2) * (-1) ^ (n + 2 - i) = (-1) ^ i := by
    rw [← pow_add]
    have : n + 2 + (n + 2 - i) = i + 2 * (n + 2 - i) := by omega
    rw [this, pow_add, pow_mul]; simp
  rw [neg_pow]
  linear_combination (∏ k ∈ range (n + 2 - i), (z + Fintype.card L + k)) *
    ((n + 1 : ℕ) : ℂ) ^ i * mVal (dualT a) w (dualM M) * hpow.symm

end HodgeDual

section Relabel

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {q D : ℕ}

theorem mVal_relabel (e : ι ≃ ι') (x : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    {M : ι → Option (Fin q)} (hM : IsPInj M) :
    mVal (fun F : ι' → Fin D => x (F ∘ e)) w (M ∘ e.symm) = mVal x w M := by
  have hM' : IsPInj (M ∘ e.symm) := fun l l' j h h' => e.symm.injective (hM _ _ _ h h')
  unfold mVal
  rw [← Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin D))) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun g _ => ?_
  have hF : (Equiv.arrowCongr e (Equiv.refl (Fin D))) F ∘ e = F := by
    funext l; simp [Equiv.arrowCongr]
  have hL : mLeft (M ∘ e.symm) ((Equiv.arrowCongr e (Equiv.refl (Fin D))) F) g ∘ e =
      mLeft M F g := by
    funext l; simp [mLeft, Equiv.arrowCongr]
  have hR : mRight (M ∘ e.symm) ((Equiv.arrowCongr e (Equiv.refl (Fin D))) F) g =
      mRight M F g := by
    funext j
    by_cases hj : ∃ l, M l = some j
    · obtain ⟨l, hl⟩ := hj
      have hl' : (M ∘ e.symm) (e l) = some j := by simpa using hl
      rw [mRight_of_some hM' hl', mRight_of_some hM hl]
      simp [Equiv.arrowCongr]
    · have h1 : ∀ l, (M ∘ e.symm) l ≠ some j := fun l h => hj ⟨e.symm l, h⟩
      have h2 : ∀ l, M l ≠ some j := fun l h => hj ⟨l, h⟩
      rw [mRight_of_not h1, mRight_of_not h2]
  simp only [hF, hL, hR]

theorem mPhi_relabel (e : ι ≃ ι') (x : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (z : ℂ) :
    mPhi (fun F : ι' → Fin D => x (F ∘ e)) w z = mPhi x w z := by
  unfold mPhi
  symm
  refine Finset.sum_nbij' (fun M => M ∘ e.symm) (fun M => M ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    exact fun l l' j h h' => e.symm.injective (hM _ _ _ h h')
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    exact fun l l' j h h' => e.injective (hM _ _ _ h h')
  · intro M _; funext l; simp
  · intro M _; funext l; simp
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hc : (msupp (M ∘ e.symm)).card = (msupp M).card := by
      have : msupp (M ∘ e.symm) = (msupp M).map e.toEmbedding := by
        ext l; simp [mem_msupp]
      rw [this, Finset.card_map]
    rw [hc, mVal_relabel e x w hM]

end Relabel

section HodgeMatrix

open scoped ComplexOrder

variable {s n : ℕ}

/-- The block layout `Fin s × Fin (n + 1) ≃ Fin (s * (n + 1))`. -/
@[expose] def eB : Fin s × Fin (n + 1) ≃ Fin (s * (n + 1)) := finProdFinEquiv

/-- The Hodge dual on `Fin (s * (n + 1))`. -/
@[expose] noncomputable def dualTN (a : (Fin s → Fin (n + 2)) → ℂ) : (Fin (s * (n + 1)) →
    Fin (n + 2)) → ℂ :=
  fun F => dualT a (F ∘ eB)

/-- The Hodge matrix `Ψ(F, b) = ∏_l ε(b_l, F_l)`. -/
@[expose] noncomputable def PsiM : Matrix (Fin (s * (n + 1)) → Fin (n + 2)) (Fin s → Fin (n +
    2)) ℂ :=
  fun F b => ∏ l, epsLC (b l) (fun x => F (eB (l, x)))

theorem dualTN_eq_mulVec (a : (Fin s → Fin (n + 2)) → ℂ) :
    dualTN a = PsiM *ᵥ fun b => star (a b) := by
  funext F
  simp only [dualTN, dualT, Matrix.mulVec, dotProduct, PsiM, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem sum_comp_eB {M : Type*} [AddCommMonoid M] {X : Type*} [Fintype X]
    (h : (Fin s × Fin (n + 1) → X) → M) :
    ∑ F : Fin (s * (n + 1)) → X, h (F ∘ eB) = ∑ F' : Fin s × Fin (n + 1) → X, h F' :=
  Fintype.sum_equiv (Equiv.arrowCongr eB.symm (Equiv.refl X)) _ _ (fun F => by
    congr 1)

theorem star_PsiM (F : Fin (s * (n + 1)) → Fin (n + 2)) (b : Fin s → Fin (n + 2)) :
    star (PsiM F b) = PsiM F b := by
  simp only [PsiM, star_prod, star_epsLC]

/-- `Ψ^* Ψ = (n+1)!^s`. -/
theorem PsiM_conjTranspose_mul_self :
    (PsiM (s := s) (n := n))ᴴ * PsiM =
      (((n + 1).factorial : ℂ) ^ s) • (1 : Matrix (Fin s → Fin (n + 2)) (Fin s → Fin (n +
        2)) ℂ) := by
  ext b b'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, star_PsiM]
  simp only [PsiM]
  have h := sum_comp_eB (s := s) (n := n) (X := Fin (n + 2))
    (fun F' => ∏ l, (epsLC (b l) (fun x => F' (l, x)) * epsLC (b' l) (fun x => F' (l, x))))
  simp only [Function.comp_apply] at h
  rw [show (∑ F : Fin (s * (n + 1)) → Fin (n + 2), (∏ l, epsLC (b l) fun x => F (eB (l, x))) *
      ∏ l, epsLC (b' l) fun x => F (eB (l, x))) =
      ∑ F : Fin (s * (n + 1)) → Fin (n + 2), ∏ l, (epsLC (b l) (fun x => F (eB (l, x))) *
        epsLC (b' l) (fun x => F (eB (l, x)))) from
      Finset.sum_congr rfl fun F _ => (Finset.prod_mul_distrib).symm, h,
    sum_blocks (fun l G => epsLC (b l) G * epsLC (b' l) G)]
  simp_rw [sum_epsLC_mul_epsLC]
  by_cases hb : b = b'
  · subst hb; simp
  · rw [ite_eq_right hb, smul_zero]
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ b' l := by
      by_contra h'; push Not at h'; exact hb (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

theorem prod_comp_of_bijective_cons {m : ℕ} (e : Fin (m + 1)) (G : Fin m → Fin (m + 1))
    (hG : Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1))) (x : Fin (m + 1) → ℂ) :
    ∏ y, x (G y) = xcomp x e := by
  obtain ⟨he, hinj⟩ := (bijective_cons_iff e G).1 hG
  unfold xcomp
  rw [← Finset.prod_image (f := x) (s := univ) (g := G) (fun a _ b _ h => hinj h)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_erase.2 ⟨fun h => he ⟨y, h⟩, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

/-- `∑_G ε(e, G) ε(e', G) ∏_y x_{G y} = m! [e = e'] ∏_{j ≠ e} x_j`. -/
theorem sum_epsLC_mul_epsLC_mul_prod {m : ℕ} (e e' : Fin (m + 1)) (x : Fin (m + 1) → ℂ) :
    ∑ G : Fin m → Fin (m + 1), epsLC e G * epsLC e' G * ∏ y, x (G y) =
      if e = e' then (m.factorial : ℂ) * xcomp x e else 0 := by
  have hterm : ∀ G : Fin m → Fin (m + 1), epsLC e G * epsLC e' G * ∏ y, x (G y) =
      epsLC e G * epsLC e' G * xcomp x e := by
    intro G
    by_cases hG : Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1))
    · rw [prod_comp_of_bijective_cons e G hG]
    · have h0 : epsLC e G = 0 := by unfold epsLC sgnC; rw [dite_eq_right hG]
      simp [h0]
  simp_rw [hterm, ← Finset.sum_mul, sum_epsLC_mul_epsLC]
  split_ifs <;> simp

theorem prod_comp_eB (F : Fin (s * (n + 1)) → Fin (n + 2)) (x : Fin (n + 2) → ℂ) :
    ∏ k, x (F k) = ∏ l, ∏ y : Fin (n + 1), x (F (eB (l, y))) := by
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv eB _ _ (fun _ => rfl)).symm

/-- `Ψ^* D^{⊗} Ψ = (n+1)!^s D'^{⊗}` with `D' = diag(x')`. -/
theorem PsiM_conjTranspose_mul_diag_mul (x : Fin (n + 2) → ℂ) :
    (PsiM (s := s) (n := n))ᴴ * tensorMat (fun _ => Matrix.diagonal x) * PsiM =
      (((n + 1).factorial : ℂ) ^ s) • tensorMat (fun _ => Matrix.diagonal (xcomp x)) := by
  ext b b'
  rw [tensorMat_diagonal, tensorMat_diagonal, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_PsiM]
  have hF : ∀ F : Fin (s * (n + 1)) → Fin (n + 2), PsiM F b * (∏ k, x (F k)) * PsiM F b' =
      ∏ l, (epsLC (b l) (fun y => F (eB (l, y))) * epsLC (b' l) (fun y => F (eB (l, y))) *
        ∏ y, x (F (eB (l, y)))) := by
    intro F
    rw [prod_comp_eB, PsiM, PsiM, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun F _ => hF F]
  have h := sum_comp_eB (s := s) (n := n) (X := Fin (n + 2))
    (fun F' => ∏ l, (epsLC (b l) (fun y => F' (l, y)) * epsLC (b' l) (fun y => F' (l, y)) *
        ∏ y, x (F' (l, y))))
  simp only [Function.comp_apply] at h
  rw [h, sum_blocks (fun l G => epsLC (b l) G * epsLC (b' l) G * ∏ y, x (G y))]
  simp_rw [sum_epsLC_mul_epsLC_mul_prod]
  by_cases hb : b = b'
  · subst hb
    simp only [↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · rw [ite_eq_right hb, smul_zero]
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ b' l := by
      by_contra h'; push Not at h'; exact hb (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- The block permutation of `σ ∈ S_s` on `Fin (s * (n + 1))`. -/
@[expose] def blkPerm (σ : Perm (Fin s)) : Perm (Fin (s * (n + 1))) :=
  eB.permCongr (Equiv.prodCongr σ (Equiv.refl (Fin (n + 1))))

theorem blkPerm_eB (σ : Perm (Fin s)) (l : Fin s) (y : Fin (n + 1)) :
    blkPerm (n := n) σ (eB (l, y)) = eB (σ l, y) := by
  simp [blkPerm, Equiv.permCongr_apply]

/-- `σ ↦ σ^{bl}` as a group homomorphism. -/
@[expose] def blkHom : Perm (Fin s) →* Perm (Fin (s * (n + 1))) where
  toFun := blkPerm
  map_one' := by ext x; simp [blkPerm, Equiv.permCongr_apply]
  map_mul' σ τ := by
    ext x
    simp only [blkPerm, Equiv.permCongr_apply, Perm.mul_apply, Equiv.symm_apply_apply]
    rfl

/-- The block embedding `ℂ[S_s] → ℂ[S_{s(n+1)}]`. -/
@[expose] noncomputable def blkAlg : MonoidAlgebra ℂ (Perm (Fin s)) →ₐ[ℂ]
    MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))) :=
  MonoidAlgebra.lift ℂ _ _ ((MonoidAlgebra.of ℂ _).comp (blkHom (s := s) (n := n)))

theorem permTensorMat_mul_apply' {N D : ℕ} {κ : Type*} (π : Perm (Fin N))
    (A : Matrix (Fin N → Fin D) κ ℂ) (F : Fin N → Fin D) (b : κ) :
    (permTensorMat (d := D) π * A) F b = A (F ∘ π) b := by
  rw [Matrix.mul_apply]
  simp [permTensorMat_apply]

theorem mul_permTensorMat_apply' {N D : ℕ} {κ : Type*} (π : Perm (Fin N))
    (A : Matrix κ (Fin N → Fin D) ℂ) (F : κ) (b : Fin N → Fin D) :
    (A * permTensorMat (d := D) π) F b = A F (b ∘ ⇑π⁻¹) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (b ∘ ⇑π⁻¹)]
  · simp only [permTensorMat_apply]
    rw [ite_eq_left (by funext i; simp)]
    ring
  · intro b' _ hb'
    simp only [permTensorMat_apply]
    rw [ite_eq_right (fun h => hb' (by subst h; funext i; simp)), mul_zero]
  · simp

theorem permTensorMat_blkPerm_mul_PsiM (σ : Perm (Fin s)) :
    permTensorMat (blkPerm (n := n) σ) * PsiM = PsiM * permTensorMat (d := n + 2) σ := by
  ext F b
  rw [permTensorMat_mul_apply', mul_permTensorMat_apply']
  simp only [PsiM, Function.comp_apply, blkPerm_eB]
  exact Fintype.prod_equiv σ _ _ (fun l => by simp)

theorem tensorAction_blkAlg_mul_PsiM (c : MonoidAlgebra ℂ (Perm (Fin s))) :
    tensorAction (blkAlg (n := n) c) * PsiM = PsiM * tensorAction (d := n + 2) c := by
  induction c using MonoidAlgebra.induction_on with
  | of σ =>
    rw [show (MonoidAlgebra.of ℂ (Perm (Fin s)) σ) = single σ 1 from rfl]
    have : blkAlg (n := n) (single σ (1 : ℂ)) = single (blkPerm σ) 1 := by
      simp [blkAlg, blkHom]
    rw [this, tensorAction_single, tensorAction_single, one_smul, one_smul,
      permTensorMat_blkPerm_mul_PsiM]
  | add a b ha hb => rw [map_add, map_add, Matrix.add_mul, ha, hb, map_add, Matrix.mul_add]
  | smul r a ha => rw [map_smul, map_smul, Matrix.smul_mul, ha, map_smul, Matrix.mul_smul]

theorem epsLC_eq_zero_of_not_injective {m : ℕ} (e : Fin (m + 1)) {G : Fin m → Fin (m + 1)}
    (hG : ¬ Function.Injective G) : epsLC e G = 0 := by
  have : ¬ Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1)) := fun h =>
    hG ((bijective_cons_iff e G).1 h).2
  unfold epsLC sgnC; rw [dite_eq_right this]

theorem sum_sign_comp_eq_zero {m : ℕ} {G : Fin m → Fin (m + 1)} (hG : ¬ Function.Injective G)
    (G' : Fin m → Fin (m + 1)) :
    ∑ π : Perm (Fin m), ((Perm.sign π : ℤ) : ℂ) * (if G' = G ∘ π then 1 else 0) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, G i = G j ∧ i ≠ j := by
    by_contra h; push Not at h; exact hG fun a b hab => h a b hab
  have hGτ : G ∘ swap i j = G := by
    funext x
    simp only [Function.comp_apply]
    by_cases hx : x = i
    · subst hx; rw [swap_apply_left, hij]
    · by_cases hx' : x = j
      · subst hx'; rw [swap_apply_right, hij]
      · rw [swap_apply_of_ne_of_ne hx hx']
  set F : Perm (Fin m) → ℂ := fun π => ((Perm.sign π : ℤ) : ℂ) * (if G' = G ∘ π then 1 else 0)
  have hF : ∀ π, F (swap i j * π) = -F π := by
    intro π
    simp only [F]
    rw [Perm.sign_mul, Perm.sign_swap hne, Perm.coe_mul, ← Function.comp_assoc, hGτ]
    push_cast; ring
  have h0 : ∑ π, F (swap i j * π) = ∑ π, F π :=
    Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ (fun _ => rfl)
  simp_rw [hF, Finset.sum_neg_distrib] at h0
  have : (2 : ℂ) * ∑ π, F π = 0 := by linear_combination -h0
  simpa using this

theorem sum_epsLC_sq_of_injective {m : ℕ} {G : Fin m → Fin (m + 1)} (hG : Function.Injective G) :
    ∑ e, epsLC e G * epsLC e G = 1 := by
  simp_rw [epsLC, sgnC_mul_self, bijective_cons_iff, hG, and_true]
  rw [Finset.sum_boole]
  have : (univ.filter fun e : Fin (m + 1) => e ∉ Set.range G) = univ \ univ.image G := by
    ext e; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ hG]
  simp

/-- The per-block identity `∑_e ε(e, G) ε(e, G') = ∑_π sign π [G' = G ∘ π]`. -/
theorem sum_epsLC_mul_epsLC_eq {m : ℕ} (G G' : Fin m → Fin (m + 1)) :
    ∑ e, epsLC e G * epsLC e G' =
      ∑ π : Perm (Fin m), ((Perm.sign π : ℤ) : ℂ) * (if G' = G ∘ π then 1 else 0) := by
  by_cases hG : Function.Injective G
  · by_cases hex : ∃ π : Perm (Fin m), G' = G ∘ π
    · obtain ⟨π0, rfl⟩ := hex
      rw [Finset.sum_eq_single π0]
      · simp_rw [epsLC_comp_perm, mul_left_comm _ ((Perm.sign π0 : ℤ) : ℂ), ← Finset.mul_sum,
          sum_epsLC_sq_of_injective hG]
        simp
      · intro π _ hπ
        rw [ite_eq_right (fun h => hπ (by
          ext x; exact congrArg Fin.val (hG (congrFun h.symm x)))), mul_zero]
      · simp
    · have hR : ∑ π : Perm (Fin m), ((Perm.sign π : ℤ) : ℂ) * (if G' = G ∘ π then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun π _ => by rw [ite_eq_right (fun h => hex ⟨π, h⟩), mul_zero])
      rw [hR]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_contra hne
      have h1 : Function.Bijective (Fin.cons e G : Fin (m + 1) → Fin (m + 1)) := by
        by_contra h; exact hne (by unfold epsLC sgnC; rw [dite_eq_right h, zero_mul])
      have h2 : Function.Bijective (Fin.cons e G' : Fin (m + 1) → Fin (m + 1)) := by
        by_contra h; exact hne (by unfold epsLC sgnC; rw [dite_eq_right h, mul_zero])
      obtain ⟨he, -⟩ := (bijective_cons_iff e G).1 h1
      obtain ⟨he', hG'⟩ := (bijective_cons_iff e G').1 h2
      have hrange : ∀ x, G' x ∈ Set.range G := by
        intro x
        obtain ⟨y, hy⟩ := h1.2 (G' x)
        revert hy
        refine Fin.cases (fun hy => ?_) (fun i hi => ⟨i, by simpa using hi⟩) y
        exact absurd ⟨x, by simpa using hy.symm⟩ he'
      let f : Fin m → Fin m := fun x => (Equiv.ofInjective G hG).symm ⟨G' x, hrange x⟩
      have hf : ∀ x, G (f x) = G' x := fun x => by
        simp only [f]
        exact congrArg Subtype.val ((Equiv.ofInjective G hG).apply_symm_apply ⟨G' x, hrange x⟩)
      have hfinj : Function.Injective f := fun x y h => hG' (by rw [← hf, ← hf, h])
      exact hex ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj),
        funext fun x => (hf x).symm⟩
  · rw [sum_sign_comp_eq_zero hG]
    exact Finset.sum_eq_zero fun e _ => by rw [epsLC_eq_zero_of_not_injective e hG, zero_mul]

/-- The block shear on `Fin (s * (n + 1))`. -/
@[expose] def blkShearN (Pm : Fin s → Perm (Fin (n + 1))) : Perm (Fin (s * (n + 1))) :=
  eB.permCongr (blockShear Pm)

theorem blkShearN_eB (Pm : Fin s → Perm (Fin (n + 1))) (l : Fin s) (y : Fin (n + 1)) :
    blkShearN Pm (eB (l, y)) = eB (l, Pm l y) := by
  simp [blkShearN, blockShear, Equiv.permCongr_apply, Equiv.prodShear_apply]

/-- The (unnormalized) block antisymmetrizer. -/
@[expose] noncomputable def antiS : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))) :=
  ∑ Pm : Fin s → Perm (Fin (n + 1)), (∏ l, ((Perm.sign (Pm l) : ℤ) : ℂ)) • single (blkShearN Pm) 1

theorem eq_comp_blkShearN_iff (F F' : Fin (s * (n + 1)) → Fin (n + 2))
    (Pm : Fin s → Perm (Fin (n + 1))) :
    F' = F ∘ blkShearN Pm ↔
      ∀ l, (fun y => F' (eB (l, y))) = (fun y => F (eB (l, y))) ∘ Pm l := by
  constructor
  · rintro rfl l; funext y; simp [blkShearN_eB]
  · intro h; funext k
    obtain ⟨⟨l, y⟩, rfl⟩ := eB.surjective k
    have := congrFun (h l) y
    simpa [blkShearN_eB] using this

/-- `Ψ Ψ^* = T(A)`, `A` the block antisymmetrizer. -/
theorem PsiM_mul_conjTranspose :
    (PsiM (s := s) (n := n)) * PsiMᴴ = tensorAction (antiS (s := s) (n := n)) := by
  ext F F'
  rw [Matrix.mul_apply, antiS, map_sum, Matrix.sum_apply]
  simp_rw [Matrix.conjTranspose_apply, star_PsiM, map_smul, tensorAction_single, one_smul,
    Matrix.smul_apply, permTensorMat_apply, smul_eq_mul]
  simp only [PsiM]
  rw [show (∑ b : Fin s → Fin (n + 2), (∏ l, epsLC (b l) fun x => F (eB (l, x))) *
      ∏ l, epsLC (b l) fun x => F' (eB (l, x))) =
      ∑ b : Fin s → Fin (n + 2), ∏ l, (epsLC (b l) (fun x => F (eB (l, x))) *
        epsLC (b l) (fun x => F' (eB (l, x)))) from
      Finset.sum_congr rfl fun b _ => (Finset.prod_mul_distrib).symm]
  rw [← Fintype.prod_sum (fun l e => epsLC e (fun x => F (eB (l, x))) *
    epsLC e (fun x => F' (eB (l, x))))]
  simp_rw [sum_epsLC_mul_epsLC_eq]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Pm _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [eq_comp_blkShearN_iff]
  rw [Finset.prod_boole]
  simp

theorem star_centralProj_apply {N D : ℕ} (γ : Nat.Partition N) (f g : Fin N → Fin D) :
    star (centralProj (d := D) γ f g) = centralProj γ f g := by
  rw [centralProj_eq_sum, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_div₀, star_natCast, star_spechtChar,
    permTensorMat_apply]
  split_ifs <;> simp

theorem star_centralProj_mulVec {N D : ℕ} (γ : Nat.Partition N) (v : (Fin N → Fin D) → ℂ) :
    star (centralProj (d := D) γ *ᵥ v) = centralProj γ *ᵥ star v := by
  funext f
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    star_centralProj_apply]

theorem trace_spechtAct_centralIdempotent {N : ℕ} (γ ν : Nat.Partition N) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (centralIdempotent γ)) =
      if γ = ν then spechtChar γ 1 else 0 := by
  rw [spechtAct_centralIdempotent]
  split_ifs with h
  · subst h
    rw [one_smul, LinearMap.trace_id, spechtChar_one_eq_finrank']
  · simp

theorem tensorMat_diagonal_one {N D : ℕ} :
    tensorMat (fun _ : Fin N => Matrix.diagonal (fun _ : Fin D => (1 : ℂ))) = 1 := by
  rw [Matrix.diagonal_one]; exact tensorMat_one

theorem xcomp_ofReal {m : ℕ} (x : Fin m → ℝ) :
    xcomp (fun i => (x i : ℂ)) = fun i => ((xcomp x i : ℝ) : ℂ) := by
  funext i; simp [xcomp]

theorem schurPoly_ofReal (μ : YoungDiagram) {m : ℕ} (x : Fin m → ℝ) :
    schurPoly μ (fun i => (x i : ℂ)) = ((schurPoly μ x : ℝ) : ℂ) :=
  (map_schurPoly Complex.ofRealHom μ x).symm

/-- **The dual of a `γ`-isotypic tensor is `γ^c`-isotypic** (`S_γ(ℂ^q)^* ≅
det^{-s} ⊗ S_{γ^c}(ℂ^q)`). -/
theorem centralProj_mulVec_dualTN (γ : Nat.Partition s) (μ : Nat.Partition (s * (n + 1)))
    (hμ : YoungDiagram.ofPartition μ ≠ compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (a : (Fin s → Fin (n + 2)) → ℂ) :
    centralProj (d := n + 2) μ *ᵥ dualTN (centralProj γ *ᵥ a) = 0 := by
  by_cases hrows : n + 2 < (YoungDiagram.ofPartition μ).colLen 0
  · rw [centralProj_eq_zero_of_lt_colLen μ hrows, Matrix.zero_mulVec]
  push Not at hrows
  by_cases hγ : n + 2 < (YoungDiagram.ofPartition γ).colLen 0
  · have h0 : dualTN (s := s) (n := n) (0 : (Fin s → Fin (n + 2)) → ℂ) = 0 := by
      funext F; simp [dualTN, dualT]
    rw [centralProj_eq_zero_of_lt_colLen γ hγ, Matrix.zero_mulVec, h0, Matrix.mulVec_zero]
  push Not at hγ
  have hγrows : (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2 := hγ
  set Zγ := centralProj (d := n + 2) γ
  set Zμ := centralProj (d := n + 2) μ
  set y := blkAlg (n := n) (centralIdempotent γ) * antiS (s := s) (n := n)
  have hy : tensorAction (d := n + 2) y = PsiM * Zγ * PsiMᴴ := by
    rw [map_mul, ← PsiM_mul_conjTranspose, ← Matrix.mul_assoc, tensorAction_blkAlg_mul_PsiM]
    rfl
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  -- the character identity
  have hchar : ∀ x : Fin (n + 2) → ℂ,
      ∑ ν : Nat.Partition (s * (n + 1)), schurPoly (YoungDiagram.ofPartition ν) x *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      c * spechtChar γ 1 * schurPoly (YoungDiagram.ofPartition γ) (xcomp x) := by
    intro x
    rw [← trace_diag_mul_tensorAction, hy]
    have e1 : tensorMat (fun _ : Fin (s * (n + 1)) => Matrix.diagonal x) *
        (PsiM (s := s) (n := n) * Zγ * PsiMᴴ) =
        (tensorMat (fun _ : Fin (s * (n + 1)) => Matrix.diagonal x) * PsiM (s := s) (n := n) * Zγ) *
          PsiMᴴ := by
      rw [Matrix.mul_assoc (tensorMat _ * PsiM (s := s) (n := n)) Zγ,
        Matrix.mul_assoc (tensorMat _) (PsiM (s := s) (n := n)),
        Matrix.mul_assoc (PsiM (s := s) (n := n)) Zγ]
    rw [e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      PsiM_conjTranspose_mul_diag_mul, Matrix.smul_mul, Matrix.trace_smul,
      show Zγ = tensorAction (centralIdempotent γ) from rfl, trace_diag_mul_tensorAction]
    simp_rw [trace_spechtAct_centralIdempotent]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul]
    ring
  -- vanishing of the `μ`-trace
  have ht : LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ y) = 0 := by
    set t := fun ν : Nat.Partition (s * (n + 1)) => LinearMap.trace ℂ (spechtSpace ν)
      (spechtAct ν y)
    have hγc : (YoungDiagram.ofPartition γ).card = s := YoungDiagram.card_ofPartition γ
    have hf : spechtChar γ 1 = ((Module.finrank ℂ (spechtSpace γ) : ℕ) : ℂ) :=
      spechtChar_one_eq_natCast γ
    have hreal : ∀ x : Fin (n + 2) → ℝ,
        ∑ ν, ((schurPoly (YoungDiagram.ofPartition ν) x : ℝ) : ℂ) * t ν =
        (((((n + 1).factorial : ℝ) ^ s) * (Module.finrank ℂ (spechtSpace γ) : ℝ) *
          schurPoly (compDiag (YoungDiagram.ofPartition γ) s (n + 2)) x : ℝ) : ℂ) := by
      intro x
      have := hchar (fun i => (x i : ℂ))
      simp_rw [schurPoly_ofReal, xcomp_ofReal, schurPoly_ofReal] at this
      rw [this, hf, schurPoly_xcomp _ s hγrows hγc]
      simp only [c]
      push_cast; ring
    have hre := coeff_eq_zero_of_sum_schurPoly (fun ν => (t ν).re) _ (compDiag_colLen_le _ s (n +
      2))
      ((((n + 1).factorial : ℝ) ^ s) * (Module.finrank ℂ (spechtSpace γ) : ℝ)) (fun x => by
        have := congrArg Complex.re (hreal x)
        rw [Complex.ofReal_re, Complex.re_sum] at this
        simp only [Complex.re_ofReal_mul] at this
        rw [← this]
        exact Finset.sum_congr rfl fun ν _ => mul_comm _ _) μ hrows hμ
    have him := coeff_eq_zero_of_sum_schurPoly (fun ν => (t ν).im) _ (compDiag_colLen_le _ s (n +
      2))
      0 (fun x => by
        have := congrArg Complex.im (hreal x)
        rw [Complex.ofReal_im, Complex.im_sum] at this
        simp only [Complex.im_ofReal_mul] at this
        rw [zero_mul, ← this]
        exact Finset.sum_congr rfl fun ν _ => mul_comm _ _) μ hrows hμ
    exact Complex.ext hre him
  -- `K = Zμ Ψ Zγ` vanishes
  have hK : Zμ * PsiM (s := s) (n := n) * Zγ = 0 := by
    have hZμH : Zμᴴ = Zμ := centralProj_isHermitian μ
    have hZγH : Zγᴴ = Zγ := centralProj_isHermitian γ
    have hZμ2 : Zμ * Zμ = Zμ := by simp only [Zμ, centralProj, ← map_mul,
      centralIdempotent_mul_self]
    have hZγ2 : Zγ * Zγ = Zγ := by simp only [Zγ, centralProj, ← map_mul,
      centralIdempotent_mul_self]
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.trace_mul_comm]
    have h1 : Zμ * PsiM (s := s) (n := n) * Zγ * (Zμ * PsiM (s := s) (n := n) * Zγ)ᴴ =
        Zμ * ((PsiM (s := s) (n := n) * Zγ * PsiMᴴ) * Zμ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZμH, hZγH]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Zγ Zγ, hZγ2]
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, hZμ2, Matrix.trace_mul_comm, ← hy]
    have h2 := trace_centralProj_mul_diag_mul_tensorAction (d := n + 2) μ (fun _ => 1) y
    rw [tensorMat_diagonal_one, Matrix.mul_one, ht, mul_zero] at h2
    exact h2
  rw [dualTN_eq_mulVec, show (fun b => star ((Zγ *ᵥ a) b)) = star (Zγ *ᵥ a) from rfl,
    star_centralProj_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]

end HodgeMatrix

section Termwise

open Finset

/-- **Sorted products**: for `Y ⊆ {0, …, b-1}` and `g` monotone and nonnegative,
`∏_{y ∈ Y} g(y) ≤ ∏_{k < |Y|} g(b - 1 - k)`. -/
theorem prod_le_prod_top (g : ℕ → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg : Monotone g) :
    ∀ (b : ℕ) (Y : Finset ℕ), Y ⊆ range b →
      ∏ y ∈ Y, g y ≤ ∏ k ∈ range Y.card, g (b - 1 - k)
  | 0, Y, hY => by
    have : Y = ∅ := Finset.subset_empty.1 (by simpa using hY)
    subst this; simp
  | b + 1, Y, hY => by
    by_cases hb : b ∈ Y
    · have hY' : Y.erase b ⊆ range b := by
        intro y hy
        have h1 := Finset.mem_erase.1 hy
        have h2 := Finset.mem_range.1 (hY h1.2)
        exact Finset.mem_range.2 (by omega)
      have ih := prod_le_prod_top g hg0 hg b (Y.erase b) hY'
      rw [← Finset.mul_prod_erase Y g hb, ← Finset.card_erase_add_one hb, Finset.prod_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [mul_comm (g b)]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 b)
      refine ih.trans (le_of_eq (Finset.prod_congr rfl fun k _ => ?_))
      congr 1; omega
    · have hY' : Y ⊆ range b := by
        intro y hy
        have h2 := Finset.mem_range.1 (hY hy)
        exact Finset.mem_range.2 (by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact h
          · exact absurd (h ▸ hy) hb)
      refine (prod_le_prod_top g hg0 hg b Y hY').trans ?_
      exact Finset.prod_le_prod₀ (fun k _ => hg0 _) (fun k _ => hg (by omega))

/-- The ratio increases with `j` for any second row `b ≥ 2`. -/
theorem rhoB_le_succ {r q b j : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb2 : 2 ≤ b) (hb : b ≤ q)
    (hj : j + 1 < b) : rhoB r q b j ≤ rhoB r q b (j + 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hjb : (j : ℝ) + 2 ≤ b := by exact_mod_cast hj
  have hbq : (b : ℝ) ≤ q := by exact_mod_cast hb
  have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  unfold rhoB
  push_cast
  have hA : ((r : ℝ) + j) / ((r : ℝ) + 2 * q + b - 2 - j) ≤
      ((r : ℝ) + (j + 1)) / ((r : ℝ) + 2 * q + b - 2 - (j + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hB : ((q : ℝ) + b - 2 - j) / ((q : ℝ) - j) ≤
      ((q : ℝ) + b - 2 - (j + 1)) / ((q : ℝ) - (j + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hA0 : 0 ≤ ((r : ℝ) + j) / ((r : ℝ) + 2 * q + b - 2 - j) := by
    apply div_nonneg <;> linarith
  exact mul_le_mul hA hB (by apply div_nonneg <;> linarith) (le_trans hA0 hA)

theorem rhoB_mono {r q b : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb2 : 2 ≤ b) (hb : b ≤ q) {i j : ℕ}
    (hij : i ≤ j) (hj : j < b) : rhoB r q b i ≤ rhoB r q b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (rhoB_le_succ hr hq hb2 hb hj)

/-- From the binomial criterion in `paper/paper.tex`: `R_i ≤ 1` for every even `i ≤ b`. -/
theorem prod_rhoB_le_one_of_test {r q b : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)))
    {i : ℕ} (hi : i ≤ b) (heven : Even i) : ∏ k ∈ range i, rhoB r q b k ≤ 1 := by
  set K := 2 * (b / 2) with hK
  have hiK : i ≤ K := by obtain ⟨m, rfl⟩ := heven; omega
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0; simp
  rcases htest with h0 | htest
  · omega
  have hK0 : 0 < K := by omega
  have hb2 : 2 ≤ b := by omega
  have hKb : K ≤ b := by omega
  have hpos : ∀ j, j < b → 0 < rhoB r q b j := fun j hj => rhoB_pos hr hq hb hj
  have hK1 : ∏ k ∈ range K, rhoB r q b k ≤ 1 := by
    have hlink := prod_rhoB_mul hr hq hb K hKb
    have hCpos : (0 : ℝ) < ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
      have h1 : 0 < q.choose K := Nat.choose_pos (by omega)
      have h2 : 0 < (r + 2 * q + b - 2).choose K := Nat.choose_pos (by omega)
      positivity
    have htest' : (((r + K - 1).choose K : ℕ) : ℝ) * (((q + b - 2).choose K : ℕ) : ℝ) ≤
        ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
      exact_mod_cast htest
    rw [← hlink] at htest'
    exact le_of_mul_le_mul_right (by linarith) hCpos
  by_cases hlast : rhoB r q b (i - 1) ≤ 1
  · refine Finset.prod_le_one₀ (fun j hj => (hpos j (by
      have := Finset.mem_range.1 hj; omega)).le) (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    exact (rhoB_mono hr hq hb2 hb (by omega : j ≤ i - 1) (by omega)).trans hlast
  · replace hlast := not_le.1 hlast
    rw [← Finset.prod_range_mul_prod_Ico _ hiK] at hK1
    have hIco : 1 ≤ ∏ j ∈ Finset.Ico i K, rhoB r q b j := by
      have h := Finset.prod_le_prod₀ (s := Finset.Ico i K) (f := fun _ => (1 : ℝ))
        (g := fun j => rhoB r q b j) (fun _ _ => zero_le_one) (fun j hj => by
          have hj := Finset.mem_Ico.1 hj
          exact (hlast.trans_le (rhoB_mono hr hq hb2 hb (by omega) (by omega))).le)
      simpa using h
    have hP0 : 0 ≤ ∏ j ∈ range i, rhoB r q b j := Finset.prod_nonneg fun j hj =>
      (hpos j (by have := Finset.mem_range.1 hj; omega)).le
    nlinarith

theorem descFactorial_cast (q : ℕ) : ∀ i, i ≤ q →
    ((q.descFactorial i : ℕ) : ℝ) = ∏ k ∈ range i, ((q : ℝ) - k)
  | 0, _ => by simp
  | i + 1, h => by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega),
      descFactorial_cast q i (by omega),
      Finset.prod_range_succ]
    ring

/-- The sorted bound for the lower strip cells. -/
theorem prod_ratio_le (r q b : ℕ) (hr : 1 ≤ r) (hq : 1 ≤ q) (S : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℝ)
    (y : ℕ × ℕ → ℕ) (hd1 : ∀ x ∈ S, 1 ≤ d x) (hdy : ∀ x ∈ S, d x ≤ (q : ℝ) - 1 + y x)
    (hyb : ∀ x ∈ S, y x < b) (hyinj : Set.InjOn y S) :
    ∏ x ∈ S, d x / ((r : ℝ) + q + d x) ≤
      ∏ k ∈ range S.card, ((q : ℝ) - 1 + (b - 1 - k : ℕ)) / ((r : ℝ) + q + ((q : ℝ) - 1 +
        (b - 1 - k : ℕ))) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set φ : ℝ → ℝ := fun t => t / ((r : ℝ) + q + t)
  have hφmono : ∀ t u : ℝ, 0 ≤ t → t ≤ u → φ t ≤ φ u := by
    intro t u ht htu
    simp only [φ]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hφ0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun t ht => by simp only [φ]; positivity
  have h1 : ∏ x ∈ S, φ (d x) ≤ ∏ x ∈ S, φ ((q : ℝ) - 1 + y x) :=
    Finset.prod_le_prod₀ (fun x hx => hφ0 _ (by linarith [hd1 x hx]))
      (fun x hx => hφmono _ _ (by linarith [hd1 x hx]) (hdy x hx))
  have h2 : ∏ x ∈ S, φ ((q : ℝ) - 1 + y x) = ∏ t ∈ S.image y, φ ((q : ℝ) - 1 + t) :=
    (Finset.prod_image (f := fun t : ℕ => φ ((q : ℝ) - 1 + t)) hyinj).symm
  have hq1 : ∀ t : ℕ, 0 ≤ (q : ℝ) - 1 + t := by
    intro t
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  have h3 := prod_le_prod_top (fun t : ℕ => φ ((q : ℝ) - 1 + t)) (fun t => hφ0 _ (hq1 t))
    (fun t u htu => hφmono _ _ (hq1 t) (by have : (t : ℝ) ≤ u := by exact_mod_cast htu
                                           linarith)) b (S.image y) (by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_range.2 (hyb x hx))
  rw [Finset.card_image_of_injOn hyinj] at h3
  exact h1.trans (h2 ▸ h3)

/-- **The worst even strip**: for `μ = γ^c` and a horizontal `q`-strip `ν / μ` with at
most `q` rows, `B r^{\overline q} ≤ A q!` with `A = ∏ (r + s + q - 1 - c(x))`,
`B = ∏ (1 - s + c(x))`. -/
theorem strip_ineq (r q b s : ℕ) (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hb : b ≤ q)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)))
    (G : YoungDiagram) (hGcol : G.colLen 0 ≤ r) (hGrow : G.rowLen 0 ≤ b) (ν : YoungDiagram)
    (hh : IsHorizStripOver (compDiag G s q) ν)
    (hcard : (ν.cells \ (compDiag G s q).cells).card = q) (hνcol : ν.colLen 0 ≤ q) :
    (∏ x ∈ ν.cells \ (compDiag G s q).cells, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) *
        ∏ k ∈ range q, ((r : ℝ) + k) ≤
      (∏ x ∈ ν.cells \ (compDiag G s q).cells, ((r : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1))) *
        (q.factorial : ℝ) := by
  set μ := compDiag G s q with hμdef
  set S := ν.cells \ μ.cells with hSdef
  have hq2 : 2 ≤ q := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hle, hhor⟩ := (isHorizStripOver_iff_rowLen μ ν).1 hh
  have hμrow : ∀ i, i < q → μ.rowLen i = s - G.rowLen (q - 1 - i) := by
    intro i hi; rw [compDiag_rowLen, compRows, ite_eq_left hi]
  have hG0 : G.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff G _).2 (by omega)
  have hμ0 : μ.rowLen 0 = s := by rw [hμrow 0 (by omega), Nat.sub_zero, hG0, Nat.sub_zero]
  have hμlow : ∀ i, i < q → s - b ≤ μ.rowLen i := by
    intro i hi
    rw [hμrow i hi]
    have := G.rowLen_anti 0 (q - 1 - i) (Nat.zero_le _)
    omega
  have hmem : ∀ x : ℕ × ℕ, x ∈ S ↔ x.2 < ν.rowLen x.1 ∧ μ.rowLen x.1 ≤ x.2 := by
    intro x
    rw [hSdef, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  -- row-zero cells
  set m := ν.rowLen 0 - s
  have hS0 : S.filter (fun x => x.1 = 0) = (range m).image (fun k => ((0 : ℕ), s + k)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, hmem, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      rw [hμ0] at h2
      exact ⟨j - s, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      refine ⟨⟨by omega, by rw [hμ0]; omega⟩, rfl⟩
  -- lower cells
  set S1 := S.filter (fun x => ¬ x.1 = 0)
  have hS1 : ∀ x ∈ S1, 1 ≤ x.1 ∧ x.1 < q ∧ x.2 < s ∧ s - b ≤ x.2 := by
    intro x hx
    simp only [S1, Finset.mem_filter, hmem] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hi : x.1 < q := by
      by_contra hc
      have : ν.rowLen x.1 = 0 := (YoungAux.rowLen_eq_zero_iff ν _).2 (by omega)
      omega
    obtain ⟨i, hi'⟩ : ∃ i, x.1 = i + 1 := ⟨x.1 - 1, by omega⟩
    have h4 := hhor i
    rw [← hi'] at h4
    have h5 : μ.rowLen i ≤ s := by
      have := μ.rowLen_anti 0 i (Nat.zero_le _); rw [hμ0] at this; exact this
    exact ⟨by omega, hi, by omega, (hμlow x.1 hi).trans h2⟩
  have hcard0 : (S.filter (fun x => x.1 = 0)).card = m := by
    rw [hS0, Finset.card_image_of_injective _ (fun k k' h => by simpa using h), Finset.card_range]
  have hcardsplit : m + S1.card = q := by
    rw [← hcard0, Finset.card_filter_add_card_filter_not, hcard]
  set i := S1.card
  -- the shifted contents of the lower cells
  set d : ℕ × ℕ → ℝ := fun x => (s : ℝ) - 1 - x.2 + x.1
  have hd1 : ∀ x ∈ S1, 1 ≤ d x := by
    intro x hx
    obtain ⟨h1, -, h3, -⟩ := hS1 x hx
    have : (x.2 : ℝ) + 1 ≤ s := by exact_mod_cast h3
    have : (1 : ℝ) ≤ x.1 := by exact_mod_cast h1
    simp only [d]; linarith
  set y : ℕ × ℕ → ℕ := fun x => s - 1 - x.2
  have hyb : ∀ x ∈ S1, y x < b := by
    intro x hx; obtain ⟨-, -, h3, h4⟩ := hS1 x hx; simp only [y]; omega
  have hdy : ∀ x ∈ S1, d x ≤ (q : ℝ) - 1 + y x := by
    intro x hx
    obtain ⟨-, h2, h3, -⟩ := hS1 x hx
    simp only [d, y]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (x.1 : ℝ) + 1 ≤ q := by exact_mod_cast h2
    push_cast; linarith
  have hyinj : Set.InjOn y S1 := by
    intro x hx x' hx' he
    have h1 := hS1 x hx
    have h2 := hS1 x' hx'
    simp only [y] at he
    have hcol : x.2 = x'.2 := by omega
    have hx0 : x ∈ S := (Finset.mem_filter.1 hx).1
    have hx0' : x' ∈ S := (Finset.mem_filter.1 hx').1
    exact hh.2 x hx0 x' hx0' hcol
  have hib : i ≤ b := by
    have := Finset.card_le_card_of_injOn y (t := range b) (fun x hx => Finset.mem_range.2
      (hyb x hx))
      hyinj
    simpa using this
  -- split the products
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0),
    ← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0), hS0,
    Finset.prod_image (fun k _ k' _ h => by simpa using h),
    Finset.prod_image (fun k _ k' _ h => by simpa using h)]
  have hB1 : ∏ x ∈ S1, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1)) = (-1) ^ i * ∏ x ∈ S1, d x := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by simp only [d]; ring
  have hA1 : ∏ x ∈ S1, ((r : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1)) = ∏ x ∈ S1, ((r : ℝ) + q + d x) :=
    Finset.prod_congr rfl fun x _ => by simp only [d]; ring
  have hB0 : ∏ k ∈ range m, (1 - (s : ℝ) + ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s + k).1 : ℝ))) =
      ∏ k ∈ range m, ((k : ℝ) + 1) :=
    Finset.prod_congr rfl fun k _ => by push_cast; ring
  have hA0 : ∏ k ∈ range m, ((r : ℝ) + s + q - 1 - ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s +
    k).1 : ℝ))) =
      ∏ k ∈ range m, ((r : ℝ) + i + (m - 1 - k : ℕ)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (m : ℝ) + i = q := by exact_mod_cast hcardsplit
    push_cast; linarith
  rw [hB1, hA1, hB0, hA0, Finset.prod_range_reflect (fun k => (r : ℝ) + i + k) m]
  have hiq : i ≤ q := by omega
  have hfact : ∏ k ∈ range m, ((k : ℝ) + 1) = (m.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have hrq' : ∏ k ∈ range q, ((r : ℝ) + k) =
      (∏ k ∈ range i, ((r : ℝ) + k)) * ∏ k ∈ range m, ((r : ℝ) + i + k) := by
    rw [← hcardsplit, add_comm m i, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by push_cast; ring
  have hqf : (q.factorial : ℝ) = (m.factorial : ℝ) * ∏ k ∈ range i, ((q : ℝ) - k) := by
    have h := Nat.factorial_mul_descFactorial hiq
    rw [show q - i = m by omega] at h
    rw [← h, Nat.cast_mul, descFactorial_cast q i hiq]
  rw [hfact, hrq', hqf]
  have hR' : 0 < ∏ k ∈ range m, ((r : ℝ) + i + k) := Finset.prod_pos fun k _ => by positivity
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hPd : 0 < ∏ x ∈ S1, ((r : ℝ) + q + d x) :=
    Finset.prod_pos fun x hx => by have := hd1 x hx; positivity
  have hdnn : 0 ≤ ∏ x ∈ S1, d x := Finset.prod_nonneg fun x hx => by linarith [hd1 x hx]
  have hRi : 0 < ∏ k ∈ range i, ((r : ℝ) + k) := Finset.prod_pos fun k _ => by positivity
  have hQi : 0 < ∏ k ∈ range i, ((q : ℝ) - k) := Finset.prod_pos fun k hk => by
    have := Finset.mem_range.1 hk
    have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
    linarith
  rcases Nat.even_or_odd i with heven | hodd
  · rw [heven.neg_one_pow, one_mul]
    -- reduce to the ratio bound
    have hratio := prod_ratio_le r q b hr (by omega) S1 d y hd1 hdy hyb hyinj
    have hrho := prod_rhoB_le_one_of_test hr hq2 hb htest hib heven
    set T := ∏ k ∈ range i, ((q : ℝ) - 1 + (b - 1 - k : ℕ)) /
      ((r : ℝ) + q + ((q : ℝ) - 1 + (b - 1 - k : ℕ)))
    have hT : (∏ k ∈ range i, rhoB r q b k) * ∏ k ∈ range i, ((q : ℝ) - k) =
        T * ∏ k ∈ range i, ((r : ℝ) + k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hqk : (q : ℝ) - k ≠ 0 := by
        have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
        linarith
      have hden : (r : ℝ) + 2 * q + b - 2 - k ≠ 0 := by
        have : (k : ℝ) + 1 ≤ b := by exact_mod_cast (show k + 1 ≤ b by omega)
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      have hden2 : (r : ℝ) + q + ((q : ℝ) - 1 + ((b : ℝ) - 1 - k)) ≠ 0 := by
        have : (k : ℝ) + 1 ≤ b := by exact_mod_cast (show k + 1 ≤ b by omega)
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      unfold rhoB
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff
        (mul_ne_zero hden hqk) hden2]
      ring
    have hdΦ : ∏ x ∈ S1, d x = (∏ x ∈ S1, d x / ((r : ℝ) + q + d x)) *
        ∏ x ∈ S1, ((r : ℝ) + q + d x) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x hx => by
        have := hd1 x hx
        field_simp
    have hΦ0 : 0 ≤ ∏ x ∈ S1, d x / ((r : ℝ) + q + d x) :=
      Finset.prod_nonneg fun x hx => by have := hd1 x hx; positivity
    have key : (∏ x ∈ S1, d x) * ∏ k ∈ range i, ((r : ℝ) + k) ≤
        (∏ x ∈ S1, ((r : ℝ) + q + d x)) * ∏ k ∈ range i, ((q : ℝ) - k) := by
      rw [hdΦ]
      calc (∏ x ∈ S1, d x / ((r : ℝ) + q + d x)) * (∏ x ∈ S1, ((r : ℝ) + q + d x)) *
            ∏ k ∈ range i, ((r : ℝ) + k)
          ≤ T * (∏ x ∈ S1, ((r : ℝ) + q + d x)) * ∏ k ∈ range i, ((r : ℝ) + k) := by
            gcongr
        _ = (∏ x ∈ S1, ((r : ℝ) + q + d x)) *
            ((∏ k ∈ range i, rhoB r q b k) * ∏ k ∈ range i, ((q : ℝ) - k)) := by rw [hT]; ring
        _ ≤ (∏ x ∈ S1, ((r : ℝ) + q + d x)) * (1 * ∏ k ∈ range i, ((q : ℝ) - k)) := by
            gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left key (le_of_lt (mul_pos hmf hR'))
    nlinarith [this]
  · rw [hodd.neg_one_pow]
    have h1 : 0 ≤ (∏ k ∈ range m, ((r : ℝ) + i + k)) * (∏ x ∈ S1, ((r : ℝ) + q + d x)) *
        ((m.factorial : ℝ) * ∏ k ∈ range i, ((q : ℝ) - k)) := by positivity
    have h2 : (m.factorial : ℝ) * (-1 * ∏ x ∈ S1, d x) *
        ((∏ k ∈ range i, ((r : ℝ) + k)) * ∏ k ∈ range m, ((r : ℝ) + i + k)) ≤ 0 := by
      have : 0 ≤ (m.factorial : ℝ) * (∏ x ∈ S1, d x) *
          ((∏ k ∈ range i, ((r : ℝ) + k)) * ∏ k ∈ range m, ((r : ℝ) + i + k)) := by positivity
      linarith
    linarith

end Termwise

section Core

open scoped ComplexOrder

variable {n s : ℕ}

theorem dualTN_add (a a' : (Fin s → Fin (n + 2)) → ℂ) :
    dualTN (s := s) (n := n) (a + a') = dualTN a + dualTN a' := by
  funext F
  simp only [dualTN, dualT, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem dualTN_sum {ι : Type*} (t : Finset ι) (a : ι → (Fin s → Fin (n + 2)) → ℂ) :
    dualTN (s := s) (n := n) (∑ i ∈ t, a i) = ∑ i ∈ t, dualTN (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => funext F; simp [dualTN, dualT]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dualTN_add, ih]

/-- The component of `μ` in the dual comes from a `γ` with `μ = γ^c`. -/
theorem exists_of_centralProj_dualTN_ne_zero (a : (Fin s → Fin (n + 2)) → ℂ)
    (μ : Nat.Partition (s * (n + 1))) (h : centralProj (d := n + 2) μ *ᵥ dualTN a ≠ 0) :
    ∃ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a ≠ 0 ∧
      YoungDiagram.ofPartition μ = compDiag (YoungDiagram.ofPartition γ) s (n + 2) := by
  by_contra hcon
  push Not at hcon
  apply h
  have ha : a = ∑ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a := by
    rw [← Matrix.sum_mulVec, sum_centralProj, Matrix.one_mulVec]
  rw [ha, dualTN_sum, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  by_cases hγ : centralProj (d := n + 2) γ *ᵥ a = 0
  · rw [hγ]
    have : dualTN (s := s) (n := n) (0 : (Fin s → Fin (n + 2)) → ℂ) = 0 := by
      funext F; simp [dualTN, dualT]
    rw [this, Matrix.mulVec_zero]
  · exact centralProj_mulVec_dualTN γ μ (hcon γ hγ) a

theorem prod_neg_add_range (q : ℕ) :
    ∏ k ∈ range q, (-((q : ℕ) : ℂ) + k) = (-1) ^ q * (q.factorial : ℂ) := by
  have h : ∏ k ∈ range q, (-((q : ℕ) : ℂ) + k) = ∏ k ∈ range q, (-1 * (((q - 1 - k : ℕ) : ℂ) +
    1)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_range_reflect (fun k => ((k : ℕ) : ℂ) + 1) q,
      ← Finset.prod_range_add_one_eq_factorial]
  push_cast; rfl

/-- The content product at the dual parameter, as a real number. -/
theorem skewContentProd_dual (B G : YoungDiagram) (q : ℕ) (hcard : (G.cells \ B.cells).card = q)
    (r s : ℕ) :
    (-1) ^ q * skewContentProd B G (1 - r - s - q) =
      ((∏ x ∈ G.cells \ B.cells, ((r : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1)) : ℝ) : ℂ) := by
  unfold skewContentProd
  rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  push_cast
  exact Finset.prod_congr rfl fun x _ => by ring

theorem skewContentProd_dual' (B G : YoungDiagram) (s : ℕ) :
    skewContentProd B G (1 - s) =
      ((∏ x ∈ G.cells \ B.cells, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1)) : ℝ) : ℂ) := by
  unfold skewContentProd
  push_cast
  exact Finset.prod_congr rfl fun x _ => by ring

/-- **The core positivity**: for a tensor `a` on `(ℂ^q)^{⊗ s}` whose isotypic
components have at most `r` rows and width at most `b`, and a symmetric tensor `w`,
`Re(Φ_r(a)/r^{\overline q} - Φ_{-q}(a)/(-q)^{\overline q}) ≥ 0`. -/
theorem core_nonneg {r b : ℕ} (hr : 1 ≤ r) (hrq : r + 1 ≤ n + 2) (hb : b ≤ n + 2)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (n + 2 + b - 2) (2 * (b / 2)) ≤
        Nat.choose (n + 2) (2 * (b / 2)) * Nat.choose (r + 2 * (n + 2) + b - 2) (2 * (b / 2)))
    (a : (Fin s → Fin (n + 2)) → ℂ)
    (ha : ∀ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a ≠ 0 →
      (YoungDiagram.ofPartition γ).colLen 0 ≤ r ∧ (YoungDiagram.ofPartition γ).rowLen 0 ≤ b)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    0 ≤ mPhi a w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi a w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _)
  have hcpos : (0 : ℂ) ≤ c⁻¹ := by
    have : c⁻¹ = ((((n + 1).factorial : ℝ) ^ s)⁻¹ : ℝ) := by simp [c]
    rw [this]; exact Complex.zero_le_real.2 (by positivity)
  have hH : ∀ z : ℂ, mPhi a w z = c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s * (n + 1)),
      ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
          (1 - z - s - (n + 2)) * eigenW (dualTN a) w μ ν) := by
    intro z
    rw [eq_inv_mul_iff_mul_eq₀ hc, ← mPhi_eq_sum_eigenW _ w hw]
    have h := mPhi_hodge a w hw z
    rw [Fintype.card_fin] at h
    rw [h]
    congr 1
    exact (mPhi_relabel eB (dualT a) w _).symm
  set Pr : ℂ := ∏ k ∈ range (n + 2), ((r : ℂ) + k)
  set Pq : ℂ := ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k)
  have hPq : Pq = (-1) ^ (n + 2) * ((n + 2).factorial : ℂ) := prod_neg_add_range (n + 2)
  have hPrR : Pr = ((∏ k ∈ range (n + 2), ((r : ℝ) + k) : ℝ) : ℂ) := by simp [Pr]
  have hPrpos : (0 : ℝ) < ∏ k ∈ range (n + 2), ((r : ℝ) + k) :=
    Finset.prod_pos fun k _ => by positivity
  have hfpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hX : mPhi a w (r : ℂ) / Pr - mPhi a w (-((n + 2 : ℕ) : ℂ)) / Pq =
      c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          ((-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
              (YoungDiagram.ofPartition ν) (1 - r - s - (n + 2)) / Pr -
            (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
              (YoungDiagram.ofPartition ν) (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) / Pq) := by
    rw [hH, hH]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [hX]
  refine mul_nonneg hcpos (Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_)
  by_cases hE0 : eigenW (dualTN a) w μ ν = 0
  · rw [hE0, zero_mul]
  have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_le _ w h)
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hw h)
  have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  have hproj : centralProj (d := n + 2) μ *ᵥ dualTN a ≠ 0 := by
    intro h; exact hE0 (eigenW_eq_zero_of_proj _ w ν h)
  obtain ⟨γ, hγa, hμγ⟩ := exists_of_centralProj_dualTN_ne_zero a μ hproj
  obtain ⟨hγr, hγb⟩ := ha γ hγa
  have hcard : ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
      n + 2 := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
    have h1 := YoungDiagram.card_ofPartition ν
    have h2 := YoungDiagram.card_ofPartition μ
    simp only [YoungDiagram.card] at h1 h2
    omega
  have hstrip := strip_ineq r (n + 2) b s hr hrq hb htest (YoungDiagram.ofPartition γ) hγr hγb
    (YoungDiagram.ofPartition ν) (hμγ ▸ hhor) (hμγ ▸ hcard) hcol
  rw [← hμγ] at hstrip
  set A := ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
    ((r : ℝ) + s + (n + 2 : ℕ) - 1 - ((x.2 : ℝ) - x.1))
  set B := ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
    (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))
  have h1 : (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
      (YoungDiagram.ofPartition ν) (1 - r - s - (n + 2)) = ((A : ℝ) : ℂ) := by
    rw [← skewContentProd_dual _ _ (n + 2) hcard r s]
    push_cast; rfl
  have h2 : skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
      (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) = ((B : ℝ) : ℂ) := by
    rw [← skewContentProd_dual' _ _ s]
    congr 1; push_cast; ring
  have hbr : (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
        (YoungDiagram.ofPartition ν) (1 - r - s - (n + 2)) / Pr -
      (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
        (YoungDiagram.ofPartition ν) (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) / Pq =
      ((A / ∏ k ∈ range (n + 2), ((r : ℝ) + k) - B / ((n + 2).factorial : ℝ) : ℝ) : ℂ) := by
    rw [h1, h2, hPq, hPrR]
    have hs : ((-1 : ℂ)) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hf : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    field_simp
  rw [hbr]
  refine mul_nonneg (eigenW_nonneg _ w μ ν) (Complex.zero_le_real.2 ?_)
  rw [sub_nonneg, div_le_div_iff₀ hfpos hPrpos]
  linarith

end Core

section Patterns

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q D : ℕ}

/-- The slots of `f` with a high colour (`≥ q`). -/
@[expose] def hiSet (q : ℕ) (f : ι → Fin D) : Finset ι := univ.filter fun l => q ≤ (f l : ℕ)

/-- The part of `u` with high slots exactly `H`. -/
@[expose] def patR (q : ℕ) (u : (ι → Fin D) → ℂ) (H : Finset ι) : (ι → Fin D) → ℂ :=
  fun f => if hiSet q f = H then u f else 0

/-- A right tensor supported on low colours. -/
@[expose] def IsLowT (w : (Fin q → Fin D) → ℂ) : Prop := ∀ g, w g ≠ 0 → ∀ j, (g j : ℕ) < q

omit [DecidableEq ι] in
theorem hiSet_mLeft {M : ι → Option (Fin q)} (f : ι → Fin D) (g : Fin q → Fin D)
    (hg : ∀ j, (g j : ℕ) < q) (hf : ∀ l, (M l).isSome → (f l : ℕ) < q) :
    hiSet q (mLeft M f g) = hiSet q f := by
  ext l
  simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hl : M l with _ | j
  · simp [mLeft, hl]
  · have h1 := hf l (by simp [hl])
    have h2 := hg j
    simp only [mLeft, hl, Option.elim_some]
    omega

omit [DecidableEq ι] in
/-- The low colours of the matched slots, from the support of `w`. -/
theorem low_of_mRight {M : ι → Option (Fin q)} (hM : IsPInj M) {w : (Fin q → Fin D) → ℂ}
    (f : ι → Fin D) (g : Fin q → Fin D) (hw : IsLowT w) (h : w (mRight M f g) ≠ 0) :
    ∀ l, (M l).isSome → (f l : ℕ) < q := by
  intro l hl
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
  have := hw _ h j
  rwa [mRight_of_some hM hj] at this

theorem mVal_eq_sum_patR (u : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsLowT w)
    {M : ι → Option (Fin q)} (hM : IsPInj M) :
    mVal u w M = ∑ H : Finset ι, mVal (patR q u H) w M := by
  unfold mVal
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, f]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases hwg : w g = 0
  · simp [hwg]
  by_cases hwr : w (mRight M f g) = 0
  · simp [hwr]
  have hlow := low_of_mRight hM f g hw hwr
  have hS := hiSet_mLeft (M := M) f g (hw g hwg) hlow
  rw [Finset.sum_eq_single (hiSet q f)]
  · simp [patR, hS]
  · intro H _ hH
    simp [patR, Ne.symm hH]
  · simp

theorem mPhi_eq_sum_patR (u : (ι → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsLowT w)
    (z : ℂ) : mPhi u w z = ∑ H : Finset ι, mPhi (patR q u H) w z := by
  unfold mPhi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
  rw [mVal_eq_sum_patR u w hw hM, Finset.mul_sum]

/-- Relabelling a pattern. -/
theorem patR_comp {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (u : (ι → Fin D) → ℂ)
    (H : Finset ι) :
    (fun F : ι' → Fin D => patR q u H (F ∘ e.symm)) =
      patR q (fun F : ι' → Fin D => u (F ∘ e.symm)) (H.map e.symm.toEmbedding) := by
  funext F
  simp only [patR]
  congr 1
  apply propext
  constructor
  · rintro rfl; ext l; simp [hiSet]
  · intro h; ext l
    have := congrArg (fun S => e.symm l ∈ S) h
    simpa [hiSet] using this

end Patterns

section Slicing

variable {q d : ℕ}

theorem sum_low {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Type*} [AddCommMonoid M]
    (hqd : q ≤ d) (k : (κ → Fin d) → M) (hk : ∀ F, k F ≠ 0 → ∀ i, (F i : ℕ) < q) :
    ∑ F, k F = ∑ f : κ → Fin q, k (Fin.castLE hqd ∘ f) := by
  have hinj : Function.Injective (fun f : κ → Fin q => Fin.castLE hqd ∘ f) := by
    intro f f' h; funext i; exact Fin.castLE_injective hqd (congrFun h i)
  have hmap := Finset.sum_map univ ⟨fun f : κ → Fin q => Fin.castLE hqd ∘ f, hinj⟩ k
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun F _ hF => ?_
  by_contra hne
  apply hF
  have hlow := hk F hne
  refine Finset.mem_map.2 ⟨fun i => ⟨F i, hlow i⟩, Finset.mem_univ _, ?_⟩
  funext i; rfl

/-- The restriction of a right tensor to low colours. -/
@[expose] def wLow (hqd : q ≤ d) (w : (Fin q → Fin d) → ℂ) : (Fin q → Fin q) → ℂ :=
  fun g => w (Fin.castLE hqd ∘ g)

theorem isSymT_wLow (hqd : q ≤ d) {w : (Fin q → Fin d) → ℂ} (hw : IsSymT w) :
    IsSymT (wLow hqd w) := fun τ g => by simp only [wLow]; rw [← Function.comp_assoc, hw]

variable {s m : ℕ}

/-- The extension of a matching of the low slots by unmatched high slots. -/
@[expose] def extM (M0 : Fin s → Option (Fin q)) : Fin s ⊕ Fin m → Option (Fin q) :=
  Sum.elim M0 (fun _ => none)

private theorem isPInj_extM {M0 : Fin s → Option (Fin q)} (hM0 : IsPInj M0) :
    IsPInj (extM (m := m) M0) := by
  rintro (l | l) (l' | l') j h h'
  · exact congrArg Sum.inl (hM0 l l' j h h')
  · cases h'
  · cases h
  · cases h

/-- The slice of `x` at the high colours `η`. -/
@[expose] def sliceT (hqd : q ≤ d) (x : (Fin s ⊕ Fin m → Fin d) → ℂ) (η : Fin m → Fin d) :
    (Fin s → Fin q) → ℂ :=
  fun f => x (Sum.elim (Fin.castLE hqd ∘ f) η)

theorem mVal_extM (hqd : q ≤ d) (x : (Fin s ⊕ Fin m → Fin d) → ℂ) (w : (Fin q → Fin d) → ℂ)
    (hw : IsLowT w) (hx : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < q)
    {M0 : Fin s → Option (Fin q)} (hM0 : IsPInj M0) :
    mVal x w (extM (m := m) M0) = ∑ η : Fin m → Fin d, mVal (sliceT hqd x η) (wLow hqd w) M0 := by
  have hM : IsPInj (extM (m := m) M0) := by
    exact isPInj_extM hM0
  unfold mVal
  -- split the left sum
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin s) (Fin m) (Fin d)).symm
    (fun p => ∑ g, star (x (Sum.elim p.1 p.2)) * star (w g) *
      (x (mLeft (extM M0) (Sum.elim p.1 p.2) g) * w (mRight (extM M0) (Sum.elim p.1 p.2) g)))
    _ (fun p => by simp [Equiv.sumArrowEquivProdArrow]), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hL : ∀ (f : Fin s → Fin q) (g : Fin q → Fin q),
      mLeft (extM (m := m) M0) (Sum.elim (Fin.castLE hqd ∘ f) η) (Fin.castLE hqd ∘ g) =
        Sum.elim (Fin.castLE hqd ∘ mLeft M0 f g) η := by
    intro f g; funext l
    rcases l with i | j
    · simp only [mLeft, extM, Sum.elim_inl, Function.comp_apply]
      cases M0 i <;> rfl
    · rfl
  have hR : ∀ (f : Fin s → Fin q) (g : Fin q → Fin q),
      mRight (extM (m := m) M0) (Sum.elim (Fin.castLE hqd ∘ f) η) (Fin.castLE hqd ∘ g) =
        Fin.castLE hqd ∘ mRight M0 f g := by
    intro f g; funext j
    by_cases hj : ∃ i, M0 i = some j
    · obtain ⟨i, hi⟩ := hj
      have hi' : extM (m := m) M0 (Sum.inl i) = some j := by simp [extM, hi]
      rw [mRight_of_some hM hi', Function.comp_apply, mRight_of_some hM0 hi]
      rfl
    · have h1 : ∀ l, extM (m := m) M0 l ≠ some j := by
        rintro (i | i) h
        · exact hj ⟨i, by simpa [extM] using h⟩
        · simp [extM] at h
      have h2 : ∀ i, M0 i ≠ some j := fun i h => hj ⟨i, h⟩
      rw [mRight_of_not h1]
      simp only [Function.comp_apply]
      rw [mRight_of_not h2]
  rw [sum_low hqd (fun F1 => ∑ g, star (x (Sum.elim F1 η)) * star (w g) *
      (x (mLeft (extM M0) (Sum.elim F1 η) g) * w (mRight (extM M0) (Sum.elim F1 η) g)))
    (fun F1 hne i => by
      by_contra hc
      apply hne
      have : x (Sum.elim F1 η) = 0 := by
        by_contra hx0
        exact hc (by simpa using hx _ hx0 i)
      simp [this])]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_low hqd (fun g => star (x (Sum.elim (Fin.castLE hqd ∘ f) η)) * star (w g) *
      (x (mLeft (extM M0) (Sum.elim (Fin.castLE hqd ∘ f) η) g) *
        w (mRight (extM M0) (Sum.elim (Fin.castLE hqd ∘ f) η) g)))
    (fun g hne j => by
      by_contra hc
      apply hne
      have : w g = 0 := by
        by_contra hw0
        exact hc (hw g hw0 j)
      simp [this])]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hL, hR]
  rfl

theorem mPhi_slice (hqd : q ≤ d) (x : (Fin s ⊕ Fin m → Fin d) → ℂ) (w : (Fin q → Fin d) → ℂ)
    (hw : IsLowT w) (hlo : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < q)
    (hhi : ∀ F, x F ≠ 0 → ∀ j, q ≤ (F (Sum.inr j) : ℕ)) (z : ℂ) :
    mPhi x w z = ∑ η : Fin m → Fin d, mPhi (sliceT hqd x η) (wLow hqd w) z := by
  unfold mPhi
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun M : Fin s ⊕ Fin m → Option (Fin q) =>
    ∀ j, M (Sum.inr j) = none)]
  have h0 : ∑ M ∈ (univ.filter (fun M : Fin s ⊕ Fin m → Option (Fin q) => IsPInj M)).filter
      (fun M => ¬ ∀ j, M (Sum.inr j) = none),
      (∏ i ∈ Ico (msupp M).card q, (z + i)) * mVal x w M = 0 := by
    refine Finset.sum_eq_zero fun M hM => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hM
    obtain ⟨hP, j, hj⟩ := hM
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun F _ => Finset.sum_eq_zero fun g _ => ?_)
    by_cases hxF : x F = 0
    · simp [hxF]
    by_cases hwr : w (mRight M F g) = 0
    · simp [hwr]
    have h1 := low_of_mRight hP F g hw hwr (Sum.inr j) (Option.isSome_iff_ne_none.2 hj)
    have h2 := hhi F hxF j
    omega
  rw [h0, add_zero, Finset.sum_comm, Finset.filter_filter]
  refine Finset.sum_nbij' (fun M => M ∘ Sum.inl) (fun M0 => extM M0) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    exact fun l l' j h h' => Sum.inl_injective (hM.1 _ _ _ h h')
  · intro M0 hM0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM0 ⊢
    refine ⟨?_, fun j => rfl⟩
    exact isPInj_extM hM0
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    funext l; rcases l with l | l
    · rfl
    · exact (hM.2 l).symm
  · intro M0 _; rfl
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hext : M = extM (M ∘ Sum.inl) := by
      funext l; rcases l with l | l
      · rfl
      · exact hM.2 l
    have hP0 : IsPInj (M ∘ Sum.inl) := fun l l' j h h' => Sum.inl_injective (hM.1 _ _ _ h h')
    have hcard : (msupp M).card = (msupp (M ∘ Sum.inl)).card := by
      have : msupp M = (msupp (M ∘ Sum.inl)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext l; rcases l with l | l
        · simp [mem_msupp]
        · simp [mem_msupp, hM.2 l]
      rw [this, Finset.card_map]
    rw [hcard]
    conv_lhs => arg 2; rw [hext]
    rw [mVal_extM hqd x w hw hlo hP0, Finset.mul_sum]

end Slicing

section Branching

/-- **Iterated branching**: `e_γ e_β ≠ 0` in `ℂ[S_t]` for `γ ⊢ s ≤ t` forces `γ ⊆ β`. -/
theorem le_of_blockLeftAlg_mul_ne_zero {s : ℕ} (γ : Nat.Partition s) :
    ∀ t (hm : s ≤ t) (β : Nat.Partition t),
      blockLeftAlg hm (centralIdempotent γ) * centralIdempotent β ≠ 0 →
        YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β := by
  intro t hm
  induction t, hm using Nat.le_induction with
  | base =>
    intro β h
    have e : blockLeftAlg (le_refl s) (centralIdempotent γ) = centralIdempotent γ :=
      blockLeftAlg_refl _
    rw [e] at h
    by_cases hγβ : γ = β
    · subst hγβ; exact le_rfl
    · exact absurd (centralIdempotent_mul_of_ne hγβ) h
  | succ t hst ih =>
    intro β h
    have hsplit : blockLeftAlg (hst.trans (Nat.le_succ t)) (centralIdempotent γ) =
        ∑ δ : Nat.Partition t, blockLeftAlg (Nat.le_succ t)
          (blockLeftAlg hst (centralIdempotent γ) * centralIdempotent δ) := by
      rw [← map_sum, ← Finset.mul_sum, sum_centralIdempotent, mul_one, blockLeftAlg_blockLeftAlg]
    have h' : blockLeftAlg (hst.trans (Nat.le_succ t)) (centralIdempotent γ) *
        centralIdempotent β ≠ 0 := h
    rw [hsplit, Finset.sum_mul] at h'
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    rw [map_mul, mul_assoc] at hδ
    have h1 : blockLeftAlg hst (centralIdempotent γ) * centralIdempotent δ ≠ 0 := by
      intro h0
      apply hδ
      have : blockLeftAlg (Nat.le_succ t) (blockLeftAlg hst (centralIdempotent γ)) *
          blockLeftAlg (Nat.le_succ t) (centralIdempotent δ) = 0 := by rw [← map_mul, h0, map_zero]
      rw [← mul_assoc, this, zero_mul]
    have h2 : blockLeftAlg (Nat.le_succ t) (centralIdempotent δ) * centralIdempotent β ≠ 0 := by
      intro h0; exact hδ (by rw [h0, mul_zero])
    have hrem : YoungDiagram.ofPartition δ ∈ removableSubdiagrams (YoungDiagram.ofPartition β) := by
      by_contra hn; exact h2 (blockLeftAlg_centralIdempotent_mul_eq_zero δ β hn)
    exact (ih δ h1).trans (mem_removableSubdiagrams.1 hrem).1

end Branching

section ReductionR1

open scoped ComplexOrder

variable {t s q d : ℕ}

/-- The slice of a tensor on `Fin t` along `e : Fin s ⊕ Fin (t - s) ≃ Fin t` at the colours `η`
of the second block, with low colours on the first block. -/
@[expose] def slT (hqd : q ≤ d) (e : Fin s ⊕ Fin (t - s) ≃ Fin t) (v : (Fin t → Fin d) → ℂ)
    (η : Fin (t - s) → Fin d) : (Fin s → Fin q) → ℂ :=
  fun f => v ((Sum.elim (Fin.castLE hqd ∘ f) η) ∘ e.symm)

theorem slT_permTensorMat (hqd : q ≤ d) (e : Fin s ⊕ Fin (t - s) ≃ Fin t) (v : (Fin t → Fin d) → ℂ)
    (η : Fin (t - s) → Fin d) (σ : Perm (Fin s)) :
    slT hqd e (permTensorMat (e.permCongr (Perm.sumCongr σ 1)) *ᵥ v) η =
      permTensorMat σ *ᵥ slT hqd e v η := by
  funext f
  simp only [slT, Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases e.symm x with i | j <;> rfl

theorem slT_add (hqd : q ≤ d) (e : Fin s ⊕ Fin (t - s) ≃ Fin t) (v v' : (Fin t → Fin d) → ℂ)
    (η : Fin (t - s) → Fin d) : slT hqd e (v + v') η = slT hqd e v η + slT hqd e v' η := rfl

theorem slT_smul (hqd : q ≤ d) (e : Fin s ⊕ Fin (t - s) ≃ Fin t) (c : ℂ) (v : (Fin t → Fin d) → ℂ)
    (η : Fin (t - s) → Fin d) : slT hqd e (c • v) η = c • slT hqd e v η := rfl

/-- The conjugated block embedding `c ↦ π' c^{bl} π'^{-1}`. -/
@[expose] noncomputable def conjBlk (hm : s ≤ t) (e : Fin s ⊕ Fin (t - s) ≃ Fin t)
    (c : MonoidAlgebra ℂ (Perm (Fin s))) : MonoidAlgebra ℂ (Perm (Fin t)) :=
  MonoidAlgebra.single ((blockEquiv hm).symm.trans e) 1 * blockLeftAlg hm c *
    MonoidAlgebra.single ((blockEquiv hm).symm.trans e)⁻¹ 1

theorem slT_tensorAction_conjBlk (hqd : q ≤ d) (hm : s ≤ t) (e : Fin s ⊕ Fin (t - s) ≃ Fin t)
    (v : (Fin t → Fin d) → ℂ) (η : Fin (t - s) → Fin d) (c : MonoidAlgebra ℂ (Perm (Fin s))) :
    slT hqd e (tensorAction (conjBlk hm e c) *ᵥ v) η = tensorAction c *ᵥ slT hqd e v η := by
  induction c using MonoidAlgebra.induction_on generalizing v with
  | of σ =>
    rw [show (MonoidAlgebra.of ℂ (Perm (Fin s)) σ) = single σ 1 from rfl]
    have hb : blockLeftAlg hm (single σ (1 : ℂ)) = single (blockPerm hm σ 1) 1 := by
      simp [blockLeftAlg, blockHom_apply]
    have hperm : (blockEquiv hm).symm.trans e * blockPerm hm σ 1 *
        ((blockEquiv hm).symm.trans e)⁻¹ = e.permCongr (Perm.sumCongr σ 1) := by
      ext x
      simp [blockPerm, Equiv.permCongr_apply, Perm.mul_apply]
    rw [conjBlk, hb, single_mul_single, single_mul_single, one_mul, one_mul, hperm,
      tensorAction_single, tensorAction_single, one_smul, one_smul, slT_permTensorMat]
  | add a b ha hb =>
    simp only [conjBlk] at ha hb ⊢
    rw [map_add, mul_add, add_mul, map_add, Matrix.add_mulVec, slT_add, ha, hb, map_add,
      Matrix.add_mulVec]
  | smul r a ha =>
    simp only [conjBlk] at ha ⊢
    rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, Matrix.smul_mulVec, slT_smul, ha,
      map_smul, Matrix.smul_mulVec]

theorem tensorAction_conjBlk_mulVec_eq_zero (hm : s ≤ t) (e : Fin s ⊕ Fin (t - s) ≃ Fin t)
    (γ : Nat.Partition s) (β : Nat.Partition t) (u : (Fin t → Fin d) → ℂ)
    (hu : centralProj β *ᵥ u = u)
    (hγβ : ¬ YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β) :
    tensorAction (conjBlk hm e (centralIdempotent γ)) *ᵥ u = 0 := by
  have h0 : blockLeftAlg hm (centralIdempotent γ) * centralIdempotent β = 0 := by
    by_contra h; exact hγβ (le_of_blockLeftAlg_mul_ne_zero γ t hm β h)
  have h1 : conjBlk hm e (centralIdempotent γ) * centralIdempotent β = 0 := by
    rw [conjBlk, mul_assoc, centralIdempotent_mul_comm β (single _ 1), ← mul_assoc,
      mul_assoc (single _ 1), h0, mul_zero, zero_mul]
  rw [← hu, Matrix.mulVec_mulVec, centralProj, ← map_mul, h1, map_zero, Matrix.zero_mulVec]

theorem exists_equiv_split (H : Finset (Fin t)) :
    ∃ e : Fin (t - H.card) ⊕ Fin (t - (t - H.card)) ≃ Fin t,
      (∀ i, e (Sum.inl i) ∉ H) ∧ ∀ j, e (Sum.inr j) ∈ H := by
  have hH : H.card ≤ t := by simpa using Finset.card_le_univ H
  have c1 : Fintype.card (Fin (t - H.card)) = Fintype.card {l : Fin t // l ∉ H} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have c2 : Fintype.card (Fin (t - (t - H.card))) = Fintype.card {l : Fin t // ¬ (l ∉ H)} := by
    simp only [not_not, Fintype.card_fin, Fintype.card_coe]
    omega
  refine ⟨(Equiv.sumCongr (Fintype.equivOfCardEq c1) (Fintype.equivOfCardEq c2)).trans
    (Equiv.sumCompl (fun l => l ∉ H)), fun i => ?_, fun j => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (Fintype.equivOfCardEq c1 i).property
  · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact not_not.1 (Fintype.equivOfCardEq c2 j).property

theorem slT_patR (hqd : q ≤ d) (e : Fin s ⊕ Fin (t - s) ≃ Fin t) {H : Finset (Fin t)}
    (h1 : ∀ i, e (Sum.inl i) ∉ H) (h2 : ∀ j, e (Sum.inr j) ∈ H) (u : (Fin t → Fin d) → ℂ)
    (η : Fin (t - s) → Fin d) :
    slT hqd e (patR q u H) η = if ∀ j, q ≤ (η j : ℕ) then slT hqd e u η else 0 := by
  funext f
  simp only [slT, patR]
  have key : hiSet q ((Sum.elim (Fin.castLE hqd ∘ f) η) ∘ e.symm) = H ↔ ∀ j, q ≤ (η j : ℕ) := by
    constructor
    · intro h j
      have := h2 j
      rw [← h] at this
      simpa [hiSet] using this
    · intro h
      ext l
      simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      obtain ⟨y, rfl⟩ := e.surjective l
      rw [Equiv.symm_apply_apply]
      rcases y with i | j
      · simp only [Sum.elim_inl, Function.comp_apply, Fin.val_castLE]
        constructor
        · intro hq; exact absurd hq (not_le.2 (f i).isLt)
        · intro hm; exact absurd hm (h1 i)
      · simp only [Sum.elim_inr]
        exact ⟨fun _ => h2 j, fun _ => h j⟩
  by_cases hη : ∀ j, q ≤ (η j : ℕ)
  · rw [ite_eq_left (key.2 hη), ite_eq_left hη]; rfl
  · rw [ite_eq_right (fun h => hη (key.1 h)), ite_eq_right hη]; rfl

/-- **Reduction to the span of the short vectors**. For `u` in the `β`-isotypic part
of `(ℂ^d)^{⊗ t}` and a symmetric right tensor `w` with low colours,
`Re(Φ_r(u)/r^{\overline q} - Φ_{-q}(u)/(-q)^{\overline q}) ≥ 0`. -/
theorem r1_nonneg {n r b : ℕ} (hr : 1 ≤ r) (hrq : r + 1 ≤ n + 2) (hb : b ≤ n + 2)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (n + 2 + b - 2) (2 * (b / 2)) ≤
        Nat.choose (n + 2) (2 * (b / 2)) * Nat.choose (r + 2 * (n + 2) + b - 2) (2 * (b / 2)))
    (hqd : n + 2 ≤ d) (β : Nat.Partition t) (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβb : (YoungDiagram.ofPartition β).rowLen 0 ≤ b) (u : (Fin t → Fin d) → ℂ)
    (hu : centralProj β *ᵥ u = u) (w : (Fin (n + 2) → Fin d) → ℂ) (hw : IsSymT w)
    (hwl : IsLowT w) :
    0 ≤ mPhi u w (r : ℂ) / ∏ k ∈ range (n + 2), ((r : ℂ) + k) -
      mPhi u w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  rw [mPhi_eq_sum_patR u w hwl, mPhi_eq_sum_patR u w hwl, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun H _ => ?_
  obtain ⟨e, he1, he2⟩ := exists_equiv_split H
  have hm : t - H.card ≤ t := Nat.sub_le _ _
  set x : (Fin (t - H.card) ⊕ Fin (t - (t - H.card)) → Fin d) → ℂ :=
    fun F => patR (n + 2) u H (F ∘ e.symm)
  have hrel : ∀ z, mPhi (patR (n + 2) u H) w z = mPhi x w z := fun z =>
    (mPhi_relabel e.symm (patR (n + 2) u H) w z).symm
  have hlo : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < n + 2 := by
    intro F hF i
    simp only [x, patR] at hF
    split_ifs at hF with h
    · by_contra hc
      have hm : e (Sum.inl i) ∈ hiSet (n + 2) (F ∘ e.symm) := by
        simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.symm_apply_apply]
        omega
      rw [h] at hm
      exact he1 i hm
    · exact absurd rfl hF
  have hhi : ∀ F, x F ≠ 0 → ∀ j, n + 2 ≤ (F (Sum.inr j) : ℕ) := by
    intro F hF j
    simp only [x, patR] at hF
    split_ifs at hF with h
    · have hj : e (Sum.inr j) ∈ hiSet (n + 2) (F ∘ e.symm) := by rw [h]; exact he2 j
      simpa [hiSet] using hj
    · exact absurd rfl hF
  rw [hrel, hrel, mPhi_slice hqd x w hwl hlo hhi, mPhi_slice hqd x w hwl hlo hhi,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun η _ => ?_
  refine core_nonneg hr hrq hb htest _ ?_ _ (isSymT_wLow hqd hw)
  intro γ hγ
  have ha : sliceT hqd x η = slT hqd e (patR (n + 2) u H) η := rfl
  rw [ha, slT_patR hqd e he1 he2] at hγ
  by_cases hη : ∀ j, n + 2 ≤ (η j : ℕ)
  · rw [ite_eq_left hη] at hγ
    have hle : YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β := by
      by_contra hγβ
      apply hγ
      have h0 := tensorAction_conjBlk_mulVec_eq_zero hm e γ β u hu hγβ
      rw [centralProj, ← slT_tensorAction_conjBlk hqd hm e u η, h0]
      funext f; rfl
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hβr
      rw [← YoungAux.rowLen_eq_zero_iff]
      have h1 := (le_iff_rowLen_le _ _).1 hle ((YoungDiagram.ofPartition β).colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
      omega
    · exact ((le_iff_rowLen_le _ _).1 hle 0).trans hβb
  · rw [ite_eq_right hη, Matrix.mulVec_zero] at hγ
    exact absurd rfl hγ

end ReductionR1

section Outer

open scoped ComplexOrder

variable {N q D : ℕ}

/-- The compressed matching operator `F_z = ∑_k C(N,k) q^{\underline k}/z^{\overline k} E_k`. -/
@[expose] noncomputable def matchF (N q : ℕ) (z : ℂ) : MonoidAlgebra ℂ (Perm (Fin (N + q))) :=
  ∑ k ∈ range (min N q + 1),
    ((N.choose k * q.descFactorial k : ℂ) / ∏ i ∈ range k, (z + i)) • matchingAvg N q k

theorem dot_matchF_eq (x : (Fin N → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w)
    (z : ℂ) (hz : ∀ i < q, z + i ≠ 0) :
    star (prodT x w) ⬝ᵥ (tensorAction (matchF N q z) *ᵥ prodT x w) =
      mPhi x w z / ∏ i ∈ range q, (z + i) := by
  have hX := tensorAction_symIdemRight_mulVec_prodT x w hw
  have hH := tensorAction_symIdemRight_conjTranspose (N := N) (q := q) (D := D)
  have hsand : ∀ y : MonoidAlgebra ℂ (Perm (Fin (N + q))),
      star (prodT x w) ⬝ᵥ (tensorAction (symIdemRight N q * y * symIdemRight N q) *ᵥ
        prodT x w) = star (prodT x w) ⬝ᵥ (tensorAction y *ᵥ prodT x w) := by
    intro y
    rw [map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _ hH, hX]
  have hP : ∏ i ∈ range q, (z + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => hz i (Finset.mem_range.1 hi)
  rw [eq_div_iff hP, ← dot_jmProd_eq_mPhi x w hw z, ← hsand (jmProd N q z),
    compressed_jucysMurphy z hz, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hsand, mul_comm]
  rfl

/-- **Adapted Gram vectors**: a positive semidefinite `A` is the Gram matrix of vectors whose
members indexed by `S` have colours below `q`. -/
theorem exists_gram_low {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) (_hq : q ≤ N)
    (S : Fin q → Fin N) :
    ∃ v : Fin N → Fin N → ℂ, (∀ i j, A i j = ∑ c, v i c * star (v j c)) ∧
      ∀ j (c : Fin N), q ≤ (c : ℕ) → v (S j) c = 0 := by
  obtain ⟨v0, hv0⟩ := exists_gram_of_posSemidef hA
  set V : Fin N → EuclideanSpace ℂ (Fin N) := fun i => WithLp.toLp 2 (v0 i)
  set f : Fin N → EuclideanSpace ℂ (Fin N) := fun k =>
    if h : (k : ℕ) < q then V (S ⟨k, h⟩) else 0
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by simp
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  refine ⟨fun i c => b.repr (V i) c, fun i j => ?_, fun j c hc => ?_⟩
  · rw [hv0]
    simp only [OrthonormalBasis.repr_apply_apply]
    have e1 : ∀ c, star (inner ℂ (b c) (V j)) = inner ℂ (V j) (b c) := fun c =>
      inner_conj_symm (V j) (b c)
    simp_rw [e1]
    rw [show (∑ c, inner ℂ (b c) (V i) * inner ℂ (V j) (b c)) =
        ∑ c, inner ℂ (V j) (b c) * inner ℂ (b c) (V i) from
        Finset.sum_congr rfl fun c _ => mul_comm _ _, b.sum_inner_mul_inner]
    simp [V, PiLp.inner_apply]
  · have hj : f ⟨j, by omega⟩ = V (S j) := by
      simp only [f, dite_eq_left j.isLt]
    have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hdim f
      (i := ⟨j, by omega⟩) (j := c) (by
        change (j : ℕ) < c
        omega)
    rw [hj] at this
    exact this

/-- `(F_r - F_{-q})` as an element of the group algebra. -/
@[expose] noncomputable def matchDiff (t q r : ℕ) : MonoidAlgebra ℂ (Perm (Fin (t + q))) :=
  matchF t q (r : ℂ) - matchF t q (-((q : ℕ) : ℂ))

/-- **Product-tensor positivity of `e (F_r - F_{-q}) e`**. -/
theorem dot_matchDiff_nonneg {t q r b : ℕ} (β : Nat.Partition t)
    (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβb : (YoungDiagram.ofPartition β).rowLen 0 ≤ b) (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hb : b ≤ q)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)))
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) (g : Perm (Fin (t + q))) :
    0 ≤ ∑ τ : Perm (Fin (t + q)),
      ((blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q) *
        matchDiff t q r *
        (blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q)).coeff τ *
        ∏ i, A i ((g * τ * g⁻¹) i) := by
  obtain ⟨p0, rfl⟩ : ∃ p0, q = p0 + 2 := ⟨q - 2, by omega⟩
  obtain ⟨v, hv, hlow⟩ := exists_gram_low hA (Nat.le_add_left (p0 + 2) t)
    (fun j => g (Fin.natAdd t j))
  rw [← star_tensorVec_comp_dotProduct_tensorAction v hv]
  set U : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∏ l, v (g (Fin.castAdd (p0 + 2) l)) (a l)
  set W : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c => ∏ j, v (g (Fin.natAdd t j)) (c j)
  have hX : (tensorVec fun i => v (g i)) = fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      U (f ∘ Fin.castAdd (p0 + 2)) * W (f ∘ Fin.natAdd t) := by
    funext f
    simp [tensorVec, U, W, Fin.prod_univ_add]
  rw [hX, map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _
    (tensorAction_pieriIdem_conjTranspose β), tensorAction_pieriIdem_mulVec]
  set u : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∑ σ : Perm (Fin t),
    spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * U (a ∘ σ)
  set w : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c =>
    ((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (c ∘ τ)
  have hprod : (fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      (∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
        U (f ∘ Fin.castAdd (p0 + 2) ∘ σ)) *
      (((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (f ∘ Fin.natAdd t ∘ τ))) =
      prodT u w := rfl
  rw [hprod]
  have hu : centralProj β *ᵥ u = u := by
    have hu' : u = centralProj β *ᵥ U := by
      funext a
      rw [centralProj_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    rw [hu', Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_self]
  have hw : IsSymT w := by
    intro τ0 c
    simp only [w]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ0) _ _ (fun τ => by simp [Function.comp_assoc])
  have hwl : IsLowT w := by
    intro c hc j
    simp only [w] at hc
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
    have h1 : v (g (Fin.natAdd t (τ⁻¹ j))) ((c ∘ τ) (τ⁻¹ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 hτ _ (Finset.mem_univ _)
    have e : τ (τ⁻¹ j) = j := by simp
    simp only [Function.comp_apply, e] at h1
    by_contra hcj
    exact h1 (hlow _ _ (not_lt.1 hcj))
  rw [matchDiff, map_sub, Matrix.sub_mulVec, dotProduct_sub,
    dot_matchF_eq u w hw _ (fun i hi => by positivity),
    dot_matchF_eq u w hw _ (fun i hi => by
      have : (i : ℂ) ≠ ((p0 + 2 : ℕ) : ℂ) := by exact_mod_cast (show i ≠ p0 + 2 by omega)
      intro h; apply this; linear_combination h)]
  exact r1_nonneg hr hrq hb htest (Nat.le_add_left _ t) β hβr hβb u hu w hw hwl

/-- The real weight `α_k = C(t,k) q^{\underline k} (1/r^{\overline k} - 1/(-q)^{\overline k})`. -/
@[expose] noncomputable def alphaW (t q r k : ℕ) : ℝ :=
  (t.choose k * q.descFactorial k : ℝ) *
    (1 / ∏ i ∈ range k, ((r : ℝ) + i) - 1 / ∏ i ∈ range k, (-(q : ℝ) + i))

theorem matchDiff_eq (t q r : ℕ) :
    matchDiff t q r = ∑ k ∈ range (min t q + 1), ((alphaW t q r k : ℝ) : ℂ) •
      matchingAvg t q k := by
  rw [matchDiff, matchF, matchF, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [alphaW]
  push_cast
  ring

/-- **The combined Pieri inequality**: `∑_ν (∑_k α_k c_k(ν)) I_ν(A) ≥ 0`. -/
theorem pieriComb_immanant_nonneg {t q r b : ℕ} (β : Nat.Partition t)
    (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβb : (YoungDiagram.ofPartition β).rowLen 0 ≤ b) (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hb : b ≤ q)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)))
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition (t + q), (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re := by
  set e := blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q
  set y := e * matchDiff t q r * e
  have hpos : 0 ≤ ∑ g : Perm (Fin (t + q)), ∑ τ : Perm (Fin (t + q)),
      y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) :=
    Finset.sum_nonneg fun g _ => dot_matchDiff_nonneg β hβr hβb hr hrq hb htest A hA g
  rw [sum_conj_eq_sum_spechtChar] at hpos
  have hTr : ∀ ν : Nat.Partition (t + q), LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      ∑ k ∈ range (min t q + 1), ((alphaW t q r k : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k)) := by
    intro ν
    have h1 : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchDiff t q r)) := by
      simp only [y]
      rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
        pieriIdem_mul_self]
    rw [h1, matchDiff_eq, Finset.mul_sum]
    simp_rw [mul_smul_comm]
    exact trace_spechtAct_sum_smul ν _ _ _
  have hNβ : spechtChar β 1 = ((Module.finrank ℂ (spechtSpace β) : ℕ) : ℂ) :=
    spechtChar_one_eq_natCast β
  have hNpos : (0 : ℝ) < (Module.finrank ℂ (spechtSpace β) : ℕ) := by
    exact_mod_cast finrank_spechtSpace_pos β
  have hre : ∀ ν : Nat.Partition (t + q),
      (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A).re =
      (Module.finrank ℂ (spechtSpace β) : ℕ) * ((∑ k ∈ range (min t q + 1),
        alphaW t q r k * pieriCoeff β q k ν) * (normImmanant ν A).re) := by
    intro ν
    have hIm := normImmanant_im_eq_zero_of_posSemidef ν hA
    have hI : normImmanant ν A = (((normImmanant ν A).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hIm])
    rw [hTr, hI, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpc : pieriCoeff β q k ν = (spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k))).re /
          (Module.finrank ℂ (spechtSpace β) : ℕ) := by
      simp only [pieriCoeff, hNβ, e]
      rw [Complex.div_natCast_re]
    rw [hpc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      spechtChar_im_eq_zero, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp
  have h0 := (Complex.nonneg_iff.1 hpos).1
  rw [Complex.re_sum] at h0
  simp_rw [hre] at h0
  rw [← Finset.mul_sum] at h0
  exact (mul_nonneg_iff_of_pos_left hNpos).1 h0

end Outer

section FirstRow

open scoped ComplexOrder

/-- The tail `β` of a diagram `Λ = (q, β)` with `r + 1` rows. -/
@[expose] def tailDiag (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) : YoungDiagram :=
  YoungAux.ofRowFun (fun i => Λ.rowLen (i + 1)) (fun i j h => Λ.rowLen_anti (i + 1) (j + 1)
    (by omega)) r ((YoungAux.rowLen_eq_zero_iff Λ (r + 1)).2 (by omega))

theorem tailDiag_rowLen (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) (i : ℕ) :
    (tailDiag Λ r hΛ).rowLen i = Λ.rowLen (i + 1) :=
  YoungAux.rowLen_ofRowFun _ _ _ _ i

theorem tailDiag_colLen (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) :
    (tailDiag Λ r hΛ).colLen 0 ≤ r := by
  rw [← YoungAux.rowLen_eq_zero_iff, tailDiag_rowLen]
  exact (YoungAux.rowLen_eq_zero_iff Λ (r + 1)).2 (by omega)

theorem tailDiag_card (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) :
    (tailDiag Λ r hΛ).card + Λ.rowLen 0 = Λ.card := by
  rw [YoungAux.card_eq_sum_rowLen _ (tailDiag_colLen Λ r hΛ),
    YoungAux.card_eq_sum_rowLen Λ (le_of_eq hΛ), Finset.sum_range_succ']
  simp only [tailDiag_rowLen]

theorem isHorizStripOver_tailDiag (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) :
    IsHorizStripOver (tailDiag Λ r hΛ) Λ := by
  rw [isHorizStripOver_iff_rowLen]
  exact ⟨fun i => by rw [tailDiag_rowLen]; exact Λ.rowLen_anti i (i + 1) (Nat.le_succ i),
    fun i => by rw [tailDiag_rowLen]⟩

theorem pieriEvalR_neg_eq_zero (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1)
    {N : YoungDiagram} (hcard : N.card = Λ.card) (hN : N ≠ Λ) :
    pieriEvalR (tailDiag Λ r hΛ) N (Λ.rowLen 0) (-(Λ.rowLen 0 : ℝ)) = 0 := by
  unfold pieriEvalR
  split_ifs with hh
  · obtain ⟨hle, hhor⟩ := (isHorizStripOver_iff_rowLen _ _).1 hh
    by_cases h0 : Λ.rowLen 0 < N.rowLen 0
    · rw [Finset.prod_eq_zero (i := (0, Λ.rowLen 0)) ?_ (by simp), zero_div]
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, tailDiag_rowLen]
      exact ⟨h0, not_lt.2 (Λ.rowLen_anti 0 1 (Nat.zero_le _))⟩
    · exfalso
      apply hN
      have hNΛ : N ≤ Λ := by
        rw [le_iff_rowLen_le]
        intro i
        cases i with
        | zero => omega
        | succ i => have := hhor i; rw [tailDiag_rowLen] at this; exact this
      have hsub : N.cells ⊆ Λ.cells := YoungDiagram.cells_subset_iff.2 hNΛ
      have heq : N.cells = Λ.cells :=
        Finset.eq_of_subset_of_card_le hsub (by simp only [YoungDiagram.card] at hcard; omega)
      exact YoungDiagram.ext heq
  · rfl

theorem pieriEvalR_neg_self_pos (Λ : YoungDiagram) (r : ℕ) (hΛ : Λ.colLen 0 = r + 1) :
    0 < pieriEvalR (tailDiag Λ r hΛ) Λ (Λ.rowLen 0) (-(Λ.rowLen 0 : ℝ)) := by
  unfold pieriEvalR
  rw [ite_eq_left (isHorizStripOver_tailDiag Λ r hΛ)]
  set q := Λ.rowLen 0
  have hcard : (Λ.cells \ (tailDiag Λ r hΛ).cells).card = q := by
    have hsub : (tailDiag Λ r hΛ).cells ⊆ Λ.cells :=
      YoungDiagram.cells_subset_iff.2 (isHorizStripOver_tailDiag Λ r hΛ).1
    rw [Finset.card_sdiff_of_subset hsub]
    have := tailDiag_card Λ r hΛ
    simp only [YoungDiagram.card] at this
    omega
  have hnum : ∏ x ∈ Λ.cells \ (tailDiag Λ r hΛ).cells, (-(q : ℝ) + (x.2 : ℝ) - (x.1 : ℝ)) =
      (-1) ^ q * ∏ x ∈ Λ.cells \ (tailDiag Λ r hΛ).cells, ((q : ℝ) - x.2 + x.1) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by ring
  have hden : ∏ i ∈ range q, (-(q : ℝ) + i) = (-1) ^ q * ∏ i ∈ range q, ((q : ℝ) - i) := by
    rw [show ((-1 : ℝ)) ^ q = ∏ _i ∈ range q, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  refine div_pos (Finset.prod_pos fun x hx => ?_) (Finset.prod_pos fun i hi => ?_)
  · have hxΛ := (Finset.mem_sdiff.1 hx).1
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hxΛ
    have : x.2 < q := lt_of_lt_of_le hxΛ (Λ.rowLen_anti 0 x.1 (Nat.zero_le _))
    have : (x.2 : ℝ) + 1 ≤ q := by exact_mod_cast this
    have : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
    linarith
  · have := Finset.mem_range.1 hi
    have : (i : ℝ) + 1 ≤ q := by exact_mod_cast this
    linarith

theorem pieriComb_immanant_nonneg' {t q r b n : ℕ} (h : t + q = n) (β : Nat.Partition t)
    (hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r)
    (hβb : (YoungDiagram.ofPartition β).rowLen 0 ≤ b) (hr : 1 ≤ r) (hrq : r + 1 ≤ q) (hb : b ≤ q)
    (htest : 2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (∑ k ∈ range (min t q + 1),
      alphaW t q r k * pieriCol h β k ν) * (normImmanant ν A).re := by
  subst h
  exact pieriComb_immanant_nonneg β hβr hβb hr hrq hb htest A hA

/-- **The first-row height drop**. Let `λ = (q, β)` have
`r + 1 ≥ 2` rows, first row `q ≥ r + 1` and second row `b`, and let `K = 2 ⌊b/2⌋`. If `K = 0` or
the binomial criterion in `paper/paper.tex` holds, then `I_λ(A) ≤ ∑_ν w_ν I_ν(A)` for every positive
semidefinite `A`, for a probability vector `w` supported on partitions with at most `r` rows. -/
theorem firstRow_height_drop_of_binomial_test (n r : ℕ) (lam : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition lam).colLen 0 = r + 1) (hr : 1 ≤ r)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0)
    (htest : 2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2) = 0 ∨
      Nat.choose (r + 2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2) - 1)
          (2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2)) *
        Nat.choose ((YoungDiagram.ofPartition lam).rowLen 0 +
          (YoungDiagram.ofPartition lam).rowLen 1 - 2)
          (2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2)) ≤
      Nat.choose ((YoungDiagram.ofPartition lam).rowLen 0)
          (2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2)) *
        Nat.choose (r + 2 * (YoungDiagram.ofPartition lam).rowLen 0 +
          (YoungDiagram.ofPartition lam).rowLen 1 - 2)
          (2 * ((YoungDiagram.ofPartition lam).rowLen 1 / 2))) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  classical
  set Λ := YoungDiagram.ofPartition lam with hΛdef
  set q := Λ.rowLen 0 with hqdef
  set b := Λ.rowLen 1 with hbdef
  have hΛn : Λ.card = n := YoungDiagram.card_ofPartition lam
  set Bd := tailDiag Λ r hh
  have hBq : Bd.card + q = Λ.card := tailDiag_card Λ r hh
  have hBcard : Bd.card = n - q := by omega
  set β : Nat.Partition (n - q) := Bd.toPartition hBcard
  have hβ : YoungDiagram.ofPartition β = Bd := YoungDiagram.ofPartition_toPartition hBcard
  have hsum : n - q + q = n := by omega
  have hβr : (YoungDiagram.ofPartition β).colLen 0 ≤ r := by rw [hβ]; exact tailDiag_colLen Λ r hh
  have hβb : (YoungDiagram.ofPartition β).rowLen 0 ≤ b := by rw [hβ, tailDiag_rowLen]
  have hbq : b ≤ q := Λ.rowLen_anti 0 1 (Nat.zero_le _)
  have hf : ∀ ν : Nat.Partition n, 0 < (spechtChar ν 1).re := fun ν => spechtChar_one_re_pos ν
  -- the two evaluations
  set pr : Nat.Partition n → ℝ := fun ν =>
    pieriEvalR Bd (YoungDiagram.ofPartition ν) q (r : ℝ)
  set pq : Nat.Partition n → ℝ := fun ν =>
    pieriEvalR Bd (YoungDiagram.ofPartition ν) q (-(q : ℝ))
  have hzr : ∀ i < q, (((r : ℝ) : ℝ) : ℂ) + i ≠ 0 := fun i _ => by
    have : (0 : ℝ) < (r : ℝ) + i := by positivity
    exact_mod_cast this.ne'
  have hzq : ∀ i < q, (((-(q : ℝ)) : ℝ) : ℂ) + i ≠ 0 := fun i hi => by
    have : (-(q : ℝ)) + i ≠ 0 := by
      have : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      linarith
    exact_mod_cast this
  have hcomb : ∀ ν, ∑ k ∈ range (min (n - q) q + 1), alphaW (n - q) q r k * pieriCol hsum β k ν =
      (spechtChar ν 1).re * (pr ν - pq ν) := by
    intro ν
    have h1 := sum_pieriCol_eq hsum β ν (r : ℝ) hzr
    have h2 := sum_pieriCol_eq hsum β ν (-(q : ℝ)) hzq
    rw [hβ] at h1 h2
    rw [mul_sub, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [alphaW]
    ring
  -- the normalization
  have hnorm : ∀ z : ℝ, (∀ i < q, ((z : ℝ) : ℂ) + i ≠ 0) →
      ∑ ν : Nat.Partition n, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ ν : Nat.Partition n, pieriCol hsum β 0 ν := by
    intro z hz
    have h1 : ∀ ν : Nat.Partition n, (spechtChar ν 1).re *
      pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ k ∈ range (min (n - q) q + 1), ((n - q).choose k * q.descFactorial k : ℝ) /
          (∏ i ∈ range k, (z + i)) * pieriCol hsum β k ν := by
      intro ν; rw [sum_pieriCol_eq hsum β ν z hz, hβ]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [← Finset.mul_sum, sum_pieriCol_eq_zero hsum β (Nat.pos_of_ne_zero hk), mul_zero]
    · simp
  have hpq0 : ∀ ν, ν ≠ lam → pq ν = 0 := by
    intro ν hν
    exact pieriEvalR_neg_eq_zero Λ r hh (by rw [YoungDiagram.card_ofPartition, hΛn])
      (fun h => hν (ofPartition_injective (n := n) h))
  have hpqlam : 0 < pq lam := pieriEvalR_neg_self_pos Λ r hh
  set N0 := ∑ ν, (spechtChar ν 1).re * pr ν
  have hN0 : N0 = (spechtChar lam 1).re * pq lam := by
    have := hnorm (r : ℝ) hzr
    have h2 := hnorm (-(q : ℝ)) hzq
    rw [show N0 = ∑ ν, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q (r : ℝ)
      from rfl, this, ← h2, Finset.sum_eq_single lam (fun ν _ hν => by
        change (spechtChar ν 1).re * pq ν = 0
        rw [hpq0 ν hν, mul_zero]) (by simp)]
  have hN0pos : 0 < N0 := by rw [hN0]; exact mul_pos (hf lam) hpqlam
  have hpr_nonneg : ∀ ν, 0 ≤ pr ν := by
    intro ν
    by_cases hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ r
    · exact pieriEvalR_nonneg _ _ _ _ hc
    · exact (pieriEvalR_eq_zero_of_colLen (tailDiag_colLen Λ r hh) (by omega)).ge
  refine ⟨fun ν => (spechtChar ν 1).re * pr ν / N0, fun ν => div_nonneg
    (mul_nonneg (hf ν).le (hpr_nonneg ν)) hN0pos.le, ?_, fun ν hν => ?_, fun A hA => ?_⟩
  · rw [← Finset.sum_div, div_self hN0pos.ne']
  · by_contra hc
    apply hν
    simp only [pr]
    rw [pieriEvalR_eq_zero_of_colLen (tailDiag_colLen Λ r hh) (by omega), mul_zero, zero_div]
  · have h := pieriComb_immanant_nonneg' hsum β hβr hβb hr hq hbq htest A hA
    simp_rw [hcomb] at h
    have hsplit : ∑ ν, (spechtChar ν 1).re * (pr ν - pq ν) * (normImmanant ν A).re =
        ∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re -
          (spechtChar lam 1).re * pq lam * (normImmanant lam A).re := by
      rw [← Finset.sum_eq_single (s := Finset.univ) lam (f := fun ν => (spechtChar ν 1).re * pq ν *
        (normImmanant ν A).re) (fun ν _ hν => by rw [hpq0 ν hν, mul_zero, zero_mul]) (by simp),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsplit, ← hN0] at h
    have : ∑ ν, (spechtChar ν 1).re * pr ν / N0 * (normImmanant ν A).re =
        (∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re) / N0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [this, le_div_iff₀ hN0pos]
    linarith

end FirstRow

section SharpWidth

open scoped ComplexOrder

/-- **The sharp width drop**. Let `p ⊢ n` have height `h ≥ 2` and first
row `q` with `1019 (h - 1) ≤ 250 q`. There is a probability vector `w`, supported on partitions
with fewer than `h` rows, with `I_p(A) ≤ ∑_ν w_ν I_ν(A)` for every positive semidefinite `A`. -/
theorem sharp_width_drop_immanant_le (n : ℕ) (p : Nat.Partition n)
    (hh : 2 ≤ (YoungDiagram.ofPartition p).colLen 0)
    (hw : 1019 * ((YoungDiagram.ofPartition p).colLen 0 - 1) ≤
      250 * (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 <
        (YoungDiagram.ofPartition p).colLen 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  set r := (YoungDiagram.ofPartition p).colLen 0 - 1 with hrdef
  have hhr : (YoungDiagram.ofPartition p).colLen 0 = r + 1 := by omega
  have hb : (YoungDiagram.ofPartition p).rowLen 1 ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
    (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)
  obtain ⟨hq, htest⟩ := binomial_test_of_sharp_width r _ _ (by omega) hb hw
  obtain ⟨w, hw0, hw1, hsupp, hineq⟩ :=
    firstRow_height_drop_of_binomial_test n r p hhr (by omega) hq htest
  exact ⟨w, hw0, hw1, fun ν hν => by have := hsupp ν hν; omega, hineq⟩

/-- **Minimum-height maximizers are narrow**: if `p` maximizes `Re I_ν(A)` among
all `ν ⊢ n`, beats the permanent, and has the least height among the maximizers, then
`250 q < 1019 (h - 1)`. -/
theorem width_lt_sharp_of_minHeight_maximizer (n : ℕ) (_hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (p : Nat.Partition n)
    (hper : A.permanent.re < (normImmanant p A).re)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition ν).colLen 0) :
    250 * (YoungDiagram.ofPartition p).rowLen 0 <
      1019 * ((YoungDiagram.ofPartition p).colLen 0 - 1) := by
  by_contra hcon
  push Not at hcon
  by_cases h2 : (YoungDiagram.ofPartition p).colLen 0 ≤ 2
  · have := normImmanant_le_permanent_of_colLen_le_two n p h2 A hA
    linarith
  obtain ⟨w, hw0, hw1, hsupp, hineq⟩ := sharp_width_drop_immanant_le n p (by omega) hcon
  have hle := hineq A hA
  -- the weighted average is at most the maximum, so it equals it
  have hdiff : ∑ ν, w ν * ((normImmanant p A).re - (normImmanant ν A).re) ≤ 0 := by
    have : ∑ ν, w ν * ((normImmanant p A).re - (normImmanant ν A).re) =
        (normImmanant p A).re - ∑ ν, w ν * (normImmanant ν A).re := by
      rw [Finset.sum_congr rfl fun ν _ => mul_sub (w ν) _ _, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hw1, one_mul]
    rw [this]; linarith
  have hterm : ∀ ν, w ν * ((normImmanant p A).re - (normImmanant ν A).re) = 0 := by
    have hnn : ∀ ν ∈ Finset.univ, 0 ≤ w ν * ((normImmanant p A).re - (normImmanant ν A).re) :=
      fun ν _ => mul_nonneg (hw0 ν) (sub_nonneg.2 (hmax ν))
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hdiff (Finset.sum_nonneg hnn))
    exact fun ν => this ν (Finset.mem_univ ν)
  obtain ⟨ν, -, hν⟩ : ∃ ν ∈ Finset.univ, w ν ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hw1
    exact zero_ne_one hw1
  have heq : (normImmanant ν A).re = (normImmanant p A).re := by
    have := hterm ν
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hν
    · linarith
  have h1 := hmin ν heq
  have h2' := hsupp ν hν
  omega

/-- The real form of `width_lt_sharp_of_minHeight_maximizer`:
`q < (1019 / 250) (h - 1)`. -/
theorem width_lt_sharp_of_minHeight_maximizer' (n : ℕ) (_hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (p : Nat.Partition n)
    (hper : A.permanent.re < (normImmanant p A).re)
    (hmax : ∀ ν : Nat.Partition n, (normImmanant ν A).re ≤ (normImmanant p A).re)
    (hmin : ∀ ν : Nat.Partition n, (normImmanant ν A).re = (normImmanant p A).re →
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition ν).colLen 0) :
    ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) <
      (1019 / 250 : ℝ) * (((YoungDiagram.ofPartition p).colLen 0 - 1 : ℕ) : ℝ) := by
  have h := width_lt_sharp_of_minHeight_maximizer n _hn A hA p hper hmax hmin
  have h' : (250 : ℝ) * ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) <
      1019 * (((YoungDiagram.ofPartition p).colLen 0 - 1 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

end SharpWidth


end SWD

/-- **The first-row height drop**. Let `λ ⊢ n` have
`r + 1 ≥ 2` rows, first row `q ≥ r + 1` and second row `b`, and let `K = 2 ⌊b/2⌋`. If `K = 0` or
`C(r+K-1, K) C(q+b-2, K) ≤ C(q, K) C(r+2q+b-2, K)`, then there is a probability vector `w` on
partitions with at most `r` rows such that `I_λ(A) ≤ ∑_ν w_ν I_ν(A)` for every positive
semidefinite `A`. -/
alias firstRow_height_drop_of_binomial_test := SWD.firstRow_height_drop_of_binomial_test

/-- **The uniform binomial width test**. For `r ≥ 1`, `b ≤ q` and
`1019 r ≤ 250 q`, we have `r + 1 ≤ q`, and the binomial criterion in `paper/paper.tex` holds at
`K = 2 ⌊b / 2⌋`. -/
alias binomial_test_of_sharp_width := SWD.binomial_test_of_sharp_width

/-- **The sharp width drop**. If `p ⊢ n` has height `h ≥ 2` and first row
`q` with `1019 (h - 1) ≤ 250 q`, then `I_p(A) ≤ ∑_ν w_ν I_ν(A)` for a probability vector `w`
supported on partitions with fewer than `h` rows, for every positive semidefinite `A`. -/
alias sharp_width_drop_immanant_le := SWD.sharp_width_drop_immanant_le

/-- **Minimum-height maximizers are narrow**: if `p` maximizes `Re I_ν(A)`, beats the permanent,
and has the least height among the maximizers, then `250 q < 1019 (h - 1)`. -/
alias width_lt_sharp_of_minHeight_maximizer := SWD.width_lt_sharp_of_minHeight_maximizer

/-- The real form `q < (1019 / 250) (h - 1)` of `width_lt_sharp_of_minHeight_maximizer`. -/
alias width_lt_sharp_of_minHeight_maximizer' := SWD.width_lt_sharp_of_minHeight_maximizer'

end Lieb
