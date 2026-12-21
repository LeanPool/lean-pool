/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Slim.C549Bridge
public import LeanPool.Kepler.Nli.Engines.BernPoly.Core

/-!
# C549Close

Kepler.Text.TaylorSecond.NLI6.C549G5.Close — lane `slim-c549-c257-w1`.

Drop-in replacement for the legacy 1,983-leaf / 16-shard NLI6 certificate
for C549 (`lp_ineqs` #89, `5490182221`, `dihY < 1.893` on `[2, 2.52]^6`).

Proof (pure calculus + single kernel-decided 5D Bernstein polynomial):
1. `dihAtn x = π/2 + arctan (qArg x)` with `qArg = -deltaX4 / √(4 * x0 * deltaX)`.
   Pin `x3 ↑ 6.3504`: `∂qArg/∂x3 > 0` everywhere on `[4, 6.3504]^6`
   (`4 * x0 * (deltaX4^2 + 4 * x0 * deltaX) > 0`).
2. Pin `x0 ↑ 6.3504` on `x3 = 6.3504`: `∂qArg/∂x0` has numerator `4 * num_x1`,
   certified strictly positive on `[4, 6.3504]^5` by a single kernel `decide`
   (`allPos (polyToUB (pTrim poly549)) = true`, 1,280 integer Bernstein terms).
3. Pin `x1, x2, x4, x5 ↓ 4` on `x0 = x3 = 6.3504`: the four cross-partials
   satisfy exact algebraic factorizations `2*c*(H-a) + (H-b)*(H-d) + c*(b+d-c) > 0`,
   making `qArg` strictly antitone in all four slots.
4. At the single corner `(6.3504, 4, 4, 6.3504, 4, 4)`, exact rational arithmetic
   gives `qArg < 667/2000`, and `BernPoly.arctan_le_poly9` + `Real.pi_lt_d6` give
   `π/2 + arctan (667/2000) < 1893/1000`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Slim.C549Close

open Kepler.Text
open Kepler.Nli.Engines.BernPoly


/-! ## Reduced arctan argument and 1D calculus helpers -/

/-- The argument inside `Real.arctan` in `C549Bridge.dihAtn`. -/
private noncomputable def qArg (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)

private theorem hasDerivAt_neg_div_sqrt {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hfpos : 0 < f t) :
    HasDerivAt (fun s => -(g s) / Real.sqrt (f s))
      ((g t * f' - 2 * g' * f t) / (2 * f t * Real.sqrt (f t))) t := by
  have hsqrt : HasDerivAt (fun s => Real.sqrt (f s)) (f' / (2 * Real.sqrt (f t))) t :=
    hf.sqrt (ne_of_gt hfpos)
  have hsqpos : 0 < Real.sqrt (f t) := Real.sqrt_pos.mpr hfpos
  have hsqne : Real.sqrt (f t) ≠ 0 := ne_of_gt hsqpos
  have hdiv := hg.neg.div hsqrt hsqne
  refine hdiv.congr_deriv ?_
  have hsq2 : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hfpos.le
  field_simp [hsqne, ne_of_gt hfpos]
  rw [hsq2]
  simp only [Pi.neg_apply]
  ring

private theorem le_at_right_of_deriv_nonneg {F F' : ℝ → ℝ} {a b x : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hD : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ F' t) :
    F x ≤ F b := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) := fun t ht =>
    (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn F (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun t ht => by
      have ht' : t ∈ Set.Icc a b := interior_subset ht
      rw [(hD t ht').deriv]
      exact hnn t ht'
  exact hmono ⟨hax, hxb⟩ ⟨hax.trans hxb, le_rfl⟩ hxb

private theorem le_at_left_of_deriv_nonpos {F F' : ℝ → ℝ} {a b x : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (hD : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hnp : ∀ t ∈ Set.Icc a b, F' t ≤ 0) :
    F x ≤ F a := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) := fun t ht =>
    (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn F (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun t ht => by
      have ht' : t ∈ Set.Icc a b := interior_subset ht
      rw [(hD t ht').deriv]
      exact hnp t ht'
  exact hanti ⟨le_rfl, hax.trans hxb⟩ ⟨hax, hxb⟩ hax

private theorem hasDerivAt_quad_local (a b c x : ℝ) :
    HasDerivAt (fun q : ℝ => a * (q * q) + (b * q + c)) (2 * a * x + b) x := by
  have h1 : HasDerivAt (fun q : ℝ => q * q) (2 * x) x := by
    have hp : (fun q : ℝ => q * q) = fun q : ℝ => q ^ 2 := by funext q; ring
    rw [hp]
    simpa [pow_one] using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun q : ℝ => a * (q * q)) (a * (2 * x)) x := h1.const_mul a
  have h3 : HasDerivAt (fun q : ℝ => b * q + c) (b * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul b).add (hasDerivAt_const x c)
  exact (h2.add h3).congr_deriv (by ring)

private theorem hasDerivAt_affine_local (a b x : ℝ) :
    HasDerivAt (fun q : ℝ => a * q + b) a x := by
  exact (((hasDerivAt_id x).const_mul a).add (hasDerivAt_const x b)).congr_deriv (by ring)

/-! ## Local partial-derivative polynomials of `deltaX` -/

private def dx1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -2 * x1 * x4 + x2 * x4 + x2 * x5 - x2 * x6 + x3 * x4 - x3 * x5 + x3 * x6
    - x4 ^ 2 + x4 * x5 + x4 * x6

private def dx2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 + x1 * x5 - x1 * x6 - 2 * x2 * x5 - x3 * x4 + x3 * x5 + x3 * x6
    + x4 * x5 - x5 ^ 2 + x5 * x6

private def dx3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 - x1 * x5 + x1 * x6 - x2 * x4 + x2 * x5 + x2 * x6 - 2 * x3 * x6
    + x4 * x6 + x5 * x6 - x6 ^ 2

private def dx6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x5 - x3 ^ 2 + x3 * x4
    + x3 * x5 - 2 * x3 * x6 - x4 * x5

/-! ## Step 1: Pin `x4 ↑ 6.3504` (`6D → 5D`) -/

private theorem qArg_pin_x4 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h4 : 4 ≤ x4 ∧ x4 ≤ 6.3504)
    (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg x1 x2 x3 x4 x5 x6 ≤ qArg x1 x2 x3 6.3504 x5 x6 := by
  refine le_at_right_of_deriv_nonneg (a := 4) (b := 6.3504) h4.1 h4.2
    (F := fun t => qArg x1 x2 x3 t x5 x6)
    (F' := fun t =>
      (4 * x1 * (deltaX4 x1 x2 x3 t x5 x6 ^ 2 + 4 * x1 * deltaX x1 x2 x3 t x5 x6)) /
        (2 * (4 * x1 * deltaX x1 x2 x3 t x5 x6) *
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX x1 x2 x3 t x5 x6 :=
      C549Bridge.deltaX_ge_128 x1 x2 x3 t x5 x6
        h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 ht.1 ht.2 h5.1 h5.2 h6.1 h6.2
    have h4pos : 0 < 4 * x1 * deltaX x1 x2 x3 t x5 x6 := by
      have hx1 : 0 < x1 := by linarith [h1.1]
      have hdp : 0 < deltaX x1 x2 x3 t x5 x6 := by linarith
      positivity
    have hf : HasDerivAt (fun s => 4 * x1 * deltaX x1 x2 x3 s x5 x6)
        (4 * x1 * deltaX4 x1 x2 x3 t x5 x6) t := by
      have hd4 : HasDerivAt (fun s => deltaX x1 x2 x3 s x5 x6)
          (deltaX4 x1 x2 x3 t x5 x6) t := by
        have h := hasDerivAt_quad_local (-x1)
          (x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6))
          (x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
            - x1 * x3 * x5 - x1 * x2 * x6) t
        have he : (fun s => deltaX x1 x2 x3 s x5 x6) = fun q => (-x1) * (q * q)
            + ((x1 * (-x1 + x2 + x3 + x5 + x6) + (x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6)) * q
              + (x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6)
                - x1 * x3 * x5 - x1 * x2 * x6)) := by
          funext q; unfold deltaX; ring
        rw [he]
        exact h.congr_deriv (by unfold deltaX4; ring)
      exact hd4.const_mul (4 * x1)
    have hg : HasDerivAt (fun s => deltaX4 x1 x2 x3 s x5 x6) (-2 * x1) t := by
      have h := hasDerivAt_affine_local (-2 * x1)
        (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)) t
      have he : (fun s => deltaX4 x1 x2 x3 s x5 x6) = fun q => (-2 * x1) * q
          + (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 + x5 + x6)) := by
        funext q; unfold deltaX4; ring
      rw [he]; exact h
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    ring
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX x1 x2 x3 t x5 x6 :=
      C549Bridge.deltaX_ge_128 x1 x2 x3 t x5 x6
        h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 ht.1 ht.2 h5.1 h5.2 h6.1 h6.2
    have hx1 : 0 < x1 := by linarith [h1.1]
    have hdp : 0 < deltaX x1 x2 x3 t x5 x6 := by linarith
    positivity

/-! ## Step 2: Pin `x1 ↑ 6.3504` on `x4 = 6.3504` (`5D → 4D`) via Bernstein `decide` -/

private def deltaXP5 (a1 a2 a3 a4 a5 a6 : Poly 5) : Poly 5 :=
  let t1 := pMul (pMul a1 a4) (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6)))))
  let t2 := pMul (pMul a2 a5) (pAdd a1 (pAdd (pNeg a2) (pAdd a3 (pAdd a4 (pAdd (pNeg a5) a6)))))
  let t3 := pMul (pMul a3 a6) (pAdd a1 (pAdd a2 (pAdd (pNeg a3) (pAdd a4 (pAdd a5 (pNeg a6))))))
  pSub (pSub (pSub (pSub (pAdd t1 (pAdd t2 t3))
    (pMul (pMul a2 a3) a4)) (pMul (pMul a1 a3) a5)) (pMul (pMul a1 a2) a6)) (pMul (pMul a4 a5) a6)

private def deltaX4P5 (a1 a2 a3 a4 a5 a6 : Poly 5) : Poly 5 :=
  pAdd (pNeg (pMul a2 a3))
    (pAdd (pNeg (pMul a1 a4))
      (pAdd (pMul a2 a5)
        (pAdd (pMul a3 a6)
          (pAdd (pNeg (pMul a5 a6))
            (pMul a1 (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6))))))))))

private def dx1P5 (a1 a2 a3 a4 a5 a6 : Poly 5) : Poly 5 :=
  pAdd (pMul (pConst (-2)) (pMul a1 a4))
    (pAdd (pMul a2 a4)
      (pAdd (pMul a2 a5)
        (pAdd (pNeg (pMul a2 a6))
          (pAdd (pMul a3 a4)
            (pAdd (pNeg (pMul a3 a5))
              (pAdd (pMul a3 a6)
                (pAdd (pNeg (pMul a4 a4))
                  (pAdd (pMul a4 a5) (pMul a4 a6)))))))))

private theorem evalPoly_deltaXP5 (a1 a2 a3 a4 a5 a6 : Poly 5) (t : Fin 5 → ℝ) :
    evalPoly (deltaXP5 a1 a2 a3 a4 a5 a6) t =
      deltaX (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaXP5, deltaX, evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_deltaX4P5 (a1 a2 a3 a4 a5 a6 : Poly 5) (t : Fin 5 → ℝ) :
    evalPoly (deltaX4P5 a1 a2 a3 a4 a5 a6) t =
      deltaX4 (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaX4P5, deltaX4, evalPoly_add, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_dx1P5 (a1 a2 a3 a4 a5 a6 : Poly 5) (t : Fin 5 → ℝ) :
    evalPoly (dx1P5 a1 a2 a3 a4 a5 a6) t =
      dx1 (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [dx1P5, dx1, evalPoly_add, evalPoly_neg, evalPoly_mul, evalPoly_const]
  push_cast
  ring

private def linSlot (i : Fin 5) : Poly 5 :=
  pAdd (pConst 2500) (pMul (pConst 1469) (pVar i))

/-- Scaled 5D numerator polynomial `625^5 * num_x1` on `X_i = 625 * x_i ∈ [2500, 3969]`
with `X4 = 3969`. -/
private def poly549 : Poly 5 :=
  let x1 := linSlot 0
  let x2 := linSlot 1
  let x3 := linSlot 2
  let x4 := pConst 3969
  let x5 := linSlot 3
  let x6 := linSlot 4
  let d := deltaXP5 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4P5 x1 x2 x3 x4 x5 x6
  let d1 := dx1P5 x1 x2 x3 x4 x5 x6
  let lin := pAdd (pMul (pConst (-2)) x1)
    (pAdd x2 (pAdd x3 (pAdd (pMul (pConst (-2)) x4) (pAdd x5 x6))))
  pSub (pAdd (pMul d4 d) (pMul (pMul x1 d4) d1))
    (pMul (pConst 2) (pMul (pMul x1 d) lin))

/-- Kernel-decided Bernstein positivity of `poly549` on `[0, 1]^5` (1,280 terms). -/
private theorem poly549_bern_pos : allPos (polyToUB (pTrim poly549)) = true := by
  decide +kernel

private theorem num_x1_pos {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX4 x1 x2 x3 6.3504 x5 x6 * deltaX x1 x2 x3 6.3504 x5 x6
        + x1 * deltaX4 x1 x2 x3 6.3504 x5 x6 * dx1 x1 x2 x3 6.3504 x5 x6
        - 2 * x1 * deltaX x1 x2 x3 6.3504 x5 x6 * (-2 * x1 + x2 + x3 - 2 * 6.3504 + x5 + x6) := by
  let t : Fin 5 → ℝ :=
    ![(625 * x1 - 2500) / 1469, (625 * x2 - 2500) / 1469, (625 * x3 - 2500) / 1469,
      (625 * x5 - 2500) / 1469, (625 * x6 - 2500) / 1469]
  have htmem : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2]
  have hpos : 0 < evalPoly poly549 t := evalPoly_pos_of_bern poly549 t poly549_bern_pos htmem
  have hlin : ∀ (i : Fin 5) (v : ℝ), t i = (625 * v - 2500) / 1469 →
      evalPoly (linSlot i) t = 625 * v := by
    intro i v hv
    simp only [linSlot, evalPoly_add, evalPoly_const, evalPoly_mul, evalPoly_var, hv]
    push_cast
    ring
  have he0 : evalPoly (linSlot 0) t = 625 * x1 := hlin 0 x1 rfl
  have he1 : evalPoly (linSlot 1) t = 625 * x2 := hlin 1 x2 rfl
  have he2 : evalPoly (linSlot 2) t = 625 * x3 := hlin 2 x3 rfl
  have he3 : evalPoly (linSlot 3) t = 625 * x5 := hlin 3 x5 rfl
  have he4 : evalPoly (linSlot 4) t = 625 * x6 := hlin 4 x6 rfl
  have hc4 : evalPoly (pConst (n := 5) 3969) t = 625 * (6.3504 : ℝ) := by
    rw [evalPoly_const]; norm_num
  have hds : deltaX (625 * x1) (625 * x2) (625 * x3) (625 * 6.3504) (625 * x5) (625 * x6) =
      (625 : ℝ) ^ 3 * deltaX x1 x2 x3 6.3504 x5 x6 := by unfold deltaX; ring
  have hd4s : deltaX4 (625 * x1) (625 * x2) (625 * x3) (625 * 6.3504) (625 * x5) (625 * x6) =
      (625 : ℝ) ^ 2 * deltaX4 x1 x2 x3 6.3504 x5 x6 := by unfold deltaX4; ring
  have hd1s : dx1 (625 * x1) (625 * x2) (625 * x3) (625 * 6.3504) (625 * x5) (625 * x6) =
      (625 : ℝ) ^ 2 * dx1 x1 x2 x3 6.3504 x5 x6 := by unfold dx1; ring
  have heval : evalPoly poly549 t =
      (625 : ℝ) ^ 5 *
        (deltaX4 x1 x2 x3 6.3504 x5 x6 * deltaX x1 x2 x3 6.3504 x5 x6
          + x1 * deltaX4 x1 x2 x3 6.3504 x5 x6 * dx1 x1 x2 x3 6.3504 x5 x6
          - 2 * x1 * deltaX x1 x2 x3 6.3504 x5 x6 * (-2 * x1 + x2 + x3 - 2 * 6.3504 + x5 + x6)) :=
            by
    simp only [poly549, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_const,
      evalPoly_deltaXP5, evalPoly_deltaX4P5, evalPoly_dx1P5,
      he0, he1, he2, he3, he4, hc4, hds, hd4s, hd1s]
    push_cast
    ring
  rw [heval] at hpos
  nlinarith [show (0 : ℝ) < (625 : ℝ) ^ 5 by norm_num]

private theorem qArg_pin_x1 {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg x1 x2 x3 6.3504 x5 x6 ≤ qArg 6.3504 x2 x3 6.3504 x5 x6 := by
  refine le_at_right_of_deriv_nonneg (a := 4) (b := 6.3504) h1.1 h1.2
    (F := fun t => qArg t x2 x3 6.3504 x5 x6)
    (F' := fun t =>
      (4 * (deltaX4 t x2 x3 6.3504 x5 x6 * deltaX t x2 x3 6.3504 x5 x6
          + t * deltaX4 t x2 x3 6.3504 x5 x6 * dx1 t x2 x3 6.3504 x5 x6
          - 2 * t * deltaX t x2 x3 6.3504 x5 x6 * (-2 * t + x2 + x3 - 2 * 6.3504 + x5 + x6))) /
        (2 * (4 * t * deltaX t x2 x3 6.3504 x5 x6) *
          Real.sqrt (4 * t * deltaX t x2 x3 6.3504 x5 x6))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX t x2 x3 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 t x2 x3 6.3504 x5 x6
        ht.1 ht.2 h2.1 h2.2 h3.1 h3.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have h4pos : 0 < 4 * t * deltaX t x2 x3 6.3504 x5 x6 := by
      have htpos : 0 < t := by linarith [ht.1]
      have hdp : 0 < deltaX t x2 x3 6.3504 x5 x6 := by linarith
      positivity
    have hd1 : HasDerivAt (fun s => deltaX s x2 x3 6.3504 x5 x6)
        (dx1 t x2 x3 6.3504 x5 x6) t := by
      have h := hasDerivAt_quad_local (-6.3504)
        (6.3504 * (x2 + x3 - 6.3504 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6)
        (x2 * x5 * (-x2 + x3 + 6.3504 - x5 + x6) + x3 * x6 * (x2 - x3 + 6.3504 + x5 - x6)
          - x2 * x3 * 6.3504 - 6.3504 * x5 * x6) t
      have he : (fun s => deltaX s x2 x3 6.3504 x5 x6) = fun q => (-6.3504) * (q * q)
          + ((6.3504 * (x2 + x3 - 6.3504 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * q
            + (x2 * x5 * (-x2 + x3 + 6.3504 - x5 + x6) + x3 * x6 * (x2 - x3 + 6.3504 + x5 - x6)
              - x2 * x3 * 6.3504 - 6.3504 * x5 * x6)) := by
        funext q; unfold deltaX; ring
      rw [he]
      exact h.congr_deriv (by unfold dx1; ring)
    have hf : HasDerivAt (fun s => 4 * s * deltaX s x2 x3 6.3504 x5 x6)
        (4 * (deltaX t x2 x3 6.3504 x5 x6 + t * dx1 t x2 x3 6.3504 x5 x6)) t := by
      have h4t : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      have hm := h4t.mul hd1
      have he : ((fun s : ℝ => 4 * s) * fun s => deltaX s x2 x3 6.3504 x5 x6) =
          fun s => 4 * s * deltaX s x2 x3 6.3504 x5 x6 := by funext s; rfl
      rw [he] at hm
      exact hm.congr_deriv (by ring)
    have hg : HasDerivAt (fun s => deltaX4 s x2 x3 6.3504 x5 x6)
        (-2 * t + x2 + x3 - 2 * 6.3504 + x5 + x6) t := by
      have h := hasDerivAt_quad_local (-1) (x2 + x3 - 2 * 6.3504 + x5 + x6)
        (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6) t
      have he : (fun s => deltaX4 s x2 x3 6.3504 x5 x6) = fun q => (-1) * (q * q)
          + ((x2 + x3 - 2 * 6.3504 + x5 + x6) * q + (-x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6)) := by
        funext q; unfold deltaX4; ring
      rw [he]
      exact h.congr_deriv (by ring)
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    ring
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX t x2 x3 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 t x2 x3 6.3504 x5 x6
        ht.1 ht.2 h2.1 h2.2 h3.1 h3.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have hnum := num_x1_pos ht h2 h3 h5 h6
    have htpos : 0 < t := by linarith [ht.1]
    have hdp : 0 < deltaX t x2 x3 6.3504 x5 x6 := by linarith
    positivity

/-! ## Step 3: Pin `x2, x3, x5, x6 ↓ 4` on `x1 = x4 = 6.3504` (`4D → 0D`, zero leaves!) -/

private theorem upsX_pos_box {a b : ℝ} (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504) :
    0 < upsX 6.3504 a b := by
  unfold upsX
  have hdiff : (a - b) ^ 2 ≤ (2.3504 : ℝ) ^ 2 := by
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  nlinarith [ha.1, hb.1, hdiff]

private theorem cross_factor_pos {a b c d : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 6.3504) (hb : 4 ≤ b ∧ b ≤ 6.3504)
    (hc : 4 ≤ c ∧ c ≤ 6.3504) (hd : 4 ≤ d ∧ d ≤ 6.3504) :
    0 < 2 * c * (6.3504 - a) + (6.3504 - b) * (6.3504 - d) + c * (b + d - c) := by
  have h1 : 0 ≤ 2 * c * (6.3504 - a) := by nlinarith [hc.1, ha.2]
  have h2 : 0 ≤ (6.3504 - b) * (6.3504 - d) := mul_nonneg (by linarith [hb.2]) (by linarith [hd.2])
  have h3 : 0 < c * (b + d - c) := by nlinarith [hb.1, hc.1, hc.2, hd.1]
  linarith

private theorem qArg_pin_x2 {x2 x3 x5 x6 : ℝ}
    (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg 6.3504 x2 x3 6.3504 x5 x6 ≤ qArg 6.3504 4 x3 6.3504 x5 x6 := by
  refine le_at_left_of_deriv_nonpos (a := 4) (b := 6.3504) h2.1 h2.2
    (F := fun t => qArg 6.3504 t x3 6.3504 x5 x6)
    (F' := fun t =>
      (-(4 * 6.3504 * (upsX 6.3504 x3 x5 * dx3 6.3504 t x3 6.3504 x5 x6))) /
        (2 * (4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6) *
          Real.sqrt (4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 t x3 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 6.3504 t x3 6.3504 x5 x6
        (by norm_num) le_rfl ht.1 ht.2 h3.1 h3.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have h4pos : 0 < 4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6 := by linarith
    have hf : HasDerivAt (fun s => 4 * 6.3504 * deltaX 6.3504 s x3 6.3504 x5 x6)
        (4 * 6.3504 * dx2 6.3504 t x3 6.3504 x5 x6) t := by
      have h := hasDerivAt_quad_local (-x5)
        (6.3504 * 6.3504 + 6.3504 * x5 + x3 * x5 + 6.3504 * x5 - x5 ^ 2 + x5 * x6 + x3 * x6 - x3 *
          6.3504 - 6.3504 * x6)
        (6.3504 * 6.3504 * (-6.3504 + x3 - 6.3504 + x5 + x6) + x3 * x6 * (6.3504 - x3 + 6.3504 + x5
          - x6)
          - 6.3504 * x3 * x5 - 6.3504 * x5 * x6) t
      have he : (fun s => deltaX 6.3504 s x3 6.3504 x5 x6) = fun q => (-x5) * (q * q)
          + ((6.3504 * 6.3504 + 6.3504 * x5 + x3 * x5 + 6.3504 * x5 - x5 ^ 2 + x5 * x6 + x3 * x6 -
            x3 * 6.3504 - 6.3504 * x6) * q
            + (6.3504 * 6.3504 * (-6.3504 + x3 - 6.3504 + x5 + x6) + x3 * x6 * (6.3504 - x3 + 6.3504
              + x5 - x6)
              - 6.3504 * x3 * x5 - 6.3504 * x5 * x6)) := by
        funext q; unfold deltaX; ring
      have hd2 : HasDerivAt (fun s => deltaX 6.3504 s x3 6.3504 x5 x6)
          (dx2 6.3504 t x3 6.3504 x5 x6) t := by
        rw [he]; exact h.congr_deriv (by unfold dx2; ring)
      exact hd2.const_mul (4 * 6.3504)
    have hg : HasDerivAt (fun s => deltaX4 6.3504 s x3 6.3504 x5 x6) (6.3504 - x3 + x5) t := by
      have h := hasDerivAt_affine_local (6.3504 - x3 + x5)
        (-6.3504 * 6.3504 + x3 * x6 - x5 * x6 + 6.3504 * (-6.3504 + x3 - 6.3504 + x5 + x6)) t
      have he : (fun s => deltaX4 6.3504 s x3 6.3504 x5 x6) = fun q => (6.3504 - x3 + x5) * q
          + (-6.3504 * 6.3504 + x3 * x6 - x5 * x6 + 6.3504 * (-6.3504 + x3 - 6.3504 + x5 + x6)) :=
            by
        funext q; unfold deltaX4; ring
      rw [he]; exact h
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    have hid : deltaX4 6.3504 t x3 6.3504 x5 x6 * dx2 6.3504 t x3 6.3504 x5 x6
        - 2 * (6.3504 - x3 + x5) * deltaX 6.3504 t x3 6.3504 x5 x6 =
        -(upsX 6.3504 x3 x5 * dx3 6.3504 t x3 6.3504 x5 x6) := by
      unfold deltaX deltaX4 dx2 dx3 upsX; ring
    have hnum : deltaX4 6.3504 t x3 6.3504 x5 x6 * (4 * 6.3504 * dx2 6.3504 t x3 6.3504 x5 x6)
        - 2 * (6.3504 - x3 + x5) * (4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6) =
        -(4 * 6.3504 * (upsX 6.3504 x3 x5 * dx3 6.3504 t x3 6.3504 x5 x6)) := by
      linear_combination (4 * 6.3504 : ℝ) * hid
    rw [hnum]
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 t x3 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 6.3504 t x3 6.3504 x5 x6
        (by norm_num) le_rfl ht.1 ht.2 h3.1 h3.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have hu : 0 < upsX 6.3504 x3 x5 := upsX_pos_box h3 h5
    have hdx3 : 0 < dx3 6.3504 t x3 6.3504 x5 x6 := by
      have heq : dx3 6.3504 t x3 6.3504 x5 x6 =
          2 * x6 * (6.3504 - x3) + (6.3504 - t) * (6.3504 - x5) + x6 * (t + x5 - x6) := by
        unfold dx3; ring
      rw [heq]; exact cross_factor_pos h3 ht h6 h5
    have hden : 0 < 2 * (4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6) *
        Real.sqrt (4 * 6.3504 * deltaX 6.3504 t x3 6.3504 x5 x6) := by
      have hdp : 0 < deltaX 6.3504 t x3 6.3504 x5 x6 := by linarith
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

private theorem qArg_pin_x3 {x3 x5 x6 : ℝ}
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg 6.3504 4 x3 6.3504 x5 x6 ≤ qArg 6.3504 4 4 6.3504 x5 x6 := by
  have h2 : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 6.3504 := by norm_num
  refine le_at_left_of_deriv_nonpos (a := 4) (b := 6.3504) h3.1 h3.2
    (F := fun t => qArg 6.3504 4 t 6.3504 x5 x6)
    (F' := fun t =>
      (-(4 * 6.3504 * (upsX 6.3504 4 x6 * dx2 6.3504 4 t 6.3504 x5 x6))) /
        (2 * (4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6) *
          Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 t 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 6.3504 4 t 6.3504 x5 x6
        (by norm_num) le_rfl h2.1 h2.2 ht.1 ht.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have h4pos : 0 < 4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6 := by linarith
    have hf : HasDerivAt (fun s => 4 * 6.3504 * deltaX 6.3504 4 s 6.3504 x5 x6)
        (4 * 6.3504 * dx3 6.3504 4 t 6.3504 x5 x6) t := by
      have h := hasDerivAt_quad_local (-x6)
        (6.3504 * 6.3504 - 6.3504 * x5 - 4 * 6.3504 + 4 * x5 + 6.3504 * x6 + 4 * x6 + 6.3504 * x6 +
          x5 * x6 - x6 ^ 2)
        (6.3504 * 6.3504 * (-6.3504 + 4 - 6.3504 + x5 + x6) + 4 * x5 * (6.3504 - 4 + 6.3504 - x5 +
          x6)
          - 6.3504 * 4 * x6 - 6.3504 * x5 * x6) t
      have he : (fun s => deltaX 6.3504 4 s 6.3504 x5 x6) = fun q => (-x6) * (q * q)
          + ((6.3504 * 6.3504 - 6.3504 * x5 - 4 * 6.3504 + 4 * x5 + 6.3504 * x6 + 4 * x6 + 6.3504 *
            x6 + x5 * x6 - x6 ^ 2) * q
            + (6.3504 * 6.3504 * (-6.3504 + 4 - 6.3504 + x5 + x6) + 4 * x5 * (6.3504 - 4 + 6.3504 -
              x5 + x6)
              - 6.3504 * 4 * x6 - 6.3504 * x5 * x6)) := by
        funext q; unfold deltaX; ring
      have hd3 : HasDerivAt (fun s => deltaX 6.3504 4 s 6.3504 x5 x6)
          (dx3 6.3504 4 t 6.3504 x5 x6) t := by
        rw [he]; exact h.congr_deriv (by unfold dx3; ring)
      exact hd3.const_mul (4 * 6.3504)
    have hg : HasDerivAt (fun s => deltaX4 6.3504 4 s 6.3504 x5 x6) (6.3504 - 4 + x6) t := by
      have h := hasDerivAt_affine_local (6.3504 - 4 + x6)
        (-6.3504 * 6.3504 + 4 * x5 - x5 * x6 + 6.3504 * (-6.3504 + 4 - 6.3504 + x5 + x6)) t
      have he : (fun s => deltaX4 6.3504 4 s 6.3504 x5 x6) = fun q => (6.3504 - 4 + x6) * q
          + (-6.3504 * 6.3504 + 4 * x5 - x5 * x6 + 6.3504 * (-6.3504 + 4 - 6.3504 + x5 + x6)) := by
        funext q; unfold deltaX4; ring
      rw [he]; exact h
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    have hid : deltaX4 6.3504 4 t 6.3504 x5 x6 * dx3 6.3504 4 t 6.3504 x5 x6
        - 2 * (6.3504 - 4 + x6) * deltaX 6.3504 4 t 6.3504 x5 x6 =
        -(upsX 6.3504 4 x6 * dx2 6.3504 4 t 6.3504 x5 x6) := by
      unfold deltaX deltaX4 dx2 dx3 upsX; ring
    have hnum : deltaX4 6.3504 4 t 6.3504 x5 x6 * (4 * 6.3504 * dx3 6.3504 4 t 6.3504 x5 x6)
        - 2 * (6.3504 - 4 + x6) * (4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6) =
        -(4 * 6.3504 * (upsX 6.3504 4 x6 * dx2 6.3504 4 t 6.3504 x5 x6)) := by
      linear_combination (4 * 6.3504 : ℝ) * hid
    rw [hnum]
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 t 6.3504 x5 x6 :=
      C549Bridge.deltaX_ge_128 6.3504 4 t 6.3504 x5 x6
        (by norm_num) le_rfl h2.1 h2.2 ht.1 ht.2 (by norm_num) le_rfl h5.1 h5.2 h6.1 h6.2
    have hu : 0 < upsX 6.3504 4 x6 := upsX_pos_box h2 h6
    have hdx2 : 0 < dx2 6.3504 4 t 6.3504 x5 x6 := by
      have heq : dx2 6.3504 4 t 6.3504 x5 x6 =
          2 * x5 * (6.3504 - 4) + (6.3504 - t) * (6.3504 - x6) + x5 * (t + x6 - x5) := by
        unfold dx2; ring
      rw [heq]; exact cross_factor_pos h2 ht h5 h6
    have hden : 0 < 2 * (4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6) *
        Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 t 6.3504 x5 x6) := by
      have hdp : 0 < deltaX 6.3504 4 t 6.3504 x5 x6 := by linarith
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

private theorem qArg_pin_x5 {x5 x6 : ℝ}
    (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg 6.3504 4 4 6.3504 x5 x6 ≤ qArg 6.3504 4 4 6.3504 4 x6 := by
  have h4b : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 6.3504 := by norm_num
  refine le_at_left_of_deriv_nonpos (a := 4) (b := 6.3504) h5.1 h5.2
    (F := fun t => qArg 6.3504 4 4 6.3504 t x6)
    (F' := fun t =>
      (-(4 * 6.3504 * (upsX 6.3504 4 x6 * dx6 6.3504 4 4 6.3504 t x6))) /
        (2 * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6) *
          Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 4 6.3504 t x6 :=
      C549Bridge.deltaX_ge_128 6.3504 4 4 6.3504 t x6
        (by norm_num) le_rfl h4b.1 h4b.2 h4b.1 h4b.2 (by norm_num) le_rfl ht.1 ht.2 h6.1 h6.2
    have h4pos : 0 < 4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6 := by linarith
    have hf : HasDerivAt (fun s => 4 * 6.3504 * deltaX 6.3504 4 4 6.3504 s x6)
        (4 * 6.3504 * deltaX5 6.3504 4 4 6.3504 t x6) t := by
      have h := hasDerivAt_quad_local (-4)
        (6.3504 * 6.3504 + 6.3504 * 4 - 4 ^ 2 + 4 * 4 + 4 * 6.3504 + 4 * x6 + 4 * x6 - 6.3504 * 4 -
          6.3504 * x6)
        (6.3504 * 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + x6) + 4 * x6 * (6.3504 + 4 - 4 + 6.3504 - x6)
          - 4 * 4 * 6.3504 - 6.3504 * 4 * x6) t
      have he : (fun s => deltaX 6.3504 4 4 6.3504 s x6) = fun q => (-4) * (q * q)
          + ((6.3504 * 6.3504 + 6.3504 * 4 - 4 ^ 2 + 4 * 4 + 4 * 6.3504 + 4 * x6 + 4 * x6 - 6.3504 *
            4 - 6.3504 * x6) * q
            + (6.3504 * 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + x6) + 4 * x6 * (6.3504 + 4 - 4 + 6.3504
              - x6)
              - 4 * 4 * 6.3504 - 6.3504 * 4 * x6)) := by
        funext q; unfold deltaX; ring
      have hd5 : HasDerivAt (fun s => deltaX 6.3504 4 4 6.3504 s x6)
          (deltaX5 6.3504 4 4 6.3504 t x6) t := by
        rw [he]; exact h.congr_deriv (by unfold deltaX5; ring)
      exact hd5.const_mul (4 * 6.3504)
    have hg : HasDerivAt (fun s => deltaX4 6.3504 4 4 6.3504 s x6) (6.3504 + 4 - x6) t := by
      have h := hasDerivAt_affine_local (6.3504 + 4 - x6)
        (-4 * 4 - 6.3504 * 6.3504 + 4 * x6 + 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + x6)) t
      have he : (fun s => deltaX4 6.3504 4 4 6.3504 s x6) = fun q => (6.3504 + 4 - x6) * q
          + (-4 * 4 - 6.3504 * 6.3504 + 4 * x6 + 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + x6)) := by
        funext q; unfold deltaX4; ring
      rw [he]; exact h
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    have hid : deltaX4 6.3504 4 4 6.3504 t x6 * deltaX5 6.3504 4 4 6.3504 t x6
        - 2 * (6.3504 + 4 - x6) * deltaX 6.3504 4 4 6.3504 t x6 =
        -(upsX 6.3504 4 x6 * dx6 6.3504 4 4 6.3504 t x6) := by
      unfold deltaX deltaX4 deltaX5 dx6 upsX; ring
    have hnum : deltaX4 6.3504 4 4 6.3504 t x6 * (4 * 6.3504 * deltaX5 6.3504 4 4 6.3504 t x6)
        - 2 * (6.3504 + 4 - x6) * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6) =
        -(4 * 6.3504 * (upsX 6.3504 4 x6 * dx6 6.3504 4 4 6.3504 t x6)) := by
      linear_combination (4 * 6.3504 : ℝ) * hid
    rw [hnum]
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 4 6.3504 t x6 :=
      C549Bridge.deltaX_ge_128 6.3504 4 4 6.3504 t x6
        (by norm_num) le_rfl h4b.1 h4b.2 h4b.1 h4b.2 (by norm_num) le_rfl ht.1 ht.2 h6.1 h6.2
    have hu : 0 < upsX 6.3504 4 x6 := upsX_pos_box h4b h6
    have hdx6 : 0 < dx6 6.3504 4 4 6.3504 t x6 := by
      have heq : dx6 6.3504 4 4 6.3504 t x6 =
          2 * 4 * (6.3504 - x6) + (6.3504 - 4) * (6.3504 - t) + 4 * (4 + t - 4) := by
        unfold dx6; ring
      rw [heq]; exact cross_factor_pos h6 h4b h4b ht
    have hden : 0 < 2 * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6) *
        Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 t x6) := by
      have hdp : 0 < deltaX 6.3504 4 4 6.3504 t x6 := by linarith
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

private theorem qArg_pin_x6 {x6 : ℝ} (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    qArg 6.3504 4 4 6.3504 4 x6 ≤ qArg 6.3504 4 4 6.3504 4 4 := by
  have h4b : (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 6.3504 := by norm_num
  refine le_at_left_of_deriv_nonpos (a := 4) (b := 6.3504) h6.1 h6.2
    (F := fun t => qArg 6.3504 4 4 6.3504 4 t)
    (F' := fun t =>
      (-(4 * 6.3504 * (upsX 6.3504 4 4 * deltaX5 6.3504 4 4 6.3504 4 t))) /
        (2 * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t) *
          Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t))) ?_ ?_
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 4 6.3504 4 t :=
      C549Bridge.deltaX_ge_128 6.3504 4 4 6.3504 4 t
        (by norm_num) le_rfl h4b.1 h4b.2 h4b.1 h4b.2 (by norm_num) le_rfl h4b.1 h4b.2 ht.1 ht.2
    have h4pos : 0 < 4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t := by linarith
    have hf : HasDerivAt (fun s => 4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 s)
        (4 * 6.3504 * dx6 6.3504 4 4 6.3504 4 t) t := by
      have h := hasDerivAt_quad_local (-4)
        (6.3504 * 6.3504 + 4 * 4 + 6.3504 * 4 + 4 * 4 - 4 ^ 2 + 4 * 6.3504 + 4 * 4 - 6.3504 * 4 -
          6.3504 * 4)
        (6.3504 * 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + 4) + 4 * 4 * (6.3504 - 4 + 4 + 6.3504 - 4)
          - 4 * 4 * 6.3504 - 6.3504 * 4 * 4) t
      have he : (fun s => deltaX 6.3504 4 4 6.3504 4 s) = fun q => (-4) * (q * q)
          + ((6.3504 * 6.3504 + 4 * 4 + 6.3504 * 4 + 4 * 4 - 4 ^ 2 + 4 * 6.3504 + 4 * 4 - 6.3504 * 4
            - 6.3504 * 4) * q
            + (6.3504 * 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + 4) + 4 * 4 * (6.3504 - 4 + 4 + 6.3504 -
              4)
              - 4 * 4 * 6.3504 - 6.3504 * 4 * 4)) := by
        funext q; unfold deltaX; ring
      have hd6 : HasDerivAt (fun s => deltaX 6.3504 4 4 6.3504 4 s)
          (dx6 6.3504 4 4 6.3504 4 t) t := by
        rw [he]; exact h.congr_deriv (by unfold dx6; ring)
      exact hd6.const_mul (4 * 6.3504)
    have hg : HasDerivAt (fun s => deltaX4 6.3504 4 4 6.3504 4 s) (6.3504 + 4 - 4) t := by
      have h := hasDerivAt_affine_local (6.3504 + 4 - 4)
        (-4 * 4 - 6.3504 * 6.3504 + 4 * 4 + 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + 4)) t
      have he : (fun s => deltaX4 6.3504 4 4 6.3504 4 s) = fun q => (6.3504 + 4 - 4) * q
          + (-4 * 4 - 6.3504 * 6.3504 + 4 * 4 + 6.3504 * (-6.3504 + 4 + 4 - 6.3504 + 4)) := by
        funext q; unfold deltaX4; ring
      rw [he]; exact h
    refine (hasDerivAt_neg_div_sqrt hf hg h4pos).congr_deriv ?_
    have hid : deltaX4 6.3504 4 4 6.3504 4 t * dx6 6.3504 4 4 6.3504 4 t
        - 2 * (6.3504 + 4 - 4) * deltaX 6.3504 4 4 6.3504 4 t =
        -(upsX 6.3504 4 4 * deltaX5 6.3504 4 4 6.3504 4 t) := by
      unfold deltaX deltaX4 deltaX5 dx6 upsX; ring
    have hnum : deltaX4 6.3504 4 4 6.3504 4 t * (4 * 6.3504 * dx6 6.3504 4 4 6.3504 4 t)
        - 2 * (6.3504 + 4 - 4) * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t) =
        -(4 * 6.3504 * (upsX 6.3504 4 4 * deltaX5 6.3504 4 4 6.3504 4 t)) := by
      linear_combination (4 * 6.3504 : ℝ) * hid
    rw [hnum]
  · intro t ht
    have hd : (128 : ℝ) ≤ deltaX 6.3504 4 4 6.3504 4 t :=
      C549Bridge.deltaX_ge_128 6.3504 4 4 6.3504 4 t
        (by norm_num) le_rfl h4b.1 h4b.2 h4b.1 h4b.2 (by norm_num) le_rfl h4b.1 h4b.2 ht.1 ht.2
    have hu : 0 < upsX 6.3504 4 4 := upsX_pos_box h4b h4b
    have hdx5 : 0 < deltaX5 6.3504 4 4 6.3504 4 t := by
      have heq : deltaX5 6.3504 4 4 6.3504 4 t =
          2 * 4 * (6.3504 - 4) + (6.3504 - 4) * (6.3504 - t) + 4 * (4 + t - 4) := by
        unfold deltaX5; ring
      rw [heq]; exact cross_factor_pos h4b h4b h4b ht
    have hden : 0 < 2 * (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t) *
        Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 t) := by
      have hdp : 0 < deltaX 6.3504 4 4 6.3504 4 t := by linarith
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

/-! ## Step 4: Single-corner bound (`0D`) and terminal theorem `hleaf549` -/

private theorem qArg_corner_lt :
    qArg 6.3504 4 4 6.3504 4 4 < (667 : ℝ) / 2000 := by
  unfold qArg
  have hd_pos : 0 < 4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 4 := by
    unfold deltaX; norm_num
  have hsqrt_pos : 0 < Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 4) :=
    Real.sqrt_pos.mpr hd_pos
  rw [div_lt_iff₀ hsqrt_pos]
  have hsq : (-(deltaX4 6.3504 4 4 6.3504 4 4)) ^ 2 <
      (((667 : ℝ) / 2000) * Real.sqrt (4 * 6.3504 * deltaX 6.3504 4 4 6.3504 4 4)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
    unfold deltaX deltaX4
    norm_num
  have hnum_pos : 0 < -(deltaX4 6.3504 4 4 6.3504 4 4) := by
    unfold deltaX4; norm_num
  nlinarith [mul_pos (show (0 : ℝ) < 667 / 2000 by norm_num) hsqrt_pos]

private theorem corner_dih_lt :
    Real.pi / 2 + Real.arctan ((667 : ℝ) / 2000) < (1893 : ℝ) / 1000 := by
  have h1 := arctan_le_poly9 (x := (667 : ℝ) / 2000) (by norm_num)
  have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  linarith [show (3.141593 : ℝ) / 2 +
      ((667 : ℝ) / 2000 - ((667 : ℝ) / 2000) ^ 3 / 3 + ((667 : ℝ) / 2000) ^ 5 / 5 -
        ((667 : ℝ) / 2000) ^ 7 / 7 + ((667 : ℝ) / 2000) ^ 9 / 9) < (1893 : ℝ) / 1000
      by norm_num]

/-- **C549 G5 full-box leaf positivity**: the `hleaf` input of
`C549Bridge.c549_bank_bridge` / `c549_bank_bridge_089`. -/
theorem hleaf549 : ∀ x, C549Bridge.xBoxMem x → 0 < C549Bridge.F549 x := by
  intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  have hq : qArg (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < (667 : ℝ) / 2000 :=
    calc qArg (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
        ≤ qArg (x 0) (x 1) (x 2) 6.3504 (x 4) (x 5) := qArg_pin_x4 h0 h1 h2 h3 h4 h5
      _ ≤ qArg 6.3504 (x 1) (x 2) 6.3504 (x 4) (x 5) := qArg_pin_x1 h0 h1 h2 h4 h5
      _ ≤ qArg 6.3504 4 (x 2) 6.3504 (x 4) (x 5) := qArg_pin_x2 h1 h2 h4 h5
      _ ≤ qArg 6.3504 4 4 6.3504 (x 4) (x 5) := qArg_pin_x3 h2 h4 h5
      _ ≤ qArg 6.3504 4 4 6.3504 4 (x 5) := qArg_pin_x5 h4 h5
      _ ≤ qArg 6.3504 4 4 6.3504 4 4 := qArg_pin_x6 h5
      _ < (667 : ℝ) / 2000 := qArg_corner_lt
  have hatan : Real.arctan (qArg (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) <
      Real.arctan ((667 : ℝ) / 2000) :=
    Real.arctan_strictMono hq
  unfold C549Bridge.F549 C549Bridge.dihAtn
  change 0 < (1893 : ℝ) / 1000 -
    (Real.pi / 2 + Real.arctan (qArg (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))
  linarith [corner_dih_lt]

end Kepler.Nli.Slim.C549Close
