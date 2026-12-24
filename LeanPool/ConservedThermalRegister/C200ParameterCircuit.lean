/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ParameterAddress

/-! # Exact cold endpoint circuit starting with fixed-parameter name words only
The raw square and temperature denominator are computed, not assumed as inputs. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
namespace BExpr
/-- For fixed program text, bit width is linear in the input width. -/
theorem width_linear {V} (e : BExpr V) (h : ℕ) : width h e ≤ width 1 e * (h + 1) := by
  induction e with
  | zero
  | one => simp [width]
  | arg j => simp [width]
  | bin o a b ah bh => simp only [width]; nlinarith only [ah, bh]
/-- Total straight-line gate and fetch cap is quadratic in input width for fixed text. -/
theorem pay_quadratic {V} (e : BExpr V) (h : ℕ) : pay h e ≤ pay 1 e * (h + 1) ^ 2 := by
  induction e with
  | zero
  | one => simp only [pay, one_mul]; exact Nat.one_le_pow _ _ (by omega)
  | arg j => simp [pay]; nlinarith
  | bin op a b ha hb =>
    have w := width_linear (.bin op a b) h
    have w' : width h (.bin op a b) + 1 ≤ (width 1 (.bin op a b) + 1) * (h + 1) := by
      nlinarith only [w]
    have sq := Nat.pow_le_pow_left w' 2
    simp only [width, mul_pow] at sq
    simp only [pay, stepPay]
    nlinarith only [ha, hb, sq]
end BExpr
namespace Parameter
/-- Every source word fits the named bit-width plus the width of its lattice address. -/
theorem input_fit {B : Box} {b H : ℕ} {t : ℚ} (fit : B.Fits H) (tf : RFit t H) (i : Sites b) :
    ∀ k, inputs B (site i) t k < 2 ^ (H + b + 1) :=
  by
  have s : (site i).natAbs ≤ b := by
    cases i with
    | none => simp [site]
    | some v =>
      obtain ⟨j, k⟩ := v
      cases k
      · change (-((j.val : ℤ) + 1)).natAbs ≤ b;
        rw [Int.natAbs_neg, ← Int.natCast_add_one, Int.natAbs_natCast]; exact j.isLt
      · change ((j.val : ℤ) + 1).natAbs ≤ b; rw [← Int.natCast_add_one, Int.natAbs_natCast];
        exact j.isLt
  have nfit : 2 ^ H < (2 : ℕ) ^ (H + b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have zfit : (site i).natAbs < (2 : ℕ) ^ (H + b + 1) :=
    s.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have pos (a : ℤ) : a.toNat ≤ a.natAbs := by omega
  have neg (a : ℤ) : (-a).toNat ≤ a.natAbs := by simpa only [Int.natAbs_neg] using pos (-a)
  intro k; cases k
  exacts [(pos _).trans_lt zfit, (neg _).trans_lt zfit,
    (pos _).trans_lt (fit.1.1.trans_lt nfit), (neg _).trans_lt (fit.1.1.trans_lt nfit),
    (pos _).trans_lt (fit.2.1.1.trans_lt nfit), (neg _).trans_lt (fit.2.1.1.trans_lt nfit),
    fit.1.2.trans_lt nfit, fit.2.1.2.trans_lt nfit, tf.1.trans_lt nfit, tf.2.trans_lt nfit]
/-- A constant set by the source circuit only, bounding both exponent input widths. -/
def scaleWidth (far : Bool) : ℕ :=
  max (BExpr.width 1 (numerator far)) (BExpr.width 1 denominator)
/-- Cost of both fixed input circuits at height one; a universal shape constant. -/
def scaleCost (far : Bool) : ℕ :=
  BExpr.pay 1 (numerator far) + BExpr.pay 1 denominator
/-- Full estimated gate count including raw input routing to the exponential evaluator. -/
def endpointFee (h p : ℕ) (far : Bool) : ℕ :=
  let w := scaleWidth far * (h + 1)
  scaleCost far * (h + 1) ^ 2 + 2 * (w + 1) + nativeExpFee w p
/-- Circuit with a signed coordinate and the original T and u name as its only data. -/
def endpoint (B : Box) (z : ℤ) (t : ℚ) (h p : ℕ) (far up : Bool) : EndpointWord :=
  let f := inputs B z t;
  let n := BExpr.tape h f (numerator far);
  let d := BExpr.tape h f denominator
  let w := scaleWidth far * (h + 1);
  let y := rawPairTape w p (value n.bits) (value d.bits) up
  ⟨y.bits, n.pay + d.pay + 2 * (w + 1) + y.pay⟩
theorem raw_out_width (h p A D : ℕ) (up : Bool) :
    (rawPairTape h p A D up).bits.length ≤ p + (p + 1) + 4 + 1 :=
  by
  dsimp only [rawPairTape]; split
  · simp only; generalize (if up then shortTicks p else 0) = n
    have wl (w n : ℕ) : (word w n).length = w := by
      induction w generalizing n with
      | zero => rfl
      | succ k ih => simp [word, ih]
    rw [wl]
  · dsimp only [kernelTape, restoreTape]; rw [Function.iterate_succ_apply']; dsimp [squarer];
    split <;> simp
/--
Every charged numerical endpoint equals the exact specified dyadic endpoint; its output and
gate count
are bounded without any presupposed height or unit-cost oracle for the derived rational abscissa.
-/
theorem endpoint_ok {B : Box} {t : ℚ} {z : ℤ} {h : ℕ} (tp : 0 < t)
    (fits : ∀ k, inputs B z t k < 2 ^ h) (p : ℕ) (far up : Bool) :
    let y := endpoint B z t h p far up
    let x :=
      (if far then (distEnds z B.low B.high).2 else (distEnds z B.low B.high).1) ^ 2 / (2 * t)
    value y.bits = (if up then (rawFixed x p).2 else (rawFixed x p).1) ∧
      y.bits.length ≤ p + (p + 1) + 4 + 1 ∧ y.pay ≤ endpointFee h p far :=
  by
  let f := inputs B z t
  let n := BExpr.tape h f (numerator far); let d := BExpr.tape h f denominator;
  let w := scaleWidth far * (h + 1)
  obtain ⟨nv, nw, nc⟩ := BExpr.tape_ok fits (numerator far)
  obtain ⟨dv, dw, dc⟩ := BExpr.tape_ok fits denominator
  obtain ⟨dp, eq⟩ := abscissa B z tp far
  have w1 : n.bits.length ≤ w :=
    nw.trans ((BExpr.width_linear ..).trans (Nat.mul_le_mul_right _ (le_max_left ..)))
  have w2 : d.bits.length ≤ w :=
    dw.trans ((BExpr.width_linear ..).trans (Nat.mul_le_mul_right _ (le_max_right ..)))
  have b1 : value n.bits ≤ 2 ^ w :=
    (value_fits n.bits).le.trans (Nat.pow_le_pow_right (by decide) w1)
  have b2 : value d.bits ≤ 2 ^ w :=
    (value_fits d.bits).le.trans (Nat.pow_le_pow_right (by decide) w2)
  have pos : 0 < value d.bits := by rw [show value d.bits = _ from dv]; exact dp
  obtain ⟨v, c⟩ := rawPairTape_ok pos b1 b2 p up
  have nCost : n.pay ≤ BExpr.pay 1 (numerator far) * (h + 1) ^ 2 :=
    nc.trans (BExpr.pay_quadratic ..)
  have dCost : d.pay ≤ BExpr.pay 1 denominator * (h + 1) ^ 2 :=
    dc.trans (BExpr.pay_quadratic ..)
  refine ⟨?_, raw_out_width .., ?_⟩
  · dsimp only [endpoint]
    change value (rawPairTape w p (value n.bits) (value d.bits) up).bits = _
    rw [v, show value n.bits = _ from nv, show value d.bits = _ from dv, eq]
  · dsimp only [endpoint, endpointFee, scaleCost]
    change
      n.pay + d.pay + 2 * (w + 1) + (rawPairTape w p (value n.bits) (value d.bits) up).pay ≤ _
    rw [add_mul]; exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add nCost dCost) _) c
end Parameter
end C200.Coding.InnerBits
