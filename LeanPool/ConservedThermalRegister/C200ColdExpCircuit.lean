/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdProjectionCircuit

/-! # End-to-end cold exponential on Boolean circuits at bounded input precision
The dyadic numerator used by a native Gaussian endpoint passes from the actual Taylor
tape to one polarity of directed projection and through *all* required grid restorations.
The design uses public loop lengths, never a prior transcendental value. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Independent mathematical endpoint before squaring, at common grid exponent g. -/
def initialTick (A B g : ℕ) (up : Bool) : ℕ :=
  if up then gridHi (2 ^ g) (expPartial ((A : ℚ) / B) (2 * g + 2))
  else gridLo (2 ^ g) (expPartial ((A : ℚ) / B) (2 * g + 1))
private theorem tick_bounded {A B g : ℕ} (bp : 0 < B) (ab : 2 * A ≤ B) (up : Bool) :
    initialTick A B g up ≤ 2 ^ g :=
  by
  have positive : 0 < (B : ℚ) := by exact_mod_cast bp
  have p : 0 ≤ (A : ℚ) / B := by positivity
  have s : (A : ℚ) / B ≤ 1 / 2 := by
    rw [div_le_iff₀ positive]
    have hh : (2 : ℚ) * A ≤ B := by exact_mod_cast ab
    linarith
  cases up
  · have hi : ((expPartial ((A : ℚ) / B) (2 * g + 1) : ℚ) : ℝ) ≤ 1 :=
      (actual_paired_exp_enclosure p s g).1.trans
        (Real.exp_le_one_iff.mpr (by exact_mod_cast neg_nonpos.mpr p))
    have upper : expPartial ((A : ℚ) / B) (2 * g + 1) ≤ 1 := by exact_mod_cast hi
    change ⌊(↑(2 ^ g : ℕ) : ℚ) * max 0 (expPartial _ _)⌋₊ ≤ 2 ^ g
    have hh :=
      Nat.floor_mono
        (mul_le_mul_of_nonneg_left (max_le (by norm_num : (0 : ℚ) ≤ 1) upper)
          (Nat.cast_nonneg (2 ^ g) : (0 : ℚ) ≤ ↑(2 ^ g : ℕ)))
    simpa only [mul_one, Nat.floor_natCast] using hh
  · exact
      Nat.ceil_le.mpr
        (by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left
              (min_le_left (1 : ℚ) (expPartial ((A : ℚ) / B) (2 * g + 2)))
              (Nat.cast_nonneg (2 ^ g) : (0 : ℚ) ≤ ↑(2 ^ g : ℕ)))
/-- Unroll a single active endpoint; both precision and input bit capacity are public,
primitive paid work is Boolean plus structural routing. Lower and upper may use different
physical rational abscissae, as required by an uncertain thermal offset. -/
def kernelTape (A B H g r : ℕ) (up : Bool) : EndpointWord :=
  let S := 2 * g + 2;
  let w := taylorWidth H S;
  let j := 2 * g + 1 + up.toNat
  let v := wireRun w (word w A) (word w B) j
  let a := projectBits w g up v.p v.m v.d
  restoreTape g up r ⟨a.bits, v.pay + a.pay⟩
/-- Single-side polynomial gate bound for the exact exponential endpoint on raw input A/B
at denominator bit capacity H, active on 2A≤B. The expression is polynomial in H,g,r. -/
def kernelFee (H g r : ℕ) : ℕ :=
  let S := 2 * g + 2;
  let w := taylorWidth H S
  S * stepFee w + projectFee w g + r * squarePay g
/-- Every actual bit operation through the native directed endpoint is tied to its exact
mathematical meaning and a single polynomial gate budget. -/
theorem kernelTape_ok {A B H : ℕ} (dp : 0 < B) (range : 2 * A ≤ B) (inp : B ≤ 2 ^ H) (g r : ℕ)
    (up : Bool) :
    let out := kernelTape A B H g r up
    value out.bits =
        (if up then squareUp (2 ^ g) else squareLow (2 ^ g))^[r] (initialTick A B g up) ∧
      out.bits.length ≤ g + 1 ∧ out.pay ≤ kernelFee H g r :=
  by
  let S := 2 * g + 2; let w := taylorWidth H S; let j := 2 * g + 1 + up.toNat;
  let v := wireRun w (word w A) (word w B) j
  let z := taylorRegs A B j; let a := projectBits w g up v.p v.m v.d
  have jl : j ≤ S := by cases up <;> simp [j, S]
  have ab : A ≤ B := by omega
  obtain ⟨mw, work⟩ := wireRun_ok ab dp inp jl
  obtain ⟨_, dd, ss, _⟩ := wireRun_exact ab dp inp jl
  obtain ⟨zd, _, _, tot⟩ := taylorRegs_eq A B j dp
  have vd : 0 < value v.d := dd.symm ▸ zd
  have co := projectBits_ok (g := g) mw.p.width mw.m.width mw.d.width vd up
  have tar :
    (if up then upProject (2 ^ g) ((value v.p : ℤ) - value v.m) (value v.d)
      else lowProject (2 ^ g) ((value v.p : ℤ) - value v.m) (value v.d)) =
      initialTick A B g up :=
    by
    change (value v.p : ℤ) - value v.m = z.s at ss
    change value v.d = z.d at dd
    rw [ss, dd]
    have eh := project_exact (2 ^ g) z.s z.d zd
    cases up
    · change lowProject _ _ _ = gridLo _ _
      rw [eh.1, show (z.s : ℚ) / z.d = _ from tot]; rfl
    · change upProject _ _ _ = gridHi _ _
      rw [eh.2, show (z.s : ℚ) / z.d = _ from tot]; rfl
  obtain ⟨av, aw, ac⟩ := co
  rw [tar,
    Nat.mod_eq_of_lt
      ((tick_bounded dp range up).trans_lt
        (Nat.pow_lt_pow_right (by decide) (by omega)))] at av
  have hb : value a.bits ≤ 2 ^ g := av ▸ tick_bounded dp range up
  let start : EndpointWord := ⟨a.bits, v.pay + a.pay⟩
  obtain ⟨res, outw, _, pay⟩ := @restoreTape_ok g start aw hb up r
  change value (kernelTape A B H g r up).bits = (_ : ℕ) at res
  change value (kernelTape A B H g r up).bits = _ ∧ _ ∧ _
  refine ⟨res.trans (congrArg _ av), outw, pay.trans ?_⟩
  change v.pay + a.pay + r * squarePay g ≤ S * stepFee w + projectFee w g + r * squarePay g
  exact Nat.add_le_add_right (Nat.add_le_add (work.trans (Nat.mul_le_mul_right _ jl)) ac) _
end C200.Coding.InnerBits
