/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback
public import LeanPool.ConservedThermalRegister.C200ParameterRow
public import LeanPool.ConservedThermalRegister.C200P6CompactDivisionReadback

/-! # storage and readout Compact Gaussian Core Readback -/

@[expose] public section

namespace C200.P6.GaussianReadback
open C200.Coding C200.Coding.InnerBits
open C200.Coding.Resource (shortTicks)
open C200.P6.Public

theorem bitsOf_eq (h n : ℕ) : Public.Routing.bitsOf h n = word h n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [Public.Routing.bitsOf, word, ih]

theorem value_eq (bits : List Bool) : Public.Routing.value bits = value bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [Public.Routing.value, value, ih]

theorem add_eq (a b : List Bool) (c : Bool) :
    Public.Routing.add a b c = InnerBits.plus a b c :=
  Denotation.add_exact a b c

theorem compare_eq (a b : List Bool) (c : Bool) :
    Public.Routing.compareWords a b c = compareWords a b c :=
  Denotation.compare_exact a b c

theorem clamp_eq (w : Nat) (a b : List Bool) : Routing.clampTape w a b = clampTape w a b :=
  by
  simp only [Routing.clampTape, clampTape, compare_eq, add_eq]
  rfl

/-- Read back an endpoint circuit's bit word and its fee in the registry model. -/
def observe (v : EndpointWord) : Routing.EndpointWord :=
  ⟨v.bits, v.pay⟩

private theorem word_recovers (a : List Bool) : word a.length (value a) = a := by
  simpa only [padRight, Nat.sub_self, List.replicate_zero, List.append_nil] using
    (Parameter.rewire (a := a) (w := a.length) (by rfl))

theorem productLayout_exact (a b : List Bool) :
    Gaussian.productLayout b.length a = ((times a b).1.length, (times a b).2) := by
  induction a with
  | nil => rfl
  | cons bit a ih =>
    have s := plus_spec b (false :: (times a b).1) false
    simp only [Gaussian.productLayout, Denotation.productMeter] at ih
    cases bit
    · simp only [Gaussian.productLayout, Denotation.productMeter, List.foldr_cons, ih, times,
        Bool.false_eq_true, ite_false, List.length_cons]
    · simp only [Gaussian.productLayout, Denotation.productMeter, List.foldr_cons, ih, times,
        ite_true, s.2.1, s.2.2, List.length_cons]

/-- Product coefficients, stored width, high zeroes, and exact branch-sensitive fee. -/
theorem product_exact (a b : List Bool) : Gaussian.product a b = times a b :=
  by
  rw [Gaussian.product, productLayout_exact, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  rw [bitsOf_eq, value_eq, value_eq, ← (times_value_width a b).1, word_recovers]

/-- Directed projection on exactly the native finite word with its exact fee. -/
theorem project_exact (w g : Nat) (up : Bool) (p m d : List Bool) :
    Gaussian.project w g up p m d = observe (projectBits w g up p m d) :=
  by
  let u := clampTape w p m
  let a := if up && !(compareWords u.1 d true).1 then d else u.1
  let dividend := List.replicate g false ++ a
  let q := qr d dividend
  have c := compareWords_spec u.1 d true
  have z := compareWords_spec [] q.r false
  have r := (qr_width_fee d dividend).1
  have nz : (compareWords [] q.r false).1 = decide (value q.r ≠ 0) :=
    by
    apply Bool.eq_iff_iff.mpr
    rw [z.1]
    simp [value, Nat.pos_iff_ne_zero]
  have zCost : (compareWords [] q.r false).2 = 6 * d.length :=
    by
    rw [z.2, r]
    simp
  simp only [Gaussian.project, projectBits, observe, clamp_eq, compare_eq,
    ← qr_eq_public_divide, value_eq, add_eq]
  change
    Routing.EndpointWord.mk
        ((plus q.q (if up && decide (value q.r ≠ 0) then [true] else []) false).1.take
          (g + 1))
        (u.2 + 6 * max u.1.length d.length + q.pay + 6 * d.length +
            (plus q.q (if up && decide (value q.r ≠ 0) then [true] else []) false).2 +
          8 * (w + g + 2)) =
      Routing.EndpointWord.mk
        ((plus q.q (if up && (compareWords [] q.r false).1 then [true] else []) false).1.take
          (g + 1))
        (u.2 + (compareWords u.1 d true).2 + q.pay + (compareWords [] q.r false).2 +
            (plus q.q (if up && (compareWords [] q.r false).1 then [true] else []) false).2 +
          8 * (w + g + 2))
  rw [c.2, zCost, nz]

theorem square_exact (g : Nat) (up : Bool) (z : EndpointWord) :
    Gaussian.square g up (observe z) = observe (squarer g up z) := by
  cases up <;> simp [Gaussian.square, squarer, observe, product_exact, add_eq]

private theorem restore_exact (g : Nat) (up : Bool) (r : Nat) (z : EndpointWord) :
    (Gaussian.square g up)^[r] (observe z) = observe (restoreTape g up r z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [restoreTape, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, square_exact]

private theorem mulClip_exact (w : Nat) (a b : List Bool) :
    Gaussian.mulClip w a b = mulWire w a b := by
  simp only [Gaussian.mulClip, mulWire, product_exact]

private theorem addClip_exact (w : Nat) (a b : List Bool) :
    Gaussian.addClip w a b = addWire w a b := by simp only [Gaussian.addClip, addWire, add_eq]

/-- Read back the four Taylor words and the circuit fee in the registry model. -/
def observeTaylor (v : TaylorWires) : Gaussian.Taylor :=
  ⟨v.t, v.d, v.p, v.m, v.pay⟩

theorem taylor_exact (w : Nat) (a b : List Bool) (j : Nat) :
    Gaussian.taylor w a b j = observeTaylor (wireRun w a b j) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    simp only [Gaussian.taylor, wireRun, ih, bitsOf_eq, mulClip_exact, addClip_exact,
      observeTaylor, wireStep, decide_eq_true_eq]

theorem kernel_exact (A B H g r : Nat) (up : Bool) :
    Gaussian.kernel A B H g r up = observe (kernelTape A B H g r up) :=
  by
  simp only [Gaussian.kernel, taylor_exact, observeTaylor, bitsOf_eq, project_exact,
    kernelTape, taylorWidth]
  let w := taylorWidth H (2 * g + 2)
  let t := wireRun w (word w A) (word w B) (2 * g + 1 + up.toNat)
  let z := projectBits w g up t.p t.m t.d
  exact restore_exact g up r ⟨z.bits, t.pay + z.pay⟩

theorem raw_exact (h p A D : Nat) (up : Bool) :
    Gaussian.raw h p A D up = observe (rawPairTape h p A D up) :=
  by
  simp only [Gaussian.raw, rawPairTape, rawCut, bitsOf_eq, product_exact, compare_eq]
  split <;> rename_i c <;> simp [c, observe, kernel_exact, shortTicks]

end C200.P6.GaussianReadback
