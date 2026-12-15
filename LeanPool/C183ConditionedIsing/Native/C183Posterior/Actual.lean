/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Unsigned.Decode
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Domino
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Posterior expectation given the actual field-magnitude array. -/

@[expose] public section
namespace C183Posterior
open C183Dipole C183Gradient C183X Finset unitInterval
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- Half log-odds as in the original unbiased-to-biased inference scaling. -/
def halfLogOdds (p : I) : ℝ := (Real.log (p:ℝ)-Real.log (1-(p:ℝ)))/2

open scoped Classical in
/-- The Bernoulli mass of `b`, with success probability `p`. -/
def bitMass (p : I) (b : Bool) : ℝ := if b then (p:ℝ) else 1-(p:ℝ)

open scoped Classical in
/-- The probability mass of the complete iid Bernoulli mark configuration `a`. -/
def markMass (p : I) (a : Mark L) : ℝ :=
  ∏ y : ZMod L, ∏ x : ZMod L, bitMass p (a x y)

open scoped Classical in
/-- The iid Bernoulli mass of the canonical row after orienting it by `d`. -/
def rowMass (p : I) (a : Mark L) (y : ZMod L) (d : Bool) : ℝ :=
  ∏ x : ZMod L, bitMass p (turn d (canon a x y))

open scoped Classical in
/-- The sum of the masses of the two orientations of the canonical row. -/
def rowNormalizer (p : I) (a : Mark L) (y : ZMod L) : ℝ :=
  rowMass p a y true + rowMass p a y false

open scoped Classical in
/-- The probability of row orientation `d` conditional on the observed row data. -/
def rowPosterior (p : I) (a : Mark L) (y : ZMod L) (d : Bool) : ℝ :=
  rowMass p a y d / rowNormalizer p a y

open scoped Classical in
/-- The conditioning event uses the full actual real unsigned dipole field,
under the unchanged native iid grid law. -/
def observedMass (p : I) (t : ℝ) (a : Mark L) : ℝ :=
  gridEvent (fun _ : Site L => p) (fun b => absField t (Function.curry b)=absField t a)

open scoped Classical in
/-- The finite iid expectation of `f` conditional on the observed unsigned field of `a`. -/
def conditioned (p : I) (t : ℝ) (a : Mark L) (f : Mark L → ℝ) : ℝ :=
  gridExpectation (fun _ : Site L => p) (fun b =>
    if absField t (Function.curry b)=absField t a then f (Function.curry b) else 0) /
  observedMass p t a

open scoped Classical in
private def marksEquiv (L : ℕ) [NeZero L] :
    (Fin (Fintype.card (Site L)) → Bool) ≃ Mark L :=
  ((gridIndex L).arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.curry (ZMod L) (ZMod L) Bool)

open scoped Classical in
private theorem native_atom_expansion (p : I) (f : Mark L → ℝ) :
    gridExpectation (fun _ : Site L => p) (fun b => f (Function.curry b)) =
      ∑ a : Mark L, markMass p a*f a := by
  unfold gridExpectation
  rw [bitExpect_actual_product]
  let e := marksEquiv L
  have A (j : Fin (Fintype.card (Site L)) → Bool) :
      binaryWordMass (gridBias fun _ : Site L => p) j = markMass p (e j) := by
    unfold binaryWordMass markMass
    change (∏ k, bitMass p (j k)) = ∏ y : ZMod L, ∏ x : ZMod L, bitMass p (j (gridIndex L (x,y)))
    rw [prod_comm,← Fintype.prod_prod_type (fun v : Site L => bitMass p (j (gridIndex L v)))]
    exact ((gridIndex L).prod_comp (fun k => bitMass p (j k))).symm
  simp_rw [A]
  exact e.sum_comp (fun a => markMass p a*f a)

open scoped Classical in
private theorem mass_of_oriented_canon (p : I) (a : Mark L) (d : Code L) :
    markMass p (rowAction d (canon a)) = ∏ y, rowMass p a y (d y) := by
  rfl

open scoped Classical in
private theorem fiber_numerator (p : I) {t : ℝ} (t0 : 0 < t) (a : Mark L) (f : Mark L → ℝ) :
    gridExpectation (fun _ : Site L => p) (fun b =>
      if absField t (Function.curry b)=absField t a then f (Function.curry b) else 0) =
    ∑ d : Code L, (∏ y, rowMass p a y (d y))*f (rowAction d (canon a)) := by
  let P (b : Mark L) := absField t b=absField t a
  change gridExpectation (fun _ : Site L => p)
    (fun b => (fun c => if P c then f c else 0) (Function.curry b))=_
  rw [native_atom_expansion p (fun c => if P c then f c else 0)]
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,← sum_subtype_eq_sum_filter,Finset.subtype_univ]
  let e := fiberEquiv t0 a
  have S := e.sum_comp (fun b : {b : Mark L // P b} => markMass p b.val*f b.val)
  rw [← S]
  simp only [e,fiberEquiv,Equiv.coe_fn_mk,mass_of_oriented_canon]

open scoped Classical in
theorem observed_mass_native_product (p : I) {t : ℝ} (t0 : 0 < t) (a : Mark L) :
    observedMass p t a = ∏ y, rowNormalizer p a y := by
  have W : observedMass p t a = gridExpectation (fun _ : Site L => p) (fun b =>
      if absField t (Function.curry b)=absField t a then (1:ℝ) else 0) := by
    unfold observedMass gridEvent
    congr 1
    funext b
    split_ifs <;> rfl
  rw [W,fiber_numerator p t0 a (fun _ => 1)]
  simp only [mul_one]
  rw [← Fintype.prod_sum (fun y d => rowMass p a y d)]
  apply prod_congr rfl
  intro y _
  rw [Fintype.sum_bool]
  unfold rowNormalizer
  ring

open scoped Classical in
private theorem row_mass_positive (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) (d : Bool) : 0<rowMass p a y d := by
  unfold rowMass
  apply prod_pos
  intro x _
  unfold bitMass
  split
  · exact hp
  · exact sub_pos.mpr hq

open scoped Classical in
theorem row_posterior_normalized (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) :
    0 < rowPosterior p a y true ∧ 0 < rowPosterior p a y false ∧
      rowPosterior p a y true + rowPosterior p a y false=1 := by
  have A := row_mass_positive p hp hq a y true
  have B := row_mass_positive p hp hq a y false
  have C : 0<rowNormalizer p a y := add_pos A B
  unfold rowPosterior
  exact ⟨div_pos A C,div_pos B C, by rw [←add_div]; exact div_self C.ne'⟩

open scoped Classical in
/-- Exact conditional joint law of the row signs and the actual native
vertical domino current. Conditional independence is a conclusion from the
real observation and iid atom weights, not an input. -/
theorem actual_conditioned_native_joint_law (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    {t : ℝ} (t0 : 0 < t) (a : Mark L) (F : Code L → ℝ → ℝ) :
    0 < observedMass p t a ∧
      conditioned p t a (fun b => F (orientation b) (verticalCurrent b)) =
      ∑ d : Code L, (∏ y, rowPosterior p a y (d y)) *
        F d (∑ y, spin (d y)*canonicalWeight a y) := by
  have pos (y : ZMod L) : 0<rowNormalizer p a y :=
    add_pos (row_mass_positive p hp hq a y true) (row_mass_positive p hp hq a y false)
  refine ⟨?_,?_⟩
  · rw [observed_mass_native_product p t0]
    exact prod_pos fun y _ => pos y
  · unfold conditioned
    rw [fiber_numerator p t0 a (fun b => F (orientation b) (verticalCurrent b)),
      observed_mass_native_product p t0]
    simp_rw [act_on_canonical,native_current_orbit]
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro d _
    unfold rowPosterior
    rw [Finset.prod_div_distrib]
    ring

end
end C183Posterior
