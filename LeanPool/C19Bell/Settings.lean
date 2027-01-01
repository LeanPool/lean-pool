/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Bound

/-! # Spin directions, sharp settings and a quantitative separation -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein.Stage1 C19Born C19Born.Angles C19Pauli
open LeanDirac (UniformCell2)

/-- Two orthogonal first settings. -/
def inputAxis : Bool → Direction
  | false => ⟨1, 0, 0⟩
  | true => ⟨0, 1, 0⟩

/-- The two diagonal second settings. -/
def analyzerAxis : Bool → Direction
  | false => ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0⟩
  | true => ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0⟩

theorem input_unit (a : Bool) : (inputAxis a).dot (inputAxis a) = 1 := by
  cases a <;> norm_num [inputAxis, Direction.dot]

theorem analyzer_unit (b : Bool) : (analyzerAxis b).dot (analyzerAxis b) = 1 := by
  have e : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases b <;> simp only [analyzerAxis, Direction.dot] <;> nlinarith

theorem contrast_score {C : Bool → Bool → ℝ}
    (hc : ∀ a b, C a b = (inputAxis a).dot (analyzerAxis b)) :
    score C = 2 * Real.sqrt 2 := by
  simp only [score, hc, inputAxis, analyzerAxis, Direction.dot]
  ring

theorem above_two : 2 < 2 * Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

/-- Even the best uniform approximation by a separated correlation table
must miss at least one setting pair by (√2 - 1)/2. -/
theorem mismatch (C E : Bool → Bool → ℝ)
    (hc : score C = 2 * Real.sqrt 2) (he : |score E| ≤ 2) :
    ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |C a b - E a b| := by
  by_contra! bad
  have h₀ := (abs_lt.mp (bad false false)).2
  have h₁ := (abs_lt.mp (bad false true)).2
  have h₂ := (abs_lt.mp (bad true false)).2
  have h₃ := (abs_lt.mp (bad true true)).1
  have h₄ := (abs_le.mp he).2
  unfold score at hc h₄
  linarith

end C19Bell

namespace C19Bell.SingletLaw
open C19Born C19Born.Angles C19Pauli LeanEinstein.Stage1
open LeanDirac (UniformCell2)
open SpinTest (partner other_axis)

theorem complement (u v : UniformCell2) :
    Complex.normSq (Exchange.det u v) + Complex.normSq (Optics.overlap u v) =
      size u * size v := by
  simp [Exchange.det, Optics.overlap, size, LeanDirac.uniformCell2Density, Fin.sum_univ_two,
    Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

variable {u v : UniformCell2} {h : ℝ}

theorem partner_ne (hu : u ≠ 0) : partner u ≠ 0 := by
  intro e
  have k := (other_axis u).1
  have p : 0 < size u := size_pos hu
  rw [← k, e] at p
  simp [size, LeanDirac.uniformCell2Density] at p

theorem realize_axis (a : Direction) (ha : a.dot a = 1) :
    ∃ u : UniformCell2, u ≠ 0 ∧ axis u = a := by
  obtain ⟨u,hu,aligned⟩ := realize a ha
  exact ⟨u,hu,(unique_axis ha hu aligned).symm⟩

theorem score_neg (E : Bool → Bool → ℝ) :
    score (fun a b => -E a b) = -score E := by unfold score; ring

end C19Bell.SingletLaw
