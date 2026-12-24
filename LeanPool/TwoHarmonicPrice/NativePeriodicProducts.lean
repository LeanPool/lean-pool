/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicTests

/-! # Native Periodic Products -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace ContDiff

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}

theorem tang_le (p : State d) (a : Dir d) (x : State d) : ‖tangent p a x‖ ≤ 1 := by
  unfold tangent
  split <;> simp only [norm_neg, Real.norm_eq_abs]
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem drift_cont (D : Fields p) (s : NativeCurrentSign) (a : Dir d) :
    Continuous (drift D s a) := by
  have c : Continuous (second p a) := by
    unfold second z
    rcases a with ⟨i, _ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, continuous_fun_neg_iff]
      fun_prop
    · simp only [↓reduceIte, neg_mul, continuous_fun_neg_iff]
      fun_prop
  exact
    ((pt p a).continuous.mul (D.drift_smooth s a.1).continuous).add
      (c.mul (D.mc a.1 a.1).continuous)

theorem bounds (D : Fields p) (s : NativeCurrentSign) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ a x, ‖drift D s a x‖ ≤ K) ∧ (∀ a b x, ‖tensor D a b x‖ ≤ K) := by
  obtain ⟨B, b, v, m⟩ := D.bounded s
  refine ⟨B + ‖w p‖ * B, by positivity, fun a x => ?_, fun a c x => ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tang_le _ _ _)).trans (v x _)
    · have e : ‖second p a x‖ ≤ ‖w p‖ := by
        rw [second, norm_mul, norm_neg]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_le_pi_norm _ _)
        split
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
      rw [norm_mul]
      exact mul_le_mul e (m x _ _) (norm_nonneg _) (norm_nonneg _)
  · rw [tensor, norm_mul, norm_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact
      (mul_le_of_le_one_left (norm_nonneg _)
            ((mul_le_of_le_one_left (norm_nonneg _) (tang_le _ _ _)).trans
              (tang_le _ _ _))).trans
        (m x _ _)

theorem tensor_cont (D : Fields p) (a b : Dir d) : Continuous (tensor D a b) :=
  ((pt p a).continuous.mul (pt p b).continuous).mul (D.mc a.1 b.1).continuous

theorem gen_mul (D : Fields p) (s : NativeCurrentSign) {f g : State d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : State d) :
    generator D.ρ D.M D.v s (fun y => f y * g y) x =
      generator D.ρ D.M D.v s f x * g x + generator D.ρ D.M D.v s g x * f x +
        ∑ j,
          ∑ i,
            D.M x i j *
              (partialAt j f x * partialAt i g x + partialAt i f x * partialAt j g x) := by
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have dp (j) :
    partialAt j (fun y => f y * g y) = fun y =>
      partialAt j f y * g y + f y * partialAt j g y :=
    funext fun _ => partial_prod j (df _) (dg _)
  have pd {f : State d → ℝ} (h : ContDiff ℝ 2 f) (j) : DifferentiableAt ℝ (partialAt j f) x := by
    have g : ContDiff ℝ 1 (partialAt j f) :=
      (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    exact g.differentiable one_ne_zero _
  have dd (i j) :
    partialAt i (partialAt j (fun y => f y * g y)) x =
      (partialAt i (partialAt j f) x * g x + partialAt j f x * partialAt i g x) +
        (partialAt i f x * partialAt j g x + f x * partialAt i (partialAt j g) x) := by
    rw [dp, ← partial_prod i (pd hf j) (dg x), ← partial_prod i (df x) (pd hg j)]
    unfold partialAt
    erw [fderiv_fun_add ((pd hf j).mul (dg x)) ((df x).mul (pd hg j))]
    rfl
  rw [gen_expand _ _ D.rp D.rc D.mc (hf.mul hg), gen_expand _ _ D.rp D.rc D.mc hf,
    gen_expand _ _ D.rp D.rc D.mc hg]
  simp_rw [dd, dp]
  simp only [add_mul, Finset.sum_mul]
  rw [show ∀ a b c d e : ℝ, (a + b) + (c + d) + e = (a + c) + (b + d + e) from by
      intros
      ring]
  congr 1
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  · simp only [← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring

theorem gen_pair (D : Fields p) (s : NativeCurrentSign) (a b : Dir d) (x : State d) :
    generator D.ρ D.M D.v s (fun z => y p a z * y p b z) x =
      drift D s a x * y p b x + drift D s b x * y p a x + 2 * tensor D a b x := by
  rw [gen_mul D s ((py p a).of_le (by simp)) ((py p b).of_le (by simp)), gen_y, gen_y]
  congr 1
  have e : D.M x b.1 a.1 = D.M x a.1 b.1 := by
    simpa using congrArg (fun A => A a.1 b.1) (D.mp x).isHermitian.eq
  simp [py₁ D, mul_add, mul_ite, ite_mul, sum_add_distrib, e, tensor]
  ring
end Circle
end Bridge
end C201.AppendixB.Path
