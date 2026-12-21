/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzbLastRow

/-! Supports the binary-movie formalization, beginning with `measurable_snoc`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
theorem measurable_snoc {X : Type*} [MeasurableSpace X] {n : ℕ} :
    Measurable (fun z : (Fin n→X)×X => Fin.snoc (α:=fun _ => X) z.1 z.2) := by
  apply Measurable.of_eval;intro i;refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using (measurable_snd : Measurable (Prod.snd : (Fin n→X)×X→X))
  · simp only [Fin.snoc_castSucc];exact (measurable_pi_apply j).comp measurable_fst
/-- Average over finite buffer histories and their conditional duration laws. -/
def expectation (k c hc b n) (H : Buffers k n → Block n → ℝ≥0∞) :=
  ∑ x,blockMass k b (pad x) n * ∫⁻ v,H x v ∂oldRows k c hc b n x
theorem expectation_succ (k c hc b n) (H : Buffers k (n + 1) → Block (n + 1) → ℝ≥0∞)
    (mH : ∀ x, Measurable (H x)) :
    expectation k c hc b (n + 1) H =
      expectation k c hc b n
        (fun x v =>
          ∑ y,
            nextK k (lastReg b x) (on b (n + 1 : ℕ), y) *
              ∫⁻ s, H (Fin.snoc x y) (Fin.snoc v s) ∂holding k c hc (on b (n + 1 : ℕ), y)) := by
  classical
  let F := fun x : Buffers k (n + 1) =>
    blockMass k b (pad x) (n + 1) * ∫⁻ v, H x v ∂oldRows k c hc b (n + 1) x
  change (∑ x, F x) = _
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1 + 1) => Buffer k)).sum_comp F,
    Fintype.sum_prod_type, Finset.sum_comm]
  unfold expectation; apply Finset.sum_congr rfl; intro x _
  change (∑ y, F (Fin.snoc x y)) = _
  simp only [F, prefix_weight, extend_rows _ _ _ _ _ _ _ _ (mH _), mul_assoc,
    ← Finset.mul_sum]
  congr 1
  have me (y : Buffer k) :
    Measurable
      (fun v : Block n =>
        ∫⁻ t, H (Fin.snoc x y) (Fin.snoc v t) ∂holding k c hc (on b (n + 1 : ℕ), y)) :=
    ((mH _).comp measurable_snoc).lintegral_prod_right'
  rw [lintegral_finsetSum Finset.univ (f := fun y (v : Block n) =>
      nextK k (lastReg b x) (on b (n + 1 : ℕ), y) *
        ∫⁻ t, H (Fin.snoc x y) (Fin.snoc v t) ∂holding k c hc (on b (n + 1 : ℕ), y))
      (fun y _ => measurable_const.mul (me y))]
  simp only [lintegral_const_mul _ (me _)]
theorem expectation_zero (k c hc b) (H : Buffers k 0 → Block 0 → ℝ≥0∞) (mH : ∀ x,
    Measurable (H x)) :
    expectation k c hc b 0 H=∑ x,ENNReal.ofReal (unif (Buffer k))*
      ∫⁻ t,H (fun _ => x) (fun _ => t) ∂holding k c hc (b,x) := by
  classical
  let e := Equiv.funUnique (Fin 1) (Buffer k)
  unfold expectation;rw [←e.symm.sum_comp];apply Finset.sum_congr rfl;intro x _
  simp only [blockMass,Finset.range_zero,Finset.prod_empty,mul_one];congr 1
  let μ (i : Fin 1) := holding k c hc ((slot b i.val).1,x)
  have eq : (slot b 0).1=b := by cases b <;> decide
  have h := (measurePreserving_piUnique μ).symm.lintegral_comp (mH (fun _ => x))
  change (∫⁻ v,H (fun _ => x) v ∂Measure.pi μ)=_
  rw [←h]
  have one : μ default=holding k c hc (b,x) := by change holding k c hc ((slot b 0).1,x)=_;rw [eq]
  rw [one];rfl
end A62U12.Ideal
