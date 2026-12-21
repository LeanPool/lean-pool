/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.FiniteCoding
public import LeanPool.ConservedThermalRegister.ProductLaw

/-! # Product-block accounting in finite native alphabets -/

@[expose] public section

namespace C200.Entropy.Pulse.Code
open Finset
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

/-- The iid block-product mass on a finite tuple. -/
def iid (P : X → ℝ) (x : I → X) : ℝ := ∏ i, P (x i)

theorem iid_one (P : X → ℝ) (hn : ∑ x, P x = 1) : ∑ x : I → X, iid P x = 1 := by
  unfold iid; rw [←Fintype.prod_sum]; simp [hn]

omit [DecidableEq I] [Fintype X] in
theorem iid_pos_atom {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (x : I → X) (hx : 0 < iid P x) (i : I) :
    0 < P (x i) := by
  apply lt_of_le_of_ne (hp _); intro eq
  have z : iid P x = 0 := prod_eq_zero (mem_univ i) eq.symm
  linarith

/-- Exact marginal expectation of a single coordinate, including arbitrary signed scores. -/
theorem iid_mean (P H : X → ℝ) (hn : ∑ x, P x = 1) (j : I) :
    ∑ x : I → X, iid P x * H (x j) = ∑ a, P a * H a := by
  classical
  let h (i : I) (a : X) := P a * (if i = j then H a else 1)
  have pt (x : I → X) : ∏ i, h i (x i) = iid P x * H (x j) := by
    dsimp only [h, iid]; rw [prod_mul_distrib]; simp
  have a (i : I) : ∑ b, h i b = if i = j then ∑ b, P b * H b else 1 := by
    by_cases e : i = j <;> simp [h, e, hn]
  trans ∑ x : I → X, ∏ i, h i (x i)
  · simp only [pt]
  rw [←Fintype.prod_sum]
  simp [a]

/-- A sum of independent block observations costs no more entropy than their individual
marginal entropies; no assumption of injectivity of the global reconstruction. -/
theorem iid_observation_sum [AddCommMonoid Y] (P : X → ℝ) (hp : ∀ a, 0 ≤ P a) (pn : ∑ a, P a = 1)
    (f : I → X → Y) :
    H (push (iid P) (fun x : I → X => ∑ i, f i (x i))) ≤ ∑ i, H (push P (f i)) := by
  classical
  let R := fun d : I → Y => ∏ i, push P (f i) (d i)
  let desc := fun x : I → X => fun i => f i (x i)
  have qn (i : I) : ∑ y, push P (f i) y = 1 := (push_sum P _).trans pn
  have dom (x : I → X) (hx : 0 < iid P x) (i : I) : 0 < push P (f i) (f i (x i)) :=
    (iid_pos_atom hp x hx i).trans_le (atom_le_push hp (f i) (x i))
  have rn : ∑ d, R d = 1 := by unfold R; rw [←Fintype.prod_sum]; simp [qn]
  have z := descriptor_bound (P := iid P) (fun x => prod_nonneg (fun i _ => hp _))
    (iid_one P pn) desc (fun d => ∑ i, d i) _ (fun _ => rfl) (R := R)
    (fun z => prod_nonneg (fun i _ => push_nonneg hp _ _)) rn.le (fun x hx => prod_pos (fun i _ =>
      dom x hx i))
  have pt (x : I → X) : iid P x * (-Real.log (R (desc x))) =
      ∑ i, iid P x * (-Real.log (push P (f i) (f i (x i)))) := by
    have pos : 0 ≤ iid P x := prod_nonneg (fun i _ => hp _)
    rcases pos.eq_or_lt with e|e
    · simp [←e]
    · dsimp [R, desc]
      rw [Real.log_prod (fun i _ => (dom x e i).ne'), ←sum_neg_distrib, mul_sum]
  simp_rw [pt] at z; rw [sum_comm] at z
  have e (i : I) : (∑ x : I → X, iid P x * (-Real.log (push P (f i) (f i (x i))))) = H (push P (f
    i)) :=
    (iid_mean P (fun a => -Real.log (push P (f i) (f i a))) pn i).trans (push_mean P (f i) (fun y
      => -Real.log (push P (f i) y))).symm
  simpa only [e] using z

end
end C200.Entropy.Pulse.Code
