/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.OriginalReports

/-! # Fair Origin -/

@[expose] public section
namespace C200.Physical
open Finset
noncomputable section
variable {A Z H : Type*} [Fintype A] [Fintype Z] [Fintype H] [AddCommGroup Z] [AddCommGroup H]

/-- A lift test at the true predecessor, averaged over the *uniform initial origin*
and K iid equilibrium endpoint charges. The index pairs all possible origins; the
decision uses the index only through its two candidate projected addresses. -/
def fairStepRisk (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (e : A × Bool ≃ Z) : ℝ := by
  classical
  exact (∑ θ : Z, ∑ z : Fin K → Z, likelihood p z *
    (let i := (e.symm θ).1
     let choose := picksLeft (readLaw (pushLaw p P) (P (e (i, false))))
       (readLaw (pushLaw p P) (P (e (i, true)))) (fun j => P (θ - z j))
     if (e.symm θ).2 then (if choose then 1 else 0) else (if choose then 0 else 1))) /
      Fintype.card Z

omit [Fintype H] in
/-- Pairing truly uniform origins, rather than assuming fair posterior odds given
all reports, converts two-lift risks into an exact average under the original law. -/
theorem fairStep_sum (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (e : A × Bool ≃ Z) :
    fairStepRisk K P p e =
      (∑ a, 2 * rawPairError K P p (e (a, false)) (e (a, true))) / Fintype.card Z := by
  classical
  unfold fairStepRisk
  congr 1
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  rw [Fintype.sum_bool]
  simp only [Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true, rawPairError]
  ring

omit [Fintype A] in
/-- Complete one-level error estimate for genuinely uniform origins at any depth,
when the true-predecessor fibers admit equiprobable paired lifts of constant shift t. -/
theorem fairStep_le (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (e : A × Bool ≃ Z) (t : H)
    (hpair : ∀ a, P (e (a, true)) = P (e (a, false)) + t)
    (hp : ∀ z, 0 ≤ p z) (pn : ∑ z, p z = 1)
    {C : ℝ} (hC : 0 ≤ C) (hTV : C ≤ variation (pushLaw p P) (fun z => pushLaw p P (z + t))) :
    fairStepRisk K P p e ≤ Real.sqrt (1 - C ^ 2) ^ K / 2 := by
  classical
  let : Fintype A := Fintype.ofInjective (fun a : A => e (a, false))
    (fun _ _ h => congrArg Prod.fst (e.injective h))
  have hcard : Fintype.card Z = Fintype.card A * 2 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
  have hc : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [fairStep_sum, div_le_iff₀ hc]
  calc
    _ ≤ ∑ _ : A, 2 * (Real.sqrt (1 - C ^ 2) ^ K / 2) := by
      apply sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_left (rawPair_le K P p _ _ t (hpair a) hp pn hC hTV) (by norm_num)
    _ = _ := by rw [hcard]; simp; ring
end
end C200.Physical
