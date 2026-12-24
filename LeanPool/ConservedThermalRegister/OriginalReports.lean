/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ProjectedChannel

/-! # Original Reports -/

@[expose] public section
namespace C200.Physical
open Finset
noncomputable section
variable {Z H : Type*} [Fintype Z] [Fintype H] [AddCommGroup Z] [AddCommGroup H]

/-- Expected test score of a full-charge, signed, non-reset report sequence after
an additive projection. The only independence used is that of the equilibrium endpoints. -/
theorem raw_projected_test (K : ℕ) (P : Z →+ H) (p : Z → ℝ)
    (θ : Z) (score : (Fin K → H) → ℝ) :
    (∑ z : Fin K → Z, likelihood p z * score (fun i => P (θ - z i))) =
      ∑ y : Fin K → H, likelihood (readLaw (pushLaw p P) (P θ)) y * score y := by
  classical
  let f : Z → H := fun z => P (θ - z)
  change (∑ z : Fin K → Z, likelihood p z * score (f ∘ z)) = _
  rw [← push_expectation (likelihood p) (fun z : Fin K → Z => f ∘ z) score]
  apply sum_congr rfl; intro y _
  rw [push_iid K p f]
  have h : pushLaw p f = readLaw (pushLaw p P) (P θ) := by
    funext h; exact project_signed_report _ _ _ _
  rw [h]

/-- Equal-prior error made on a *pair of true origins* at this lift, measured as
an expectation over K complete unprojected equilibrium endpoints, before a statistic
is applied. Left and right origins are not independent experiments in one trajectory:
these are the two terms of a mixture. -/
def rawPairError (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (θ₀ θ₁ : Z) : ℝ := by
  classical
  let l := readLaw (pushLaw p P) (P θ₀)
  let r := readLaw (pushLaw p P) (P θ₁)
  exact ((∑ z : Fin K → Z, likelihood p z *
                (if picksLeft l r (fun i => P (θ₀ - z i)) then 0 else 1)) +
         (∑ z : Fin K → Z, likelihood p z *
                (if picksLeft l r (fun i => P (θ₁ - z i)) then 1 else 0))) / 2

/-- Computing the projected likelihood test on real signed reports gives its exact
nominal Bayes error, with no replacement of the joint experiment by iid marginals. -/
theorem rawPair_eq (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (θ₀ θ₁ : Z) :
    rawPairError K P p θ₀ θ₁ = testError K
      (readLaw (pushLaw p P) (P θ₀)) (readLaw (pushLaw p P) (P θ₁)) := by
  classical
  let l := readLaw (pushLaw p P) (P θ₀)
  let r := readLaw (pushLaw p P) (P θ₁)
  have hl := raw_projected_test K P p θ₀ (fun y => if picksLeft l r y then 0 else 1)
  have hr := raw_projected_test K P p θ₁ (fun y => if picksLeft l r y then 1 else 0)
  unfold rawPairError testError
  dsimp only at hl hr ⊢
  rw [hl, hr, ← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro y _; split <;> simp_all [l, r]

/-- Normalization survives the count-to-charge projection without requiring all fibers
to have the same size. -/
theorem push_normalized (P : Z →+ H) (p : Z → ℝ) (hp : ∑ z, p z = 1) :
    ∑ x, pushLaw p P x = 1 := by
  simpa [hp] using push_expectation p P (fun _ => (1 : ℝ))

/-- Upper side of the true-predecessor test for a pair of origins whose projected
difference is t, proved on original complete reports. Each charge law may be an
arbitrary real probability law, including laws with zero atoms. -/
theorem rawPair_le (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (θ₀ θ₁ : Z) (t : H)
    (hpair : P θ₁ = P θ₀ + t) (hp : ∀ z, 0 ≤ p z) (pn : ∑ z, p z = 1)
    {C : ℝ} (hC : 0 ≤ C) (hTV : C ≤ variation (pushLaw p P) (fun z => pushLaw p P (z + t))) :
    rawPairError K P p θ₀ θ₁ ≤ Real.sqrt (1 - C ^ 2) ^ K / 2 := by
  classical
  rw [rawPair_eq, hpair]
  have hnonneg (x : H) : 0 ≤ pushLaw p P x := sum_nonneg (fun z _ => by
    split <;> first | exact hp z | exact le_rfl)
  exact signed_lift_error _ hnonneg (push_normalized P p pn) _ _ K hC hTV
end
end C200.Physical
