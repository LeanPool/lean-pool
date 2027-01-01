/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DuguePowerDomains
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Set MeasureTheory Dugue Dugue.Free

public theorem exercise_dugue :
    ∀ (S : Set ℝ),
      (∃ μ : ProbabilityMeasure ℝ, (∀ u, charFun (μ : Measure ℝ) u ≠ 0) ∧ lawPowers μ = S) ↔
        ScalarAdmissible S :=
  Dugue.dugue

public theorem exercise_joint_law_iff :
    ∀ {d : ℕ} (S : Set (Fin d → ℝ)),
      (∃ μ : Fin d → ProbabilityMeasure ℝ, (∀ i u, charFun (μ i : Measure ℝ) u ≠ 0) ∧
        jointPowers μ ∩ Ici 0 = S) ↔ Admissible S ∧ S ⊆ Ici 0 :=
  Dugue.joint_law_iff

public theorem exercise_signed_law_iff :
    ∀ {d : ℕ} (S : Set (Fin d → ℝ)),
      (∃ μ : Fin d → ProbabilityMeasure ℝ,
        (∀ i u, ∃ x : ℝ, 0 < x ∧ charFun (μ i : Measure ℝ) u = x) ∧ jointPowers μ = S) ↔
        Admissible S ∧ lineality S ⊆ S :=
  Dugue.signed_law_iff

public theorem exercise_free_classification :
    ∀ {d : ℕ} (S : Set (Fin d → ℝ)) {ε : ℝ}, 0 < ε →
      ((∃ g : Fin d → ℝ → ℝ, (∀ i, Continuous (g i)) ∧ (∀ i, g i 0 = 1) ∧
        (∀ i u, 0 < g i u) ∧ (∀ i u, |Real.log (g i u)| < ε) ∧
        (domain (fun i u => Real.log (g i u)) = S)) ↔ Conditions S) :=
  Dugue.Free.classification

public theorem exercise_free_joint :
    ∀ {d : ℕ} (S : Set (Fin d → ℝ)),
      (∃ H : Fin d → ℝ → ℂ, (∀ i, Continuous (H i)) ∧ (∀ i, H i 0 = 0) ∧
        passes H ∩ Ici 0 = S) ↔
        IsClosed S ∧ (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) ∧ 0 ∈ S ∧ S ⊆ Ici 0 :=
  Dugue.Free.joint

public theorem exercise_free_scalar :
    ∀ (S : Set ℝ),
      (∃ H : ℝ → ℂ, Continuous H ∧ H 0 = 0 ∧
        {t : ℝ | 0 < t ∧ IsCharacteristic (fun u => Complex.exp ((t : ℂ) * H u))} = S) ↔
        S ⊆ Ioi 0 ∧ IsClosed ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' S) ∧
          (∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S) :=
  Dugue.Free.scalar

public theorem exercise_two_generator_law :
    ∀ (α : ℝ) (_ha : 0 < α),
      ∃ μ : ProbabilityMeasure ℝ,
        (∀ u, ∃ x : ℝ, 0 < x ∧ charFun (μ : Measure ℝ) u = x) ∧
          lawPowers μ = Ioi 0 ∩ {x | ∃ m n : ℕ, x = m + n * α} :=
  Dugue.two_generator_law

public theorem exercise_two_interval_law :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ u, ∃ x : ℝ, 0 < x ∧ charFun (μ : Measure ℝ) u = x) ∧
        lawPowers μ = Icc (1 / 2) (3 / 4) ∪ Ici 1 :=
  Dugue.two_interval_law

public theorem exercise_fractional_part_laws :
    ∃ μ : Fin 2 → ProbabilityMeasure ℝ,
      (∀ i u, ∃ x : ℝ, 0 < x ∧ charFun (μ i : Measure ℝ) u = x) ∧
        jointPowers μ = {t | 0 ≤ t ∧ Int.fract (t 0) ≤ t 1} :=
  Dugue.fractional_part_laws
