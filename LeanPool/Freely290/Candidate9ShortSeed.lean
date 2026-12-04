/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate9ShortCertificate
public import LeanPool.Freely290.OneTwoTwoCrossSeedCore

/-! # Candidate 9 short seed

Finite checks and representation data for escalation candidate 9.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem universal_of_oneTwoTwoCross_short {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical) (f : (Fin 3 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = oneTwoTwoCross) : Universal Q :=
  by
  obtain ⟨k, g, hk, hg, _, _⟩ :=
    exists_quaternary_code hQ oneTwoTwoCross_posDef oneTwoTwoCross_truant_thirteen hf
      (hchecks 13 (by decide))
  obtain ⟨c, hc⟩ := oneTwoTwoCross_quaternary_code_eq_upgrade k
  have hvalid : OneTwoTwoCrossUpgradeValid c :=
    by
    apply oneTwoTwoCrossUpgrade_valid_of_nonneg
    intro u
    rw [← hc]
    exact hk u
  exact candidate9Short_universal_of_comp hchecks c hvalid g (hg.trans hc)

theorem universal_of_candidate9_short_certificate {Q : QuadraticForm ℤ M}
    (hQ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 3 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = ternarySubformCandidateForm 9) : Universal Q :=
  by
  apply
    universal_of_oneTwoTwoCross_short hQ hchecks
      (f.comp oneTwoTwoCrossCandidateChange.toLin') _
  apply QuadraticMap.ext
  intro x
  change Q (f (oneTwoTwoCrossCandidateChange.toLin' x)) = oneTwoTwoCross x
  exact
    (congrArg
          (fun R : QuadraticForm ℤ (Fin 3 → ℤ) ↦
            R (oneTwoTwoCrossCandidateChange.toLin' x))
          hf).trans
      (congrArg (fun R : QuadraticForm ℤ (Fin 3 → ℤ) ↦ R x)
        oneTwoTwoCross_candidate_contains_cross)

end Freely290
