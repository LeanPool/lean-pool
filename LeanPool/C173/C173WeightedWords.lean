/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173OperatorWords

/-!
# Extracting core words from weighted short-time derivatives

The input represents actual moments with one free terminal core observable. The
derivative hypothesis is a one-step calculation after weighting by earlier observed
values. The finite reduction itself does not need a Markov representation.
-/

@[expose] public section

open Function Set

namespace C173OperatorWords

private theorem hasRightDeriv_of_shift (f : ℝ → ℝ) (f' t : ℝ)
    (h : HasDerivWithinAt (fun u => f (t + u)) f' (Ici 0) 0) :
    HasDerivWithinAt f f' (Ici t) t := by
  have hshift : HasDerivWithinAt (fun u : ℝ => u - t) 1 (Ici t) t :=
    ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
  have hcancel (u : ℝ) : t + (u - t) = u := by
    rw [add_comm t, sub_add_cancel]
  simpa only [Function.comp_def, hcancel, one_smul] using h.scomp_of_eq t hshift
    (fun _ hs => mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))) (by simp)

variable {Core : Type*} (L : Core → Core) (multiplyCore : ℕ → Core → Core)
    (moment : List ℝ → Core → ℝ) {δ : ℝ}

variable
    (generator :
      ∀ (ts : List ℝ), (∀ t ∈ ts, t ∈ Ico 0 δ) → ∀ (u : ℝ), u ∈ Ico 0 δ → ∀ p : Core,
        HasDerivWithinAt (fun h => moment (ts ++ [u + h]) p)
          (moment (ts ++ [u]) (L p)) (Ici 0) 0)

include generator in
/-- Iterating the weighted one-step generator identity inserts each successive generator
on the terminal observable, throughout the local gap interval. -/
theorem rightDeriv_iterate_weightedGap (ts : List ℝ) (hts : ∀ t ∈ ts, t ∈ Ico 0 δ) (r : ℕ)
    (p : Core) :
    EqOn (rightDeriv^[r] (fun u => moment (ts ++ [u]) p))
      (fun u => moment (ts ++ [u]) ((L^[r]) p)) (Ico 0 δ) := by
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    intro u hu
    rw [iterate_succ_apply', iterate_succ_apply']
    have heq := rightDeriv_iterate_eqOn_Ico 1 ih hu
    simp only [iterate_one] at heq
    rw [heq]
    exact (hasRightDeriv_of_shift (fun v => moment (ts ++ [v]) ((L^[r]) p)) _ u
      (generator ts hts u hu ((L^[r]) p))).derivWithin (uniqueDiffWithinAt_Ici u)

variable (zeroGap : ∀ ts p, moment (ts ++ [0]) p =
    moment ts (multiplyCore ts.length p))

include generator zeroGap in
/-- Recover the finite core word from the observed local moment function and the weighted
one-step generator identity. The zero-gap relation multiplies by the observation power
at the preceding sampling time, where the terminal observable is evaluated. -/
theorem extract_weightedCoreWord (hδ : 0 < δ) (rs : List ℕ) (p : Core)
    (observed : List ℝ → ℝ)
    (hObs : ∀ ts, ts.length = rs.length → (∀ t ∈ ts, t ∈ Ico 0 δ) → observed ts = moment ts p) :
    rightWordDeriv rs observed [] = moment [] (coreWord L multiplyCore 0 rs p) := by
  induction rs generalizing p observed with
  | nil =>
    exact hObs [] rfl (by simp)
  | cons r rs ih =>
    rw [rightWordDeriv, coreWord]
    apply ih
    intro ts hlen hts
    have heq : EqOn (fun u => observed (ts ++ [u])) (fun u => moment (ts ++ [u]) p)
        (Ico 0 δ) := by
      intro u hu
      apply hObs (ts ++ [u]) (by simp [hlen])
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hts t ht
      · simpa only [List.mem_singleton.mp ht] using hu
    rw [rightDeriv_iterate_eqOn_Ico r heq ⟨le_rfl, hδ⟩,
      rightDeriv_iterate_weightedGap L moment generator ts hts r p ⟨le_rfl, hδ⟩]
    simpa only [hlen, Nat.zero_add] using zeroGap ts ((L^[r]) p)

end C173OperatorWords
