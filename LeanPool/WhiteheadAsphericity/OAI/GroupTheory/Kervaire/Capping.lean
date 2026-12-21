/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Splicing

/-!
# Capping paired darts

The capping operation preserves the involution on the darts that remain and changes the
sign labels only on the specified pairs.
-/

@[expose] public section

namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

omit [Fintype D] in
lemma suppress_paired (θ : Perm D) {x y : D} (ht : θ x = y) :
    suppress θ x y = swap x y * θ := by
  simp only [suppress, ht, swap_self]
  change swap x y * (1 * θ * 1) = _
  simp only [one_mul, mul_one]

omit [Fintype D] in
lemma suppress_involutive_all (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) :
    ∀ d, suppress θ x y (suppress θ x y d) = d := by
  by_cases ht : θ x = y
  · rw [suppress_paired θ ht]
    have hty : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    intro d
    by_cases hd : d = x
    · subst d; simp only [mul_apply, ht, swap_apply_right]
    by_cases hd' : d = y
    · subst d; simp only [mul_apply, hty, swap_apply_left]
    have hdx : θ d ≠ x := fun h ↦ hd' (by simpa only [hθ, ht] using congrArg θ h)
    have hdy : θ d ≠ y := fun h ↦ hd (by simpa only [hθ, hty] using congrArg θ h)
    simp only [mul_apply, swap_apply_of_ne_of_ne hdx hdy, hθ, swap_apply_of_ne_of_ne hd hd']
  · exact suppress_involutive θ hθ hxy hx ht hy

omit [Fintype D] in
lemma suppress_fixed_all (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) :
    suppress θ x y x = x ∧ suppress θ x y y = y := by
  by_cases ht : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    rw [suppress_paired θ ht]
    simp only [mul_apply, ht, hyx, swap_apply_left, swap_apply_right, and_self]
  · exact ⟨(suppress_apply θ hθ hxy hx ht hy).1, (suppress_apply θ hθ hxy hx ht hy).2.1⟩

/-- Reset the two erased darts to sign zero and preserve every other sign. -/
def capSign (t : D → ℤ) (x y : D) (d : D) : ℤ := if d = x ∨ d = y then 0 else t d

omit [Fintype D] in
lemma capSign_other (t : D → ℤ) {x y d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    capSign t x y d = t d := ite_eq_right (not_or_intro hdx hdy)

omit [Fintype D] in
lemma suppress_sign (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (t : D → ℤ) (ht : ∀ d, t (θ d) = -t d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) (hpair : t y = -t x) :
    ∀ d, capSign t x y (suppress θ x y d) = - capSign t x y d := by
  have hf := suppress_fixed_all θ hθ hxy hx hy
  intro d
  by_cases hdx : d = x
  · subst d; rw [hf.1]; simp [capSign]
  by_cases hdy : d = y
  · subst d; rw [hf.2]; simp [capSign]
  have htx : suppress θ x y d ≠ x := fun h ↦ hdx ((suppress θ x y).injective (h.trans hf.1.symm))
  have hty : suppress θ x y d ≠ y := fun h ↦ hdy ((suppress θ x y).injective (h.trans hf.2.symm))
  rw [capSign_other t htx hty, capSign_other t hdx hdy]
  by_cases htp : θ x = y
  · have hyt : θ y = x := by simpa only [hθ] using (congrArg θ htp).symm
    rw [suppress_paired θ htp, mul_apply, swap_apply_of_ne_of_ne]
    · exact ht d
    · exact fun h ↦ hdy (by simpa only [hθ, htp] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ, hyt] using congrArg θ h)
  · have hs := suppress_apply θ hθ hxy hx htp hy
    by_cases hdp : d = θ x
    · subst d; rw [hs.2.2.1, ht, ht, hpair]
    by_cases hdq : d = θ y
    · subst d; rw [hs.2.2.2, ht, ht, hpair]; omega
    rw [suppress_other θ hθ hdx hdy hdp hdq, ht]

omit [Fintype D] [Group A] in
lemma suppress_u_except (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y)
    (hup : u (θ x) = u y) {d : D} (hdx : d ≠ x) (hdy : d ≠ y) (hdp : d ≠ θ x) :
    u (suppress θ x y d) = u (θ d) := by
  by_cases ht : θ x = y
  · have hyt : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    rw [suppress_paired θ ht, mul_apply, swap_apply_of_ne_of_ne]
    · exact fun h ↦ hdy (by simpa only [hθ, ht] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ, hyt] using congrArg θ h)
  · by_cases hdq : d = θ y
    · subst d; rw [(suppress_apply θ hθ hxy hx ht hy).2.2.2, hθ, hup]
    · rw [suppress_other θ hθ hdx hdy hdp hdq]
end

-- Local excerpt. The colored alignment argument is in IdentitySystem.Alignment.
end KervaireRibbon

end

end OAI
