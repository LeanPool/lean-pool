/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-!
# The affine seed for the compiler iteration

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, line 412;
the one-segment inverse is recorded in §1.1, line 64, and the family invariant is
Definition `def:family`, lines 71–78. DAG node: `A01_Seed`.

The theorem retains the actual seed family, its inverse and its first variation, as well
as membership in `AnalyticFamily 1 0 1`. The empty short base is the convention already
implemented by `Paper.PositiveWord` and required by the source's zero base budget.
The explicit positive parameter radius is an elementary elaboration of "sufficiently small".
The global affine evaluation formulas do not assert global legality: the latter is required
only on the compact tube and parameter interval stored in the family.
-/

@[expose] public section

namespace Hilbert16

/-- The source seed `W_u(x) = 2 + exp(u) * (x - 2)` belongs to `𝓕(1, 0, 1)` on `[1, 3]`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, line 412;
§1.1, line 64 (exact inverse) and lines 71–78 (family invariant).

Proof (expanded from the source, following the seven steps of `A01_Seed`):

1. Choose `lower = 1`, `upper = 3` and `radius = log (4/3) > 0`. If `|u| ≤ radius`,
   monotonicity of the exponential and `exp(log(4/3)) = 4/3` give
   `0 < exp(u) ≤ 4/3` and `0 < exp(-u) ≤ 4/3`. For `1 ≤ x ≤ 3`, we have
   `-1 ≤ x - 2 ≤ 1`, hence `2/3 ≤ 2 + exp(u) * (x - 2) ≤ 10/3`.
   The same bound holds with `-u`. In particular the closed parameter endpoints are legal.

2. Let the forward list contain just the parameter-dependent segment
   `(a, c, nu) = (2 - 2 * exp(u), exp(u), 1)`. Its coefficient and exponent are positive
   for every real parameter. Since the real power with exponent one is the identity,
   its evaluation is the asserted affine formula for every real input. Its length is one
   and exponent product is one. The empty prefix is positive on `[1, 3]`, and the sole
   nonempty prefix is positive by step 1. A negative translation is permitted.

3. Use the same singleton with parameter `-u` for the inverse. The identity
   `exp(-u) * exp(u) = 1` proves both affine inverse identities on all real inputs.
   If `y = W_u(x)` with `x ∈ [1, 3]`, then `y > 0` by step 1 and the inverse output is
   `x ≥ 1`. These are its only prefix conditions on the moving image `W_u([1, 3])`.
   Both lists have length one. No claim that `W_u` preserves `[1, 3]` is needed.

4. Constants, the identity, negation and the exponential are real analytic; closure under
   composition, multiplication and subtraction makes all three scalar coordinates of each
   list analytic everywhere, hence on neighborhoods of the closed parameter interval.
   For an explicit open legal neighborhood, `3/4 < x < 13/4` and `|u| < log(3/2)` imply
   `W_u(x) > 2 - (3/2)*(5/4) = 1/8`, also for `-u`. This parameter neighborhood contains
   the chosen closed interval. On its moving image the inverse returns to the input tube.

5. At zero, `exp(0) = 1`, so `W_0(x) = x`. Choose both short base lists to be empty.
   Their lengths are zero, evaluations are identity, and exponent products are one.
   Their only prefixes are identity and are positive on `[1, 3]`; the base image is
   `[1, 3]` itself. This proves both base legality conditions, base equality and inversion.

6. Differentiating the affine formula with respect to `u` gives `exp(u) * (x - 2)`;
   at zero this is `x - 2` for every real `x`, exactly the defined first variation.
   Its spatial derivative is one. Choose `roots : Fin 1 → ℝ` constantly equal to 2.
   Strict monotonicity is vacuous on `Fin 1`, and `1 < 2 < 3`, `2 - 2 = 0` and `1 ≠ 0`
   prove all root conditions. The zero is in fact unique, although only one is required.

7. Assemble these endpoint, radius, list, budget, analytic, legality, inverse, product,
   base and root data into `AnalyticFamily 1 0 1`. The same computations give all the
   displayed equalities. This retains the entire parameter family for iteration; no
   terminal nonzero parameter has been chosen.
-/
theorem seed :
    ∃ F : AnalyticFamily 1 0 1,
      F.lower = 1 ∧ F.upper = 3 ∧
      F.base = [] ∧ F.baseInverse = [] ∧
      (∀ u x : ℝ, (F.forward.word u).eval x = 2 + Real.exp u * (x - 2)) ∧
      (∀ u x : ℝ, (F.inverse.word u).eval x = 2 + Real.exp (-u) * (x - 2)) ∧
      (∀ x : ℝ, F.forward.firstVariation x = x - 2) ∧
      (∀ i : Fin 1, F.roots i = 2) := by
  let s : ℝ → PowerSegment := fun u ↦
    ⟨2 - 2 * Real.exp u, Real.exp u, 1, Real.exp_pos u, zero_lt_one⟩
  let W : PositiveWordFamily := [s]
  let U : PositiveWordFamily := [fun u ↦ s (-u)]
  have hW (u x : ℝ) : (W.word u).eval x = 2 + Real.exp u * (x - 2) := by
    change 2 - 2 * Real.exp u + Real.exp u * Real.rpow x 1 = _
    rw [show Real.rpow x 1 = x from Real.rpow_one x]
    ring
  have hU (u x : ℝ) : (U.word u).eval x = 2 + Real.exp (-u) * (x - 2) :=
    hW (-u) x
  have hzero (x : ℝ) : (W.word 0).eval x = x := by simp [hW]
  have hinverse (u x : ℝ) : (U.word u).eval ((W.word u).eval x) = x := by
    rw [hU, hW]
    have hcancel : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      _ = 2 + (Real.exp (-u) * Real.exp u) * (x - 2) := by ring
      _ = x := by rw [hcancel]; ring
  have hpos (u : ℝ) (hu : |u| ≤ Real.log (4 / 3 : ℝ))
      (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 3) : 0 < (W.word u).eval x := by
    rw [hW]
    have he := Real.exp_pos u
    have hbound : Real.exp u ≤ 4 / 3 := by
      calc
        Real.exp u ≤ Real.exp (Real.log (4 / 3 : ℝ)) :=
          Real.exp_le_exp_of_le ((le_abs_self u).trans hu)
        _ = 4 / 3 := Real.exp_log (by norm_num)
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx.1)]
  have hlegal (u : ℝ) (S : Set ℝ)
      (hinput : ∀ x ∈ S, 0 < x) (houtput : ∀ x ∈ S, 0 < (W.word u).eval x) :
      (W.word u).LegalOn S := by
    intro x hx k hk
    change k ≤ 1 at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa [PositiveWord.prefixEval, PositiveWord.eval] using hinput x hx
    · exact houtput x hx
  have hWA : W.AnalyticOn (Set.Icc (-Real.log (4 / 3 : ℝ)) (Real.log (4 / 3))) := by
    intro t ht
    have ht' : t = s := List.mem_singleton.mp ht
    subst t
    refine ⟨?_, ?_, ?_⟩
    · intro u _
      exact analyticAt_const.sub (analyticAt_const.mul analyticAt_rexp)
    · intro u _
      exact analyticAt_rexp
    · exact analyticOnNhd_const
  have hUA : U.AnalyticOn (Set.Icc (-Real.log (4 / 3 : ℝ)) (Real.log (4 / 3))) := by
    intro t ht
    have ht' : t = (fun u ↦ s (-u)) := List.mem_singleton.mp ht
    subst t
    refine ⟨?_, ?_, ?_⟩
    · intro u _
      exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.neg.rexp))
    · intro u _
      exact analyticAt_id.neg.rexp
    · exact analyticOnNhd_const
  have hvar : W.firstVariation = fun x ↦ x - 2 := by
    funext x
    simp only [PositiveWordFamily.firstVariation, hW]
    simp
  have hbase : PositiveWord.LegalOn [] (Set.Icc (1 : ℝ) 3) := by
    intro x hx k _
    simpa [PositiveWord.prefixEval, PositiveWord.eval] using lt_of_lt_of_le zero_lt_one hx.1
  let F : AnalyticFamily 1 0 1 := {
    lower := 1
    upper := 3
    lower_pos := zero_lt_one
    lower_le_upper := by norm_num
    radius := Real.log (4 / 3 : ℝ)
    radius_pos := Real.log_pos (by norm_num)
    forward := W
    inverse := U
    forward_length := by simp [W]
    inverse_length := by simp [U]
    forward_analytic := hWA
    inverse_analytic := hUA
    forward_legal := fun u hu ↦ hlegal u _
      (fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1) (hpos u hu)
    inverse_legal := by
      intro u hu
      change (W.word (-u)).LegalOn ((W.word u).eval '' Set.Icc 1 3)
      apply hlegal
      · rintro y ⟨x, hx, rfl⟩
        exact hpos u hu x hx
      · rintro y ⟨x, hx, rfl⟩
        change 0 < (U.word u).eval ((W.word u).eval x)
        rw [hinverse]
        exact lt_of_lt_of_le zero_lt_one hx.1
    inverse_left := fun u _ x _ ↦ hinverse u x
    forward_product := by
      intro u _
      simp [W, s, PositiveWordFamily.word, PositiveWord.exponentProduct]
    base := []
    baseInverse := []
    base_length := by simp
    baseInverse_length := by simp
    base_eq := by
      intro x _
      simpa [PositiveWord.eval] using (hzero x).symm
    base_legal := hbase
    baseInverse_legal := by
      change PositiveWord.LegalOn [] ((fun x : ℝ ↦ x) '' Set.Icc 1 3)
      simpa only [Set.image_id'] using hbase
    baseInverse_left := by intros; rfl
    base_product := rfl
    roots := fun _ ↦ 2
    roots_strictMono := by
      intro i j hij
      have heq : i = j := Subsingleton.elim _ _
      exact (lt_irrefl i (heq ▸ hij)).elim
    roots_mem := by intro i; norm_num
    variation_zero := by intro i; simp [hvar]
    variation_simple := by
      intro i
      rw [hvar]
      have hd : deriv (fun x : ℝ ↦ x - 2) 2 = 1 := by
        simp
      rw [hd]
      exact one_ne_zero }
  exact ⟨F, rfl, rfl, rfl, rfl, hW, hU, congrFun hvar, fun _ ↦ rfl⟩

end Hilbert16
