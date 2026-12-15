/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkMetric

/-! Energy descent for lazy symmetric averages on a padded window. -/

@[expose] public noncomputable section
namespace BGT.Walks

open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Fintype ι] [DecidableEq ι]

/-- The data of step permutations for averaging vectors against a finite law. -/
structure Moves (P : Law G) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The permutation associated with a step. -/
  act : G → Equiv.Perm ι

namespace Moves
variable {P : Law G} (U : Moves P ι)

/-- Apply the permutation matrix of a step to the input vector. -/
def move (x : G) (f : ι → ℝ) := shift (U.act x) *ᵥ f

/-- The change in the vector produced by a single step. -/
def jump (f : ι → ℝ) (x : G) := U.move x f - f

/-- The expected squared length of the one-step change. -/
def en (f : ι → ℝ) := P.avg fun s => len (U.jump f s) ^ 2

/-- The expected change in the vector over one step. -/
def drift (f : ι → ℝ) := P.meanVec (U.jump f)

/-- One lazy averaging step on the vector. -/
def lazy (f : ι → ℝ) := f + (1 / 2 : ℝ) • U.drift f

theorem move_len (x : G) (f : ι → ℝ) : len (U.move x f) = len f :=
  moved_len _ _

theorem en_nonneg (f : ι → ℝ) : 0 ≤ U.en f := P.ge fun _ _ => sq_nonneg _

theorem en_le (f : ι → ℝ) : U.en f ≤ 4 * len f ^ 2 := by
  apply P.le
  intro s _
  have t := len_sub (U.move s f) f
  rw [U.move_len] at t
  exact (pow_le_pow_left₀ (len_nn _) t 2).trans_eq (by ring)

theorem jump_add (f g : ι → ℝ) (c : ℝ) (x : G) :
    U.jump (f + c • g) x = U.jump f x + c • U.jump g x := by
  unfold jump move
  rw [mulVec_add, mulVec_smul, smul_sub]
  abel

theorem jump_dot [Group G] (f g : ι → ℝ) {x : G} (hx : U.move x (U.move x⁻¹ f) = f) :
    U.jump f x ⬝ᵥ U.jump g x = - (g ⬝ᵥ U.jump f x) - g ⬝ᵥ U.jump f x⁻¹ := by
  have a : U.move x f ⬝ᵥ U.move x g = f ⬝ᵥ g := moved_dot _ _ _
  have b : f ⬝ᵥ U.move x g = U.move x⁻¹ f ⬝ᵥ g := by
    conv_lhs => lhs; rw [← hx]
    exact moved_dot _ _ _
  unfold jump
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, a, b, dotProduct_sub, dotProduct_sub,
    dotProduct_comm g f, dotProduct_comm g (U.move x f), dotProduct_comm g (U.move x⁻¹ f)]
  ring

theorem en_lazy [Group G] (sym : P.Symm) (f : ι → ℝ)
    (inv : ∀ s ∈ P.dom, U.move s (U.move s⁻¹ f) = f) :
    U.en (U.lazy f) + len (U.drift f) ^ 2 ≤ U.en f := by
  let d := U.drift f
  have cross : P.avg (fun s => U.jump f s ⬝ᵥ U.jump d s) = -2 * len d ^ 2 := by
    have e : P.avg (fun s => U.jump f s ⬝ᵥ U.jump d s) =
        P.avg (fun s => -1 * (d ⬝ᵥ U.jump f s) - d ⬝ᵥ U.jump f s⁻¹) :=
      P.congr fun s hs => by rw [U.jump_dot f d (inv _ hs), neg_one_mul]
    rw [e, P.sub, P.mul, sym (fun x => d ⬝ᵥ U.jump f x), ← P.dot_mean]
    change - 1 * (d ⬝ᵥ d) - d ⬝ᵥ d = _
    rw [dot_self]
    ring
  have e : U.en (U.lazy f) =
      P.avg (fun s => len (U.jump f s) ^ 2 + (1 / 4 : ℝ) * len (U.jump d s) ^ 2 +
        U.jump f s ⬝ᵥ U.jump d s) := by
    apply P.congr
    intro x _
    unfold lazy
    rw [U.jump_add, len_add_sq, len_smul, dotProduct_smul, smul_eq_mul, abs_of_pos (by norm_num :
        (0 : ℝ)<1 / 2)]
    unfold d
    ring
  rw [e, P.add, P.add, P.mul, cross]
  change U.en f + 1 / 4 * U.en d + -2 * len d ^ 2 + len d ^ 2 ≤ U.en f
  linarith only [U.en_le d]

theorem lazy_mass (f : ι → ℝ) : ∑ i, U.lazy f i = ∑ i, f i := by
  have eq : ∑ i, U.drift f i = 0 := by
    change (∑ i, P.avg (fun x => U.jump f x i)) = _
    rw [← P.sum, ← P.const 0]
    apply P.congr
    intro x _
    simp only [jump, move, Pi.sub_apply, Local.Paths.shift_apply, sum_sub_distrib,
      Equiv.sum_comp (U.act x).symm f, sub_self]
  simp only [lazy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, eq,
    mul_zero, add_zero]

theorem normalized {f : ι → ℝ} (pos : 0 < U.en f) :
    let v := (Real.sqrt (U.en f))⁻¹ • f
    U.en v = 1 ∧ len (U.drift v) = (Real.sqrt (U.en f))⁻¹ * len (U.drift f) := by
  let a := (Real.sqrt (U.en f))⁻¹
  have ap : 0 < a := by unfold a; positivity
  have j (x : G) : U.jump (a • f) x = a • U.jump f x := by
    unfold jump move
    rw [mulVec_smul, smul_sub]
  change U.en (a • f) = 1 ∧ len (U.drift (a • f)) = a * len (U.drift f)
  constructor
  · have e : U.en (a • f) = a ^ 2 * U.en f := by
      unfold en
      simp only [j, len_smul, abs_of_pos ap, mul_pow, P.mul]
    rw [e, show a ^ 2 = (U.en f)⁻¹ by unfold a; rw [inv_pow, Real.sq_sqrt pos.le],
      inv_mul_cancel₀ pos.ne']
  have e : U.drift (a • f) = a • U.drift f := by
    funext i
    simp only [drift, Law.meanVec, j, Pi.smul_apply, smul_eq_mul, P.mul]
  rw [e, len_smul, abs_of_pos ap]

end Moves
end BGT.Walks
