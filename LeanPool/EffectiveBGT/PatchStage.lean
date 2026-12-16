/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchFlag
public import LeanPool.EffectiveBGT.QuasipolyBox

/-! A flexible cutoff for the tower, and propagation of central
height for arbitrary sufficiently short elements. -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ} {δ : ℝ}
  {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

namespace Tower
open Classical in
theorem advance (T : Tower δ C g m S) {i : ℕ} (le : i < r) {x y z : G} (h : S i x)
    (hx : growth r * C.d x ≤ 1 / 1000000) (hy : growth r * C.d y ≤ 1 / 1000000)
    (hz : growth r * C.d z ≤ 1 / 1000000) (comm : L.mul (L.total y x) z (L.total x y)) :
    S (i + 1) z := by
  induction T with
  | stop => omega
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull, ite_eq_left (show i ≤ r by omega)] at h
    have low {x : G} (a : growth (r + 1) * C.d x ≤ 1 / 1000000) : C.d x ≤ 1 / 1000000 :=
      (le_mul_of_one_le_left (C.nn x) (growth_one _)).trans a
    have down {x : G} (a : growth (r + 1) * C.d x ≤ 1 / 1000000) :=
      (U.small_pi (r := r) (x := x) (a.trans (by norm_num))).trans a
    rcases lt_or_eq_of_le (show i ≤ r by omega) with li|ei
    · rw [Direction.pull, ite_eq_left (show i + 1 ≤ r from li)]
      exact ih li h (down hx) (down hy) (down hz)
        (U.quotient_comm (low hx) (low hy) (low hz) comm)
    subst i
    have e := U.kernel_central (low hy) (low hx) ((prev.bottom _).mp h)
    change L.total y x = L.total x y at e
    rw [e] at comm
    rw [Direction.pull, ite_eq_right (Nat.not_succ_le_self r)]
    exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial comm (L.right _)

end Tower
end BGT.Local.Chart
