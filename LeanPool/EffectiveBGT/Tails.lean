/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Tower

/-! # Tails in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

namespace Direction
variable (U : C.Direction)

open Classical in
theorem pi_unit : U.pi U.u = U.quotient.e := by
  apply Eq.symm
  apply (U.pi_eq (by rw [C.unit]; norm_num) U.small).mpr
  exact ⟨1, by rw [C.bill_one]; linarith [U.small], by rw [zpower_one, L.total_eq (L.left _)]⟩

open Classical in
theorem pi_read_cast (g : Fin r → U.Q) (i : Fin r) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (i.castSucc, s)) =
      U.quotient.readLetter g (i, s) := by
  simpa only [readLetter, lift_cast] using U.pi_read g (i, s)

open Classical in
theorem pi_read_last (g : Fin r → U.Q) (s : Bool) :
    U.pi (L.readLetter (U.liftGen g) (Fin.last r, s)) = U.quotient.e := by
  simp only [readLetter, lift_last]
  split
  · exact U.pi_unit
  rw [← U.flip_pi U.small, U.pi_unit]
  exact (inverse_of_left (U.quotient.left U.quotient.e))

open Classical in
theorem small_pi {x : G} (hx : growth (r + 1) * C.d x ≤ 1 / 10000) :
    growth r * U.nextChart.d (U.pi x) ≤ growth (r + 1) * C.d x := by
  have b := (le_mul_of_one_le_left (C.nn x) (growth_one _)).trans hx
  change growth r * U.norm (U.pi x) ≤ _
  rw [growth_succ]
  linarith only [mul_le_mul_of_nonneg_left (U.norm_pi b) (growth_pos r).le,
    mul_nonneg (growth_pos r).le (C.nn x)]

open Classical in
theorem quotient_comm {x y z : G} (hx : C.d x ≤ 1 / 1000000) (hy : C.d y ≤ 1 / 1000000)
    (hz : C.d z ≤ 1 / 1000000) (m : L.mul (L.total y x) z (L.total x y)) :
    U.quotient.mul (U.quotient.total (U.pi y) (U.pi x)) (U.pi z)
      (U.quotient.total (U.pi x) (U.pi y)) := by
  have a : C.d (L.total x y) ≤ 1 / 10000 := (C.total_le (by linarith)).trans (by linarith)
  have b : C.d (L.total y x) ≤ 1 / 10000 := (C.total_le (by linarith)).trans (by linarith)
  rw [U.pi_mul (by linarith) (by linarith) b, U.pi_mul (by linarith) (by linarith) a]
  exact U.descend b (by linarith) a m

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem signed (T : Tower δ C g m S) (a : Letter r) : S 0 (L.readLetter g a) := by
  induction T with
  | stop => exact Fin.elim0 a.1
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull, ite_eq_left (Nat.zero_le _)]
    obtain ⟨i, s⟩ := a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [U.pi_read_last]
      exact prev.unit _
    rw [U.pi_read_cast]
    exact ih _

open Classical in
theorem multiply (T : Tower δ C g m S) {x y : G} (hx : S 0 x) (hy : S 0 y)
    (le : growth r * (C.d x + C.d y) ≤ 1 / 100000) : S 0 (L.total x y) := by
  induction T with
  | @stop G L C done =>
    change x = L.e at hx
    change y = L.e at hy
    subst x y
    exact L.total_eq (L.left _)
  | @step G L C U small r g m S prev ih =>
    simp only [Direction.pull, ite_eq_left (Nat.zero_le _)] at hx hy ⊢
    have nx := C.nn x
    have ny := C.nn y
    have a := (le_mul_of_one_le_left (add_nonneg nx ny) (growth_one _)).trans le
    have b := C.total_le (x := x) (y := y) (by linarith)
    rw [← U.pi_mul (by linarith) (by linarith) (by linarith)]
    apply ih hx hy
    have px := mul_nonneg (growth_pos (r + 1)).le nx
    have py := mul_nonneg (growth_pos (r + 1)).le ny
    have u := U.small_pi (r := r) (x := x) (by linarith)
    have v := U.small_pi (r := r) (x := y) (by linarith)
    linarith only [u, v, le]

open Classical in
theorem word (T : Tower δ C g m S) (w : List G) (mem : ∀ x ∈ w, S 0 x)
    (le : growth r * weightSum C.d w ≤ 1 / 1000000) : S 0 (L.val w) := by
  induction w with
  | nil => exact T.unit _
  | cons x w ih =>
    rw [weightSum_cons] at le
    have nx := mul_nonneg (growth_pos r).le (C.nn x)
    have b : growth r * weightSum C.d w ≤ 1 / 1000000 := by linarith
    have sw := C.short w (by
      linarith [(le_mul_of_one_le_left (weightSum_nn C.nn w) (growth_one _)).trans b])
    change S 0 (L.total x (L.val w))
    exact T.multiply (mem x (by simp)) (ih (fun a ha => mem a (by simp [ha])) b)
      (by linarith only [mul_le_mul_of_nonneg_left sw (growth_pos r).le, le, nx])

open Classical in
theorem read_le (T : Tower δ C g m S) (i : Fin r) (s : Bool) :
    C.d (L.readLetter g (i, s)) ≤ m i := (C.read_cost _ _).le.trans (T.gen i)

open Classical in
theorem bracket_tail (T : Tower δ C g m S) (cut : δ ≤ 1 / 1000000)
    (i j : Fin r) (lt : i < j) (s t : Bool) (z : G)
    (comm : L.mul (L.total (L.readLetter g (j, t)) (L.readLetter g (i, s))) z
      (L.total (L.readLetter g (i, s)) (L.readLetter g (j, t)))) :
    S (j.val + 1) z := by
  induction T with
  | stop => exact Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    have T := Tower.step U small prev
    have bound (a : Fin (r + 1)) (b : Bool) :
        C.d (L.readLetter (U.liftGen g) (a, b)) ≤ 1 / 1000000 :=
      (T.read_le a b).trans ((T.le a).trans cut)
    induction j using Fin.lastCases with
    | last =>
      have e : C.d (L.readLetter (U.liftGen g) (Fin.last r, t)) = C.d U.u := by
        rw [C.read_cost]; simp
      have q := U.central e ((bound i s).trans (by norm_num))
      rw [q] at comm
      have ez := C.cancel.1 _ trivial _ trivial _ trivial _ trivial comm (L.right _)
      rw [ez]
      exact T.unit _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last _) lt)
      | cast i =>
        have hx := bound i.castSucc s
        have hy := bound j.castSucc t
        obtain ⟨v, p, b⟩ := C.bracket _ _ (by linarith : C.d (L.readLetter (U.liftGen g)
          (i.castSucc, s)) + C.d (L.readLetter (U.liftGen g) (j.castSucc, t)) ≤ 1 / 10)
        rw [C.cancel.1 _ trivial _ trivial _ trivial _ trivial p comm] at b
        have hz : C.d z ≤ 1 / 1000000 := b.trans
          ((mul_le_mul hx hy (C.nn _) (by norm_num)).trans (by norm_num))
        have q := U.quotient_comm hx hy hz comm
        rw [U.pi_read_cast, U.pi_read_cast] at q
        rw [Direction.pull, ite_eq_left (show j.castSucc.val + 1 ≤ r from j.isLt)]
        exact ih i j (Fin.castSucc_lt_castSucc_iff.mp lt) (U.pi z) q

end Tower
end BGT.Local.Chart
