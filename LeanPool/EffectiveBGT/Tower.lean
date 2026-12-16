/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Words
public import LeanPool.EffectiveBGT.Drop

/-! # Tower in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

open Classical in
/-- Pull back each quotient stage up to the cutoff, then use the identity set. -/
def Direction.pull (U : C.Direction) (r : ℕ) (S : ℕ → U.Q → Prop) (k : ℕ) (x : G) :=
  if k ≤ r then S k (U.pi x) else x = L.e

open Classical in
/-- Directions are numbered in the order used in the progression,
with the central direction last. S k consists of elements killed
after removing the directions with indices at least k. -/
inductive Tower (δ : ℝ) :
    {G : Type} → {L : Local G} → (C : Chart L) → {r : ℕ} →
      (Fin r → G) → (Fin r → ℝ) → (ℕ → G → Prop) → Prop
  | stop {G : Type} {L : Local G} (C : Chart L) (done : ∀ x, C.d x ≤ δ → x = L.e) :
    Tower δ C (Fin.elim0 : Fin 0 → G) Fin.elim0 (fun _ x => x = L.e)
  | step {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)
      (small : C.d U.u ≤ δ) {r : ℕ} {g : Fin r → U.Q} {m : Fin r → ℝ}
      {S : ℕ → U.Q → Prop} (prev : Tower δ U.nextChart g m S) :
    Tower δ C (U.liftGen g) (snoc m (C.d U.u)) (U.pull r S)

open Classical in
/-- The recursive small-radius bound for taking successive quotient charts. -/
def limit : ℕ → ℕ → ℝ
  | 0, P => min (1 / 10000) (1 / (100 * ((P : ℝ) + 1)))
  | D + 1, P => min (1 / 10000) (limit D (P * (2 ^ 8) ^ (D + 1)))

open Classical in
theorem limit_pos (D P : ℕ) : 0 < limit D P := by
  induction D generalizing P with
  | zero => rw [limit]; positivity
  | succ D ih => rw [limit]; exact lt_min (by norm_num) (ih _)

open Classical in
theorem limit_small (D P : ℕ) : limit D P ≤ 1 / 10000 := by
  cases D <;> rw [limit] <;> exact min_le_left _ _

open Classical in
/-- The growth factor accumulated across the quotient tower. -/
def growth (r : ℕ) : ℝ := 10000000000 ^ r

open Classical in
theorem growth_succ (n : ℕ) : growth (n + 1) = 10000000000 * growth n := pow_succ' _ _
open Classical in
theorem growth_one (n : ℕ) : 1 ≤ growth n := one_le_pow₀ (by norm_num)
open Classical in
theorem growth_pos (n : ℕ) : 0 < growth n := zero_lt_one.trans_le (growth_one _)
open Classical in
theorem growth_mono {n k : ℕ} (le : k ≤ n) : growth k ≤ growth n :=
  pow_le_pow_right₀ (by norm_num) le

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem construct {D P : ℕ} (hp : 0 < P) (pack : C.Packing D P) (le : δ ≤ limit D P) :
    ∃ r ≤ D, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  induction D generalizing G P with
  | zero =>
    refine ⟨0, le_rfl, _, _, _, Tower.stop C ?_⟩
    intro x hx
    by_contra ne
    obtain ⟨U, hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit, le_min_iff] at le
    have e := (le_div_iff₀ (by positivity)).mp le.2
    have b := mul_le_mul_of_nonneg_left (hu.trans hx) (Nat.cast_nonneg (α := ℝ) P)
    linarith only [e, b, U.base pack, U.pos, hu, hx]
  | succ D ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact ⟨0, by omega, _, _, _, Tower.stop C done⟩
    push Not at done
    obtain ⟨x, hx, ne⟩ := done
    obtain ⟨U, hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit, le_min_iff] at le
    obtain ⟨r, hr, g, m, S, t⟩ := ih (by positivity) (U.drop hp pack) le.2
    exact ⟨r + 1, by omega, _, _, _, Tower.step U (hu.trans hx) t⟩

open Classical in
theorem weights (T : Tower δ C g m S) :
    ∀ i, 0 < m i ∧ m i ≤ δ ∧ C.d (g i) ≤ m i := by
  induction T with
  | stop => exact fun i => Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snoc, U.pos, small]
    simp only [snoc, Fin.snoc_castSucc, U.lift_cast]
    exact ⟨(ih j).1, (ih j).2.1, (U.lift_length g j).trans (ih j).2.2⟩

open Classical in
theorem pos (T : Tower δ C g m S) (i : Fin r) : 0 < m i := (T.weights i).1
open Classical in
theorem le (T : Tower δ C g m S) (i : Fin r) : m i ≤ δ := (T.weights i).2.1
open Classical in
theorem gen (T : Tower δ C g m S) (i : Fin r) : C.d (g i) ≤ m i := (T.weights i).2.2

open Classical in
theorem unit (T : Tower δ C g m S) : ∀ k, S k L.e := by
  induction T with
  | stop => exact fun _ => rfl
  | step U _ _ ih =>
    intro k
    unfold Direction.pull
    split
    · exact ih k
    rfl

open Classical in
theorem tiny (T : Tower δ C g m S) (cut : δ ≤ 1 / 10000) :
    ∀ x, growth r * C.d x ≤ δ → S 0 x := by
  induction T with
  | stop C done =>
    intro x hx
    exact done x (by simpa [growth] using hx)
  | @step G L C U small r g m S prev ih =>
    intro x hx
    rw [Direction.pull, ite_eq_left (Nat.zero_le _)]
    have nx := C.nn x
    have b := le_mul_of_one_le_left nx (growth_one (r + 1))
    have p : C.d x ≤ 1 / 10000 := b.trans (hx.trans cut)
    apply ih
    rw [growth_succ] at hx
    change growth r * U.norm (U.pi x) ≤ _
    exact (mul_le_mul_of_nonneg_left (U.norm_pi p) (growth_pos _).le).trans
      (by linarith only [hx, mul_nonneg (growth_pos r).le nx])

end Tower
end BGT.Local.Chart

namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L} {δ : ℝ}

open Classical in
/-- The slack of a second block of E directions pays for the packing losses. -/
def linearRadius (D : ℕ) := 1 / (2 : ℝ) ^ (128 * (D + 1))

open Classical in
theorem linearRadius_pos (D : ℕ) : 0 < linearRadius D := by unfold linearRadius; positivity

open Classical in
theorem linearRadius_small (D : ℕ) : linearRadius D ≤ 1 / 10000 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by norm_num : (10000 : ℝ) ≤ 2 ^ 14).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

namespace Tower

open Classical in
/-- Fail to stop m times and one can stack full strings all the way back.
The scale at which the packed family is produced depends only on m. -/
theorem stack_or_stop (m n : ℕ) (sm : δ ≤ 1 / 10000)
    (room : δ ≤ 1 / (2 : ℝ) ^ (4 + 33 * m + n)) :
    (∃ r < m, ∃ g : Fin r → G, ∃ b S, Tower δ C g b S) ∨
    (∃ a : ℝ, 1 / (2 : ℝ) ^ (4 + 25 * m) ≤ a ∧ a ≤ 1 / 10 ∧
      ∃ (α : Type) (_ : Fintype α) (f : α → G),
        C.Packed a (a / 2 ^ (n + 8 * m)) f ∧ 2 ^ (n * m) ≤ Fintype.card α) := by
  induction m generalizing G with
  | zero =>
    right
    refine ⟨1 / 10, by norm_num, le_rfl, Unit, inferInstance, fun _ => L.e,
      ⟨fun _ => by rw [C.unit]; norm_num, fun _ _ _ => Subsingleton.elim _ _⟩, by simp⟩
  | succ m ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact .inl ⟨0, by omega, _, _, _, Tower.stop C done⟩
    push Not at done
    obtain ⟨x, hx, ne⟩ := done
    obtain ⟨U, hu⟩ := direction_of_small C ne (hx.trans sm)
    have cut := hu.trans hx
    have old := room.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 4 + 33 * m + n ≤ 4 + 33 * (m + 1) + n by omega)))
    rcases ih (C := U.nextChart) old with ⟨r, lt, g, b, S, T⟩ | ⟨a, lo, hi, α, inst, f, p, large⟩
    · exact .inl ⟨r + 1, by omega, _, _, _, Tower.step U cut T⟩
    have pos : 0 < a := lt_of_lt_of_le (by positivity) lo
    have next : 1 / (2 : ℝ) ^ (4 + 25 * (m + 1)) ≤ a / 25000000 := by
      apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 25000000))
      rw [div_div, show 4 + 25 * (m + 1) = 4 + 25 * m + 25 by omega, pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
    have step : C.d U.u ≤ (a / 25000000) / 2 ^ (n + 8 * m) := by
      apply (cut.trans room).trans
      apply le_trans _ (div_le_div_of_nonneg_right next (show (0 : ℝ) ≤ 2 ^ (n + 8 * m) by
          positivity))
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    obtain ⟨g, pg⟩ := U.enlarge pos hi p step (.inl rfl)
    rw [show n + 8 * m + 8 = n + 8 * (m + 1) by omega] at pg
    right
    refine ⟨_, next.trans (by linarith), by linarith, _, inferInstance, g, pg,?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_succ n m, pow_add]
    exact Nat.mul_le_mul large (Nat.pow_le_pow_right (by decide) (by omega))

open Classical in
theorem construct_at {E P : ℕ} (sm : δ ≤ linearRadius (2 * E)) (p : P ≤ 2 ^ E) (pack : C.Packing E
    P) :
    ∃ r ≤ 2 * E, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  let d := 2 * E + 1
  have room : linearRadius (2 * E) ≤ 1 / (2 : ℝ) ^ (4 + 33 * d + 16 * d) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold d; omega))
  rcases stack_or_stop (C := C) d (16 * d) (sm.trans (linearRadius_small _)) (sm.trans room) with
    ⟨r, lt, g, m, S, T⟩ | ⟨a, lo, hi, α, inst, f, q, large⟩
  · exact ⟨r, Nat.le_of_lt_succ lt, g, m, S, T⟩
  have b := large.trans ((pack _ a (lt_of_lt_of_le (by positivity) lo) hi f q).trans
    (Nat.mul_le_mul_right _ p))
  rw [← pow_mul, ← pow_add] at b
  have e : E + (16 * d + 8 * d) * E < 16 * d * d := by unfold d; nlinarith
  exact False.elim ((Nat.not_lt_of_ge b) (Nat.pow_lt_pow_right (by decide) e))

open Classical in
theorem construct_linear {E P : ℕ} (p : P ≤ 2 ^ E) (pack : C.Packing E P) :
    ∃ r ≤ 2 * E, ∃ g : Fin r → G, ∃ m S, Tower (linearRadius (2 * E)) C g m S := by
  exact construct_at le_rfl p pack

end Tower
end BGT.Local.Chart
