/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkTranslation

/-! The projected displacement reaches many separated radii in a short ball. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} {D : ℕ} {ε : ℝ}
variable {O : Orbit P ι N A δ}

namespace Slice
variable (Z : Slice O D ε) {x s : G} {n : ℕ}

theorem projected_drift (hx : x ∈ P.dom ^ (4 * N)) :
    len (P.meanVec (fun s => Z.c (x * s) - Z.c x)) ≤ δ := by
  simp only [c, ← mulVec_sub, P.mean_mulVec]
  exact (Z.shrink _).trans (O.mean_shift hx)

theorem step_square (hn : n ≤ N) (hx : x ∈ P.dom ^ n) (hs : s ∈ P.dom) :
    Z.d s ^ 2 ≤ len (Z.c (x * s) - Z.c x) ^ 2 + 2 * n * ε * O.q s ^ 2 := by
  have p := O.pos
  have e := Z.c_error hn hx (in_power O.unit hs (by omega))
  rw [← sub_sub, len_comm] at e
  have t := (len_diff _ _).trans e
  rw [O.isometry] at t
  have l := mul_le_mul_of_nonneg_left t (len_nn (Z.c s))
  have g : len (Z.c s) ≤ O.q s := Z.shrink _
  have u := mul_le_mul_of_nonneg_left g
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) Z.ep) (show 0 ≤ O.q s from len_nn _))
  unfold d
  linarith only [l, u, sq_nonneg (len (Z.c s) - len (Z.c (x * s) - Z.c x))]

theorem path_average (hn : n ≤ N) (hx : x ∈ P.dom ^ n) :
    Z.d x ^ 2 + P.avg (fun s => Z.d s ^ 2) ≤
      P.avg (fun s => Z.d (x * s) ^ 2) + 2 * n * ε + 2 * (n * A) * δ := by
  let v := fun s => Z.c (x * s) - Z.c x
  have cost : P.avg (fun s => Z.d s ^ 2) ≤ P.avg (fun s => len (v s) ^ 2 + 2 * n * ε * O.q s ^ 2) :=
    P.mono fun s hs => Z.step_square hn hx hs
  rw [P.add, P.mul, show P.avg (fun s => O.q s ^ 2) = 1 from O.energy, mul_one] at cost
  have e : P.avg (fun s => Z.d (x * s) ^ 2) =
      Z.d x ^ 2 + P.avg (fun s => len (v s) ^ 2) + 2 * (Z.c x ⬝ᵥ P.meanVec v) := by
    rw [P.dot_mean, ← P.mul, ← P.const (Z.d x ^ 2), ← P.add, ← P.add]
    apply P.congr
    intro s _
    unfold d
    rw [← len_add_sq]
    simp [v]
  have dp : len (P.meanVec v) ≤ δ := Z.projected_drift (O.pad hx (by omega))
  have t := (abs_le.mp ((dot_le (Z.c x) (P.meanVec v)).trans
    (mul_le_mul (Z.d_bound hn hx) dp (len_nn _) (mul_nonneg (by positivity) O.ap)))).1
  linarith only [t, e, cost]

theorem path_step {t : ℝ} (hn : n ≤ N)
    (room : (D : ℝ) ^ 2 * (t + 2 * n * ε + 2 * (n * A) * δ) ≤ 1) (hd : 0 < D)
    (hx : x ∈ P.dom ^ n) :
    ∃ s ∈ P.dom, Z.d x ^ 2 + t ≤ Z.d (x * s) ^ 2 ∧ Z.d (x * s) ≤ Z.d x + A := by
  obtain ⟨s, hs, e⟩ := P.exists_ge (fun s => Z.d (x * s) ^ 2)
  have f : t + 2 * n * ε + 2 * (n * A) * δ ≤ P.avg (fun s => Z.d s ^ 2) :=
    le_of_mul_le_mul_left (room.trans Z.energy) (by positivity)
  refine ⟨s, hs,?_,?_⟩
  · linarith only [Z.path_average hn hx, e, f]
  have u := len_diff (Z.c (x * s)) (Z.c x)
  rw [Z.c_diff (O.pad hx (by omega)) (O.base hs)] at u
  have a := u.trans (Z.shrink _)
  rw [O.isometry] at a
  exact sub_le_iff_le_add'.mp (a.trans (O.short s hs))

theorem crossing {t r : ℝ} (hn : n ≤ N)
    (room : (D : ℝ) ^ 2 * (t + 2 * n * ε + 2 * (n * A) * δ) ≤ 1) (hd : 0 < D)
    (rp : 0 ≤ r) (cap : r ^ 2 ≤ n * t) :
    ∃ x ∈ P.dom ^ n, r ≤ Z.d x ∧ Z.d x ≤ r + A := by
  have aux (i : ℕ) (hi : i ≤ n) : ∃ x ∈ P.dom ^ i,
      (r ≤ Z.d x ∨ i * t ≤ Z.d x ^ 2) ∧ Z.d x ≤ r + A := by
    induction i with
    | zero =>
      refine ⟨1, one_mem_pow O.unit, Or.inr (by simp [Z.d_one]), ?_⟩
      rw [Z.d_one]
      exact add_nonneg rp O.ap
    | succ i ih =>
      obtain ⟨x, hx, b, c⟩ := ih (by omega)
      by_cases a : r ≤ Z.d x
      · exact ⟨x, O.pad hx (by omega), Or.inl a, c⟩
      obtain ⟨s, hs, l, u⟩ := Z.path_step hn room hd (O.pad hx (by omega))
      refine ⟨x * s, by rw [pow_succ]; exact mul_mem_mul hx hs, Or.inr ?_,?_⟩
      · rw [Nat.cast_succ]
        linarith only [b.resolve_left a, l]
      exact u.trans (add_le_add_left (le_of_not_ge a) _)
  obtain ⟨x, hx, h, b⟩ := aux n le_rfl
  exact ⟨x, hx, h.elim (fun e => e) fun e => le_of_sq_le_sq (cap.trans e) (Z.d_nonneg _), b⟩

end Slice
end BGT.Walks
