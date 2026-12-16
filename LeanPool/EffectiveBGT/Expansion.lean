/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Tower

/-! # Expansion in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

open Classical in
theorem split_val (C : Chart L) (x y : List G) (le : weightSum C.d x + weightSum C.d y ≤ 1) :
    L.val (x++y) = L.total (L.val x) (L.val y) := (L.total_eq (C.split x y le)).symm

namespace Direction
variable (U : C.Direction)

open Classical in
theorem kernel_lift {x y : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000)
    (e : U.pi x = U.pi y) :
    ∃ k : ℤ, C.bill U.u k ≤ 3 * (C.d x + C.d y) ∧ L.total x (L.zpower U.u k) = y := by
  obtain ⟨k, bk, m⟩ := (U.pi_eq hx hy).mp e
  exact ⟨k, U.related_cost (hx.trans (by norm_num)) (hy.trans (by norm_num))
    (bk.trans (by norm_num)) m, m⟩

open Classical in
theorem unique_power {k l : ℤ} (hk : C.bill U.u k ≤ 1 / 10) (hl : C.bill U.u l ≤ 1 / 10)
    (e : L.zpower U.u k = L.zpower U.u l) : k = l := by
  have b := C.power_dist hk hl
  rw [e, dist, L.total_eq (L.leftInv _), C.unit] at b
  by_contra ne
  linarith only [b, C.bill_ge (show - k + l ≠ 0 by omega) U.u, U.pos]

open Classical in
theorem split_ordered {g : Fin r → U.Q} {m : Fin r → ℝ}
    (gen : ∀ i, U.nextChart.d (g i) ≤ m i) (n : Fin (r + 1) → ℤ)
    (le : expCost (snoc m (C.d U.u)) n ≤ 1 / 1000000) :
    let x := L.val (L.sequence (fun i => U.rep (g i)) (initVec n))
    let z := L.val (L.sequence (U.liftGen g) n)
    L.mul x (L.zpower U.u (n (Fin.last r))) z ∧ U.pi z =
      U.quotient.val (U.quotient.sequence g (initVec n)) ∧
    expCost m (initVec n) ≤ 1 / 1000000 ∧ C.bill U.u (n (Fin.last r)) ≤ 1 / 10 := by
  let w := L.sequence (fun i => U.rep (g i)) (initVec n)
  let k := n (Fin.last r)
  have sw : weightSum C.d w ≤ expCost m (initVec n) :=
    C.sequence_cost (fun i => (U.lift_length g i).trans (gen i)) _
  rw [expCost_succ, initVec_snoc] at le
  simp only [snoc, Fin.snoc_last] at le
  change expCost m (initVec n) + C.bill U.u k ≤ _ at le
  have p := weightSum_nn C.nn w
  have q := C.bill_nn U.u k
  have b : weightSum C.d w + weightSum C.d (L.block U.u k) ≤ 1 := by
    rw [cost_block]; linarith
  have h := C.split w _ b
  dsimp only
  rw [U.sequence_snoc]
  refine ⟨h,?_, by linarith, by linarith⟩
  have x := C.short w (by linarith)
  change U.pi (L.val (w ++ L.block U.u k)) = _
  rw [C.split_val w _ b]
  have same : U.pi (L.total (L.val w) (L.zpower U.u k)) = U.pi (L.val w) := by
    have d := C.power_le (by linarith : C.bill U.u k ≤ 1)
    have f := C.total_le (x := L.val w) (y := L.zpower U.u k) (by linarith)
    exact ((U.pi_eq (by linarith : C.d (L.val w) ≤ 1 / 10000)
      (by linarith : C.d (L.total (L.val w) (L.zpower U.u k)) ≤ 1 / 10000)).mpr
      ⟨k, by linarith, rfl⟩).symm
  exact same.trans (U.pi_sequence g _ (by change weightSum C.d w ≤ _; linarith))

end Direction

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem empty_blocks {α β : Type} (l : List α) : (l.flatMap (fun _ => ([] : List β))) = [] := by
  induction l <;> simp_all

open Classical in
theorem expand (T : Tower δ C g m S) (k : ℕ) (x : G)
    (mem : S k x) (le : growth r * C.d x ≤ 1 / 1000000) :
    ∃ n : Fin r → ℤ, expCost m n ≤ growth r * C.d x ∧
      (∀ i, i.val < k → n i = 0) ∧ L.val (L.sequence g n) = x := by
  by_cases z : x = L.e
  · subst x
    refine ⟨0,?_, fun _ _ => rfl,?_⟩
    · simp [expCost, C.unit]
    rw [sequence_eq]
    simp [block, val, empty_blocks]
  induction T with
  | stop => exact (z mem).elim
  | @step G L C U small r g m S prev ih =>
    rw [Direction.pull] at mem
    have kr : k ≤ r := by split at mem <;> first | assumption | contradiction
    rw [ite_eq_left kr] at mem
    let B := growth (r + 1) * C.d x
    have nx := C.nn x
    have base := mul_nonneg (growth_pos r).le nx
    have xle : C.d x ≤ B / 10000000000 := by
      unfold B
      rw [growth_succ]
      linarith only [le_mul_of_one_le_left nx (growth_one r)]
    have xb : B ≤ 1 / 1000000 := le
    have hx : C.d x ≤ 1 / 10000 := by linarith
    have b : growth r * U.nextChart.d (U.pi x) ≤ B / 30 := by
      unfold B
      rw [growth_succ]
      change growth r * U.norm (U.pi x) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (U.norm_pi hx) (growth_pos r).le, base]
    have aux : ∃ n : Fin r → ℤ, expCost m n ≤ B / 30 ∧
        (∀ i, i.val < k → n i = 0) ∧ U.quotient.val (U.quotient.sequence g n) = U.pi x := by
      by_cases ze : U.pi x = U.quotient.e
      · refine ⟨0,?_, fun _ _ => rfl,?_⟩
        · simp [expCost]; linarith
        rw [ze, sequence_eq]
        simp [block, val, empty_blocks]
      obtain ⟨n, bn, p, q⟩ := ih (U.pi x) mem (by linarith) ze
      exact ⟨n, bn.trans b, p, q⟩
    obtain ⟨n, bn, p, q⟩ := aux
    let w := L.sequence (fun i => U.rep (g i)) n
    have sw : weightSum C.d w ≤ expCost m n :=
      C.sequence_cost (fun i => (U.lift_length g i).trans (prev.gen i)) _
    have wy := C.short w (by linarith)
    have e : U.pi (L.val w) = U.pi x :=
      (U.pi_sequence g n (show weightSum C.d w ≤ _ by linarith)).trans q
    obtain ⟨j, bj, mj⟩ := U.kernel_lift (by linarith) hx e
    refine ⟨snoc n j,?_,?_,?_⟩
    · rw [expCost_succ, initVec_snoc, initVec_snoc]
      simp only [snoc, Fin.snoc_last]
      change expCost m n + C.bill U.u j ≤ B
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · intro h
        rw [Fin.val_last] at h
        omega
      intro hi
      simp only [snoc, Fin.snoc_castSucc]
      exact p u hi
    rw [U.sequence_snoc, initVec_snoc]
    simp only [snoc, Fin.snoc_last]
    exact (C.split_val w (L.block U.u j) (by rw [cost_block]; linarith)).trans mj

open Classical in
theorem proper (T : Tower δ C g m S) (n l : Fin r → ℤ)
    (hn : expCost m n ≤ 1 / 1000000) (hl : expCost m l ≤ 1 / 1000000)
    (e : L.val (L.sequence g n) = L.val (L.sequence g l)) : n = l := by
  induction T with
  | stop => exact Subsingleton.elim _ _
  | @step G L C U small r g m S prev ih =>
    obtain ⟨p, a, b, c⟩ := U.split_ordered prev.gen n hn
    obtain ⟨q, d, f, h⟩ := U.split_ordered prev.gen l hl
    have eq := ih (initVec n) (initVec l) b f (a.symm.trans ((congrArg U.pi e).trans d))
    rw [eq, e] at p
    have last := U.unique_power c h (C.cancel.1 _ trivial _ trivial _ trivial _ trivial p q)
    funext i
    exact Fin.lastCases last (fun j => congrFun eq j) i

end Tower
end BGT.Local.Chart
