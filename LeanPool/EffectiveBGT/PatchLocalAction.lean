/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchCyclicLayer

/-! From the constant-power project, LocalAction.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular.Layer
variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {R : Regular L A K}
  {a b c t δ B : ℝ} {x y : G} {P T : Set G} {i j : ℤ}
  (D : R.Layer P T δ c B)
include D

open Classical in
theorem member (hi : 2 * D.cost i ≤ c) : D.p i ∈ L.power A 4 :=
  (D.power_data hi).1.1.1.1

open Classical in
theorem join4 {x y : G} (hx : x ∈ R.inner c) (hy : y ∈ R.inner c) :
    L.total x y ∈ L.power A 4 :=
  (twice D.h hx hy le_rfl (by linarith [D.cap])).1.1

open Classical in
theorem sign_add {s : ℤ} (hs : s = 1 ∨ s = -1) (hj : 2 * D.cost j ≤ c) :
    L.total (D.p s) (D.p j) = D.p (s + j) := by
  rcases hs with rfl|rfl
  · rw [p_one, add_comm]
    cases j with
    | ofNat n => exact (zpower_nat_step _ _ _).symm
    | negSucc n =>
      have h : 2 * D.cost (-(n : ℤ)) ≤ c := by
        rw [Int.negSucc_eq, ← Int.natCast_succ, cost_neg, cost, Int.cast_natCast, Nat.cast_succ,
          abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] at hj
        rw [cost_neg, cost, Int.cast_natCast, abs_of_nonneg (by positivity)]
        linarith [D.pos]
      rw [show Int.negSucc n = -(n : ℤ) - 1 by omega, show - (n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
      change L.total D.u (L.zpower D.u _) = _
      rw [zpower_neg_step]
      change L.total D.u (L.total (L.inv D.u) (D.p (-(n : ℤ)))) = _
      rw [← near_assoc D.h D.gen.1.1.1
        (inverse_power D.h D.gen.1.1.1 (by decide)) (D.member h),
        L.total_eq (L.rightInv _), L.total_eq (L.left _)]
  rw [p_neg_one]
  by_cases z : j ≤ 0
  · obtain ⟨n, e⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    rw [e, show - 1+ -(n : ℤ) = -(n : ℤ) - 1 by omega]
    exact (zpower_neg_step _ _ _).symm
  obtain ⟨n, e⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  have h : 2 * D.cost n ≤ c := by
    rw [e, ← Int.natCast_succ, cost, Int.cast_natCast, Nat.cast_succ,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] at hj
    rw [cost, Int.cast_natCast, abs_of_nonneg (by positivity)]
    linarith [D.pos]
  rw [e, show - 1 + ((n : ℤ) + 1) = n by omega]
  change L.total (L.inv D.u) (L.zpower D.u _) = _
  rw [zpower_nat_step]
  change L.total (L.inv D.u) (L.total D.u (D.p n)) = _
  rw [← near_assoc D.h (inverse_power D.h D.gen.1.1.1 (by decide))
    D.gen.1.1.1 (D.member h), L.total_eq (L.leftInv _), L.total_eq (L.left _)]

open Classical in
theorem plus (h : 2 * (D.cost i + D.cost j) ≤ c) :
    L.total (D.p i) (D.p j) = D.p (i + j) := by
  induction i using D.induction with
  | z => rw [p_zero, zero_add, L.total_eq (L.left _)]
  | step s n sign eq p ih =>
    have hn : 2 * (D.cost n + D.cost j) ≤ c := by linarith [D.pos]
    rw [p, near_assoc D.h (D.signed sign).1.1.1.1 (D.member (by linarith [D.nn j]))
      (D.member (by linarith [D.nn n])), ih hn, D.sign_add sign (by linarith [D.sum n j]),
          add_assoc]

open Classical in
theorem back (h : 4 * D.cost i ≤ c) : L.total (D.p (-i)) (D.p i) = L.e := by
  rw [D.plus (by rw [cost_neg]; linarith), neg_add_cancel, p_zero]

open Classical in
theorem act_zero (x : G) : D.act 0 x = x := by
  rw [act, neg_zero, p_zero, L.total_eq (L.left _), L.total_eq (L.right _)]

open Classical in
theorem first (hi : D.cost i ≤ a) (hx : x ∈ R.inner a) (hc : 10 * a ≤ c) :
    L.total (D.p i) x ∈ R.inner (6 * a) :=
  twice D.h (D.power_small (by linarith [D.nn i])) hx (by linarith) (by linarith [D.cap])

open Classical in
theorem act_mem (hi : D.cost i ≤ a) (hx : x ∈ R.part T a) (hc : 16 * a ≤ c) :
    D.act i x ∈ R.part T (16 * a) := by
  have ap := (D.nn _).trans hi
  have v := D.first hi hx.1 (by linarith)
  have f : D.act i x ∈ R.inner (16 * a) :=
    twice D.h v (D.power_small (by rw [cost_neg]; linarith)) (by rw [cost_neg]; linarith)
      (by linarith [D.cap])
  have xc := R.mono (by linarith : a ≤ c) hx.1
  obtain ⟨px, zx⟩ := (D.ker xc).mp hx.2
  obtain ⟨u, eu⟩ := D.power_data (i := i) (by linarith)
  obtain ⟨w, ew⟩ := D.power_data (i := -i) (by rw [cost_neg]; linarith)
  have vc := R.mono (by linarith : 6 * a ≤ c) v
  obtain ⟨m, e⟩ := D.add u ⟨xc, px⟩ vc
  obtain ⟨p, q⟩ := D.add ⟨vc, m⟩ w (R.mono hc f)
  refine ⟨f, (D.ker (R.mono hc f)).mpr ⟨p,?_⟩⟩
  rw [act, q, e, zx, eu, ew, add_zero, add_neg_cancel]

open Classical in
theorem act_plus (hi : D.cost i ≤ a) (hj : D.cost j ≤ a)
    (hx : x ∈ R.inner a) (hc : 16 * a ≤ c) :
    D.act (i + j) x = D.act i (D.act j x) := by
  have ap := (D.nn _).trans hi
  have u := (D.power_data (i := i) (by linarith)).1.1
  have v := (D.power_data (i := j) (by linarith)).1.1
  have w := (D.power_data (i := -j) (by rw [cost_neg]; linarith)).1.1
  have z := (D.power_data (i := -i) (by rw [cost_neg]; linarith)).1.1
  have y := R.mono (by linarith : 6 * a ≤ c) (D.first hj hx (by linarith))
  rw [act, neg_add_rev, ← D.plus (by linarith), ← D.plus (by rw [cost_neg, cost_neg]; linarith),
    near_assoc D.h u.1.1 v.1.1 hx.1.1, ← near_assoc D.h (D.join4 u y) w.1.1 z.1.1,
    near_assoc D.h u.1.1 y.1.1 w.1.1]
  rfl

open Classical in
theorem act_mul (hi : D.cost i ≤ a) (hx : x ∈ R.part T a) (hy : y ∈ R.part T a)
    (hc : 16 * a ≤ c) : D.act i (L.total x y) = L.total (D.act i x) (D.act i y) := by
  have ap := (D.nn _).trans hi
  have u := D.member (i := i) (by linarith)
  have w := D.member (i := -i) (by rw [cost_neg]; linarith)
  have z := (D.first hi hx.1 (by linarith)).1.1
  have l := (D.first hi hy.1 (by linarith)).1.1
  have f := (D.act_mem hi hx hc).1.1.1
  rw [act, ← near_assoc D.h u hx.1.1.1 hy.1.1.1]
  unfold act at f ⊢
  rw [← near_assoc D.h f l w, near_assoc D.h z w l,
    ← near_assoc D.h w u hy.1.1.1, D.back (by linarith), L.total_eq (L.left _)]

end BGT.Local.Paths.Regular.Layer
