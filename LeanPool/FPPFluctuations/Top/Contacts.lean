/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Top.Curves
import LeanPool.FPPFluctuations.Top.LatticeCount
import LeanPool.FPPFluctuations.Top.Separation
import LeanPool.FPPFluctuations.Top.StripArms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diameter and cardinality of a contact window

The two estimates are the assertions of Lemma `top` in the pinned manuscript.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Strip

private theorem top_contact_paths {m M h c R : ℝ} (Fr : Frame m M) {p : ℤ × ℤ}
    (hh : 1 ≤ h) (hhR : h < R) (hp : Fr.IsContact h c p) :
    ∃ u ∈ terminal Fr.n, ∃ P : Fin 3 → Set (Pt 1),
      (∀ i, IsPathConnected (P i)) ∧ (∀ i, P i ⊆ strip Fr.n) ∧
      pt 0 Fr.a ∈ P 0 ∧ pt 0 Fr.b ∈ P 1 ∧ u ∈ P 2 ∧
      (∀ i, (P i ∩ ball (label p) R).Nonempty) ∧
      (∀ x ∈ P 0, Fr.IsTypeA c x) ∧ (∀ x ∈ P 1, ¬ Fr.IsTypeA c x) ∧
      (∀ i ≠ 2, ∀ x ∈ P i,
        Fr.D c x ≤ Fr.D c (label p) + (2 * M + 2) * h - m * dist (label p) x) ∧
      (∀ x ∈ P 2, Fr.D c (label p) + m * dist (label p) x - (2 * M + 2) * h ≤ Fr.D c x) := by
  obtain ⟨w, hw, hwp, hAw⟩ := hp.2.2.1
  obtain ⟨z, hz, hzp, hBz⟩ := hp.2.2.2
  obtain ⟨A, hA, hAS, ha, hwA, hAp⟩ := top_exists_prefix_A Fr hh hp.1 hw hwp hAw
  obtain ⟨B, hB, hBS, hb, hzB, hBp⟩ := top_exists_prefix_B Fr hh hp.1 hz hzp hBz
  obtain ⟨u, hu, T, hT, hTS, hpT, huT, hTp⟩ := top_exists_tail Fr hh hp
  refine ⟨u, hu, ![A, B, T], ?_, ?_, ha, hb, huT, ?_,
    fun x hx => (hAp x hx).1, fun x hx => (hBp x hx).1, ?_, hTp⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hT
  · intro i
    fin_cases i
    · exact hAS
    · exact hBS
    · exact hTS
  · intro i
    fin_cases i
    · exact ⟨w, hwA, mem_ball.mpr (hwp.trans_lt hhR)⟩
    · exact ⟨z, hzB, mem_ball.mpr (hzp.trans_lt hhR)⟩
    · exact ⟨label p, hpT, mem_ball_self ((zero_le_one.trans hh).trans_lt hhR)⟩
  · intro i hi
    fin_cases i
    · exact fun x hx => (hAp x hx).2
    · exact fun x hx => (hBp x hx).2
    · exact (hi rfl).elim

private theorem top_abs_arrival_sub_le {m M : ℝ} (Fr : Frame m M) (c : ℝ) {x y : Pt 1}
    (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    |Fr.D c x - Fr.D c y| ≤ M * dist x y := by
  have hxy := Fr.D_le_add c hx hy
  have hyx := Fr.D_le_add c hy hx
  have hdxy : Fr.d x y ≤ M * dist x y := stripDist_le_mul_dist Fr.bounds hx hy
  have hdyx : Fr.d y x ≤ M * dist x y := by
    rw [dist_comm]
    exact stripDist_le_mul_dist Fr.bounds hy hx
  exact abs_le.mpr ⟨by linarith only [hyx, hdxy], by linarith only [hxy, hdyx]⟩

private theorem top_contact_contradiction {m M h c R e : ℝ} (Fr : Frame m M) {p q : ℤ × ℤ}
    (hh : 1 ≤ h) (hp : Fr.IsContact h c p) (hq : Fr.IsContact h c q)
    (hhR : h < R)
    (he : |Fr.D c (label p) - Fr.D c (label q)| = e)
    (hmeet : 2 * ((2 * M + 2) * h) + e < m * R)
    (hdisks : 2 * R < dist (label p) (label q))
    (hfar : (2 * M + 2) * h + e + M * R < m * (dist (label p) (label q) - R)) : False := by
  let D := Fr.D c
  obtain ⟨u, hu, P, hP, hPS, hPa, hPb, hPu, hPp, hPA, hPB, hPin, hPout⟩ :=
    top_contact_paths Fr hh hhR hp
  obtain ⟨v, hv, Q, hQ, hQS, hQa, hQb, hQv, hQq, hQA, hQB, hQin, hQout⟩ :=
    top_contact_paths Fr hh hhR hq
  have hR : 0 < R := (zero_le_one.trans hh).trans_lt hhR
  have hm := Fr.bounds.pos
  have hM := Fr.bounds.upper_pos.le
  have hsepP (i : Fin 3) : Disjoint (P i) (closedBall (label q) R) := by
    refine top_disjoint_closedBall_of_arrival_bounds (D := D) hm.le hM he.le hfar
      (fun x hx => top_abs_arrival_sub_le Fr c (hPS i hx) hq.1) ?_
    intro x hx
    by_cases hi : i = 2
    · subst i
      exact Or.inr (hPout x hx)
    · exact Or.inl (hPin i hi x hx)
  have he' : |D (label q) - D (label p)| ≤ e :=
    (abs_sub_comm _ _).le.trans he.le
  have hsepQ (i : Fin 3) : Disjoint (Q i) (closedBall (label p) R) := by
    refine top_disjoint_closedBall_of_arrival_bounds (D := D) hm.le hM he'
      (by rwa [dist_comm]) (fun x hx => top_abs_arrival_sub_le Fr c (hQS i hx) hp.1) ?_
    intro x hx
    by_cases hi : i = 2
    · subst i
      exact Or.inr (hQout x hx)
    · exact Or.inl (hQin i hi x hx)
  have hAB {x : Pt 1} (hA : x ∈ P 0 ∪ Q 0) (hB : x ∈ P 1 ∪ Q 1) : False :=
    (hB.elim (hPB x) (hQB x)) (hA.elim (hPA x) (hQA x))
  have hzero (y : Pt 1) : |D y - D y| ≤ e := by
    rw [sub_self, abs_zero, ← he]
    exact abs_nonneg _
  have hmix {i : Fin 3} (hi : i ≠ 2) {x : Pt 1}
      (hin : x ∈ P i ∪ Q i) (hout : x ∈ P 2 ∪ Q 2) :
      x ∈ ball (label p) R ∪ ball (label q) R := by
    rcases hin with hin | hin <;> rcases hout with hout | hout
    · exact Or.inl (top_mem_ball_of_opposite_bounds hm (hzero (label p)) hmeet (hPin i hi x hin)
        (hPout x hout))
    · exact Or.inr (top_mem_ball_of_opposite_bounds hm he.le hmeet (hPin i hi x hin)
        (hQout x hout))
    · exact Or.inl (top_mem_ball_of_opposite_bounds hm he' hmeet (hQin i hi x hin)
        (hPout x hout))
    · exact Or.inr (top_mem_ball_of_opposite_bounds hm (hzero (label q)) hmeet (hQin i hi x hin)
        (hQout x hout))
  have hsep ⦃i j : Fin 3⦄ (hij : i ≠ j) ⦃x : Pt 1⦄
      (hi : x ∈ P i ∪ Q i) (hj : x ∈ P j ∪ Q j) :
      x ∈ ball (label p) R ∪ ball (label q) R := by
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact (hAB hi hj).elim | exact (hAB hj hi).elim |
      exact hmix hij hi hj | exact hmix (Ne.symm hij) hj hi
  exact top_not_three_strip_arms Fr.lt (zero_le_one.trans Fr.one_le_n) hR hp.1 hq.1
    (closedBall_disjoint_closedBall (by linarith only [hdisks])) hP hQ
    (fun i => union_subset (hPS i) (hQS i)) hPa hQa hPb hQb hu hv hPu hQv
    hPp hQq hsepP hsepQ hsep

/-- Eq. `diam` (Lemma `top`): any two contacts `p, q` at `h, c` satisfy
`|p − q| ≤ C (h + |D(p) − D(q)|)`. -/
theorem dist_label_le_of_isContact (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ Fr : Frame m M,
    ∀ h c : ℝ, 1 ≤ h → ∀ p q : ℤ × ℤ, Fr.IsContact h c p → Fr.IsContact h c q →
      dist (label p) (label q) ≤ C * (h + |Fr.D c (label p) - Fr.D c (label q)|) := by
  by_cases hm : 0 < m
  swap
  · exact ⟨1, zero_lt_one, fun Fr => (hm Fr.bounds.pos).elim⟩
  by_cases hM : 0 < M
  swap
  · exact ⟨1, zero_lt_one, fun Fr => (hM Fr.bounds.upper_pos).elim⟩
  let L : ℝ := 2 * M + 2
  let A : ℝ := (2 * L + 1) / m + 1
  let C : ℝ := 3 * A + (L + 1 + M * A) / m
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 1 < A := by dsimp [A]; exact lt_add_of_pos_left _ (div_pos (by positivity) hm)
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hC : 3 * A < C := lt_add_of_pos_right _ (div_pos (by positivity) hm)
  refine ⟨C, (by positivity : 0 < 3 * A).trans hC, ?_⟩
  intro Fr h c hh p q hp hq
  let e := |Fr.D c (label p) - Fr.D c (label q)|
  let s := h + e
  let R := A * s
  have he : 0 ≤ e := abs_nonneg _
  have hs : 0 < s := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hh) he
  have hs_h : h ≤ s := le_add_of_nonneg_right he
  have hs_e : e ≤ s := le_add_of_nonneg_left (zero_le_one.trans hh)
  have hR : s < R := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hA hs
  have hLh : L * h ≤ L * s := mul_le_mul_of_nonneg_left hs_h hL.le
  have hmA : m * A = 2 * L + 1 + m := by
    dsimp [A]
    field_simp
  have hmC : m * C = 3 * (m * A) + (L + 1 + M * A) := by
    change m * (3 * A + (L + 1 + M * A) / m) = _
    field_simp
  apply le_of_not_gt
  intro hfar
  change C * s < dist (label p) (label q) at hfar
  have hmeet : 2 * (L * h) + e < m * R := by
    have hms : 0 < m * s := mul_pos hm hs
    rw [show m * R = (2 * L + 1 + m) * s from by rw [← hmA]; exact (mul_assoc _ _ _).symm]
    linarith only [hLh, hs_e, hms]
  have hdist : 2 * R < dist (label p) (label q) := by
    have h₃ : 3 * R < C * s := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hC hs
    linarith only [h₃, hfar, hR, hs]
  have hfar' : L * h + e + M * R < m * (dist (label p) (label q) - R) := by
    have hmR : 0 < m * R := mul_pos hm (hs.trans hR)
    have hmd := mul_lt_mul_of_pos_left hfar hm
    have hmul : m * (C * s) = 3 * (m * R) + L * s + s + M * R := by
      rw [← mul_assoc, hmC]
      dsimp only [R]
      ring
    rw [hmul] at hmd
    rw [mul_sub]
    linarith only [hmd, hLh, hs_e, hmR]
  exact top_contact_contradiction Fr hh hp hq (hs_h.trans_lt hR) rfl hmeet hdist hfar'

/-- Lemma `top`, second assertion: at most `C (1 + h + l)²` contacts have arrival times in any
interval of length `l` (the interval may depend on the realization: it is universally
quantified after the frame). -/
theorem ncard_contacts_window_le (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ Fr : Frame m M,
    ∀ h c : ℝ, 1 ≤ h → ∀ t l : ℝ, 0 ≤ l →
      {p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}.Finite ∧
      (({p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}.ncard : ℕ) : ℝ) ≤
        C * (1 + h + l) ^ 2 := by
  obtain ⟨C, hC, hdiam⟩ := dist_label_le_of_isContact m M
  refine ⟨(2 * C + 3) ^ 2, by positivity, ?_⟩
  intro Fr h c hh t l hl
  let W := {p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}
  change W.Finite ∧ (W.ncard : ℝ) ≤ _
  by_cases hW : W.Nonempty
  · obtain ⟨p, hp⟩ := hW
    have hh₀ : 0 ≤ h := zero_le_one.trans hh
    have hR : 0 ≤ C * (h + l) := by positivity
    obtain ⟨hfin, hcount⟩ := top_ncard_le_of_dist_label_le hR (p := p) (S := W) (by
      intro q hq
      have hqt : Fr.D c (label q) ∈ Icc t (t + l) := hq.2
      have hpt : Fr.D c (label p) ∈ Icc t (t + l) := hp.2
      have hqp : |Fr.D c (label q) - Fr.D c (label p)| ≤ l :=
        abs_le.mpr ⟨by linarith only [hqt.1, hpt.2], by linarith only [hqt.2, hpt.1]⟩
      exact (hdiam Fr h c hh q p hq.1 hp.1).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hqp h) hC.le))
    refine ⟨hfin, hcount.trans ?_⟩
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hC, hh₀, hl]
  · have hEmpty : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
    rw [hEmpty, Set.ncard_empty, Nat.cast_zero]
    exact ⟨finite_empty, by positivity⟩

end FPPFluctuations.Strip
