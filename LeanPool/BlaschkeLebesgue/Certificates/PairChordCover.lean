/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordGrid
public import LeanPool.BlaschkeLebesgue.Certificates.CompletionBudgetSoundness
public import LeanPool.BlaschkeLebesgue.Certificates.FixedRational
public import LeanPool.BlaschkeLebesgue.Certificates.ParameterCover

/-! Rectangle interpolation compared with the two required affine deficit bounds. -/

@[expose] public noncomputable section

open Set

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ParameterChord ParameterCover

/-- The selected rational branch of the pair target in total-and-fraction coordinates. -/
def planeQ (cap : Bool) (a t : ℚ) : ℚ :=
  (if cap then 427 / 200000 else 133 / 2000 * a - 579 / 200000) - 1093 / 50000 * (a * (1 - t) - a /
    3)

/-- The real counterpart of the selected rational target branch. -/
def plane (cap : Bool) (a t : ℝ) : ℝ :=
  (if cap then 427 / 200000 else 133 / 2000 * a - 579 / 200000) - 1093 / 50000 * (a * (1 - t) - a /
    3)

theorem plane_cast (cap : Bool) (a t : ℚ) : (planeQ cap a t : ℝ) = plane cap a t := by
  cases cap <;> simp [planeQ, plane]

theorem target_le_plane (cap : Bool) (A T : ℝ) :
    CompletionBudget.pairLower (A * (1 - T)) (A * T) ≤ plane cap A T := by
  have h : A * (1 - T) + A * T = A := by ring
  unfold CompletionBudget.pairLower CompletionBudget.averageReal plane
  rw [h]
  cases cap
  · exact sub_le_sub_right (min_le_right _ _) _
  · exact sub_le_sub_right (min_le_left _ _) _

theorem plane_blend (cap : Bool) (al ah tl th u v : ℝ) :
    plane cap (blend u al ah) (blend v tl th) =
    bilinear u v (plane cap al tl) (plane cap al th) (plane cap ah tl) (plane cap ah th) := by
  cases cap <;> simp only [plane, blend, bilinear, ite_true, ite_false, Bool.false_eq_true] <;> ring

/-- The four quadrature corner lower bounds dominate the selected target branch at its corners. -/
def cornersPass (p : ℕ) (cap : Bool) (q : Box) (z : Corners ℤ) : Prop :=
  planeQ cap q.aLo q.bLo ≤ ratValue p z.ll ∧ planeQ cap q.aLo q.bHi ≤ ratValue p z.lh ∧
  planeQ cap q.aHi q.bLo ≤ ratValue p z.hl ∧ planeQ cap q.aHi q.bHi ≤ ratValue p z.hh

instance (p : ℕ) (cap : Bool) (q : Box) (z : Corners ℤ) : Decidable (cornersPass p cap q z) := by
  unfold cornersPass
  infer_instance

theorem plane_le {p : ℕ} {cap : Bool} {q : Box} {z : Corners ℤ} {u v : ℝ}
    (h : cornersPass p cap q z) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    plane cap (blend u q.aLo q.aHi) (blend v q.bLo q.bHi) ≤ interpolated p u v z := by
  have transfer {a t : ℚ} {w : ℤ} (h : planeQ cap a t ≤ ratValue p w) : plane cap a t ≤ value p w
      := by
    simpa only [plane_cast] using le_value h
  rw [plane_blend]
  exact blend_mono hu (blend_mono hv (transfer h.1) (transfer h.2.1))
    (blend_mono hv (transfer h.2.2.1) (transfer h.2.2.2))

/-- The pair target is established on the part of a box in the admissible parameter domain. -/
def Covered (q : Box) : Prop := ∀ {A T : ℝ}, q.Contains A T → 0 ≤ A → A ≤ 2 / 25 → T ∈ Icc 0 1 →
  CompletionBudget.pairLower (A * (1 - T)) (A * T) ≤ Completion.F (A * (1 - T)) (A * T)

theorem covered_zero {q : Box} {cap : Bool} (h : cornersPass 52 cap q zeros) : Covered q := by
  intro A T hm hA hTop hT
  obtain ⟨u, hu, eu⟩ := exists_blend (show A ∈ Icc (q.aLo : ℝ) (q.aHi : ℝ) from ⟨hm.1, hm.2.1⟩)
  obtain ⟨v, hv, ev⟩ := exists_blend hm.2.2
  have hp : plane cap A T ≤ 0 := by
    rw [eu, ev]
    simpa [interpolated, bilinear, blend, zeros, value_zero] using plane_le h hu hv
  apply (target_le_plane cap A T).trans (hp.trans _)
  apply Completion.F_nonneg (mul_nonneg hA (sub_nonneg.mpr hT.2)) (mul_nonneg hA hT.1)
  linarith only [hTop]

theorem covered_checked {q : Box} {p n : ℕ} {cap : Bool} {z : Corners ℤ} (hn : 0 < n)
    (hdom : (0 : ℚ) ≤ q.aLo ∧ q.aHi ≤ 2 / 25 ∧ (0 : ℚ) ≤ q.bLo ∧ q.bHi ≤ 1)
    (hc : ∃ masks : Array ℕ, check p n masks (rational p q.aLo) (rational p q.aHi)
      (rational p q.bLo) (rational p q.bHi) = some z) (h : cornersPass p cap q z) : Covered q := by
  intro A T hm _ _ _
  obtain ⟨masks, hc⟩ := hc
  obtain ⟨u, hu, eu⟩ := exists_blend (show A ∈ Icc (q.aLo : ℝ) (q.aHi : ℝ) from ⟨hm.1, hm.2.1⟩)
  obtain ⟨v, hv, ev⟩ := exists_blend hm.2.2
  have data := check_sound hc hn (rational_contains p q.aLo) (rational_contains p q.aHi)
    (rational_contains p q.bLo) (rational_contains p q.bHi)
    (hm.1.trans hm.2.1) (hm.2.2.1.trans hm.2.2.2) hu hv
    ((Rat.cast_nonneg (K:=ℝ)).2 hdom.1) (by
      have h := (Rat.cast_le (K := ℝ)).2 hdom.2.1
      push_cast at h
      exact h)
    ((Rat.cast_nonneg (K:=ℝ)).2 hdom.2.2.1) (by exact_mod_cast hdom.2.2.2)
  rw [eu, ev]
  exact (target_le_plane cap _ _).trans ((plane_le h hu hv).trans data)

theorem splitA {q : Box} (left : Covered q.leftA) (right : Covered q.rightA) : Covered q := by
  intro A T hm ha hb ht
  rcases le_total A (q.aMid : ℝ) with h | h
  · exact left ⟨hm.1, h, hm.2.2⟩ ha hb ht
  · exact right ⟨h, hm.2.1, hm.2.2⟩ ha hb ht

theorem splitT {q : Box} (left : Covered q.leftB) (right : Covered q.rightB) : Covered q := by
  intro A T hm ha hb ht
  rcases le_total T (q.bMid : ℝ) with h | h
  · exact left ⟨hm.1, hm.2.1, hm.2.2.1, h⟩ ha hb ht
  · exact right ⟨hm.1, hm.2.1, h, hm.2.2.2⟩ ha hb ht

/-- The rational total deficit where the two affine branches of the average bound meet. -/
def kink : ℚ := 503 / 6650

theorem sufficient (left : Covered ⟨0, kink, 0, 1⟩) (right : Covered ⟨kink, 2 / 25, 0, 1⟩)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 2 / 25) :
    CompletionBudget.pairLower a b ≤ Completion.F a b := by
  let A := a + b
  have hA : 0 ≤ A := add_nonneg ha hb
  obtain ⟨t, ht, hea, heb⟩ : ∃ t ∈ Icc (0 : ℝ) 1, A * (1 - t) = a ∧ A * t = b := by
    rcases eq_or_lt_of_le hA with hz | hz
    · refine ⟨0, by norm_num, ?_, ?_⟩ <;> dsimp [A] at * <;> linarith
    · refine ⟨b / A, ⟨div_nonneg hb hz.le, (div_le_one hz).2 (by dsimp [A]; linarith)⟩, ?_, ?_⟩
      · field_simp [hz.ne']
        dsimp [A]
        ring
      · field_simp [hz.ne']
  have bound : CompletionBudget.pairLower (A * (1 - t)) (A * t) ≤ Completion.F (A * (1 - t)) (A *
    t) := by
    rcases le_total A (kink : ℝ) with h | h
    · exact left ⟨by simpa using hA, h, by simpa using ht.1, by simpa using ht.2⟩ hA hab ht
    · exact right ⟨h, by change A ≤ ((2 / 25 : ℚ) : ℝ); push_cast; exact hab, by simpa using ht.1,
      by
      simpa using ht.2⟩ hA hab ht
  simpa only [hea, heb] using bound

end BlaschkeLebesgue.Certificates.PairChord
