/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition

/-! Iteration of the interval shortening in pl:3129–3133. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal

/-- The gap to the next site, with an unused zero gap at the last site. -/
@[expose] def gaussSiteGap {r : ℕ} (y : Fin (r + 1) → ℤ) (i : Fin (r + 1)) : ℤ :=
  if h : i.val + 1 < r + 1 then y ⟨i.val + 1, h⟩ - y i else 0

private theorem gaussSiteGap_move {r : ℕ} (y : Fin (r + 1) → ℤ)
    (i b : Fin (r + 1)) (hb : b.val + 1 < r + 1) (d : ℤ) :
    gaussSiteGap (fun a => if a ≤ b then y a + d else y a) i =
      if i = b then gaussSiteGap y i - d else gaussSiteGap y i := by
  by_cases hi : i.val + 1 < r + 1
  · simp only [gaussSiteGap, dite_eq_left hi]
    rcases lt_trichotomy i b with h | rfl | h
    · have h' : (⟨i.val + 1, hi⟩ : Fin (r + 1)) ≤ b := by
        change i.val + 1 ≤ b.val
        exact h
      rw [ite_eq_left h', ite_eq_left h.le, ite_eq_right h.ne]
      omega
    · have h' : ¬ (⟨i.val + 1, hi⟩ : Fin (r + 1)) ≤ i := by
        change ¬ i.val + 1 ≤ i.val
        omega
      rw [ite_eq_right h', ite_eq_left le_rfl, ite_eq_left rfl]
      omega
    · have h' : ¬ (⟨i.val + 1, hi⟩ : Fin (r + 1)) ≤ b := by
        change ¬ i.val + 1 ≤ b.val
        have hb : b.val < i.val := h
        omega
      rw [ite_eq_right h', ite_eq_right (not_le_of_gt h), ite_eq_right h.ne']
  · have hne : i ≠ b := fun he => hi (he ▸ hb)
    simp only [gaussSiteGap, dite_eq_right hi, ite_eq_right hne]

private theorem gauss_strictMono_of_gaps {r : ℕ} {y : Fin (r + 1) → ℤ}
    (h : ∀ i : Fin (r + 1), i.val + 1 < r + 1 → 0 < gaussSiteGap y i) :
    StrictMono y := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hi : i.castSucc.val + 1 < r + 1 := i.succ.isLt
  have hp := h i.castSucc hi
  rw [gaussSiteGap, dite_eq_left hi] at hp
  exact sub_pos.mp hp

/-- A bound on every gap bounds the diameter of the sites by the number of gaps times that bound. -/
theorem gauss_span_le {r : ℕ} (y : Fin (r + 1) → ℤ) {S : ℝ}
    (h : ∀ i : Fin (r + 1), i.val + 1 < r + 1 → (gaussSiteGap y i : ℝ) ≤ S) :
    (y (Fin.last r) : ℝ) - y 0 ≤ (r : ℝ) * S := by
  suffices hi : ∀ i : Fin (r + 1), (y i : ℝ) - y 0 ≤ (i.val : ℝ) * S from hi (Fin.last r)
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hi : i.castSucc.val + 1 < r + 1 := i.succ.isLt
    have hb := h i.castSucc hi
    rw [gaussSiteGap, dite_eq_left hi, Int.cast_sub] at hb
    change (y i.succ : ℝ) - y i.castSucc ≤ S at hb
    change (y i.succ : ℝ) - y 0 ≤ ((i.val + 1 : ℕ) : ℝ) * S
    push_cast
    change (y i.castSucc : ℝ) - y 0 ≤ (i.val : ℝ) * S at ih
    linarith only [hb, ih]

/-- Shortening all the gaps preserves the window and adds variance exactly in proportion to the
length removed from each gap. The cost is bounded by the initial span divided by the move length. -/
theorem gauss_shorten_sites (P : Measure (Config 1)) {r : ℕ} (G : Config 1 → ℤ → ℝ)
    (u : Fin (r + 1) → ℝ) (A S E : ℝ) (hS : 0 < S) (hE : 0 ≤ E)
    (d : ℤ) (hd : 0 < d) (τ : ℝ≥0)
    (v : Fin (r + 1) → ℝ≥0) (b : ℝ)
    (hmove : ∀ y : Fin (r + 1) → ℤ, StrictMono y →
      (∀ i, |(y i : ℝ)| ≤ A) → ∀ w : Fin (r + 1) → ℝ≥0, (∀ i, b ≤ (w i : ℝ)) →
      ∀ i : Fin (r + 1), i.val + 1 < r + 1 →
      S + d ≤ (gaussSiteGap y i : ℝ) →
      |noisyMin P G (fun a => if a ≤ i then y a + d else y a) u
        (fun a => if a = i then w a + τ else w a) - noisyMin P G y u w| ≤ E)
    (y : Fin (r + 1) → ℤ) (hy : ∀ i, |(y i : ℝ)| ≤ A)
    (hs : ∀ i : Fin (r + 1), i.val + 1 < r + 1 → S ≤ (gaussSiteGap y i : ℝ))
    (hv : ∀ i, b ≤ (v i : ℝ)) :
    ∃ (z : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℕ),
      StrictMono z ∧ (∀ i, |(z i : ℝ)| ≤ A) ∧
      (∀ i : Fin (r + 1), i.val + 1 < r + 1 →
        S ≤ (gaussSiteGap z i : ℝ) ∧ (gaussSiteGap z i : ℝ) < S + d) ∧
      (∀ i : Fin (r + 1), gaussSiteGap z i + (c i : ℤ) * d = gaussSiteGap y i) ∧
      |noisyMin P G z u (fun i => v i + (c i : ℝ≥0) * τ) - noisyMin P G y u v| ≤
        ((y (Fin.last r) : ℝ) - y 0) / d * E := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let span (z : Fin (r + 1) → ℤ) := (z (Fin.last r) - z 0).toNat
  suffices H : ∀ n : ℕ, ∀ y, span y = n →
      (∀ i, |(y i : ℝ)| ≤ A) →
      (∀ i : Fin (r + 1), i.val + 1 < r + 1 → S ≤ (gaussSiteGap y i : ℝ)) →
      ∀ v : Fin (r + 1) → ℝ≥0, (∀ i, b ≤ (v i : ℝ)) →
      ∃ (z : Fin (r + 1) → ℤ) (c : Fin (r + 1) → ℕ),
        StrictMono z ∧ (∀ i, |(z i : ℝ)| ≤ A) ∧
        (∀ i : Fin (r + 1), i.val + 1 < r + 1 →
          S ≤ (gaussSiteGap z i : ℝ) ∧ (gaussSiteGap z i : ℝ) < S + d) ∧
        (∀ i : Fin (r + 1), gaussSiteGap z i + (c i : ℤ) * d = gaussSiteGap y i) ∧
        |noisyMin P G z u (fun i => v i + (c i : ℝ≥0) * τ) - noisyMin P G y u v| ≤
          ((y (Fin.last r) : ℝ) - y 0) / d * E from H (span y) y rfl hy hs v hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hn hy hs v hv
    have hm : StrictMono y := gauss_strictMono_of_gaps fun i hi => by
      exact_mod_cast hS.trans_le (hs i hi)
    have hspan : 0 ≤ (y (Fin.last r) : ℝ) - y 0 := by
      exact sub_nonneg.mpr (by exact_mod_cast hm.monotone (Fin.zero_le _))
    by_cases hstop : ∀ i : Fin (r + 1), i.val + 1 < r + 1 →
        (gaussSiteGap y i : ℝ) < S + d
    · refine ⟨y, fun _ => 0, hm, hy, fun i hi => ⟨hs i hi, hstop i hi⟩, ?_, ?_⟩
      · simp
      · simpa using mul_nonneg (div_nonneg hspan hdR.le) hE
    push Not at hstop
    obtain ⟨i, hi, hgap⟩ := hstop
    let y' (a : Fin (r + 1)) := if a ≤ i then y a + d else y a
    let v' (a : Fin (r + 1)) := if a = i then v a + τ else v a
    have hgs (a : Fin (r + 1)) := gaussSiteGap_move y a i hi d
    have hs' (a : Fin (r + 1)) (ha : a.val + 1 < r + 1) :
        S ≤ (gaussSiteGap y' a : ℝ) := by
      change S ≤ (gaussSiteGap (fun a => if a ≤ i then y a + d else y a) a : ℝ)
      rw [hgs]
      split_ifs with he
      · rw [he, Int.cast_sub]
        linarith only [hgap]
      · exact hs a ha
    have hm' : StrictMono y' := gauss_strictMono_of_gaps fun a ha => by
      exact_mod_cast hS.trans_le (hs' a ha)
    have hlast : y' (Fin.last r) = y (Fin.last r) := by
      apply ite_eq_right
      change ¬ r ≤ i.val
      omega
    have hfirst : y' 0 = y 0 + d := ite_eq_left (Fin.zero_le _)
    have hy' (a : Fin (r + 1)) : |(y' a : ℝ)| ≤ A := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hb : (y 0 : ℝ) ≤ y' a := by
          exact_mod_cast (show y 0 ≤ y' a from by
            rw [show y 0 = y' 0 - d by omega]
            exact (Int.sub_le_self _ hd.le).trans (hm'.monotone (Fin.zero_le _)))
        exact (abs_le.mp (hy 0)).1.trans hb
      · have hb := hm'.monotone (Fin.le_last a)
        rw [hlast] at hb
        exact (show (y' a : ℝ) ≤ y (Fin.last r) by exact_mod_cast hb).trans
          (abs_le.mp (hy (Fin.last r))).2
    have hv' (a : Fin (r + 1)) : b ≤ (v' a : ℝ) := by
      dsimp [v']
      split_ifs
      · exact (hv a).trans (by push_cast; exact le_add_of_nonneg_right (by positivity))
      · exact hv a
    have hn' : span y' < n := by
      rw [← hn]
      dsimp [span]
      rw [hlast, hfirst]
      have hh := hm'.monotone (Fin.zero_le (Fin.last r))
      rw [hlast, hfirst] at hh
      omega
    obtain ⟨z, c, hz, hzw, hzg, hc, hcost⟩ := ih (span y') hn' y' rfl hy' hs' v' hv'
    let c' (a : Fin (r + 1)) := if a = i then c a + 1 else c a
    refine ⟨z, c', hz, hzw, hzg, ?_, ?_⟩
    · intro a
      have hh := hc a
      change gaussSiteGap z a + (c a : ℤ) * d = _ at hh
      rw [hgs] at hh
      dsimp [c']
      split_ifs at hh ⊢
      · push_cast
        rw [add_mul, one_mul]
        omega
      · exact hh
    · have heq : (fun a => v a + (c' a : ℝ≥0) * τ) =
          fun a => v' a + (c a : ℝ≥0) * τ := by
        funext a
        dsimp [v', c']
        split_ifs
        · push_cast
          ring
        · rfl
      rw [heq]
      have hstep := hmove y hm hy v hv i hi hgap
      change |noisyMin P G y' u v' - noisyMin P G y u v| ≤ E at hstep
      calc
        _ ≤ |noisyMin P G z u (fun a => v' a + (c a : ℝ≥0) * τ) - noisyMin P G y' u v'| +
              |noisyMin P G y' u v' - noisyMin P G y u v| := abs_sub_le _ _ _
        _ ≤ ((y' (Fin.last r) : ℝ) - y' 0) / d * E + E := add_le_add hcost hstep
        _ = _ := by
          rw [hlast, hfirst, Int.cast_add]
          field_simp
          ring

end FPPCurvature
