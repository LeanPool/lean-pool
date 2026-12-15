/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Shells
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import Mathlib.Algebra.Order.Floor.Semiring

/-! Clipping the shell partition to a window of whole layers (pl:3615–3622). -/

@[expose] public section

namespace FPPCurvature

/-- Shells meeting the nonempty part of a half-open interval of layer indices. -/
def joinedShellPieces (K : ℕ) (a b : ℤ) : Finset (ℤ × ℤ) :=
  (shellIntervals K).filter (fun I => max a I.1 < min b I.2)

/-- The time length of the intersection of a shell and the window. -/
def joinedPieceLength (L : ℕ) (a b : ℤ) (I : ℤ × ℤ) : ℝ :=
  ((min b I.2 : ℤ) - max a I.1 : ℤ) * (L : ℝ)

theorem joinedShellPieces_mem {K : ℕ} {a b : ℤ} {I : ℤ × ℤ} :
    I ∈ joinedShellPieces K a b ↔ I ∈ shellIntervals K ∧ max a I.1 < min b I.2 := by
  exact Finset.mem_filter

theorem joinedPieceLength_ge {K L : ℕ} {a b : ℤ} {I : ℤ × ℤ}
    (hI : I ∈ joinedShellPieces K a b) : (L : ℝ) ≤ joinedPieceLength L a b I := by
  have hh : (1 : ℤ) ≤ min b I.2 - max a I.1 := by
    have := (joinedShellPieces_mem.mp hI).2
    omega
  have hh' : (1 : ℝ) ≤ (min b I.2 - max a I.1 : ℤ) := by exact_mod_cast hh
  simpa only [one_mul, joinedPieceLength] using
    mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg L : (0 : ℝ) ≤ L)

theorem joinedPieceLength_le {L : ℕ} {a b : ℤ} (I : ℤ × ℤ) :
    joinedPieceLength L a b I ≤ ((b : ℝ) - a) * L ∧
      joinedPieceLength L a b I ≤ ((I.2 : ℝ) - I.1) * L := by
  have h₁ : min b I.2 - max a I.1 ≤ b - a := sub_le_sub (min_le_left ..) (le_max_left ..)
  have h₂ : min b I.2 - max a I.1 ≤ I.2 - I.1 := sub_le_sub (min_le_right ..) (le_max_right ..)
  simp only [joinedPieceLength, Int.cast_sub]
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (Nat.cast_nonneg L)⟩

/-- Removing the shell at the left endpoint leaves the partition of the remaining window. -/
theorem joinedShellPieces_eq_insert {K : ℕ} {a b : ℤ} {I : ℤ × ℤ}
    (hab : a < b) (hI : I ∈ shellIntervals K) (hlo : I.1 ≤ a) (hhi : a < I.2) :
    let j := min b I.2
    I ∉ joinedShellPieces K j b ∧
      joinedShellPieces K a b = insert I (joinedShellPieces K j b) ∧
      ∀ J ∈ joinedShellPieces K j b, j ≤ J.1 ∧ max a J.1 = J.1 := by
  dsimp only
  have ha : a < min b I.2 := lt_min hab hhi
  have hI' : I ∈ joinedShellPieces K a b :=
    joinedShellPieces_mem.mpr ⟨hI, by rw [max_eq_left hlo]; exact ha⟩
  have hnot : I ∉ joinedShellPieces K (min b I.2) b := fun h =>
    (not_lt_of_ge (le_max_left ..)) (joinedShellPieces_mem.mp h).2
  have hnext (J : ℤ × ℤ) (hJ : J ∈ shellIntervals K) (hne : I ≠ J)
      (hJhi : a < J.2) : I.2 ≤ J.1 := by
    rcases freq_shellIntervals_disjoint hI hJ hne with h | h
    · exact h
    · exact (not_lt_of_ge (h.trans hlo) hJhi).elim
  refine ⟨hnot, ?_, ?_⟩
  · ext J
    simp only [Finset.mem_insert]
    by_cases h : J = I
    · exact ⟨fun _ => Or.inl h, fun _ => h.symm ▸ hI'⟩
    · simp only [h, false_or, joinedShellPieces_mem]
      constructor
      · rintro ⟨hJ, hJ'⟩
        have hnext' := hnext J hJ (Ne.symm h)
          ((le_max_left ..).trans_lt (hJ'.trans_le (min_le_right ..)))
        have hmax : max a J.1 = J.1 := max_eq_right (hhi.le.trans hnext')
        rw [hmax] at hJ'
        exact ⟨hJ, by rwa [max_eq_right ((min_le_right ..).trans hnext')]⟩
      · rintro ⟨hJ, hJ'⟩
        exact ⟨hJ, (max_le_max ha.le le_rfl).trans_lt hJ'⟩
  · intro J hJ
    have hne : I ≠ J := fun h => hnot (h ▸ hJ)
    have hJ' := joinedShellPieces_mem.mp hJ
    have hnext' := hnext J hJ'.1 hne
      (ha.trans ((le_max_left ..).trans_lt (hJ'.2.trans_le (min_le_right ..))))
    exact ⟨(min_le_right ..).trans hnext', max_eq_right (hhi.le.trans hnext')⟩

/-- The window radius, rounded down to whole layers, lies in the shell partition. -/
theorem joined_floor_le_shell_extent {L : ℕ} {s N : ℝ} (hL : (0 : ℝ) < L) (hLs : (L : ℝ) ≤ s)
    (hs : s ≤ N) : (⌊s / L⌋₊ : ℤ) ≤ (2 : ℤ) ^ shellCount L N := by
  have hdiv : 0 ≤ s / L := div_nonneg (hL.le.trans hLs) hL.le
  have h := (Nat.floor_le hdiv).trans
    ((div_le_div_of_nonneg_right hs hL.le).trans (Nat.le_ceil (N / L)))
  have hh : ⌊s / L⌋₊ ≤ ⌈N / L⌉₊ := by exact_mod_cast h
  have hN := Nat.le_pow_clog Nat.one_lt_two ⌈N / L⌉₊
  exact_mod_cast hh.trans hN

/-- The clipped shell lengths add up to the time length of the window. -/
theorem joined_sum_piece_length {K L : ℕ} {a b : ℤ} (hab : a ≤ b)
    (ha : -(2 : ℤ) ^ K ≤ a) (hb : b ≤ (2 : ℤ) ^ K) :
    ∑ I ∈ joinedShellPieces K a b, joinedPieceLength L a b I = ((b : ℝ) - a) * L := by
  let n := (b - a).toNat
  have he : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  clear_value n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hz : a = b
    · subst a
      have hh : joinedShellPieces K b b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun I hI => (not_lt_of_ge ((min_le_left ..).trans (le_max_left ..)))
          (joinedShellPieces_mem.mp hI).2
      simp only [hh, Finset.sum_empty, sub_self, zero_mul]
    have hab' : a < b := lt_of_le_of_ne hab hz
    obtain ⟨I, hI, hleft, hright⟩ := joined_shell_cover ha (hab'.trans_le hb)
    obtain ⟨hnot, hsplit, hnext⟩ := joinedShellPieces_eq_insert hab' hI hleft hright
    let j := min b I.2
    have haj : a < j := lt_min hab' hright
    have hjb : j ≤ b := min_le_left ..
    have hh : (b - j).toNat < n := by omega
    rw [hsplit, Finset.sum_insert hnot]
    have hsum : ∑ J ∈ joinedShellPieces K j b, joinedPieceLength L a b J =
        ∑ J ∈ joinedShellPieces K j b, joinedPieceLength L j b J := by
      apply Finset.sum_congr rfl
      intro J hJ
      obtain ⟨hJ₁, hJ₂⟩ := hnext J hJ
      change j ≤ J.1 at hJ₁
      simp only [joinedPieceLength, hJ₂, max_eq_right hJ₁]
    rw [hsum, ih _ hh hjb (ha.trans haj.le) (Int.toNat_of_nonneg (sub_nonneg.mpr hjb)),
      joinedPieceLength, max_eq_left hleft, Int.cast_sub]
    change ((j : ℝ) - a) * L + ((b : ℝ) - j) * L = _
    ring

end FPPCurvature
