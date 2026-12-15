/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds

/-! Shell bounds for unchanged weights off the hole and completed option weights in the hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped ENNReal

private theorem hit_shell_pow_pos (j : ℕ) : (1 : ℤ) ≤ 2 ^ j :=
  one_le_pow₀ (by decide)

private theorem hit_shell_pow_le {i j : ℕ} (h : i ≤ j) :
    (2 : ℤ) ^ i ≤ 2 ^ j :=
  pow_le_pow_right₀ (by decide) h

/-- An endpoint of the hole at a dyadic number of layers never cuts a test shell. -/
private theorem hit_shell_inside_or_disjoint {K j : ℕ} {I : ℤ × ℤ}
    (hI : I ∈ shellIntervals K) :
    let s : ℤ := 2 ^ j
    (-s ≤ I.1 ∧ I.2 ≤ s) ∨ I.2 ≤ -s ∨ s ≤ I.1 := by
  dsimp only
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · have hs := hit_shell_pow_pos j
    exact Or.inl ⟨by omega, hs⟩
  · have hs := hit_shell_pow_pos j
    exact Or.inl ⟨by omega, by omega⟩
  · by_cases hi : i < j
    · have h := hit_shell_pow_le hi
      have hp := hit_shell_pow_pos i
      have hs := hit_shell_pow_pos j
      exact Or.inl ⟨by omega, h⟩
    · exact Or.inr (Or.inr (hit_shell_pow_le (Nat.le_of_not_gt hi)))
  · by_cases hi : i < j
    · have h := hit_shell_pow_le hi
      have hp := hit_shell_pow_pos i
      have hs := hit_shell_pow_pos j
      exact Or.inl ⟨by omega, by omega⟩
    · have h := hit_shell_pow_le (Nat.le_of_not_gt hi)
      exact Or.inr (Or.inl (by omega))

/-- The completed field on the hole layers and the old field on the other layers inherit the
ordinary tests on every shell. This only uses the two fields on their respective layers. -/
private theorem hit_shell_tests_hole_paste (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (N c₁ uStar ε Cε lam Z r h : ℝ) (o : Site) (j : ℕ) (old completed : RSample)
    (hL : (0 : ℝ) < L) (hs : h * r = (2 : ℝ) ^ j * L)
    (hold : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o old)
    (hnew : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (InHole L h r) o completed) :
    let s : ℤ := 2 ^ j
    let field : Config 1 := fun e => if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
      then primaryField completed e else primaryField old e
    ∀ I ∈ shellIntervals (shellCount L N),
      intervalZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L (o.1 + I.1) (o.1 + I.2)
          c₁ uStar ε Cε field ≤
        ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ lam) := by
  dsimp only
  intro I hI
  let s : ℤ := 2 ^ j
  have hs₀ : (0 : ℤ) < s := by dsimp [s]; positivity
  rcases hit_shell_inside_or_disjoint (j := j) hI with ⟨hlo, hhi⟩ | hleft | hright
  · have hlo' : -s ≤ I.1 := hlo
    have hhi' : I.2 ≤ s := hhi
    have hI₀ : I.1 ≤ I.2 := by
      simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range] at hI
      rcases hI with ((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
      · decide
      · decide
      · exact hit_shell_pow_le (Nat.le_succ i)
      · exact neg_le_neg (hit_shell_pow_le (Nat.le_succ i))
    have hhole : InHole L h r I := by
      rw [InHole, hs]
      have hcoe : (s : ℝ) = (2 : ℝ) ^ j := by simp [s]
      rw [← hcoe]
      refine ⟨mul_le_mul_of_nonneg_right ?_ hL.le, mul_le_mul_of_nonneg_right ?_ hL.le⟩
      · apply abs_le.mpr
        exact ⟨by exact_mod_cast hlo', by exact_mod_cast hI₀.trans hhi'⟩
      · apply abs_le.mpr
        exact ⟨by exact_mod_cast hlo'.trans hI₀, by exact_mod_cast hhi'⟩
    refine le_of_eq_of_le (one_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hnew.1 I hI hhole)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_left]
    exact ⟨by omega, by omega⟩
  · refine le_of_eq_of_le (one_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hold.1 I hI trivial)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_right]
    intro hband
    change I.2 ≤ -s at hleft
    omega
  · refine le_of_eq_of_le (one_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) (hold.1 I hI trivial)
    rintro e ⟨i, hi, hi', _, hd⟩
    rw [hd, ite_eq_right]
    intro hband
    change s ≤ I.1 at hright
    omega

/-- An interval of shells contains the central layer only if it is the shell of that layer. -/
private theorem hit_shell_central_or_away {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) :
    I = (0, 1) ∨ (I.2 ≤ 0 ∨ 1 ≤ I.1) := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl le_rfl)
  · exact Or.inr (Or.inr (one_le_pow₀ (by decide)))
  · exact Or.inr (Or.inl (by simp))

private theorem hit_shell_lt {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) : I.1 < I.2 := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · decide
  · decide
  · have hpos : (0 : ℤ) < 2 ^ j := by positivity
    simp only [pow_succ]
    omega
  · have hpos : (0 : ℤ) < 2 ^ j := by positivity
    simp only [pow_succ]
    omega

/-- The selected option field agrees with the primary field away from the modified layer. -/
theorem hit_option_field_eq_outside {L d : ℕ} {t : ℝ} {i : ℤ} (κ : OptionKind)
    (primary auxiliary : Config 1) (x : Edge 1) (hx : ¬ InLayer L i x) :
    κ.field L t d i primary auxiliary x = primary x := by
  cases h : κ.cut with
  | none => simp only [OptionKind.field, h]
  | some z =>
    simpa only [OptionKind.field, h] using modLayer_apply_of_not_inLayer primary auxiliary hx

/-- Use the completed sample in the dyadic hole, replacing its central layer by the chosen option
field. Every other shell retains its ordinary tests. -/
theorem hit_option_shellZ_hole_paste (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (N c₁ uStar ε Cε lam Z r h : ℝ) (o : Site) (j : ℕ) (old completed : RSample)
    (hL : (0 : ℝ) < L) (hr : 0 < r) (hs : h * r = (2 : ℝ) ^ j * L)
    (hold : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o old)
    (hnew : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (InHole L h r) o completed)
    (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2)) :
    let s : ℤ := 2 ^ j
    let field : Config 1 := fun e => if layerOf L e = o.1
      then κ.field L t d o.1 (primaryField completed) (auxField completed) e
      else if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
        then primaryField completed e else primaryField old e
    shellZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
      L N c₁ uStar ε Cε lam o.1 r field ≤ ENNReal.ofReal Z := by
  dsimp only
  apply Finset.sup_le
  intro I hI
  let s : ℤ := 2 ^ j
  let hline := (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
  let field : Config 1 := fun e => if layerOf L e = o.1
    then κ.field L t d o.1 (primaryField completed) (auxField completed) e
    else if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
      then primaryField completed e else primaryField old e
  have ht : intervalZ μ t hline L (o.1 + I.1) (o.1 + I.2) c₁ uStar ε Cε field ≤
      ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ lam) := by
    rcases hit_shell_central_or_away hI with rfl | haway
    · have hhole : InHole L h r (0, 1) := by
        rw [InHole, hs]
        norm_num
        exact le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num))
      have hh := hnew.2 hhole κ hκ
      simp only [add_zero, sub_zero, Int.cast_one, one_mul] at hh ⊢
      refine le_of_eq_of_le (one_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_) hh
      rintro x ⟨a, ha, hb, _, hLayer⟩
      have h : layerOf L x = (o.1 : ℤ) := by omega
      simp only [field, h, ite_true]
    · refine le_of_eq_of_le (one_intervalZ_congr _ _ _ _ _ _ _ _ _ _ ?_)
        (hit_shell_tests_hole_paste μ t L d N c₁ uStar ε Cε lam Z r h o j old completed
          hL hs hold hnew I hI)
      rintro x ⟨a, ha, hb, _, hLayer⟩
      have h : layerOf L x ≠ (o.1 : ℤ) := by
        rcases haway with haway | haway <;> omega
      simp only [field, s, h, ite_false]
  let χ := chiRatio (((I.2 : ℝ) - I.1) * L) r
  have hχ : 0 < χ := by
    have hh : (0 : ℝ) < (I.2 : ℝ) - I.1 := sub_pos.mpr (by exact_mod_cast hit_shell_lt hI)
    exact (by positivity : 0 < ((I.2 : ℝ) - I.1) * L / r).trans_le (le_max_left ..)
  change _ * ENNReal.ofReal (χ ^ (-lam)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (Z * χ ^ lam) * ENNReal.ofReal (χ ^ (-lam)) :=
      mul_le_mul' (by simpa only [χ, Int.cast_sub] using ht) le_rfl
    _ = ENNReal.ofReal Z := by
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hχ.le _), mul_assoc,
        ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one]

end FPPCurvature
