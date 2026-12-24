/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon

/-!
# Linear growth of last-passage values with linear-growth inputs

If the inputs `f₀, …, f_n` of the last-passage recursion (`lppValue`, DZ §2.3) grow like
`f_j(x) - f_j(0) = c_j x ± (ε|x| + Λ)` with slopes separated by more than the accumulated
error, then `lppValue n f x - lppValue n f 0 = c_n x ± E_n (ε|x| + Λ)` with
`E_0 = 1`, `E_{n+1} = 2 E_n + 3` (`tailStep_lpp_growth`). The suprema in the recursion are then
genuine (bounded above), so Mathlib's convention for unbounded suprema never enters.
This is the deterministic half of the growth bound `|R_i(x) - a_i x| ≤ |x| + M` for the
stationary horizon used in DZ Lemma 3.10.
-/

public section

open Set

namespace KPZIdentification.DZ

/-- The error multipliers `E_0 = 1`, `E_{n+1} = 2 E_n + 3`. -/
@[expose] def tailStepLppMult : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * tailStepLppMult n + 3

theorem tailStepLppMult_pos (n : ℕ) : 1 ≤ tailStepLppMult n := by
  induction n with
  | zero => simp [tailStepLppMult]
  | succ n ih => simp only [tailStepLppMult]; linarith

theorem tailStepLppMult_succ_ge (n : ℕ) : tailStepLppMult n + 1 ≤ tailStepLppMult (n + 1) := by
  have := tailStepLppMult_pos n
  simp only [tailStepLppMult]
  linarith

theorem tailStepLppMult_mono {m n : ℕ} (h : m ≤ n) : tailStepLppMult m ≤ tailStepLppMult n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by linarith [tailStepLppMult_succ_ge ‹_›])

/-- `y ↦ Δ y + κ |y|` is monotone when `κ ≤ Δ`. -/
theorem tailStep_lin_abs_mono {Δ κ : ℝ} (hκ : 0 ≤ κ) (hκΔ : κ ≤ Δ) {y x : ℝ} (hyx : y ≤ x) :
    Δ * y + κ * |y| ≤ Δ * x + κ * |x| := by
  have h1 : |y| - |x| ≤ |x - y| := by
    have := abs_sub_abs_le_abs_sub y x
    rwa [abs_sub_comm] at this
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h1
  nlinarith

/-- One step of the recursion: the running supremum of `g` with `g(y) - g(0) = Δ y ± K(ε|y|+Λ)`. -/
theorem tailStep_runSup_growth {g : ℝ → ℝ} {Δ K ε Λ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hKΔ : K * ε ≤ Δ)
    (hg : ∀ y, |g y - g 0 - Δ * y| ≤ K * (ε * |y| + Λ)) (x : ℝ) :
    |runSup g x - g 0 - Δ * x| ≤ K * (ε * |x| + Λ) := by
  have hup : ∀ y : Iic x, g y ≤ g 0 + Δ * x + K * (ε * |x| + Λ) := by
    rintro ⟨y, hy⟩
    have h1 := (abs_le.mp (hg y)).2
    have h2 := tailStep_lin_abs_mono (mul_nonneg hK hε) hKΔ (mem_Iic.mp hy)
    change g y ≤ _
    nlinarith
  have hbdd : BddAbove (range fun y : Iic x => g y) := ⟨_, by rintro _ ⟨y, rfl⟩; exact hup y⟩
  have hle : runSup g x ≤ g 0 + Δ * x + K * (ε * |x| + Λ) := ciSup_le hup
  have hge : g x ≤ runSup g x :=
    le_ciSup (f := fun y : Iic x => g y) hbdd ⟨x, le_rfl⟩
  have h3 := (abs_le.mp (hg x)).1
  rw [abs_le]
  constructor <;> linarith

/-- **Linear growth of last-passage values.** -/
theorem tailStep_lpp_growth (n : ℕ) :
    ∀ (f : ℕ → C(ℝ, ℝ)) (c : ℕ → ℝ) (ε Λ : ℝ), 0 ≤ ε → 0 ≤ Λ →
      (∀ j ≤ n, ∀ x, |f j x - f j 0 - c j * x| ≤ ε * |x| + Λ) →
      (∀ i j, i < j → j ≤ n → c i + tailStepLppMult n * ε ≤ c j) →
      ∀ x, |lppValue n f x - lppValue n f 0 - c n * x| ≤
        tailStepLppMult n * (ε * |x| + Λ) := by
  induction n with
  | zero =>
    intro f c ε Λ _ _ hf _ x
    simpa [lppValue_zero, tailStepLppMult] using hf 0 le_rfl x
  | succ n ih =>
    intro f c ε Λ hε hΛ hf hc x
    set E := tailStepLppMult n
    have hE1 := tailStepLppMult_pos n
    have hEs := tailStepLppMult_succ_ge n
    -- the shifted family at level `n`
    have ih' := ih (fun j => f (j + 1)) (fun j => c (j + 1)) ε Λ hε hΛ
      (fun j hj x => hf (j + 1) (by omega) x)
      (fun i j hij hjn => by
        have h1 := hc (i + 1) (j + 1) (by omega) (by omega)
        have h2 : E * ε ≤ tailStepLppMult (n + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε
        linarith)
    set g : ℝ → ℝ := fun y => lppValue n (fun j => f (j + 1)) y - f 0 y
    set Δ := c (n + 1) - c 0
    have hgap : (E + 1) * ε ≤ Δ := by
      have := hc 0 (n + 1) (Nat.succ_pos n) le_rfl
      have : (E + 1) * ε ≤ tailStepLppMult (n + 1) * ε := mul_le_mul_of_nonneg_right hEs hε
      simp only [Δ]
      linarith
    have hg : ∀ y, |g y - g 0 - Δ * y| ≤ (E + 1) * (ε * |y| + Λ) := by
      intro y
      have h1 := ih' y
      have h2 := hf 0 (by omega) y
      have e : g y - g 0 - Δ * y = (lppValue n (fun j => f (j + 1)) y -
          lppValue n (fun j => f (j + 1)) 0 - c (n + 1) * y) - (f 0 y - f 0 0 - c 0 * y) := by
        simp only [g, Δ]; ring
      rw [e]
      calc _ ≤ |lppValue n (fun j => f (j + 1)) y - lppValue n (fun j => f (j + 1)) 0 -
              c (n + 1) * y| + |f 0 y - f 0 0 - c 0 * y| := abs_sub _ _
        _ ≤ E * (ε * |y| + Λ) + (ε * |y| + Λ) := add_le_add h1 h2
        _ = (E + 1) * (ε * |y| + Λ) := by ring
    have hK : 0 ≤ E + 1 := by linarith
    have hr := tailStep_runSup_growth hK hε hgap hg
    have hrx := hr x
    have hr0 := hr 0
    simp only [abs_zero, mul_zero, zero_add, sub_zero] at hr0
    have hfx := hf 0 (by omega) x
    have hsucc : ∀ z, lppValue (n + 1) f z = f 0 z + runSup g z := fun z => rfl
    rw [hsucc, hsucc]
    have e : f 0 x + runSup g x - (f 0 0 + runSup g 0) - c (n + 1) * x =
        (f 0 x - f 0 0 - c 0 * x) + (runSup g x - g 0 - Δ * x) - (runSup g 0 - g 0) := by
      simp only [Δ]; ring
    rw [e]
    have hΛ' : 0 ≤ ε * |x| + Λ := by positivity
    calc _ ≤ |f 0 x - f 0 0 - c 0 * x| + |runSup g x - g 0 - Δ * x| + |runSup g 0 - g 0| :=
          (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans (by linarith)
      _ ≤ (ε * |x| + Λ) + (E + 1) * (ε * |x| + Λ) + (E + 1) * Λ := by gcongr
      _ ≤ tailStepLppMult (n + 1) * (ε * |x| + Λ) := by
          simp only [tailStepLppMult]
          nlinarith [mul_nonneg hε (abs_nonneg x)]

end KPZIdentification.DZ

end
