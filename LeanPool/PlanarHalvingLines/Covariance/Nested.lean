/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.Grid

/-! # Nested grid events and the covariance increment -/

@[expose] public section

namespace Halving.Covariance

open Finset

section Defs

variable {Ω : Type*}

/-- The wfun given by `y ω - s ω * (x ω - dleft j (x ω))`. -/
noncomputable def Wfun (s x y : Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := y ω - s ω * (x ω - dleft j (x ω))

/-- The cell event given by `{ω | dcell n (g ω) = dcell n (g f)}`. -/
def cellEv (g : Ω → ℝ) (n : ℕ) (f : Ω) : Set Ω := {ω | dcell n (g ω) = dcell n (g f)}

/-- The grid event given by `{ω | gcell θ ℓ (V ω) = gcell θ ℓ (V f)}`. -/
def gridEv (V : Ω → ℝ) (θ ℓ : ℝ) (f : Ω) : Set Ω := {ω | gcell θ ℓ (V ω) = gcell θ ℓ (V f)}

/--
The fev given by `cellEv x j f ∩ cellEv s n f ∩ gridEv (Wfun s x y j) θW (2 ^ ((c : ℤ) - n -
j)) f`.
-/
noncomputable def Fev (s x y : Ω → ℝ) (θW : ℝ) (c j n : ℕ) (f : Ω) : Set Ω :=
  cellEv x j f ∩ cellEv s n f ∩ gridEv (Wfun s x y j) θW (2 ^ ((c : ℤ) - n - j)) f

/-- The fval given by `-Real.logb 2 (mass σ (Fev s x y θW c j n f))`. -/
noncomputable def fval [Fintype Ω] (σ : Ω → ℝ) (s x y : Ω → ℝ) (θW : ℝ) (c j n : ℕ) (f : Ω) :
    ℝ :=
  -Real.logb 2 (mass σ (Fev s x y θW c j n f))

/-- The numerical gev used in the covariance estimate. -/
noncomputable def Gev (s x y : Ω → ℝ) (θZ : ℝ) (B c i j k : ℕ) (f : Ω) : Set Ω :=
  cellEv s k f ∩ cellEv x j f ∩ gridEv (Zfun s x y k) θZ (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) f
/-- The hev given by `gridEv (Wfun s x y j) θW (2 ^ ((B : ℤ) - i - j)) f`. -/
noncomputable def Hev (s x y : Ω → ℝ) (θW : ℝ) (B i j : ℕ) (f : Ω) : Set Ω :=
  gridEv (Wfun s x y j) θW (2 ^ ((B : ℤ) - i - j)) f

end Defs
theorem zpow_two_add_nat (a : ℤ) (p : ℕ) : (2 : ℝ) ^ (a + p) = 2 ^ p * 2 ^ a := by
  rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
theorem one_div_two_pow_eq_zpow (n : ℕ) : 1 / (2 : ℝ) ^ n = 2 ^ (-(n : ℤ)) := by
  rw [zpow_neg, zpow_natCast, one_div]

theorem Z_sub_Z {Ω : Type*} {s x y : Ω → ℝ} {k j : ℕ} {ω f : Ω}
    (hs : dcell k (s ω) = dcell k (s f)) (hx : dcell j (x ω) = dcell j (x f)) :
    Zfun s x y k ω - Zfun s x y k f = (Wfun s x y j ω - Wfun s x y j f) +
      ((s ω - dleft k (s f)) * (x ω - dleft j (x f)) -
        (s f - dleft k (s f)) * (x f - dleft j (x f))) := by
  unfold Zfun Wfun
  rw [dleft_eq_of_dcell_eq hs, dleft_eq_of_dcell_eq hx]
  ring

theorem bracket_bound {Ω : Type*} {s x : Ω → ℝ} {k j : ℕ} {ω f : Ω}
    (hs : dcell k (s ω) = dcell k (s f)) (hx : dcell j (x ω) = dcell j (x f)) :
    |(s ω - dleft k (s f)) * (x ω - dleft j (x f)) -
        (s f - dleft k (s f)) * (x f - dleft j (x f))| < 1 / 2 ^ k * (1 / 2 ^ j) := by
  have a0 := dleft_le k (s ω)
  have a1 := lt_dleft_add k (s ω)
  have b0 := dleft_le j (x ω)
  have b1 := lt_dleft_add j (x ω)
  have c0 := dleft_le k (s f)
  have c1 := lt_dleft_add k (s f)
  have d0 := dleft_le j (x f)
  have d1 := lt_dleft_add j (x f)
  rw [dleft_eq_of_dcell_eq hs] at a0 a1
  rw [dleft_eq_of_dcell_eq hx] at b0 b1
  set p := s ω - dleft k (s f)
  set q := x ω - dleft j (x f)
  set p' := s f - dleft k (s f)
  set q' := x f - dleft j (x f)
  have hp0 : 0 ≤ p := by simp only [p]; linarith
  have hp1 : p < 1 / 2 ^ k := by simp only [p]; linarith
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q < 1 / 2 ^ j := by simp only [q]; linarith
  have hp0' : 0 ≤ p' := by simp only [p']; linarith
  have hp1' : p' < 1 / 2 ^ k := by simp only [p']; linarith
  have hq0' : 0 ≤ q' := by simp only [q']; linarith
  have hq1' : q' < 1 / 2 ^ j := by simp only [q']; linarith
  have e1 : p * q < 1 / 2 ^ k * (1 / 2 ^ j) := by
    calc p * q ≤ p * (1 / 2 ^ j) := mul_le_mul_of_nonneg_left hq1.le hp0
      _ < 1 / 2 ^ k * (1 / 2 ^ j) := mul_lt_mul_of_pos_right hp1 (by positivity)
  have e2 : p' * q' < 1 / 2 ^ k * (1 / 2 ^ j) := by
    calc p' * q' ≤ p' * (1 / 2 ^ j) := mul_le_mul_of_nonneg_left hq1'.le hp0'
      _ < 1 / 2 ^ k * (1 / 2 ^ j) := mul_lt_mul_of_pos_right hp1' (by positivity)
  have e3 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have e4 : 0 ≤ p' * q' := mul_nonneg hp0' hq0'
  rw [abs_lt]
  constructor <;> linarith

theorem small_le_h {k i j B : ℕ} (hik : i ≤ k + B) :
    1 / (2 : ℝ) ^ k * (1 / 2 ^ j) ≤ 2 ^ ((B : ℤ) - i - j) := by
  rw [one_div_two_pow_eq_zpow, one_div_two_pow_eq_zpow, ← zpow_add₀ (by norm_num)]
  apply zpow_le_zpow_right₀ (by norm_num)
  omega

section Eq7_13

variable {Ω : Type*} [Fintype Ω] {σ : Ω → ℝ} {s x y : Ω → ℝ} {f : Ω}

omit [Fintype Ω] in
theorem F_sub {θW : ℝ} {i j B c : ℕ} (hcB : c ≤ B) :
    Fev s x y θW c j i f ⊆ cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ∩
      {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)} := by
  rintro ω ⟨⟨hx, hs⟩, hw⟩
  have hℓ : (0 : ℝ) < 2 ^ ((c : ℤ) - i - j) := by positivity
  refine ⟨⟨⟨hs, hx⟩, ?_⟩, (abs_sub_lt_of_gcell_eq hℓ hw).le⟩
  have := gcell_mono hℓ hw (B - c)
  unfold Hev gridEv
  simp only [Set.mem_ofPred_eq]
  rw [show ((B : ℤ) - i - j) = ((c : ℤ) - i - j) + ((B - c : ℕ) : ℤ) by push_cast [hcB]; ring,
    zpow_two_add_nat]
  exact this

omit [Fintype Ω] in
theorem H_sub_G {θW θZ : ℝ} {i j k B c : ℕ} (hki : k ≤ i) (hik : i ≤ k + B)
    (hNB1 : Interior θZ (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zfun s x y k f)) :
    cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ⊆ Gev s x y θZ B c i j k f := by
  rintro ω ⟨⟨hs, hx⟩, hw⟩
  have hsk : dcell k (s ω) = dcell k (s f) := dcell_mono hki hs
  refine ⟨⟨hsk, hx⟩, ?_⟩
  have hh : (0 : ℝ) < 2 ^ ((B : ℤ) - i - j) := by positivity
  have hW := abs_sub_lt_of_gcell_eq hh hw
  have hbr := bracket_bound (s := s) (x := x) hsk hx
  have hsm := small_le_h (j := j) hik
  have hZ : |Zfun s x y k ω - Zfun s x y k f| ≤ 3 / 2 ^ (c / 2) *
      2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j) := by
    rw [Z_sub_Z hsk hx, show ((B : ℤ) + (c / 2 : ℕ) - i - j) = ((B : ℤ) - i - j) + (c / 2 : ℕ) by
      ring, zpow_two_add_nat]
    have e : 3 / (2 : ℝ) ^ (c / 2) * (2 ^ (c / 2) * 2 ^ ((B : ℤ) - i - j)) =
        3 * 2 ^ ((B : ℤ) - i - j) := by field_simp
    rw [e]
    have := abs_add_le (Wfun s x y j ω - Wfun s x y j f)
      ((s ω - dleft k (s f)) * (x ω - dleft j (x f)) -
        (s f - dleft k (s f)) * (x f - dleft j (x f)))
    linarith
  exact gcell_eq_of_interior (by positivity) hNB1 hZ

omit [Fintype Ω] in
theorem G_sub_F {θW θZ : ℝ} {i j k B c : ℕ} (hBi : B ≤ i) (hik : i ≤ k + B)
    (hNB2 : Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wfun s x y j f)) :
    Gev s x y θZ B c i j k f ⊆ Fev s x y θW c j (i - B) f := by
  rintro ω ⟨⟨hsk, hx⟩, hz⟩
  refine ⟨⟨hx, dcell_mono (by omega) hsk⟩, ?_⟩
  have hh : (0 : ℝ) < 2 ^ ((B : ℤ) - i - j) := by positivity
  have hG : (0 : ℝ) < 2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j) := by positivity
  have hZ := abs_sub_lt_of_gcell_eq hG hz
  rw [show ((B : ℤ) + (c / 2 : ℕ) - i - j) = ((B : ℤ) - i - j) + (c / 2 : ℕ) by ring,
    zpow_two_add_nat] at hZ
  have hbr := bracket_bound (s := s) (x := x) hsk hx
  have hsm := small_le_h (j := j) hik
  have hW : |Wfun s x y j ω - Wfun s x y j f| ≤ (2 ^ (c / 2) + 2) / 2 ^ c *
      2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j) := by
    rw [show ((c : ℤ) - ((i - B : ℕ) : ℤ) - j) = ((B : ℤ) - i - j) + (c : ℕ) by
      push_cast [hBi]; ring, zpow_two_add_nat]
    have e : (2 ^ (c / 2) + 2) / (2 : ℝ) ^ c * (2 ^ c * 2 ^ ((B : ℤ) - i - j)) =
        (2 ^ (c / 2) + 2) * 2 ^ ((B : ℤ) - i - j) := by field_simp
    rw [e]
    have hzw := Z_sub_Z (y := y) hsk hx
    have := abs_sub_le (Wfun s x y j ω - Wfun s x y j f) (Zfun s x y k ω - Zfun s x y k f) 0
    rw [sub_zero, sub_zero, hzw] at this
    rw [show Wfun s x y j ω - Wfun s x y j f - ((Wfun s x y j ω - Wfun s x y j f) +
      ((s ω - dleft k (s f)) * (x ω - dleft j (x f)) -
        (s f - dleft k (s f)) * (x f - dleft j (x f)))) =
      -((s ω - dleft k (s f)) * (x ω - dleft j (x f)) -
        (s f - dleft k (s f)) * (x f - dleft j (x f))) by ring, abs_neg] at this
    rw [← hzw] at this
    nlinarith
  exact gcell_eq_of_interior (by positivity) hNB2 hW

omit [Fintype Ω] in
theorem mem_Fev_self (θW : ℝ) (c j n : ℕ) : f ∈ Fev s x y θW c j n f := ⟨⟨rfl, rfl⟩, rfl⟩

omit [Fintype Ω] in
theorem mem_Gev_self (θZ : ℝ) (B c i j k : ℕ) : f ∈ Gev s x y θZ B c i j k f := ⟨⟨rfl, rfl⟩, rfl⟩

theorem eq7_13_of_bound_mul (hσ : ∀ ω, 0 ≤ σ ω) (hf : σ f ≠ 0) {i j k B c : ℕ}
    (hBi : B ≤ i) (hki : k ≤ i) (hik : i ≤ k + B) (hcB : c ≤ B) (θW θZ C₁₂ : ℝ)
    (hbound : mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ∩
        {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)}) ≤
      C₁₂ / 2 ^ B * mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f))
    (hNB1 : Interior θZ (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zfun s x y k f))
    (hNB2 : Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wfun s x y j f)) :
    mass σ (Fev s x y θW c j i f) ≤ C₁₂ / 2 ^ B *
      (mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) / mass σ (Gev s x y θZ B c i j k f)) *
      mass σ (Fev s x y θW c j (i - B) f) := by
  have hGpos : 0 < mass σ (Gev s x y θZ B c i j k f) :=
      mass_pos_of_mem hσ (mem_Gev_self θZ B c i j k) hf
  have hC : 0 ≤ C₁₂ / 2 ^ B := by
    by_contra hneg
    push Not at hneg
    have h1 := le_trans (mass_nonneg hσ _) hbound
    have h2 : 0 < mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f) :=
      mass_pos_of_mem hσ (⟨⟨rfl, rfl⟩, rfl⟩) hf
    have h3 : 0 < mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ∩
        {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)}) :=
      mass_pos_of_mem hσ ⟨⟨⟨rfl, rfl⟩, rfl⟩, by
        simp only [Set.mem_ofPred_eq, sub_self, abs_zero]
        positivity⟩ hf
    nlinarith
  have h1 := mass_mono hσ (F_sub (s := s) (x := x) (y := y) (f := f) (θW := θW) (i := i) (j :=
      j) hcB)
  have h2 : mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f) ≤
      mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) :=
    mass_mono hσ fun ω hω => ⟨hω.1.1, H_sub_G (θW := θW) hki hik hNB1 hω⟩
  have h3 := mass_mono hσ (G_sub_F (θZ := θZ) (k := k) hBi hik hNB2)
  have e : mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) =
      mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) / mass σ (Gev s x y θZ B c i j k f) *
        mass σ (Gev s x y θZ B c i j k f) := by field_simp
  have hq : 0 ≤ mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) /
      mass σ (Gev s x y θZ B c i j k f) := div_nonneg (mass_nonneg hσ _) hGpos.le
  calc mass σ (Fev s x y θW c j i f)
      ≤ C₁₂ / 2 ^ B * mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f) := h1.trans hbound
    _ ≤ C₁₂ / 2 ^ B * mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = C₁₂ / 2 ^ B * (mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) /
          mass σ (Gev s x y θZ B c i j k f) * mass σ (Gev s x y θZ B c i j k f)) := by rw [← e]
    _ ≤ C₁₂ / 2 ^ B * (mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) /
          mass σ (Gev s x y θZ B c i j k f) * mass σ (Fev s x y θW c j (i - B) f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hq) hC
    _ = _ := by ring

end Eq7_13

end Halving.Covariance
