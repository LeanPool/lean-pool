/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Defs

/-! # Monotonicity of the nested-event weights -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

variable {Ω : Type} [Fintype Ω]

namespace Mono

open Classical in
theorem Fev_anti {Ω : Type*} (s x y : Ω → ℝ) (θW : ℝ) (c j : ℕ) {i i' : ℕ} (h : i ≤ i')
    (f : Ω) : Covariance.Fev s x y θW c j i' f ⊆ Covariance.Fev s x y θW c j i f := by
  rintro ω ⟨⟨hx, hs⟩, hw⟩
  refine ⟨⟨hx, Covariance.dcell_mono h hs⟩, ?_⟩
  have hℓ : (0 : ℝ) < 2 ^ ((c : ℤ) - i' - j) := by positivity
  have hw' : Covariance.gcell θW (2 ^ ((c : ℤ) - i' - j)) (Covariance.Wfun s x y j ω) =
      Covariance.gcell θW (2 ^ ((c : ℤ) - i' - j)) (Covariance.Wfun s x y j f) := hw
  have := Covariance.gcell_mono hℓ hw' (i' - i)
  have e : (2 : ℝ) ^ (i' - i) * 2 ^ ((c : ℤ) - i' - j) = 2 ^ ((c : ℤ) - i - j) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [Nat.cast_sub h]
    ring
  change Covariance.gcell θW (2 ^ ((c : ℤ) - i - j)) (Covariance.Wfun s x y j ω) =
    Covariance.gcell θW (2 ^ ((c : ℤ) - i - j)) (Covariance.Wfun s x y j f)
  rw [← e]
  exact this

open Classical in
theorem mass_le_one {σ : Ω → ℝ} (hσ : ∀ f, 0 ≤ σ f) (hσ1 : ∑ f, σ f = 1) (E : Set Ω) :
    Covariance.mass σ E ≤ 1 := by
  calc
    Covariance.mass σ E ≤ Covariance.mass σ Set.univ :=
      Covariance.mass_mono hσ (Set.subset_univ E)
    _ = 1 := by
        unfold Covariance.mass
        simp only [Set.indicator_univ]
        exact hσ1

open Classical in
theorem gcell_eq_of_interior {θ ℓ δ v v' : ℝ} (hℓ : 0 < ℓ) (hI : Covariance.Interior θ ℓ δ v)
    (hv : |v' - v| ≤ δ * ℓ) : Covariance.gcell θ ℓ v' = Covariance.gcell θ ℓ v := by
  unfold Covariance.Interior at hI
  unfold Covariance.gcell
  have hfr : Int.fract ((v - θ) / ℓ) = (v - θ) / ℓ - ⌊(v - θ) / ℓ⌋ := rfl
  rw [hfr] at hI
  have hd : |(v' - θ) / ℓ - (v - θ) / ℓ| ≤ δ := by
    rw [← sub_div, show v' - θ - (v - θ) = v' - v by ring, abs_div, abs_of_pos hℓ,
      div_le_iff₀ hℓ]
    exact hv
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  rw [Int.floor_eq_iff]
  constructor <;> linarith [hI.1, hI.2]

end Mono

open Classical in
theorem fij_mono {σ : Ω → ℝ} (hσ : ∀ f, 0 ≤ σ f) (x y S : Ω → ℝ) (θWj : ℝ) (c j : ℕ) {f : Ω}
    (hf : σ f ≠ 0) {i i' : ℕ} (hii' : i ≤ i') : fij x y S σ θWj c j i f ≤
        fij x y S σ θWj c j i' f := by
  unfold fij Covariance.fval
  have hsub := Mono.Fev_anti S x y θWj c j hii' f
  have hpos : 0 < Covariance.mass σ (Covariance.Fev S x y θWj c j i' f) :=
    Covariance.mass_pos_of_mem hσ (Covariance.mem_Fev_self θWj c j i') hf
  have hle := Covariance.mass_mono hσ hsub
  have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos (lt_of_lt_of_le hpos hle)).2 hle
  linarith

open Classical in
theorem fij_nonneg {σ : Ω → ℝ} (hσ : ∀ f, 0 ≤ σ f) (hσ1 : ∑ f, σ f = 1) (x y S : Ω → ℝ)
    (θWj : ℝ) (c j i : ℕ) (f : Ω) : 0 ≤ fij x y S σ θWj c j i f := by
  unfold fij Covariance.fval
  have h1 := Mono.mass_le_one hσ hσ1 (Covariance.Fev S x y θWj c j i f)
  have h0 := Covariance.mass_nonneg hσ (Covariance.Fev S x y θWj c j i f)
  have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h0 h1
  linarith

open Classical in
theorem fij_le_R {σ : Ω → ℝ} (hσ : ∀ f, 0 ≤ σ f) (x y S : Ω → ℝ) (n : Ω → ℕ)
    {A : ℝ} (hA : 0 ≤ A)
    (θWj : ℝ) (c j : ℕ) {f : Ω} (hf : σ f ≠ 0)
    (hint : Covariance.Interior θWj (2 ^ ((c : ℤ) - n f - j)) ((A + 2) / 2 ^ c) (Wv x y S j f)) :
    fij x y S σ θWj c j (n f) f ≤ -Real.logb 2 (Covariance.mass σ (Rset x y S n A j f)) := by
  have hQ : (0 : ℝ) < 2 ^ (n f + j) := by positivity
  have hsub : Rset x y S n A j f ⊆ Covariance.Fev S x y θWj c j (n f) f := by
    rintro f' ⟨hs, hxj, hz⟩
    refine ⟨⟨hxj, hs⟩, ?_⟩
    change Covariance.gcell θWj (2 ^ ((c : ℤ) - n f - j)) (Covariance.Wfun S x y j f') =
      Covariance.gcell θWj (2 ^ ((c : ℤ) - n f - j)) (Covariance.Wfun S x y j f)
    have hsn : Covariance.dleft (n f) (S f') = Covariance.dleft (n f)
        (S f) := Covariance.dleft_eq_of_dcell_eq hs
    have hxl : Covariance.dleft j (x f') = Covariance.dleft j
        (x f) := Covariance.dleft_eq_of_dcell_eq hxj
    have key : Covariance.Wfun S x y j f' - Covariance.Wfun S x y j f =
        (Covariance.Zfun S x y (n f) f' - Covariance.Zfun S x y (n f) f) -
          (S f' - Covariance.dleft (n f) (S f)) * (x f' - Covariance.dleft j (x f)) +
          (S f - Covariance.dleft (n f) (S f)) * (x f - Covariance.dleft j (x f)) := by
      unfold Covariance.Wfun Covariance.Zfun
      rw [hsn, hxl]
      ring
    have a1 := Covariance.dleft_le (n f) (S f')
    have a2 := Covariance.lt_dleft_add (n f) (S f')
    have a3 := Covariance.dleft_le (n f) (S f)
    have a4 := Covariance.lt_dleft_add (n f) (S f)
    have b1 := Covariance.dleft_le j (x f')
    have b2 := Covariance.lt_dleft_add j (x f')
    have b3 := Covariance.dleft_le j (x f)
    have b4 := Covariance.lt_dleft_add j (x f)
    rw [hsn] at a1 a2
    rw [hxl] at b1 b2
    have hpq : (1 : ℝ) / 2 ^ (n f) * (1 / 2 ^ j) = 1 / 2 ^ (n f + j) := by
      rw [pow_add, one_div_mul_one_div]
    have p1 : 0 ≤ (S f' - Covariance.dleft (n f) (S f)) * (x f' - Covariance.dleft j (x f)) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : (S f' - Covariance.dleft (n f) (S f)) * (x f' - Covariance.dleft j (x f)) ≤
        1 / 2 ^ (n f + j) := by
      rw [← hpq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have p3 : 0 ≤ (S f - Covariance.dleft (n f) (S f)) * (x f - Covariance.dleft j (x f)) :=
      mul_nonneg (by linarith) (by linarith)
    have p4 : (S f - Covariance.dleft (n f) (S f)) * (x f - Covariance.dleft j (x f)) ≤
        1 / 2 ^ (n f + j) := by
      rw [← hpq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have hz' : |Covariance.Zfun S x y (n f) f' - Covariance.Zfun S x y (n f) f| ≤ A / 2 ^ (n f +
        j) := hz
    obtain ⟨z1, z2⟩ := abs_le.1 hz'
    have e : (2 : ℝ) ^ ((c : ℤ) - n f - j) = 2 ^ c / 2 ^ (n f + j) := by
      rw [eq_div_iff hQ.ne', ← zpow_natCast (2 : ℝ) (n f + j), ← zpow_natCast (2 : ℝ) c,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    have hδ : (A + 2) / 2 ^ c * (2 : ℝ) ^ ((c : ℤ) - n f - j) = A / 2 ^ (n f + j) +
        1 / 2 ^ (n f + j) + 1 / 2 ^ (n f + j) := by
      rw [e]
      field_simp
      ring
    have hℓ : (0 : ℝ) < 2 ^ ((c : ℤ) - n f - j) := by positivity
    refine Mono.gcell_eq_of_interior hℓ hint ?_
    rw [hδ, key, abs_le]
    have q0 : (0 : ℝ) ≤ 1 / 2 ^ (n f + j) := by positivity
    constructor <;> linarith
  have hself : f ∈ Rset x y S n A j f := by
    refine ⟨rfl, rfl, ?_⟩
    rw [sub_self, abs_zero]
    positivity
  have hpos : 0 < Covariance.mass σ (Rset x y S n A j f) := Covariance.mass_pos_of_mem hσ hself hf
  have hle := Covariance.mass_mono hσ hsub
  unfold fij Covariance.fval
  have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos (lt_of_lt_of_le hpos hle)).2 hle
  linarith

end Prop71
end Halving
