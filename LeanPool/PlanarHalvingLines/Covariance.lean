/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.Local

/-! # The logarithmic covariance increment -/

@[expose] public section

namespace Halving.Covariance

open Finset

universe u v₁ v₂ v₃ v₄

section Log

variable {Ω : Type*} [Fintype Ω] {σ : Ω → ℝ} {s x y : Ω → ℝ} {f : Ω}

theorem eq7_13_of_bound (hσ : ∀ ω, 0 ≤ σ ω) (hf : σ f ≠ 0) {i j k B c : ℕ}
    (hBi : B ≤ i) (hki : k ≤ i) (hik : i ≤ k + B) (hcB : c ≤ B) (θW θZ C₁₂ : ℝ) (hC : 0 < C₁₂)
    (hbound : mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ∩
        {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)}) ≤
      C₁₂ / 2 ^ B * mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f))
    (hNB1 : Interior θZ (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zfun s x y k f))
    (hNB2 : Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wfun s x y j f)) :
    (B : ℝ) - Real.logb 2 C₁₂ -
        Real.logb 2 (mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) /
          mass σ (Gev s x y θZ B c i j k f)) ≤
      fval σ s x y θW c j i f - fval σ s x y θW c j (i - B) f := by
  have hmul := eq7_13_of_bound_mul hσ hf hBi hki hik hcB θW θZ C₁₂ hbound hNB1 hNB2
  have hF : 0 < mass σ (Fev s x y θW c j i f) := mass_pos_of_mem hσ (mem_Fev_self θW c j i) hf
  have hF' : 0 < mass σ (Fev s x y θW c j (i - B) f) :=
    mass_pos_of_mem hσ (mem_Fev_self θW c j (i - B)) hf
  have hG : 0 < mass σ (Gev s x y θZ B c i j k f) :=
      mass_pos_of_mem hσ (mem_Gev_self θZ B c i j k) hf
  have hSG : 0 < mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) :=
    mass_pos_of_mem hσ ⟨rfl, mem_Gev_self θZ B c i j k⟩ hf
  have hq : 0 < mass σ (cellEv s i f ∩ Gev s x y θZ B c i j k f) /
      mass σ (Gev s x y θZ B c i j k f) :=
    div_pos hSG hG
  have h2B : (0 : ℝ) < 2 ^ B := by positivity
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hF (by positivity)).2 hmul
  rw [Real.logb_mul (by positivity) hF'.ne', Real.logb_mul (by positivity) hq.ne',
    Real.logb_div hC.ne' h2B.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  unfold fval
  linarith

end Log

/--
The lemma7 2 local data used by `Covariance`, carrying `nonneg`, `sample`, `fine_a`,
`fine_b`, `fine_w`.
-/
structure Lemma7_2Local {Ω : Type*} [Fintype Ω] (ε₀ γ κ₀ ω₀ χ : ℝ) (B r : ℕ) (σ : Ω → ℝ)
    (s x y : Ω → ℝ) (f : Ω) (i j : ℕ) (θW θZ : ℝ) {α β γ' δ : Type*} (ah : Ω → α) (bh : Ω → β)
    (wh : Ω → γ') (zh : Ω → δ) (β₁ β₂ : β) (J₁ J₂ : Set ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ σ ω
  sample : σ f ≠ 0
  fine_a : ∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, ah ω = ah ω' →
    |s ω - s ω'| ≤ 1 / 2 ^ (i + r)
  fine_b : ∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, bh ω = bh ω' →
    |x ω - x ω'| ≤ 1 / 2 ^ (j + r)
  fine_w : ∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, wh ω = wh ω' →
    |Wfun s x y j ω - Wfun s x y j ω'| ≤ 1 / 2 ^ (i + j + r)
  fine_z : ∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, zh ω = zh ω' →
    |Zfun s x y i ω - Zfun s x y i ω'| ≤ 1 / 2 ^ (i + j + r)
  interior_H : Interior θW (2 ^ ((B : ℤ) - i - j)) ε₀ (Wfun s x y j f)
  interior_T : Interior θZ (2 ^ ((B : ℤ) - i - j)) ε₀ (Zfun s x y i f)
  sep_J : ∀ u ∈ J₁, ∀ v ∈ J₂, γ ≤ |u - v|
  mass_J₁ : ω₀ * mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f) ≤
    mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f ∩ {ω | 2 ^ i * (s ω - dleft i (s f)) ∈ J₁})
  mass_J₂ : ω₀ * mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f) ≤
    mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f ∩ {ω | 2 ^ i * (s ω - dleft i (s f)) ∈ J₂})
  sep_B : ∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, bh ω = β₁ → bh ω' = β₂ →
    κ₀ ≤ 2 ^ j * |x ω - x ω'|
  pos₁ : 0 < mass σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁}))
  pos₂ : 0 < mass σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂}))
  kl₁ : kl σ (fun ω => (ah ω, wh ω)) (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁}))
    (Pev s x i j f ∩ Hev s x y θW B i j f) ≤ χ
  kl₂ : kl σ (fun ω => (ah ω, wh ω)) (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂}))
    (Pev s x i j f ∩ Hev s x y θW B i j f) ≤ χ
  kl₁' : avg σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁}))
    ((Tev s x y θZ B i j f).indicator fun ω => kl σ ah
      (Pev s x i j f ∩ (Tev s x y θZ B i j f ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}))
      (Pev s x i j f ∩ Tev s x y θZ B i j f)) ≤ χ
  kl₂' : avg σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂}))
    ((Tev s x y θZ B i j f).indicator fun ω => kl σ ah
      (Pev s x i j f ∩ (Tev s x y θZ B i j f ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}))
      (Pev s x i j f ∩ Tev s x y θZ B i j f)) ≤ χ

theorem eq7_13 (c : ℕ) (ε₀ γ κ₀ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hκ₀ : 0 < κ₀) :
    ∃ C₁₂ : ℝ, 0 < C₁₂ ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ ω₀ : ℝ, 0 < ω₀ →
    ∃ r : ℕ, ∃ χ : ℝ, 0 < χ ∧
    ∀ {Ω : Type u} [Fintype Ω] (σ : Ω → ℝ) (s x y : Ω → ℝ) (f : Ω) (i j k : ℕ)
      (θW θZi θZk : ℝ) {α : Type v₁} {β : Type v₂} {γ' : Type v₃} {δ : Type v₄}
      (ah : Ω → α) (bh : Ω → β) (wh : Ω → γ') (zh : Ω → δ) (β₁ β₂ : β) (J₁ J₂ : Set ℝ),
      Lemma7_2Local ε₀ γ κ₀ ω₀ χ B r σ s x y f i j θW θZi ah bh wh zh β₁ β₂ J₁ J₂ →
      B ≤ i → k ≤ i → i ≤ k + B →
      Interior θZk (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2)) (Zfun s x y k f) →
      Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
        (Wfun s x y j f) →
      (B : ℝ) - Real.logb 2 C₁₂ -
          Real.logb 2 (mass σ (cellEv s i f ∩ Gev s x y θZk B c i j k f) /
            mass σ (Gev s x y θZk B c i j k f)) ≤
        fval σ s x y θW c j i f - fval σ s x y θW c j (i - B) f := by
  obtain ⟨C₁₂, hC, B₀, hB⟩ := lemma7_2_local.{u, v₁, v₂, v₃, v₄} c ε₀ γ κ₀ hε₀ hγ hκ₀
  refine ⟨C₁₂, hC, max B₀ c, fun B hB0 ω₀ hω₀ => ?_⟩
  obtain ⟨r, χ, hχ, hmain⟩ := hB B (le_of_max_le_left hB0) ω₀ hω₀
  refine ⟨r, χ, hχ, ?_⟩
  intro Ω _ σ s x y f i j k θW θZi θZk α β γ' δ ah bh wh zh β₁ β₂ J₁ J₂ hL hBi hki hik hNB1 hNB2
  have hbound := hmain σ s x y f i j θW θZi ah bh wh zh β₁ β₂ J₁ J₂ hL.nonneg hL.sample hL.fine_a
    hL.fine_b hL.fine_w hL.fine_z hL.interior_H hL.interior_T hL.sep_J hL.mass_J₁ hL.mass_J₂
    hL.sep_B hL.pos₁ hL.pos₂ hL.kl₁ hL.kl₂ hL.kl₁' hL.kl₂'
  exact eq7_13_of_bound hL.nonneg hL.sample hBi hki hik (le_of_max_le_right hB0) θW θZk C₁₂ hC
    hbound hNB1 hNB2

end Halving.Covariance
