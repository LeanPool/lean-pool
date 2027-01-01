/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.Lemma72
public import LeanPool.PlanarHalvingLines.Covariance.Nested

/-! # Local covariance after restricting to grid events -/

@[expose] public section

namespace Halving.Covariance

open Finset

universe u v₁ v₂ v₃ v₄

section Transport

variable {Ω : Type*} [Fintype Ω] (σ : Ω → ℝ) (P : Set Ω) [Fintype {ω // ω ∈ P}]

theorem sum_subtype_val (g : Ω → ℝ) :
    ∑ ω' : {ω // ω ∈ P}, g ω'.val = ∑ ω, P.indicator g ω := by
  classical
  rw [← Finset.sum_subtype (univ.filter (· ∈ P)) (by simp) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ P <;> simp [h]

theorem mass_preimage_val (E : Set Ω) :
    mass (fun ω' : {ω // ω ∈ P} => σ ω'.val) (Subtype.val ⁻¹' E) = mass σ (P ∩ E) := by
  unfold mass
  have e : ∀ ω' : {ω // ω ∈ P},
      (Subtype.val ⁻¹' E).indicator (fun ω' : {ω // ω ∈ P} => σ ω'.val) ω' =
          E.indicator σ ω'.val := by
    intro ω'
    by_cases h : ω'.val ∈ E
    · rw [Set.indicator_of_mem (show ω' ∈ Subtype.val ⁻¹' E from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show ω' ∉ Subtype.val ⁻¹' E from h),
        Set.indicator_of_notMem h]
  rw [Finset.sum_congr rfl fun ω' _ => e ω', sum_subtype_val P (E.indicator σ)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Set.indicator_indicator]

theorem avg_preimage_val (E : Set Ω) (Φ : Ω → ℝ) :
    avg (fun ω' : {ω // ω ∈ P} => σ ω'.val) (Subtype.val ⁻¹' E) (fun ω' => Φ ω'.val) =
      avg σ (P ∩ E) Φ := by
  unfold avg
  rw [mass_preimage_val]
  congr 1
  have e : ∀ ω' : {ω // ω ∈ P},
      (Subtype.val ⁻¹' E).indicator (fun ω' : {ω // ω ∈ P} => σ ω'.val) ω' * Φ ω'.val =
        E.indicator σ ω'.val * Φ ω'.val := by
    intro ω'
    by_cases h : ω'.val ∈ E
    · rw [Set.indicator_of_mem (show ω' ∈ Subtype.val ⁻¹' E from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show ω' ∉ Subtype.val ⁻¹' E from h),
        Set.indicator_of_notMem h]
  calc ∑ ω' : {ω // ω ∈ P}, (Subtype.val ⁻¹' E).indicator (fun ω' : {ω // ω ∈ P} => σ ω'.val) ω' *
        Φ ω'.val = ∑ ω' : {ω // ω ∈ P}, (fun ω => E.indicator σ ω * Φ ω) ω'.val :=
        Finset.sum_congr rfl fun ω' _ => e ω'
    _ = ∑ ω, P.indicator (fun ω => E.indicator σ ω * Φ ω) ω :=
        sum_subtype_val P (fun ω => E.indicator σ ω * Φ ω)
    _ = ∑ ω, (P ∩ E).indicator σ ω * Φ ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hP : ω ∈ P <;> by_cases hE : ω ∈ E <;> simp [hP, hE]

theorem kl_preimage_val {α : Type*} (X : Ω → α) (E F : Set Ω) :
    kl (fun ω' : {ω // ω ∈ P} => σ ω'.val) (fun ω' => X ω'.val) (Subtype.val ⁻¹' E)
      (Subtype.val ⁻¹' F) = kl σ X (P ∩ E) (P ∩ F) := by
  unfold kl
  have e : ∀ (A : Set Ω) (ω' : {ω // ω ∈ P}),
      mass (fun ω' : {ω // ω ∈ P} => σ ω'.val)
        (Subtype.val ⁻¹' A ∩ (fun ω' : {ω // ω ∈ P} => X ω'.val) ⁻¹' {X ω'.val}) =
        mass σ (P ∩ A ∩ X ⁻¹' {X ω'.val}) := by
    intro A ω'
    rw [Set.inter_assoc]
    exact mass_preimage_val σ P (A ∩ X ⁻¹' {X ω'.val})
  simp only [e, mass_preimage_val]
  exact avg_preimage_val σ P E (fun ω => Real.logb 2
    (mass σ (P ∩ E ∩ X ⁻¹' {X ω}) / mass σ (P ∩ E) /
      (mass σ (P ∩ F ∩ X ⁻¹' {X ω}) / mass σ (P ∩ F))))

end Transport

/-- The pev given by `cellEv s i f ∩ cellEv x j f`. -/
def Pev {Ω : Type*} (s x : Ω → ℝ) (i j : ℕ) (f : Ω) : Set Ω := cellEv s i f ∩ cellEv x j f

/-- The tev given by `gridEv (Zfun s x y i) θZ (2 ^ ((B : ℤ) - i - j)) f`. -/
noncomputable def Tev {Ω : Type*} (s x y : Ω → ℝ) (θZ : ℝ) (B i j : ℕ) (f : Ω) : Set Ω :=
  gridEv (Zfun s x y i) θZ (2 ^ ((B : ℤ) - i - j)) f

theorem two_pow_mul_zpow (i j m : ℕ) :
    (2 : ℝ) ^ (i + j) * 2 ^ ((m : ℤ) - i - j) = 2 ^ m := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_natCast]
  congr 1
  push_cast
  ring

theorem two_pow_mul_one_div (n r : ℕ) : (2 : ℝ) ^ n * (1 / 2 ^ (n + r)) = 1 / 2 ^ r := by
  rw [pow_add]
  field_simp

theorem lemma7_2_local (c : ℕ) (ε₀ γ κ₀ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hκ₀ : 0 < κ₀) :
    ∃ C₁₂ : ℝ, 0 < C₁₂ ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ ω₀ : ℝ, 0 < ω₀ →
    ∃ r : ℕ, ∃ χ : ℝ, 0 < χ ∧
    ∀ {Ω : Type u} [Fintype Ω] (σ : Ω → ℝ) (s x y : Ω → ℝ) (f : Ω) (i j : ℕ) (θW θZ : ℝ)
      {α : Type v₁} {β : Type v₂} {γ' : Type v₃} {δ : Type v₄}
      (ah : Ω → α) (bh : Ω → β) (wh : Ω → γ') (zh : Ω → δ) (β₁ β₂ : β) (J₁ J₂ : Set ℝ),
      (∀ ω, 0 ≤ σ ω) → σ f ≠ 0 →
      (∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, ah ω = ah ω' →
        |s ω - s ω'| ≤ 1 / 2 ^ (i + r)) →
      (∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, bh ω = bh ω' →
        |x ω - x ω'| ≤ 1 / 2 ^ (j + r)) →
      (∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, wh ω = wh ω' →
        |Wfun s x y j ω - Wfun s x y j ω'| ≤ 1 / 2 ^ (i + j + r)) →
      (∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, zh ω = zh ω' →
        |Zfun s x y i ω - Zfun s x y i ω'| ≤ 1 / 2 ^ (i + j + r)) →
      Interior θW (2 ^ ((B : ℤ) - i - j)) ε₀ (Wfun s x y j f) →
      Interior θZ (2 ^ ((B : ℤ) - i - j)) ε₀ (Zfun s x y i f) →
      (∀ u ∈ J₁, ∀ v ∈ J₂, γ ≤ |u - v|) →
      ω₀ * mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f) ≤
        mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f ∩
          {ω | 2 ^ i * (s ω - dleft i (s f)) ∈ J₁}) →
      ω₀ * mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f) ≤
        mass σ (Pev s x i j f ∩ Tev s x y θZ B i j f ∩
          {ω | 2 ^ i * (s ω - dleft i (s f)) ∈ J₂}) →
      (∀ ω ∈ Pev s x i j f, ∀ ω' ∈ Pev s x i j f, bh ω = β₁ → bh ω' = β₂ →
        κ₀ ≤ 2 ^ j * |x ω - x ω'|) →
      0 < mass σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁})) →
      0 < mass σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂})) →
      kl σ (fun ω => (ah ω, wh ω)) (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁}))
        (Pev s x i j f ∩ Hev s x y θW B i j f) ≤ χ →
      kl σ (fun ω => (ah ω, wh ω)) (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂}))
        (Pev s x i j f ∩ Hev s x y θW B i j f) ≤ χ →
      avg σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₁}))
        ((Tev s x y θZ B i j f).indicator fun ω => kl σ ah
          (Pev s x i j f ∩ (Tev s x y θZ B i j f ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}))
          (Pev s x i j f ∩ Tev s x y θZ B i j f)) ≤ χ →
      avg σ (Pev s x i j f ∩ (Hev s x y θW B i j f ∩ {ω | bh ω = β₂}))
        ((Tev s x y θZ B i j f).indicator fun ω => kl σ ah
          (Pev s x i j f ∩ (Tev s x y θZ B i j f ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}))
          (Pev s x i j f ∩ Tev s x y θZ B i j f)) ≤ χ →
      mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f ∩
          {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)}) ≤
        C₁₂ / 2 ^ B * mass σ (cellEv s i f ∩ cellEv x j f ∩ Hev s x y θW B i j f) := by
  obtain ⟨C₁₂, hC, B₀, hB⟩ := lemma7_2.{u, v₁, v₂, v₃, v₄} c ε₀ γ κ₀ hε₀ hγ hκ₀
  refine ⟨C₁₂, hC, B₀, fun B hB0 ω₀ hω₀ => ?_⟩
  obtain ⟨r, χ, hχ, hmain⟩ := hB B hB0 ω₀ hω₀
  refine ⟨r, χ, hχ, ?_⟩
  intro Ω _ σ s x y f i j θW θZ α β γ' δ ah bh wh zh β₁ β₂ J₁ J₂ hσ hf hah hbh hwh hzh hIW hIZ
    hJ hJ₁ hJ₂ hsep hpos₁ hpos₂ hkl₁ hkl₂ hkl₁' hkl₂'
  classical
  set P := Pev s x i j f with hPdef
  set Hs := Hev s x y θW B i j f with hHs
  set Ts := Tev s x y θZ B i j f with hTs
  set si := dleft i (s f) with hsi
  set xj := dleft j (x f) with hxj
  have hfP : f ∈ P := ⟨rfl, rfl⟩
  let f' : {ω // ω ∈ P} := ⟨f, hfP⟩
  let μ' : {ω // ω ∈ P} → ℝ := fun ω' => σ ω'.val
  let a' : {ω // ω ∈ P} → ℝ := fun ω' => 2 ^ i * (s ω'.val - si)
  let b' : {ω // ω ∈ P} → ℝ := fun ω' => 2 ^ j * (x ω'.val - xj)
  let z' : {ω // ω ∈ P} → ℝ := fun ω' => 2 ^ (i + j) * (y ω'.val - si * x ω'.val)
  let w' : {ω // ω ∈ P} → ℝ := fun ω' => z' ω' - a' ω' * b' ω'
  have hsiω : ∀ ω' : {ω // ω ∈ P}, dleft i (s ω'.val) = si := fun ω' =>
    dleft_eq_of_dcell_eq ω'.property.1
  have hxjω : ∀ ω' : {ω // ω ∈ P}, dleft j (x ω'.val) = xj := fun ω' =>
    dleft_eq_of_dcell_eq ω'.property.2
  have hw' : ∀ ω' : {ω // ω ∈ P}, w' ω' = 2 ^ (i + j) * (Wfun s x y j ω'.val - si * xj) := by
    intro ω'
    simp only [w', z', a', b', Wfun, hxjω ω', pow_add]
    ring
  have hz' : ∀ ω' : {ω // ω ∈ P}, z' ω' = 2 ^ (i + j) * Zfun s x y i ω'.val := by
    intro ω'
    simp only [z', Zfun, hsiω ω']
  have h2ij : (0 : ℝ) < 2 ^ (i + j) := by positivity
  have hwdiff : ∀ ω' ω'' : {ω // ω ∈ P},
      |w' ω' - w' ω''| = 2 ^ (i + j) * |Wfun s x y j ω'.val - Wfun s x y j ω''.val| := by
    intro ω' ω''
    rw [hw', hw', ← mul_sub, abs_mul, abs_of_pos h2ij]
    congr 1
    ring_nf
  have hzdiff : ∀ ω' ω'' : {ω // ω ∈ P},
      |z' ω' - z' ω''| = 2 ^ (i + j) * |Zfun s x y i ω'.val - Zfun s x y i ω''.val| := by
    intro ω' ω''
    rw [hz', hz', ← mul_sub, abs_mul, abs_of_pos h2ij]
  have hunit : ∀ (n : ℕ) (g : Ω → ℝ) (ω : Ω), dcell n (g ω) = dcell n (g f) →
      0 ≤ 2 ^ n * (g ω - dleft n (g f)) ∧ 2 ^ n * (g ω - dleft n (g f)) ≤ 1 := by
    intro n g ω h
    have h1 := dleft_le n (g ω)
    have h2 := lt_dleft_add n (g ω)
    rw [dleft_eq_of_dcell_eq h] at h1 h2
    have h3 : (2 : ℝ) ^ n * (1 / 2 ^ n) = 1 := by field_simp
    constructor
    · exact mul_nonneg (by positivity) (by linarith)
    · have : (2 : ℝ) ^ n * (g ω - dleft n (g f)) ≤ 2 ^ n * (1 / 2 ^ n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  have key := hmain (Ω := {ω // ω ∈ P}) μ' a' b' w' z' (fun ω' => ah ω'.val) (fun ω' => bh ω'.val)
    (fun ω' => wh ω'.val) (fun ω' => zh ω'.val) (Subtype.val ⁻¹' Hs) (Subtype.val ⁻¹' Ts) f' β₁ β₂
    J₁ J₂ (fun ω' => hσ ω'.val) (fun ω' => hunit i s ω'.val ω'.property.1)
        (fun ω' => hunit j x ω'.val ω'.property.2)
    (fun ω' => rfl)
    (fun ω' ω'' h => by
      have := hah ω'.val ω'.property ω''.val ω''.property h
      simp only [a']
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ i),
        show s ω'.val - si - (s ω''.val - si) = s ω'.val - s ω''.val by
            ring, ← two_pow_mul_one_div i r]
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (fun ω' ω'' h => by
      have := hbh ω'.val ω'.property ω''.val ω''.property h
      simp only [b']
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ j),
        show x ω'.val - xj - (x ω''.val - xj) = x ω'.val - x ω''.val by
            ring, ← two_pow_mul_one_div j r]
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (fun ω' ω'' h => by
      have := hwh ω'.val ω'.property ω''.val ω''.property h
      rw [hwdiff, ← two_pow_mul_one_div (i + j) r]
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (fun ω' ω'' h => by
      have := hzh ω'.val ω'.property ω''.val ω''.property h
      rw [hzdiff, ← two_pow_mul_one_div (i + j) r]
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (fun ω' h => by
      change gcell θW (2 ^ ((B : ℤ) - i - j)) (Wfun s x y j ω'.val) =
        gcell θW (2 ^ ((B : ℤ) - i - j)) (Wfun s x y j f)
      apply gcell_eq_of_interior (by positivity) hIW
      rw [hwdiff, ← two_pow_mul_zpow i j B] at h
      have h' : 2 ^ (i + j) * |Wfun s x y j ω'.val - Wfun s x y j f| ≤
          2 ^ (i + j) * (ε₀ * 2 ^ ((B : ℤ) - i - j)) := by linarith
      exact le_of_mul_le_mul_left h' h2ij)
    (fun ω' h => by
      change gcell θZ (2 ^ ((B : ℤ) - i - j)) (Zfun s x y i ω'.val) =
        gcell θZ (2 ^ ((B : ℤ) - i - j)) (Zfun s x y i f)
      apply gcell_eq_of_interior (by positivity) hIZ
      rw [hzdiff, ← two_pow_mul_zpow i j B] at h
      have h' : 2 ^ (i + j) * |Zfun s x y i ω'.val - Zfun s x y i f| ≤
          2 ^ (i + j) * (ε₀ * 2 ^ ((B : ℤ) - i - j)) := by linarith
      exact le_of_mul_le_mul_left h' h2ij)
    (by
      rw [mass_preimage_val]
      exact mass_pos_of_mem hσ (E := P ∩ Ts) ⟨hfP, rfl⟩ hf)
    hJ
    (by
      have e1 := mass_preimage_val σ P Ts
      have e2 := mass_preimage_val σ P (Ts ∩ {ω | 2 ^ i * (s ω - si) ∈ J₁})
      rw [Set.inter_assoc] at hJ₁
      calc ω₀ * mass μ' (Subtype.val ⁻¹' Ts) = ω₀ * mass σ (P ∩ Ts) := by rw [e1]
        _ ≤ mass σ (P ∩ (Ts ∩ {ω | 2 ^ i * (s ω - si) ∈ J₁})) := hJ₁
        _ = _ := e2.symm)
    (by
      have e1 := mass_preimage_val σ P Ts
      have e2 := mass_preimage_val σ P (Ts ∩ {ω | 2 ^ i * (s ω - si) ∈ J₂})
      rw [Set.inter_assoc] at hJ₂
      calc ω₀ * mass μ' (Subtype.val ⁻¹' Ts) = ω₀ * mass σ (P ∩ Ts) := by rw [e1]
        _ ≤ mass σ (P ∩ (Ts ∩ {ω | 2 ^ i * (s ω - si) ∈ J₂})) := hJ₂
        _ = _ := e2.symm)
    (fun ω' ω'' h1 h2 => by
      have := hsep ω'.val ω'.property ω''.val ω''.property h1 h2
      simp only [b']
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ j),
        show x ω'.val - xj - (x ω''.val - xj) = x ω'.val - x ω''.val by ring]
      exact this)
    ((mass_preimage_val σ P (Hs ∩ {ω | bh ω = β₁})).trans_gt hpos₁)
    ((mass_preimage_val σ P (Hs ∩ {ω | bh ω = β₂})).trans_gt hpos₂)
    ((kl_preimage_val σ P (fun ω => (ah ω, wh ω)) (Hs ∩ {ω | bh ω = β₁}) Hs).trans_le hkl₁)
    ((kl_preimage_val σ P (fun ω => (ah ω, wh ω)) (Hs ∩ {ω | bh ω = β₂}) Hs).trans_le hkl₂)
    (by
      refine le_of_eq_of_le ?_ hkl₁'
      rw [← avg_preimage_val σ P]
      congr 1
      funext ω'
      by_cases h : ω'.val ∈ Ts
      · rw [Set.indicator_of_mem (show ω' ∈ Subtype.val ⁻¹' Ts from h), Set.indicator_of_mem h]
        exact kl_preimage_val σ P ah (Ts ∩ {ω | bh ω = bh ω'.val ∧ zh ω = zh ω'.val}) Ts
      · rw [Set.indicator_of_notMem (show ω' ∉ Subtype.val ⁻¹' Ts from h),
          Set.indicator_of_notMem h])
    (by
      refine le_of_eq_of_le ?_ hkl₂'
      rw [← avg_preimage_val σ P]
      congr 1
      funext ω'
      by_cases h : ω'.val ∈ Ts
      · rw [Set.indicator_of_mem (show ω' ∈ Subtype.val ⁻¹' Ts from h), Set.indicator_of_mem h]
        exact kl_preimage_val σ P ah (Ts ∩ {ω | bh ω = bh ω'.val ∧ zh ω = zh ω'.val}) Ts
      · rw [Set.indicator_of_notMem (show ω' ∉ Subtype.val ⁻¹' Ts from h),
          Set.indicator_of_notMem h])
  have hset : Subtype.val ⁻¹' Hs ∩ {ω' | |w' ω' - w' f'| ≤ 2 ^ c} =
      Subtype.val ⁻¹' (Hs ∩ {ω | |Wfun s x y j ω - Wfun s x y j f| ≤ 2 ^ ((c : ℤ) - i - j)}) := by
    ext ω'
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hwdiff, ← two_pow_mul_zpow i j c]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, le_of_mul_le_mul_left h2 h2ij⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, mul_le_mul_of_nonneg_left h2 h2ij.le⟩
  rw [hset, mass_preimage_val, mass_preimage_val, ← Set.inter_assoc] at key
  exact key

end Halving.Covariance
