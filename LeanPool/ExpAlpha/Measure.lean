/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Bridge1
public import LeanPool.ExpAlpha.Endgame

/-!
# The bridge (constraints for large H) and the measure theorem.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

theorem Tf_ge_rat (d e : ℕ) (ε : ℚ) (H : ℕ) :
    ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) ≤ ((Tf d e ε H : ℕ) : ℚ) := Nat.le_ceil _

theorem Mf_ge_rat (Γc cM : ℕ) (ε : ℚ) (H : ℕ) :
    ε * (Γc : ℚ) * (H : ℚ) + (cM : ℚ) ≤ ((Mf Γc cM ε H : ℕ) : ℚ) := by
  classical
  have h : ε * (Γc : ℚ) * (H : ℚ) ≤ ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  unfold Mf
  push_cast
  linarith

theorem bridge (n : ℕ) (hn : 2 ≤ n) (d e : ℕ) (he : 0 < e) (hde : e ≤ d) (c0 Cs R Cc : ℝ)
    (hc0 : 1 ≤ c0) (hCs : 1 ≤ Cs) (hR : 1 ≤ R) (hCc : 1 ≤ Cc) (D : ℕ) (hD : 1 ≤ D)
    (Ωc Γc : ℕ) (hΩc : 1 ≤ Ωc) (ε : ℚ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (cM : ℕ)
    (hν : (n : ℝ) - δ ≤ (d : ℝ) / (e : ℝ) - (ε : ℝ) * (1 + (Γc : ℝ)) - δ / 3) :
    ∃ H1 : ℕ, ∀ H : ℕ, H1 ≤ H →
      1 ≤ H ∧ 0 < Tf d e ε H ∧ e * Tf d e ε H < d * (H + 1) ∧
      H + Mf Γc cM ε H ≤ Tf d e ε H ∧
      HtB Ωc D R (BhB d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H)) H (Mf Γc cM ε H)
        ≤ ((H : ℝ) ^ H) ^ (1 + δ) ∧
      SmB Γc (n * Ωc) D R Cc (BhB d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H)) H (Tf d e ε H)
          (Mf Γc cM ε H)
        ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) := by
  classical
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  have hde' : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast hde
  have hd1 : 1 ≤ d := le_trans he hde
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hε0 : (ε : ℝ) ≠ 0 := hεr.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΓ0 : (0 : ℝ) ≤ (Γc : ℝ) := Nat.cast_nonneg _
  have hεΓ : 0 ≤ (ε : ℝ) * (Γc : ℝ) := mul_nonneg hεr.le hΓ0
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (d : ℝ) / (e : ℝ) := ⟨_, rfl⟩
  rw [← hμ] at hν
  have hμe : μ * (e : ℝ) = (d : ℝ) := by
    rw [hμ]
    field_simp
  have hμε : 1 ≤ μ - (ε : ℝ) := by linarith
  have hq0 : 0 ≤ (d : ℚ) / (e : ℚ) - ε := by
    have h : (0 : ℝ) ≤ (((d : ℚ) / (e : ℚ) - ε : ℚ) : ℝ) := by
      push_cast
      rw [← hμ]
      linarith
    exact_mod_cast h
  have hTge : ∀ H : ℕ, (μ - (ε : ℝ)) * (H : ℝ) ≤ (Tf d e ε H : ℝ) := fun H => by
    have h := Tf_ge d e ε H
    rw [← hμ] at h
    exact h
  have hTle : ∀ H : ℕ, (Tf d e ε H : ℝ) ≤ (μ - (ε : ℝ)) * (H : ℝ) + 1 := fun H => by
    have h := Tf_le d e ε H hq0
    rw [← hμ] at h
    exact h
  have hTt : ∀ H, 1 ≤ H → (Tf d e ε H : ℝ) ≤ (μ + 1) * H := by
    intro H hH
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 := hTle H
    have p : 0 ≤ (ε : ℝ) * (H : ℝ) := mul_nonneg hεr.le (by linarith)
    linarith
  have hMm : ∀ H, 1 ≤ H → (Mf Γc cM ε H : ℝ) ≤ ((ε : ℝ) * (Γc : ℝ) + 1 + (cM : ℝ)) * H := by
    intro H hH
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 := Mf_le Γc cM ε H hε.le
    have p : 0 ≤ (cM : ℝ) * ((H : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = μ / (ε : ℝ) := ⟨_, rfl⟩
  have hμpos : 0 < μ := by linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκdef]
    exact div_nonneg hμpos.le hεr.le
  have hBhEB := EB_BhBk d e hd1 c0 Cs R Cc hc0 hCs hR hCc D hD (n * Ωc)
    (Nat.mul_pos (by omega) hΩc) (fun H => Tf d e ε H) (μ + 1) hTt κ hκ0
  obtain ⟨Ha, hHa⟩ := HtB_le Ωc D R hR
    (fun H => BhBk d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ) hBhEB
    (fun H => Mf Γc cM ε H) _ hMm δ hδ
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = μ - (ε : ℝ) * (1 + (Γc : ℝ)) - δ / 3 := ⟨_, rfl⟩
  rw [← hνdef] at hν
  have hν1 : 1 ≤ ν := by linarith
  obtain ⟨Hb, hHb⟩ := SmB_le Γc (n * Ωc) D hD R Cc hR hCc
    (fun H => BhBk d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ) hBhEB
    (fun H => Tf d e ε H) (fun H => Mf Γc cM ε H) (μ + 1) _ hTt hMm ν δ ((n : ℝ) - 1 - 2 * δ)
    hν1 hδ (by linarith)
  refine ⟨max (max Ha Hb) (max (max ⌈1 / (ε : ℝ)⌉₊ ⌈3 * ((cM : ℝ) + 1) / δ⌉₊)
    (max (3 * (cM + 1)) 1)), ?_⟩
  intro H hH
  have hHa' : Ha ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHb' : Hb ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH2 := le_trans (le_max_right _ _) hH
  have hHε : ⌈1 / (ε : ℝ)⌉₊ ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH2
  have hHδ : ⌈3 * ((cM : ℝ) + 1) / δ⌉₊ ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH2
  have hH3 : 3 * (cM + 1) ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH2
  have hH1 : 1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH2
  have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hH0r : (0 : ℝ) ≤ (H : ℝ) := by linarith
  have hHne : (H : ℝ) ≠ 0 := by
    intro h
    rw [h] at hH1r
    norm_num at hH1r
  have hεH : 1 ≤ (ε : ℝ) * (H : ℝ) := by
    have h : 1 / (ε : ℝ) ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hHε)
    have h2 := mul_le_mul_of_nonneg_left h hεr.le
    rw [mul_one_div_cancel hε0] at h2
    exact h2
  have hδH : (cM : ℝ) + 1 ≤ δ / 3 * (H : ℝ) := by
    have h : 3 * ((cM : ℝ) + 1) / δ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hHδ)
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ δ / 3)
    have hδ0 : δ ≠ 0 := hδ.ne'
    have e : δ / 3 * (3 * ((cM : ℝ) + 1) / δ) = (cM : ℝ) + 1 := by
      field_simp
    rw [e] at h2
    exact h2
  have h3H : 3 * ((cM : ℝ) + 1) ≤ (H : ℝ) := by exact_mod_cast hH3
  have hT1 := hTge H
  have hT2 := hTle H
  have hM1 := Mf_ge Γc cM ε H
  have hM2 := Mf_le Γc cM ε H hε.le
  have hx : (e : ℝ) * ((μ - (ε : ℝ)) * (H : ℝ) + 1)
      = (d : ℝ) * (H : ℝ) - (e : ℝ) * ((ε : ℝ) * (H : ℝ)) + (e : ℝ) := by
    rw [← hμe]
    ring
  have heT : (e : ℝ) * (Tf d e ε H : ℝ) ≤ (e : ℝ) * ((μ - (ε : ℝ)) * (H : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hT2 he'.le
  have heε : (e : ℝ) * 1 ≤ (e : ℝ) * ((ε : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_left hεH he'.le
  have hnum : (e : ℝ) * (Tf d e ε H : ℝ) ≤ (d : ℝ) * (H : ℝ) := by linarith
  have hcast1 : ((e * Tf d e ε H : ℕ) : ℝ) = (e : ℝ) * (Tf d e ε H : ℝ) := Nat.cast_mul _ _
  have hcast2 : ((d * (H + 1) : ℕ) : ℝ) = (d : ℝ) * ((H : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hc2 : e * Tf d e ε H < d * (H + 1) := by
    have h : ((e * Tf d e ε H : ℕ) : ℝ) < ((d * (H + 1) : ℕ) : ℝ) := by
      rw [hcast1, hcast2]
      linarith
    exact_mod_cast h
  have hc1 : 0 < Tf d e ε H := by
    have h1 : 1 ≤ (μ - (ε : ℝ)) * (H : ℝ) := one_le_mul_of_one_le_of_one_le hμε hH1r
    have h : (0 : ℝ) < (Tf d e ε H : ℝ) := by linarith
    exact_mod_cast h
  have hg3 : (1 : ℝ) / 3 ≤ μ - (ε : ℝ) * (1 + (Γc : ℝ)) - 1 := by linarith
  have hg3H : (1 / 3) * (H : ℝ) ≤ (μ - (ε : ℝ) * (1 + (Γc : ℝ)) - 1) * (H : ℝ) :=
    mul_le_mul_of_nonneg_right hg3 hH0r
  have hc3r : (H : ℝ) + (Mf Γc cM ε H : ℝ) ≤ (Tf d e ε H : ℝ) := by linarith
  have hc3 : H + Mf Γc cM ε H ≤ Tf d e ε H := by exact_mod_cast hc3r
  have hMT : Mf Γc cM ε H ≤ Tf d e ε H := by omega
  have hJ : ν * (H : ℝ) ≤ ((Tf d e ε H - Mf Γc cM ε H : ℕ) : ℝ) := by
    rw [Nat.cast_sub hMT, hνdef]
    linarith
  have hκle : ((e * Tf d e ε H : ℕ) : ℝ)
      / (((d * (H + 1) : ℕ) : ℝ) - ((e * Tf d e ε H : ℕ) : ℝ)) ≤ κ := by
    rw [hcast1, hcast2, hκdef]
    have hden : (e : ℝ) * ((ε : ℝ) * (H : ℝ))
        ≤ (d : ℝ) * ((H : ℝ) + 1) - (e : ℝ) * (Tf d e ε H : ℝ) := by linarith
    have hdenpos : 0 < (e : ℝ) * ((ε : ℝ) * (H : ℝ)) := mul_pos he' (by linarith)
    have h1 := div_le_div₀ (mul_nonneg (by linarith) hH0r) hnum hdenpos hden
    have e2 : (d : ℝ) * (H : ℝ) / ((e : ℝ) * ((ε : ℝ) * (H : ℝ))) = μ / (ε : ℝ) := by
      rw [hμ]
      field_simp
    rw [e2] at h1
    exact h1
  have hBeq := BhBk_eq d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ hκle
  refine ⟨hH1, hc1, hc2, hc3, ?_, ?_⟩
  · rw [hBeq]
    exact hHa H hHa'
  · rw [hBeq]
    exact hHb H hHb' hJ

private theorem exists_measure_error {n ε : ℝ} (hnr : 2 ≤ n) (hε : 0 < ε) :
    ∃ δ > 0, n * δ < 1 ∧ δ ≤ 1 ∧
      (1 + δ) * (1 + δ) * (n - 1) ≤ (n - 1 + ε) * (1 - n * δ) := by
  have p1 : 0 ≤ n * (n - 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ n * ε := mul_nonneg (by linarith) hε.le
  obtain ⟨Den, hDen⟩ : ∃ Den : ℝ,
      Den = 3 * (n - 1) + n * (n - 1) + n * ε + 1 := ⟨_, rfl⟩
  have hDenpos : 0 < Den := by
    rw [hDen]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / Den := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε hDenpos
  have hδDen : δ * Den = ε := by
    rw [hδdef]
    field_simp
  have hδDen' : δ * (3 * (n - 1) + n * (n - 1) + n * ε + 1) = ε := by
    rw [← hDen]
    exact hδDen
  have hnδ : n * δ < 1 := by
    by_contra h
    have h1 : 1 ≤ n * δ := not_lt.mp h
    have h2 := mul_le_mul_of_nonneg_right h1 hDenpos.le
    have h3 : n * δ * Den = n * ε := by rw [mul_assoc, hδDen]
    rw [h3, hDen] at h2
    linarith
  have hδ1 : δ ≤ 1 := by
    have h : 2 * δ ≤ n * δ := mul_le_mul_of_nonneg_right hnr hδ.le
    linarith
  have hE : (1 + δ) * (1 + δ) * (n - 1) ≤ (n - 1 + ε) * (1 - n * δ) := by
    have hδδ : δ * δ ≤ δ := by
      have h := mul_le_mul_of_nonneg_left hδ1 hδ.le
      rw [mul_one] at h
      exact h
    have p := mul_le_mul_of_nonneg_left hδδ (by linarith : (0 : ℝ) ≤ n - 1)
    nlinarith [p, hδDen', hδ.le]
  exact ⟨δ, hδ, hnδ, hδ1, hE⟩

private theorem measure_order_condition {n H c0' : ℕ} {η : ℝ} (hnr : 2 ≤ (n : ℝ))
    (hη0 : 0 < η) (hηlt : η < 1) (hη3 : 3 * (n : ℝ) * η = 1)
    (hηdef : η = 1 / (3 * (n : ℝ))) (hHb : 5 * n * n * c0' + 1 ≤ H)
    (T : ℕ) (h1 : ((n : ℝ) - 2 / 3) * (H : ℝ) ≤ T) :
    ((n : ℝ) - 1) * (H : ℝ) < (1 - η) * ((T : ℝ) - (n : ℝ) * (c0' : ℝ)) := by
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hn : 0 < (n : ℝ) := by linarith only [hnr]
  have hden : (0 : ℝ) < 5 * (n : ℝ) := mul_pos (by norm_num) hn
  have hsize : 5 * (n : ℝ) * (n : ℝ) * (c0' : ℝ) + 1 ≤ H := by exact_mod_cast hHb
  have hcoefficient : (n : ℝ) * (c0' : ℝ) ≤ (H : ℝ) / (5 * (n : ℝ)) :=
    (le_div_iff₀ hden).2 (by nlinarith only [hsize])
  have hηH : η * (H : ℝ) = (H : ℝ) / (3 * (n : ℝ)) := by
    rw [hηdef, one_div, inv_mul_eq_div]
  have hfractions : 2 / 3 * ((H : ℝ) / (3 * (n : ℝ))) =
      10 / 9 * ((H : ℝ) / (5 * (n : ℝ))) := by
    field_simp
    ring
  have hgap : (n : ℝ) * (c0' : ℝ) < 2 / 3 * (η * (H : ℝ)) := by
    rw [hηH, hfractions]
    linarith only [hcoefficient, div_pos hH hden]
  have hbalance : (1 - η) * (((n : ℝ) - 2 / 3) * (H : ℝ)) =
      ((n : ℝ) - 1) * (H : ℝ) + 2 / 3 * (η * (H : ℝ)) := by
    have h := congrArg (fun x : ℝ ↦ x * (H : ℝ)) hη3
    linarith only [h]
  have hT := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hηlt.le)
  have hnonneg : 0 ≤ η * ((n : ℝ) * (c0' : ℝ)) :=
    mul_nonneg hη0.le (mul_nonneg hn.le (Nat.cast_nonneg _))
  calc
    _ < (1 - η) * (((n : ℝ) - 2 / 3) * (H : ℝ)) - (n : ℝ) * (c0' : ℝ) := by
      rw [hbalance]
      linarith only [hgap]
    _ ≤ _ := by linarith only [hT, hnonneg]


variable {K : Type*} [Field K] [NumberField K] {𝔅 : Type*} [Fintype 𝔅]

local notation "φ" => algebraMap (𝓞 K) K

/-- **The measure theorem** (Theorem 3.13 of the 1984 book, for `n ≥ 2` numbers
`θ_i = ∑_β c_{iβ} exp(b_β)` with `D b_β` and `c_{iβ}` algebraic integers of `K`, the functions
`f_i` linearly independent, and `θ_i` invariant under all embeddings of `K`). -/
theorem measure_theorem {n : ℕ} (hn : 2 ≤ n) (bI : 𝔅 → 𝓞 K) (D : ℕ) (hD : 1 ≤ D) (b : 𝔅 → K)
    (hbI : ∀ β, (D : K) * b β = φ (bI β)) (hb : Function.Injective b)
    (cI : Fin n → 𝔅 → 𝓞 K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * φ (cI i β) = 0) → v = 0)
    (θ : Fin n → ℂ)
    (hθ : ∀ (τ : K →+* ℂ) i, ∑ β, τ (φ (cI i β)) * Complex.exp (τ (b β)) = θ i)
    (i0 : Fin n) (hθ0 : θ i0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  classical
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    rw [h] at hnr
    norm_num at hnr
  obtain ⟨δ, hδ, hnδ, hδ1, hE⟩ := exists_measure_error hnr hε
  have hne𝔅 : Nonempty 𝔅 := by
    by_contra hE'
    rw [not_nonempty_iff] at hE'
    have h0 := hc (fun _ => 1) (fun β => (hE'.false β).elim)
    have h1 : (1 : K) = 0 := congrFun h0 ⟨0, by omega⟩
    exact one_ne_zero h1
  obtain ⟨η1, hη1def⟩ : ∃ η1 : ℝ, η1 = δ / (3 * (n : ℝ)) := ⟨_, rfl⟩
  have hη1 : 0 < η1 := by
    rw [hη1def]
    exact div_pos hδ (by linarith)
  have hη1n : (n : ℝ) * η1 = δ / 3 := by
    rw [hη1def]
    field_simp
  obtain ⟨N, hN1, hNr⟩ := exists_ratio_close (fun J => (sumB b J).card) (Fintype.card 𝔅)
    (by show 0 < (sumB b 0).card
        rw [sumB_zero]
        simp) (fun J => card_sumB_le b J) η1 hη1
  have hNr' : (1 - η1) * ((sumB b N).card : ℝ) ≤ ((sumB b (N - 1)).card : ℝ) := hNr
  obtain ⟨ωI, CI, hωI, hCI, hωb, hCb⟩ := exists_system_data (n := n) bI D b hbI cI N
  have hΩ : ∀ w ∈ sumB b (N - 1), ∀ β, b β + w ∈ sumB b N := by
    intro w hw β
    have h := sumB_succ_mem b (N - 1) w hw β
    have e : N - 1 + 1 = N := by omega
    rwa [e] at h
  have hΩne : (sumB b (N - 1)).Nonempty := sumB_nonempty b (N - 1)
  have hΓne : (sumB b N).Nonempty := sumB_nonempty b N
  have hsb0 : 0 ≤ ∑ β, house (φ (bI β)) := Finset.sum_nonneg (fun β _ => house_nonneg _)
  have hsc0 : 0 ≤ ∑ i, ∑ β, house (φ (cI i β)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun β _ => house_nonneg _))
  have hNsb : 0 ≤ (N : ℝ) * ∑ β, house (φ (bI β)) := mul_nonneg (Nat.cast_nonneg N) hsb0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + (N : ℝ) * ∑ β, house (φ (bI β)) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    linarith
  obtain ⟨Cc, hCcdef⟩ : ∃ Cc : ℝ, Cc = 1 + ∑ i, ∑ β, house (φ (cI i β)) := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := by
    rw [hCcdef]
    linarith
  have hRω : ∀ a, house (φ (ωI a)) ≤ R := fun a => (hωb a).trans (by rw [hRdef]; linarith)
  have hCcb : ∀ A a, house (φ (CI A a)) ≤ Cc := fun A a =>
    (hCb A a).trans (by rw [hCcdef]; linarith)
  have hDK : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRA : ∀ A : (sumB b N), house ((A : K)) ≤ R := by
    intro A
    obtain ⟨z, hz1, hz2⟩ := sumB_integral bI D b hbI N (A : K) A.2
    have e : (A : K) = φ z / (D : K) := by
      rw [hz1]
      rw [mul_div_cancel_left₀ _ hDK]
    rw [e]
    exact (house_div_natCast_le _ D (by omega)).trans (hz2.trans (by rw [hRdef]; linarith))
  obtain ⟨d, e, c0, Cs, hepos, hslope, hdle, hc01, hCs1, hpkg⟩ :=
    approx_package b hb cI hc (by omega) D hD (sumB b (N - 1)) (sumB b N) hΩ hΩne ωI CI hωI hCI
      R Cc hR1 hCc1 hRω hRA hCcb
  obtain ⟨Ωc, hΩc⟩ : ∃ Ωc, Ωc = (sumB b (N - 1)).card := ⟨_, rfl⟩
  obtain ⟨Γc, hΓc⟩ : ∃ Γc, Γc = (sumB b N).card := ⟨_, rfl⟩
  rw [← hΩc, ← hΓc] at hslope
  rw [← hΩc, ← hΓc] at hNr'
  have hΩc1 : 1 ≤ Ωc := by
    rw [hΩc]
    exact Finset.card_pos.mpr hΩne
  have hΓc1 : (1 : ℝ) ≤ (Γc : ℝ) := by
    have h : 1 ≤ Γc := by
      rw [hΓc]
      exact Finset.card_pos.mpr hΓne
    exact_mod_cast h
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos
  have hslr : (n : ℝ) * (Ωc : ℝ) * (e : ℝ) ≤ (d : ℝ) * (Γc : ℝ) := by exact_mod_cast hslope
  have key : (n : ℝ) * (1 - η1) * (e : ℝ) ≤ (d : ℝ) := by
    have h1 : (n : ℝ) * ((1 - η1) * (Γc : ℝ)) * (e : ℝ) ≤ (n : ℝ) * (Ωc : ℝ) * (e : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNr' (by linarith))
        (Nat.cast_nonneg e)
    have h2 : (n : ℝ) * (1 - η1) * (e : ℝ) * (Γc : ℝ) ≤ (d : ℝ) * (Γc : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hμge : (n : ℝ) - δ / 3 ≤ (d : ℝ) / (e : ℝ) := by
    have h := div_le_div₀ (Nat.cast_nonneg d) key he' le_rfl
    have e1 : (n : ℝ) * (1 - η1) * (e : ℝ) / (e : ℝ) = (n : ℝ) - δ / 3 := by
      rw [mul_div_assoc, div_self he'.ne', mul_one, mul_sub, mul_one, hη1n]
    rw [e1] at h
    exact h
  have hde : e ≤ d := by
    have h : (e : ℝ) ≤ (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * (1 - η1) := by
        rw [mul_sub, mul_one, hη1n]
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg e)
      linarith
    exact_mod_cast h
  have hΓpos : (0 : ℝ) < 1 + (Γc : ℝ) := by linarith
  obtain ⟨εq, hεq0, hεq1⟩ := exists_rat_btwn
    (show (0 : ℝ) < δ / (3 * (1 + (Γc : ℝ))) from div_pos hδ (by linarith))
  have hεq0' : 0 < εq := by exact_mod_cast hεq0
  have hεΓ : (εq : ℝ) * (1 + (Γc : ℝ)) ≤ δ / 3 := by
    have h := mul_le_mul_of_nonneg_right hεq1.le hΓpos.le
    have hΓ0' : 1 + (Γc : ℝ) ≠ 0 := hΓpos.ne'
    have e2 : δ / (3 * (1 + (Γc : ℝ))) * (1 + (Γc : ℝ)) = δ / 3 := by
      field_simp
    rw [e2] at h
    exact h
  have hν : (n : ℝ) - δ ≤ (d : ℝ) / (e : ℝ) - (εq : ℝ) * (1 + (Γc : ℝ)) - δ / 3 := by linarith
  obtain ⟨H1, hbr⟩ := bridge n hn d e hepos hde c0 Cs R Cc hc01 hCs1 hR1 hCc1 D hD Ωc Γc hΩc1
    εq hεq0' δ hδ hδ1 (Γc * (n * Ωc) + n * Ωc + 1) hν
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / (3 * (n : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    exact div_pos one_pos (by linarith)
  have hη3 : (3 * (n : ℝ)) * η = 1 := by
    rw [hηdef]
    field_simp
  have hηlt : η < 1 := by nlinarith [hη3, hη0]
  obtain ⟨c0', hp311⟩ := prop311 b hb η hη0 hηlt
  refine measure_endgame (K := K) hn θ i0 hθ0 δ ε hδ hnδ hE (max H1 (5 * n * n * c0' + 1)) ?_
  intro H hH
  have hHa : H1 ≤ H := le_trans (le_max_left _ _) hH
  have hHb : 5 * n * n * c0' + 1 ≤ H := le_trans (le_max_right _ _) hH
  obtain ⟨hH1, hT0, hpq, hHM, hHt, hSm⟩ := hbr H hHa
  have hcond : ((n : ℝ) - 1) * (H : ℝ)
      < (1 - η) * ((Tf d e εq H : ℝ) - (n : ℝ) * (c0' : ℝ)) := by
    have hμε : (n : ℝ) - 2 / 3 ≤ (d : ℝ) / (e : ℝ) - (εq : ℝ) := by
      have hεΓ2 : 0 ≤ (εq : ℝ) * (Γc : ℝ) := mul_nonneg hεq0.le (by positivity)
      linarith only [hν, hεΓ2, hδ1]
    exact measure_order_condition hnr hη0 hηlt hη3 hηdef hHb (Tf d e εq H)
      ((mul_le_mul_of_nonneg_right hμε (Nat.cast_nonneg H)).trans (Tf_ge d e εq H))
  have hM0 : εq * (Fintype.card (sumB b N) : ℚ) * (H : ℚ)
      + (Fintype.card (sumB b N) : ℚ) * (Fintype.card (Fin n × (sumB b (N - 1))) : ℚ)
      + (Fintype.card (Fin n × (sumB b (N - 1))) : ℚ) + 1
      ≤ ((Mf Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H : ℕ) : ℚ) := by
    have hc1 : Fintype.card (Fin n × (sumB b (N - 1))) = n * Ωc := by
      rw [hΩc, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hc2 : Fintype.card (sumB b N) = Γc := by
      rw [hΓc, Fintype.card_coe]
    rw [hc1, hc2]
    have h := Mf_ge_rat Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc] using h
  obtain ⟨q, hspan, hht, hsm⟩ := hpkg H (Tf d e εq H) (Mf Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H)
    εq hεq0'.le hT0 hpq (Tf_ge_rat d e εq H)
    (fun Qp hdeg hQ hR =>
      hp311 n (fun i β => φ (cI i β)) hc Qp H hdeg hQ (Tf d e εq H) hR hcond)
    hM0 hHM
  rw [← hΩc] at hht
  rw [← hΩc, ← hΓc] at hsm
  refine ⟨_, q, hspan, fun m i => (hht m i).trans hHt, fun τ m => ?_⟩
  have h := hsm τ m
  have e9 : ∑ i, τ (φ (q m i)) * θ i
      = ∑ i, τ (φ (q m i)) * (∑ β, τ (φ (cI i β)) * Complex.exp (τ (b β))) :=
    Finset.sum_congr rfl (fun i _ => by rw [hθ τ i])
  rw [e9]
  exact h.trans hSm

end ExpAlpha
