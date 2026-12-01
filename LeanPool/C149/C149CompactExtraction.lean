/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ClippedReference
public import Mathlib.Topology.MetricSpace.Sequences

/-! Compact subsequence extraction for clipped moving reference pairs. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.CompactExtraction
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The capped logarithmic rate, with the cap assigned to a nonpositive eigenvalue. -/
def cappedExponent (b T x : ℝ) : ℝ :=
  if x ≤ 0 then b else min b (-Real.log x / T)

/-- The scalar CFC rate is exactly the source's capped eigenvalue exponent,
including a zero eigenvalue (rate b). No eigenbasis continuity is used. -/
theorem clippedRate_eq_cappedExponent (b x : ℝ) {T : ℝ} (hT : 0 < T) :
    C149.ClippedReference.clippedRate b T x = cappedExponent b T x := by
  by_cases hx : x ≤ 0
  · have hv : C149.ClippedReference.clippedValue b T x = Real.exp (-b*T) := by
      exact max_eq_right (hx.trans (Real.exp_pos _).le)
    simp [cappedExponent, hx, C149.ClippedReference.clippedRate, hv, Real.log_exp]
    field_simp
  · have hx0 : 0 < x := lt_of_not_ge hx
    simp only [cappedExponent, hx, ↓reduceIte]
    rcases le_total x (Real.exp (-b*T)) with h | h
    · have hv : C149.ClippedReference.clippedValue b T x = Real.exp (-b*T) :=
        max_eq_right h
      have hl : Real.log x ≤ -b*T := by
        simpa only [Real.log_exp] using Real.log_le_log hx0 h
      have hm : b ≤ -Real.log x / T := by
        apply (le_div_iff₀ hT).2
        nlinarith
      rw [C149.ClippedReference.clippedRate, hv, Real.log_exp, min_eq_left hm]
      field_simp
    · have hv : C149.ClippedReference.clippedValue b T x = x := max_eq_left h
      have hl : -b*T ≤ Real.log x := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
      have hm : -Real.log x / T ≤ b := by
        apply (div_le_iff₀ hT).2
        nlinarith
      rw [C149.ClippedReference.clippedRate, hv, min_eq_right hm]

/-- This CFC is literally the matrix of capped logarithmic eigenvalue rates
in each finite-time spectral basis. The limit theorem below selects it without
choosing a global continuous eigenbasis through ties. -/
theorem clippedGenerator_eq_cappedExponent {A : Matrix H H ℂ}
    (b : ℝ) {T : ℝ} (hT : 0 < T) :
    C149.ClippedReference.clippedGenerator A b T = cfc (cappedExponent b T) A := by
  simp only [C149.ClippedReference.clippedGenerator]
  congr 1
  funext x
  exact clippedRate_eq_cappedExponent b x hT


omit [Fintype H] in
private lemma block_le_one {A₀ A₁ τ : Matrix H H ℂ}
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hsum : A₀ + A₁ = τ) (hτ1 : τ ≤ 1) : A₀ ≤ 1 ∧ A₁ ≤ 1 := by
  constructor
  · apply le_trans (b := τ) _ hτ1
    rw [← hsum]
    exact le_add_of_nonneg_right hA₁.nonneg
  · apply le_trans (b := τ) _ hτ1
    rw [← hsum]
    exact le_add_of_nonneg_left hA₀.nonneg

private lemma mem_unit_ball_of_psd_le_one {A : Matrix H H ℂ}
    (hA : A.PosSemidef) (hA1 : A ≤ 1) :
    A ∈ Metric.closedBall 0 1 := by
  have hn : ‖A‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.nonneg).mpr hA1
  simpa [Metric.mem_closedBall] using hn

/-- Compactness is taken jointly in the actual finite-dimensional matrix
space. It does not require continuously selected eigenvectors or exclude
repeated/singular spectra. The selected limits inherit the exact physical
crossed caps and tau-compatibility from the finite-time clipping estimate. -/
theorem physical_moving_pair_subsequence
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ) (time : ℕ → ℝ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (htime : Tendsto time atTop atTop) (htimepos : ∀ k, 0 < time k) :
    ∃ (φ : ℕ → ℕ) (A₀lim A₁lim C₀lim G₀lim G₁lim : Matrix H H ℂ),
      StrictMono φ ∧
      Tendsto (A₀ ∘ φ) atTop (𝓝 A₀lim) ∧
      Tendsto (A₁ ∘ φ) atTop (𝓝 A₁lim) ∧
      Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      Tendsto (fun k => C149.ClippedReference.clippedGenerator (A₀ (φ k)) β (time (φ k)))
        atTop (𝓝 G₀lim) ∧
      Tendsto (fun k => C149.ClippedReference.clippedGenerator (A₁ (φ k)) α (time (φ k)))
        atTop (𝓝 G₁lim) ∧
      A₀lim + A₁lim = τ ∧
      0 ≤ A₀lim ∧ 0 ≤ A₁lim ∧
      0 ≤ C₀lim ∧ C₀lim ≤ τ ∧
      0 ≤ G₀lim ∧ G₀lim ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁lim ∧ G₁lim ≤ α • (1 : Matrix H H ℂ) ∧
      G₀lim * τ * G₁lim = 0 := by
  let B (r : ℝ) : Set (Matrix H H ℂ) := Metric.closedBall 0 r
  let S : Set (Matrix H H ℂ ×
      (Matrix H H ℂ × (Matrix H H ℂ × (Matrix H H ℂ × Matrix H H ℂ)))) :=
    B 1 ×ˢ (B 1 ×ˢ (B 1 ×ˢ (B β ×ˢ B α)))
  have hS : IsCompact S := by
    exact (ProperSpace.isCompact_closedBall 0 1).prod
      ((ProperSpace.isCompact_closedBall 0 1).prod
      ((ProperSpace.isCompact_closedBall 0 1).prod
      ((ProperSpace.isCompact_closedBall 0 β).prod
       (ProperSpace.isCompact_closedBall 0 α))))
  let F (k : ℕ) := (A₀ k, (A₁ k, (C₀ k,
    (C149.ClippedReference.clippedGenerator (A₀ k) β (time k),
     C149.ClippedReference.clippedGenerator (A₁ k) α (time k)))))
  have hF (k : ℕ) : F k ∈ S := by
    have hA := block_le_one (hA₀ k) (hA₁ k) (hsum k) hτ1
    have hC1 : C₀ k ≤ 1 := (hC₀ k).2.trans hτ1
    have hG0 := C149.ClippedReference.norm_clippedGenerator_le (hA₀ k) hA.1 hβ (htimepos k)
    have hG1 := C149.ClippedReference.norm_clippedGenerator_le (hA₁ k) hA.2 hα (htimepos k)
    change A₀ k ∈ B 1 ∧ A₁ k ∈ B 1 ∧ C₀ k ∈ B 1 ∧
      C149.ClippedReference.clippedGenerator (A₀ k) β (time k) ∈ B β ∧
      C149.ClippedReference.clippedGenerator (A₁ k) α (time k) ∈ B α
    refine ⟨mem_unit_ball_of_psd_le_one (hA₀ k) hA.1,
      mem_unit_ball_of_psd_le_one (hA₁ k) hA.2,
      mem_unit_ball_of_psd_le_one (hC₀ k).1 hC1, ?_, ?_⟩
    · simpa [B, Metric.mem_closedBall] using hG0
    · simpa [B, Metric.mem_closedBall] using hG1
  obtain ⟨q, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hF
  have h0 : Tendsto (A₀ ∘ φ) atTop (𝓝 q.1) := by
    simpa [F, Function.comp_def] using hlim.fst_nhds
  have h1 : Tendsto (A₁ ∘ φ) atTop (𝓝 q.2.1) := by
    simpa [F, Function.comp_def] using hlim.snd_nhds.fst_nhds
  have hC : Tendsto (C₀ ∘ φ) atTop (𝓝 q.2.2.1) := by
    simpa [F, Function.comp_def] using hlim.snd_nhds.snd_nhds.fst_nhds
  have hG0 : Tendsto
      (fun k => C149.ClippedReference.clippedGenerator (A₀ (φ k)) β (time (φ k)))
      atTop (𝓝 q.2.2.2.1) := by
    simpa [F, Function.comp_def] using hlim.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hG1 : Tendsto
      (fun k => C149.ClippedReference.clippedGenerator (A₁ (φ k)) α (time (φ k)))
      atTop (𝓝 q.2.2.2.2) := by
    simpa [F, Function.comp_def] using hlim.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hsumlim : q.1 + q.2.1 = τ := by
    have hh := h0.add h1
    apply tendsto_nhds_unique hh
    simpa only [Function.comp_def, hsum] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => τ) atTop (𝓝 τ))
  have hA0lim : 0 ≤ q.1 := by
    apply isClosed_Ici.mem_of_tendsto h0
    exact Filter.Eventually.of_forall (fun k => (hA₀ (φ k)).nonneg)
  have hA1lim : 0 ≤ q.2.1 := by
    apply isClosed_Ici.mem_of_tendsto h1
    exact Filter.Eventually.of_forall (fun k => (hA₁ (φ k)).nonneg)
  have hClim : 0 ≤ q.2.2.1 ∧ q.2.2.1 ≤ τ := by
    apply isClosed_Icc.mem_of_tendsto hC
    exact Filter.Eventually.of_forall (fun k => ⟨(hC₀ (φ k)).1.nonneg, (hC₀ (φ k)).2⟩)
  have ht : Tendsto (time ∘ φ) atTop atTop := htime.comp hφ.tendsto_atTop
  have hA0one (k : ℕ) : A₀ (φ k) ≤ 1 :=
    (block_le_one (hA₀ (φ k)) (hA₁ (φ k)) (hsum (φ k)) hτ1).1
  have hA1one (k : ℕ) : A₁ (φ k) ≤ 1 :=
    (block_le_one (hA₀ (φ k)) (hA₁ (φ k)) (hsum (φ k)) hτ1).2
  have hB0 := C149.ClippedReference.limit_bounds (A₀ ∘ φ) q.2.2.2.1
    (time ∘ φ) (fun k => hA₀ (φ k)) hA0one hβ ht hG0
  have hB1 := C149.ClippedReference.limit_bounds (A₁ ∘ φ) q.2.2.2.2
    (time ∘ φ) (fun k => hA₁ (φ k)) hA1one hα ht hG1
  have hcompat := C149.ClippedReference.limit_compatible (A₀ ∘ φ) (A₁ ∘ φ)
    τ q.2.2.2.1 q.2.2.2.2 (time ∘ φ)
    (fun k => hA₀ (φ k)) (fun k => hA₁ (φ k))
    (fun k => hsum (φ k)) hτ1 hα hβ ht hG0 hG1
  exact ⟨φ, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2,
    hφ, h0, h1, hC, hG0, hG1, hsumlim,
    hA0lim, hA1lim, hClim.1, hClim.2, hB0.1, hB0.2, hB1.1, hB1.2, hcompat⟩


end C149.CompactExtraction
