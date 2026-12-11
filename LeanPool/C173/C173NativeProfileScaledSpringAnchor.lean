/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Joint continuous second-order quotient for the actual spring derivative -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A spring derivative with zero zeroth and first quartic jets on the
whole local spring interval has a jointly continuous second-order
quotient at the anchor. No assertion from pointwise limits in the
spring parameter alone is used. -/
theorem nativeProfile_joint_scaled_second_anchor (P P₁ P₂ : ℝ × ℝ → F) {κ : ℝ}
    (hC : ContinuousAt P₂ (0, κ))
    (h0 : ∀ᶠ k in 𝓝 κ, P (0, k) = 0 ∧ P₁ (0, k) = 0)
    (hD : ∀ᶠ p in 𝓝 ((0, κ) : ℝ × ℝ),
      HasDerivAt (fun g : ℝ ↦ P (g,p.2)) (P₁ p) p.1 ∧
        HasDerivAt (fun g : ℝ ↦ P₁ (g,p.2)) (P₂ p) p.1) :
    let D (p : ℝ × ℝ) := if 0 < p.1 then (p.1^2)⁻¹ • P p else (1/2:ℝ) • P₂ (0,p.2)
    ContinuousAt D (0,κ) ∧ D (0,κ) = (1/2:ℝ) • P₂ (0,κ) ∧
      ∀ p : ℝ × ℝ, 0 < p.1 → p.1^2 • D p = P p := by
  let D (p : ℝ × ℝ) := if 0 < p.1 then (p.1^2)⁻¹ • P p else (1/2:ℝ) • P₂ (0,p.2)
  let v := P₂ (0,κ)
  have d0 : D (0,κ) = (1/2:ℝ) • v := ite_eq_right (lt_irrefl _)
  refine ⟨?_,d0,?_⟩
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hErr : ∀ᶠ p in 𝓝 ((0,κ):ℝ × ℝ), ‖P₂ p-v‖ < ε/2 :=
      ((Metric.tendsto_nhds.mp hC.tendsto) (ε/2) (half_pos hε)).mono
        (fun _ h ↦ by simpa only [dist_eq_norm] using h)
    have hBase : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,κ), P (0,p.2) = 0 ∧ P₁ (0,p.2) = 0 :=
      (show Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 ((0,κ):ℝ × ℝ)) (𝓝 κ) from
        continuous_snd.continuousAt).eventually h0
    have h := (hErr.and hD).and hBase
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨δ,hδ,?_⟩
    intro p hp
    let g := p.1
    let k := p.2
    have hp' : max |g| |k-κ| < δ := by
      simpa only [Prod.dist_eq, Real.dist_eq, sub_zero] using hp
    have axis_mem {t : ℝ} (ht : |t| ≤ |g|) : (t,k) ∈ Metric.ball (0,κ) δ := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
      exact (max_le_max_right |k-κ| ht).trans_lt hp'
    have hZero := (hd (axis_mem (t := 0) (by simpa only [abs_zero] using abs_nonneg g))).2
    have hv (t : ℝ) (ht : |t| ≤ |g|) := (hd (axis_mem ht)).1
    change dist (D p) (D (0,κ)) < ε
    rw [dist_eq_norm,d0]
    by_cases hg : 0 < g
    · have hana (t : ℝ) (ht : t ∈ Icc (0:ℝ) g) : |t| ≤ |g| := by
        simpa only [abs_of_nonneg ht.1,abs_of_nonneg hg.le] using ht.2
      let h₁ (t : ℝ) := P₁ (t,k)-t • v
      let h₂ (t : ℝ) := P (t,k)-(t^2/2) • v
      have hd₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) g) :
          HasDerivWithinAt h₁ (P₂ (t,k)-v) (Icc 0 g) t := by
        have he : HasDerivAt (fun x : ℝ ↦ x • v) v t := by
          simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const v
        exact ((hv t (hana t ht)).2.2.sub he).hasDerivWithinAt
      have h₁B (t : ℝ) (ht : t ∈ Icc (0:ℝ) g) : ‖h₁ t‖ ≤ (ε/2)*g := by
        have hTb : ∀ r ∈ Ico (0:ℝ) g, ‖P₂ (r,k)-v‖ ≤ ε/2 :=
          fun r hr ↦ (hv r (hana r ⟨hr.1,hr.2.le⟩)).1.le
        have hM := norm_image_sub_le_of_norm_deriv_le_segment' hd₁ hTb t ht
        have hEq : h₁ 0 = 0 := by simp only [h₁,hZero.2,zero_smul,sub_zero]
        rw [hEq,sub_zero,sub_zero] at hM
        exact hM.trans (mul_le_mul_of_nonneg_left ht.2 (half_pos hε).le)
      have hd₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) g) :
          HasDerivWithinAt h₂ (h₁ t) (Icc 0 g) t := by
        have he : HasDerivAt (fun x : ℝ ↦ (x^2/2) • v) (t • v) t := by
          convert (((hasDerivAt_id t).pow 2).div_const (2:ℝ)).smul_const v using 1
          · ext x
            rfl
          · congr 1
            norm_num [id]
        exact ((hv t (hana t ht)).2.1.sub he).hasDerivWithinAt
      have hMb := norm_image_sub_le_of_norm_deriv_le_segment' hd₂
        (fun t ht ↦ h₁B t ⟨ht.1,ht.2.le⟩) g ⟨hg.le,le_rfl⟩
      have hEq : h₂ 0 = 0 := by simp [h₂,hZero.1]
      rw [hEq,sub_zero,sub_zero,show ε/2*g*g = (ε/2)*g^2 by ring] at hMb
      have hDval : D p = (g^2)⁻¹ • P (g,k) := ite_eq_left hg
      rw [hDval]
      have hh : (g^2)⁻¹ • P (g,k)-(1/2:ℝ) • v = (g^2)⁻¹ • h₂ g := by
        have hs : (g^2)⁻¹*(g^2/2) = (1/2:ℝ) := by field_simp [hg.ne']
        simp only [h₂,smul_sub,smul_smul,hs]
      rw [hh, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (g ^ 2)⁻¹), ← div_eq_inv_mul]
      exact ((div_le_iff₀ (by positivity : 0 < g^2)).2 hMb).trans_lt (by linarith)
    · have hDval : D p = (1/2:ℝ) • P₂ (0,k) := ite_eq_right hg
      rw [hDval,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      exact (mul_lt_mul_of_pos_left (hv 0 (by simpa only [abs_zero] using abs_nonneg g)).1
        (by norm_num : 0 < (1/2:ℝ))).trans (by linarith)
  · intro p hp
    change p.1^2 • (if 0 < p.1 then (p.1^2)⁻¹ • P p else (1/2:ℝ) • P₂ (0,p.2)) = P p
    rw [ite_eq_left hp,smul_smul,mul_inv_cancel₀ (by positivity : (p.1^2) ≠ 0),one_smul]

end C173.Call47
