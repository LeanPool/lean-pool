/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedStateProducts
public import Mathlib.Analysis.Analytic.Binomial

/-! # Exponential expansions with bounded coefficient mass -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierNearUnitExpansion
open FourierMeasureSelfCharge MeasureTheory WeakVarianceCore WeakMeasureCore FourierMeasureTransfer
    FourierDiagonalProducts
open scoped BigOperators

/-- A finite complex linear combination of characters with explicit ℓ¹ budget. -/
def ExpBound (F : ℝ → ℂ) (B : ℝ) : Prop :=
  ∃ τ : Type, ∃ _ : Fintype τ, ∃ c : τ→ℂ, ∃ s : τ→ℝ,
    (∑ t,‖c t‖)≤B ∧ ∀ x,F x=∑ t,c t*χ (s t) x

theorem exp_one : ExpBound (fun _=>1) 1 := by
  exact ⟨Unit,inferInstance,fun _=>1,fun _=>0,by simp,by intro x;simp [χ]⟩

theorem exp_mono (F : ℝ → ℂ) (B C : ℝ) (hBC : B ≤ C) (h : ExpBound F B) :
    ExpBound F C := by
  obtain ⟨τ,fτ,c,s,hc,hs⟩:=h
  exact ⟨τ,fτ,c,s,hc.trans hBC,hs⟩

theorem exp_scale (F : ℝ → ℂ) (B : ℝ) (z : ℂ) (h : ExpBound F B) :
    ExpBound (fun x=>z*F x) (‖z‖*B) := by
  obtain ⟨τ,fτ,c,s,hc,hs⟩:=h
  let _ : Fintype τ:=fτ
  refine ⟨τ,fτ,fun t=>z*c t,s,?_,?_⟩
  · simp only [norm_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · intro x
    change z*F x=∑ t,(z*c t)*χ (s t) x
    rw [hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem exp_add (F G : ℝ → ℂ) (B C : ℝ) (hF : ExpBound F B) (hG : ExpBound G C) :
    ExpBound (fun x=>F x+G x) (B+C) := by
  obtain ⟨τ,fτ,c,s,hc,hs⟩:=hF
  obtain ⟨σ,fσ,d,t,hd,ht⟩:=hG
  let _ : Fintype τ:=fτ
  let _ : Fintype σ:=fσ
  refine ⟨τ⊕σ,inferInstance,Sum.elim c d,Sum.elim s t,?_,?_⟩
  · simpa [Fintype.sum_sum_type] using add_le_add hc hd
  · intro x
    simp [Fintype.sum_sum_type,hs,ht]

theorem exp_mul (F G : ℝ → ℂ) (B C : ℝ) (hF : ExpBound F B) (hG : ExpBound G C) :
    ExpBound (fun x=>F x*G x) (B*C) := by
  obtain ⟨τ,fτ,c,s,hc,hs⟩:=hF
  obtain ⟨σ,fσ,d,t,hd,ht⟩:=hG
  let _ : Fintype τ:=fτ
  let _ : Fintype σ:=fσ
  refine ⟨τ×σ,inferInstance,fun ij=>c ij.1*d ij.2,fun ij=>s ij.1+t ij.2,?_,?_⟩
  · have hB : 0≤B:=(Finset.sum_nonneg (fun _ _=>norm_nonneg _)).trans hc
    simp only [norm_mul,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_le_mul hc hd (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) hB
  · intro x
    change F x*G x=∑ ij : τ×σ,(c ij.1*d ij.2)*χ (s ij.1+t ij.2) x
    rw [hs,ht,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [χ_add_time]
    ring

theorem exp_raw (ν : Measure ℝ) (k e : ℝ) (w : ℝ → ℂ) (h : StdRawWitness ν k e w) :
    ExpBound w 1 := by
  obtain ⟨τ,fτ,p,s,hp,hp1,hm,hd⟩:=h
  let _ : Fintype τ:=fτ
  refine ⟨τ,fτ,fun t=>(p t:ℂ),s,?_,?_⟩
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),hp1,le_refl]
  · intro x
    rw [←hm]
    rfl

/-- The integral of the pair weight of `θ` times `F (x - y)` over the product measure. -/
def pairComparison (ν : Measure ℝ) (θ : ℝ → ℂ) (F : ℝ → ℂ) : ℂ :=
  ∫ xy : ℝ×ℝ,pairWeight θ xy*F (difference xy) ∂ν.prod ν

theorem comparison_character (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (t : ℝ) :
    pairComparison ν θ (χ t)=(‖maskedFourier ν θ (fun _=>1) t‖^2:ℂ) := by
  simpa [pairComparison] using fourier_pair_identity ν θ (fun _=>1) t

theorem comparison_expansion (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (F : ℝ → ℂ) (B ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hne : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ ω)
    (hF : ExpBound F B) :
    ‖pairComparison ν θ F-F 0‖≤3*ω*B := by
  obtain ⟨τ,fτ,c,s,hc,hs⟩:=hF
  let _ : Fintype τ:=fτ
  have hI (t : τ) : Integrable (fun xy : ℝ×ℝ=>c t*(pairWeight θ xy*χ (s t) (difference xy)))
      (ν.prod ν):=by
    apply (integrable_const ‖c t‖).mono'
    · apply Measurable.aestronglyMeasurable
      have hm : Measurable (pairWeight θ):=
        (hθm.comp measurable_fst).mul
            (Complex.continuous_conj.measurable.comp (hθm.comp measurable_snd))
      exact measurable_const.mul
          (hm.mul ((χ_measurable _).comp (measurable_fst.sub measurable_snd)))
    · filter_upwards [] with xy
      simp only [pairWeight,norm_mul,Complex.norm_conj,χ_norm,mul_one]
      have hh : ‖θ xy.1‖*‖θ xy.2‖≤1:=by
        exact (mul_le_mul (hθ _) (hθ _) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg (c t))
  have he : pairComparison ν θ F=∑ t,c t*(‖maskedFourier ν θ (fun _=>1) (s t)‖^2:ℂ):=by
    unfold pairComparison
    have heq : (fun xy : ℝ×ℝ=>pairWeight θ xy*F (difference xy))=
        fun xy=>∑ t,c t*(pairWeight θ xy*χ (s t) (difference xy)):=by
      funext xy
      rw [hs,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [heq,integral_finsetSum _ (fun t _=>hI t)]
    simp only [integral_const_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [←comparison_character ν θ (s t)]
    rfl
  rw [he,hs]
  have hsum : (∑ t,c t*(‖maskedFourier ν θ (fun _=>1) (s t)‖^2:ℂ))-
      ∑ t,c t*χ (s t) 0=∑ t,c t*((‖maskedFourier ν θ (fun _=>1) (s t)‖^2:ℂ)-1):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp [χ]
    ring
  rw [hsum]
  calc
    _≤∑ t,‖c t*((‖maskedFourier ν θ (fun _=>1) (s t)‖^2:ℂ)-1)‖:=norm_sum_le _ _
    _≤∑ t,‖c t‖*(3*ω):=by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh:=abs_le.mp (hne (s t))
      have hz : 0≤‖maskedFourier ν θ (fun _=>1) (s t)‖:=norm_nonneg _
      have hu : ‖maskedFourier ν θ (fun _=>1) (s t)‖≤1+ω:=by linarith
      have hl : 1-ω≤‖maskedFourier ν θ (fun _=>1) (s t)‖:=by linarith
      rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
      let a : ℝ:=‖maskedFourier ν θ (fun _=>1) (s t)‖
      change |a^2-1|≤3*ω
      have hL : (1-ω)^2≤a^2:=(sq_le_sq₀ (by linarith) hz).mpr hl
      have hU : a^2≤(1+ω)^2:=(sq_le_sq₀ hz (by linarith)).mpr hu
      apply abs_le.mpr
      constructor
      · nlinarith [sq_nonneg ω]
      · nlinarith [mul_nonneg hω (by linarith : 0≤1-ω)]
    _=3*ω*(∑ t,‖c t‖):=by rw [←Finset.sum_mul,mul_comm]
    _≤_:=mul_le_mul_of_nonneg_left hc (by positivity)

theorem comparison_uniform_error (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (F G : ℝ → ℂ) (A B M η : ℝ) (hη : 0 ≤ η)
    (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hFm : Measurable F) (hGm : Measurable G)
    (hF : ∀ x, ‖F x‖ ≤ A) (hG : ∀ x, ‖G x‖ ≤ B)
    (hFG : ∀ x, ‖F x - G x‖ ≤ η) :
    ‖pairComparison ν θ F-pairComparison ν θ G‖≤M^2*η := by
  have hm : Measurable (pairWeight θ):=
    (hθm.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hθm.comp measurable_snd))
  have hd : Measurable difference:=measurable_fst.sub measurable_snd
  have hb (xy : ℝ×ℝ) : ‖pairWeight θ xy‖≤1:=by
    simp only [pairWeight,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hθ _) (hθ _) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
  have hInt (H : ℝ→ℂ) (D : ℝ) (hHm : Measurable H) (hH : ∀ x,‖H x‖≤D) :
      Integrable (fun xy : ℝ×ℝ=>pairWeight θ xy*H (difference xy)) (ν.prod ν):=by
    apply (integrable_const D).mono' (hm.mul (hHm.comp hd)).aestronglyMeasurable
    filter_upwards [] with xy
    change ‖pairWeight θ xy*H (difference xy)‖≤D
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb xy) (norm_nonneg _)).trans
        (by simpa using hH (difference xy))
  unfold pairComparison
  rw [←integral_sub (hInt F A hFm hF) (hInt G B hGm hG)]
  have he : (fun xy : ℝ×ℝ=>pairWeight θ xy*F (difference xy)-pairWeight θ xy*G (difference xy))=
      fun xy=>pairWeight θ xy*(F (difference xy)-G (difference xy)):=by funext xy;ring
  rw [he]
  have hI:=hInt (fun x=>F x-G x) η (hFm.sub hGm) hFG
  calc
    _≤∫ xy : ℝ×ℝ,‖pairWeight θ xy*(F (difference xy)-G (difference xy))‖ ∂ν.prod
        ν:=norm_integral_le_integral_norm _
    _≤∫ _ : ℝ×ℝ,η ∂ν.prod ν:=integral_mono hI.norm (integrable_const _) (fun xy=>by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hb xy) (norm_nonneg _)).trans
          (by simpa using hFG (difference xy)))
    _ = (ν.prod ν).real Set.univ*η:=by simp [integral_const,smul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right (pairMass_bound ν M hν) hη

theorem comparison_from_approximation (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (F G : ℝ → ℂ) (A B C M η ω : ℝ) (hη : 0 ≤ η) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hFm : Measurable F) (hGm : Measurable G)
    (hF : ∀ x, ‖F x‖ ≤ A) (hG : ∀ x, ‖G x‖ ≤ B)
    (hFG : ∀ x, ‖F x - G x‖ ≤ η) (hG0 : G 0 = 1)
    (hne : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ ω)
    (hExp : ExpBound G C) :
    ‖pairComparison ν θ F-1‖≤M^2*η+3*ω*C := by
  have h1:=comparison_uniform_error ν θ F G A B M η hη hν hθm hθ hFm hGm hF hG hFG
  have h2:=comparison_expansion ν θ G C ω hω hω1 hθm hθ hne hExp
  rw [hG0] at h2
  calc
    _=‖(pairComparison ν θ F-pairComparison ν θ G)+(pairComparison ν θ G-1)‖:=by congr 1;ring
    _≤_ := (norm_add_le _ _).trans (add_le_add h1 h2)


end FourierNearUnitExpansion

end
end FourierBank
