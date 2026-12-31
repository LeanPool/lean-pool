/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.RelativeMeasureEntropy
public import LeanPool.BeurlingHelson.EntropyMeasureSelection

/-! # Entropy selection under strong variance bounds -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace StrongEntropySelector
open scoped BigOperators
open MeasureTheory BinaryEntropy WeakSelectionCore WeakVarianceCore WeakMeasureCore
    WeakMeasureSelection EntropyMeasureSelection RelativeMeasureEntropy
variable {X τ σ : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ] [Fintype σ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Every bounded test with `∫ ‖h‖^2 ≤ M` has `p`-averaged squared pairing with the centered family
at most `V`. -/
def strongWeak (p : τ → ℝ) (a : τ → X → ℂ) (M V : ℝ) : Prop :=
  ∀ h : X → ℂ, Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) →
    (∫ x,‖h x‖^2 ∂μ)≤M →
    ∑ t,p t*‖mlin μ h (fun x=>a t x-vecMean p a x)‖^2≤V

private theorem cmInt (f : X → ℂ) (C : ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)

private theorem bounded_product (f g : X → ℂ) (C D : ℝ) (hf : Measurable f) (hg : Measurable g)
    (hC : 0 ≤ C) (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ D) :
    Integrable (fun x=>f x*g x) μ := by
  apply cmInt μ _ (C*D) (hf.mul hg)
  intro x
  change ‖f x*g x‖≤_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hfb x) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hgb x) hC)

omit [DecidableEq τ] in
theorem strong_meanM (p : τ → ℝ) (a : τ → X → ℂ) (ham : ∀ i, Measurable (a i)) :
    Measurable (vecMean p a) :=
  vecMean_measurable p a ham

omit [DecidableEq τ] in
theorem strong_mlin_mean (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (C : ℝ) (_hC : 0 ≤ C) (hh : ∀ x, ‖h x‖ ≤ C)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    mlin μ h (vecMean p a)=cmean p (fun t=>mlin μ h (a t)) :=
  bounded_mlin_mean μ h p a hhm C hh ham ha

omit [DecidableEq τ] in
theorem strong_mlin_centered (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (C : ℝ) (hC : 0 ≤ C) (hh : ∀ x, ‖h x‖ ≤ C)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (t : τ) :
    mlin μ h (fun x=>a t x-vecMean p a x)=mlin μ h (a t)-cmean p (fun r=>mlin μ h (a r)) := by
  rw [←strong_mlin_mean μ h p a hhm C hC hh ham ha]
  have hI : Integrable (fun x=>h x*a t x) μ :=
    bounded_product μ h (a t) C 1 hhm (ham t) hC hh (ha t)
  have hJ : Integrable (fun x=>h x*vecMean p a x) μ :=
    bounded_product μ h (vecMean p a) C 1 hhm (strong_meanM p a ham) hC hh
        (vecMean_bound p a hp hp1 ha)
  unfold mlin
  simp only [mul_sub]
  exact integral_sub hI hJ

omit [DecidableEq τ] in
theorem strong_weak_iff_variance (p : τ → ℝ) (a : τ → X → ℂ) (M V : ℝ)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    strongWeak μ p a M V ↔ ∀ h : X → ℂ,Measurable h →
      (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) → (∫ x,‖h x‖^2 ∂μ)≤M →
      variance p (fun t=>mlin μ h (a t))≤V := by
  unfold strongWeak
  constructor <;> intro H h hhm hh he <;> specialize H h hhm hh he
  · obtain ⟨C,hC,hh⟩ := hh
    unfold variance
    simp only [Complex.normSq_eq_norm_sq]
    simpa only [strong_mlin_centered μ h p a hhm C hC hh ham ha hp hp1] using H
  · obtain ⟨C,hC,hh⟩ := hh
    unfold variance at H
    simp only [Complex.normSq_eq_norm_sq] at H
    simpa only [strong_mlin_centered μ h p a hhm C hC hh ham ha hp hp1] using H

omit [Fintype τ] [DecidableEq τ] in
theorem strong_measure_lin_sq_energy (h z : X → ℂ) (M C D : ℝ)
    (hhm : Measurable h) (hzm : Measurable z) (hC : 0 ≤ C)
    (hh : ∀ x, ‖h x‖ ≤ C) (hz : ∀ x, ‖z x‖ ≤ D) (he : (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ M) :
    Complex.normSq (mlin μ h z) ≤ M*menergy μ z := by
  have hCS := real_pair_CS μ (fun x=>‖h x‖) (fun x=>‖z x‖) C D
    hhm.norm hzm.norm hC (fun x=>by rw [abs_of_nonneg (norm_nonneg _)]; exact hh x)
        (fun x=>by rw [abs_of_nonneg (norm_nonneg _)]; exact hz x)
  have hbound : ‖mlin μ h z‖≤∫ x,‖h x‖*‖z x‖ ∂μ := by
    unfold mlin
    exact (norm_integral_le_integral_norm (μ:=μ) (f:=fun x=>h x*z x)).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall (fun x=>norm_mul _ _)))
  have hsq : ‖mlin μ h z‖^2≤(∫ x,‖h x‖*‖z x‖ ∂μ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hbound)).mpr hbound
  rw [Complex.normSq_eq_norm_sq]
  unfold menergy
  simp_rw [Complex.normSq_eq_norm_sq]
  exact hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right he (integral_nonneg (fun _=>sq_nonneg _))))

omit [Fintype τ] [DecidableEq τ] in
theorem strong_measure_test_variance_gain (h : X → ℂ) (q : σ → ℝ) (m : σ → X → ℂ)
    (M C : ℝ) (hhm : Measurable h) (hC : 0 ≤ C) (hh : ∀ x, ‖h x‖ ≤ C)
    (he : (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ M)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hmm : ∀ s, Measurable (m s)) (hm : ∀ s x, ‖m s x‖ ≤ 1) :
    variance q (fun s=>mlin μ h (m s))≤M*((∑ s,q s*menergy μ (m s))-menergy μ (vecMean q m)) := by
  rw [←measure_energy_variance μ q m hq hq1 hmm hm]
  unfold variance
  simp only [←strong_mlin_centered μ h q m hhm C hC hh hmm hm hq hq1]
  have he' (s : σ) : Complex.normSq (mlin μ h (fun x=>m s x-vecMean q m x))≤
      M*menergy μ (fun x=>m s x-vecMean q m x) := by
    apply strong_measure_lin_sq_energy μ _ _ M C 2 hhm ((hmm s).sub (strong_meanM q m hmm)) hC hh _
        he
    intro x
    exact (norm_sub_le _ _).trans (by linarith [hm s x,vecMean_bound q m hq hq1 hm x])
  calc
    _ ≤ ∑ s,q s*(M*menergy μ (fun x=>m s x-vecMean q m x)) :=
      Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (he' s) (hq s))
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring

theorem actual_strong_entropy_split_all (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 0 < M) (hα : 0 < α)
    (_hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hbad : ¬strongWeak μ (uniformOn S) a M (α^2)) :
    ∃ A : Finset τ,
      let bin : τ → Bool := fun i=>decide (i∈A)
      let Q := childProb S bin
      let E := fun j : ↥(S.image bin)=>menergy μ (vecMean (uniformOn (child S bin j.val)) a)
      S.image bin=Finset.univ ∧
      (∑ j,Q j*(-Real.log (Q j)))≤(16*M/α^2)*((∑ j,Q j*E j)-menergy μ (vecMean (uniformOn S) a)) :=
          by
  classical
  rw [strong_weak_iff_variance μ _ _ _ _ ham ha (uniformOn_nonneg _) (uniformOn_sum _ hS)] at hbad
  push Not at hbad
  obtain ⟨h,hhm,⟨Ctest,hCtest,hh⟩,henergy,hvar⟩ := hbad
  exact entropy_split_from_variance μ a S hS M α hM hα ham ha h hhm Ctest hh hvar
    (fun q m => strong_measure_test_variance_gain μ h q m M Ctest hhm hCtest hh henergy)

theorem actual_strong_entropy_split (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 0 < M) (hα : 0 < α)
    (_hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hbad : ¬strongWeak μ (uniformOn S) a M (α^2)) :
    ∃ T : Finset τ,T.Nonempty ∧ T ⊂ S ∧
      Real.log ((S.card:ℝ)/(T.card:ℝ))≤(16*M/α^2)*
        (menergy μ (vecMean (uniformOn T) a)-menergy μ (vecMean (uniformOn S) a)) := by
  obtain ⟨A, hfull, hprice⟩ := actual_strong_entropy_split_all μ a S hS M α hM hα _hμM ham ha hbad
  exact entropy_priced_child S A hS (fun T => menergy μ (vecMean (uniformOn T) a))
    (16 * M / α^2) hfull hprice

theorem actual_strong_entropy_selection (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 1 ≤ M) (hα : 0 < α)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    ∃ T : Finset τ,T.Nonempty ∧ T⊆S ∧ strongWeak μ (uniformOn T) a M (α^2) ∧
      Real.exp (-16*M^2/α^2) ≤ (T.card:ℝ)/(S.card:ℝ) :=
  actual_entropy_selection_of_split μ a S hS M α hM hα hμM ham ha
    (fun T => strongWeak μ (uniformOn T) a M (α^2))
    (fun T hT => actual_strong_entropy_split μ a T hT M α (by linarith) hα hμM ham ha)

end StrongEntropySelector


end
end FourierBank
