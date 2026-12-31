/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSector

/-! # Sector projections of averaged hits -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierSectorAverage
open scoped BigOperators
open MeasureTheory JointEntropyTree WeakSelectionCore WeakVarianceCore WeakMeasureCore
    WeakMeasureSelection StrongEntropySelector FourierSector

theorem projection_le_norm (u : ℝ × ℝ) (z : ℂ) (hu : u ∈ dirs) : proj u z≤‖z‖ := by
  have hnorm := dirs_norm u hu
  have hz : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hsq : (proj u z)^2≤(u.1^2+u.2^2)*(z.re^2+z.im^2) := by
    unfold proj
    nlinarith [sq_nonneg (u.1*z.im-u.2*z.re)]
  have hh := hsq.trans (mul_le_mul_of_nonneg_right hnorm (by positivity : 0≤z.re^2+z.im^2))
  rw [one_mul,←hz] at hh
  exact (le_abs_self _).trans
      ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hh))

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
theorem proj_cmean (u : ℝ × ℝ) (p : τ → ℝ) (Z : τ → ℂ) :
    proj u (cmean p Z)=∑ i,p i*proj u (Z i) := by
  unfold proj cmean
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem projected_uniform_average (u : ℝ × ℝ) (Z : τ → ℂ) (U : Finset τ) (hU : U.Nonempty)
    (g : ℝ) (hu : u ∈ dirs) (hproj : ∀ i ∈ U, g ≤ proj u (Z i)) :
    g≤‖cmean (uniformOn U) Z‖ := by
  have h := projection_le_norm u (cmean (uniformOn U) Z) hu
  rw [proj_cmean] at h
  apply le_trans _ h
  calc
    g = ∑ i,uniformOn U i*g := by rw [←Finset.sum_mul,uniformOn_sum U hU,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i∈U
      · exact mul_le_mul_of_nonneg_left (hproj i hi) (uniformOn_nonneg U i)
      · simp [uniformOn,hi]

/-- Classical decidable equality on the finite set of sector directions. -/
noncomputable local instance : DecidableEq ↥dirs := Classical.decEq _
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [DecidableEq H] in
/-- Complete actual strong macro refinement: every terminal cell inherits
a common failed-test direction and has a large mean value of one fixed test.
The energy entropy price covers all retained descendants, not merely one. -/
theorem actual_hit_macro_refinement (a : τ → X → ℂ) (Z : H → τ → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (g M α : ℝ) (hM : 0 < M) (hα : 0 < α)
    (hμ : μ.real Set.univ ≤ M) (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1)
    (hfail : ∀ i ∈ S, ∃ k : H, g ≤ ‖Z k i‖) :
    ∃ L B : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ strongWeak μ (uniformOn U) a M (α^2) ∧
        ∃ k : H,(9/10:ℝ)*g≤‖cmean (uniformOn U) (Z k)‖) ∧
      coverLinear S L ∧ coverLinear S B ∧
      (∀ V∈B,V.Nonempty ∧ V⊆S) ∧
      spent S L≤(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ))+(16*M/α^2)*
        (leafValue (fun U=>menergy μ (vecMean (uniformOn U) a)) L-
          leafValue (fun U=>menergy μ (vecMean (uniformOn U) a)) B) := by
  classical
  classical
  obtain ⟨bin,hbin,hcount⟩ := hit_labels S Z g hfail
  have hH : 0<(Fintype.card H:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0<8*(Fintype.card H:ℝ) := by positivity
  have hcount' : ((S.image bin).card:ℝ)≤8*(Fintype.card H:ℝ) := by exact_mod_cast hcount
  obtain ⟨L,hL,hcover,hprice⟩ := actual_macro_refinement μ a S hS bin (8*(Fintype.card H:ℝ)) M α
    hk hcount' hM hα hμ ham ha
  let B := (S.image bin).toList.map (fun b=>child S bin b)
  have hb := label_bins S bin
  refine ⟨L,B,?_,hcover,hb.2.1,?_,hprice⟩
  · intro U hU
    obtain ⟨hne,hsub,hgood,b,hb,hUb⟩ := hL U hU
    refine ⟨hne,hsub,hgood,b.1,?_⟩
    apply projected_uniform_average b.2.val (Z b.1) U hne ((9/10:ℝ)*g) b.2.property
    intro i hi
    have hbi : bin i=b := (Finset.mem_filter.mp (hUb hi)).2
    have hproj := hbin i (hsub hi)
    rwa [hbi] at hproj
  · intro V hV
    exact ⟨(hb.1 V hV).1,(hb.1 V hV).2.1⟩

end FourierSectorAverage


end
end FourierBank
