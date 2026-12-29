/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeakMeasureCore
public import LeanPool.BeurlingHelson.WeakSelectionCore

/-! # Energy bounds for weak-variance selection -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace WeakMeasureSelection
open scoped BigOperators
open MeasureTheory WeakVarianceCore WeakSelectionCore WeakMeasureCore
variable {X τ σ : Type*} [MeasurableSpace X] [Fintype τ] [Fintype σ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The squared `L^2` norm `∫ normSq (z x) ∂μ`. -/
def menergy (z : X → ℂ) : ℝ := ∫ x, Complex.normSq (z x) ∂μ

private theorem menergy_integrable (z : X → ℂ) (C : ℝ) (hm : Measurable z)
    (hb : ∀ x, ‖z x‖ ≤ C) : Integrable (fun x => Complex.normSq (z x)) μ := by
  simp only [Complex.normSq_eq_norm_sq]
  apply (integrable_const (C^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (z x), hb x, sq_nonneg C])

omit [IsFiniteMeasure μ] in
theorem menergy_nonneg (z : X → ℂ) : 0 ≤ menergy μ z :=
  integral_nonneg (fun _ => Complex.normSq_nonneg _)

theorem menergy_bound (z : X → ℂ) (M : ℝ)
    (hM : μ.real Set.univ ≤ M) (hm : Measurable z)
    (hb : ∀ x, ‖z x‖ ≤ 1) : menergy μ z ≤ M := by
  unfold menergy
  calc
    _ ≤ ∫ _ : X, (1:ℝ) ∂μ := by
      apply integral_mono (menergy_integrable μ z 1 hm hb) (integrable_const _)
      intro x
      change Complex.normSq (z x) ≤ 1
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z x), hb x]
    _ = μ.real Set.univ := by simp
    _ ≤ M := hM

private theorem realBoundInt (f : X → ℝ) (C : ℝ) (hm : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem integral_square_CS (f : X → ℝ) (C : ℝ)
    (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C) :
    (∫ x, f x ∂μ)^2 ≤ μ.real Set.univ * ∫ x, (f x)^2 ∂μ := by
  let A := ∫ x, f x ∂μ
  let W := μ.real Set.univ
  let B := ∫ x, (f x)^2 ∂μ
  change A^2 ≤ W*B
  have hA0 : 0 ≤ A := integral_nonneg hf
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hfI : Integrable f μ :=
      realBoundInt μ f C hm (fun x => by rw [Real.norm_of_nonneg (hf x)]; exact hb x)
  have hsqI : Integrable (fun x => (f x)^2) μ :=
    realBoundInt μ _ (C^2) (hm.pow_const 2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hf x,hb x])
  by_cases hW : W=0
  · have hAle := norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall
        (fun x => by rw [Real.norm_of_nonneg (hf x)]; exact hb x))
    change ‖A‖ ≤ C*W at hAle
    rw [Real.norm_of_nonneg hA0,hW,mul_zero] at hAle
    have hz : A=0 := le_antisymm hAle hA0
    simp [hz,hW]
  · have hnon : 0 ≤ ∫ x, (W*f x-A)^2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have he : (fun x => (W*f x-A)^2) =
        fun x => (W^2*(f x)^2 - (2*W*A)*f x) + A^2 := by
      funext x
      ring
    rw [he] at hnon
    have hi1 : Integrable (fun x => W^2*(f x)^2) μ := hsqI.const_mul _
    have hi2 : Integrable (fun x => (2*W*A)*f x) μ := hfI.const_mul _
    have hi3 : Integrable (fun x => W^2*(f x)^2-(2*W*A)*f x) μ := hi1.sub hi2
    have hrew : (∫ x, (W^2*(f x)^2 - (2*W*A)*f x)+A^2 ∂μ) =
        (∫ x, W^2*(f x)^2 ∂μ) - (∫ x, (2*W*A)*f x ∂μ) + ∫ _ : X, A^2 ∂μ := by
      rw [← integral_sub hi1 hi2]
      exact integral_add hi3 (integrable_const _)
    rw [hrew, integral_const_mul, integral_const_mul, integral_const] at hnon
    change 0 ≤ W^2*B-(2*W*A)*A + W*A^2 at hnon
    have hp : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW)
    apply le_of_not_gt
    intro hh
    have hbad := mul_lt_mul_of_pos_left hh hp
    nlinarith only [hbad,hnon]

theorem measure_lin_sq_energy (h z : X → ℂ) (M C : ℝ)
    (hM : μ.real Set.univ ≤ M) (hm : Measurable z)
    (hb : ∀ x, ‖z x‖ ≤ C) (hh : ∀ x, ‖h x‖ ≤ 1) :
    Complex.normSq (mlin μ h z) ≤ M*menergy μ z := by
  have hZI : Integrable (fun x => ‖z x‖) μ :=
    realBoundInt μ _ C hm.norm (fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb x)
  have hn : ‖mlin μ h z‖ ≤ ∫ x, ‖z x‖ ∂μ := by
    unfold mlin
    apply norm_integral_le_of_norm_le hZI
    exact Filter.Eventually.of_forall (fun x => by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hh x) (norm_nonneg (z x)))
  have hCS := integral_square_CS μ (fun x => ‖z x‖) C hm.norm (fun x => norm_nonneg _) hb
  have hA : 0 ≤ ∫ x, ‖z x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    Complex.normSq (mlin μ h z) = ‖mlin μ h z‖^2 := Complex.normSq_eq_norm_sq _
    _ ≤ (∫ x, ‖z x‖ ∂μ)^2 := (sq_le_sq₀ (norm_nonneg _) hA).mpr hn
    _ ≤ μ.real Set.univ*menergy μ z := by simpa [menergy, Complex.normSq_eq_norm_sq] using hCS
    _ ≤ M*menergy μ z := mul_le_mul_of_nonneg_right hM (menergy_nonneg μ z)

private theorem meanM (p : τ → ℝ) (a : τ → X → ℂ)
    (ham : ∀ t, Measurable (a t)) : Measurable (vecMean p a) := by
  unfold vecMean cmean
  exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (ham t))

theorem measure_energy_variance (q : σ → ℝ) (m : σ → X → ℂ)
    (hqm : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hmm : ∀ s, Measurable (m s)) (hm : ∀ s x, ‖m s x‖ ≤ 1) :
    (∑ s, q s * menergy μ (fun x => m s x - vecMean q m x)) =
      (∑ s, q s*menergy μ (m s)) - menergy μ (vecMean q m) := by
  have hi (s : σ) : Integrable (fun x => q s * Complex.normSq (m s x - vecMean q m x)) μ := by
    apply Integrable.const_mul
    apply menergy_integrable μ _ 2 ((hmm s).sub (meanM q m hmm))
    intro x
    exact (norm_sub_le _ _).trans (by linarith [hm s x, vecMean_bound q m hqm hq1 hm x])
  have hj (s : σ) : Integrable (fun x => q s * Complex.normSq (m s x)) μ :=
    (menergy_integrable μ _ 1 (hmm s) (hm s)).const_mul _
  have hk : Integrable (fun x => Complex.normSq (vecMean q m x)) μ :=
    menergy_integrable μ _ 1 (meanM q m hmm) (vecMean_bound q m hqm hq1 hm)
  unfold menergy
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun s _ => hi s), ← integral_finsetSum _ (fun s _ => hj s)]
  rw [← integral_sub (integrable_finsetSum _ (fun s _ => hj s)) hk]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change variance q (fun s => m s x) =
      (∑ s, q s*Complex.normSq (m s x)) - Complex.normSq (vecMean q m x)
    exact variance_second_moment q _ hq1)

theorem measure_test_variance_gain (h : X → ℂ) (q : σ → ℝ) (m : σ → X → ℂ) (M : ℝ)
    (hM : μ.real Set.univ ≤ M) (hhm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hmm : ∀ s, Measurable (m s)) (hm : ∀ s x, ‖m s x‖ ≤ 1) :
    variance q (fun s => mlin μ h (m s)) ≤
      M*((∑ s, q s * menergy μ (m s)) - menergy μ (vecMean q m)) := by
  rw [← measure_energy_variance μ q m hq hq1 hmm hm]
  unfold variance
  simp only [← mlin_centered μ h q m hhm hh hmm hm hq hq1]
  have he (s : σ) :
      Complex.normSq (mlin μ h (fun x => m s x - vecMean q m x)) ≤
        M*menergy μ (fun x => m s x - vecMean q m x) := by
    apply measure_lin_sq_energy μ _ _ M 2 hM ((hmm s).sub (meanM q m hmm)) _ hh
    intro x
    exact (norm_sub_le _ _).trans (by linarith [hm s x, vecMean_bound q m hq hq1 hm x])
  calc
    _ ≤ ∑ s, q s * (M*menergy μ (fun x => m s x - vecMean q m x)) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (he s) (hq s))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem measure_split_gain (h : X → ℂ) (q : σ → ℝ) (p : σ → τ → ℝ)
    (a : σ → τ → X → ℂ) (M α : ℝ) (hM : 0 < M)
    (hμM : μ.real Set.univ ≤ M) (hhm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hparent : α ^ 2 < variance (joint q p) (fun st => mlin μ h (a st.1 st.2)))
    (hwithin : ∀ s, variance (p s) (fun t => mlin μ h (a s t)) ≤ α ^ 2 / 8) :
    α^2/(2*M) ≤
      (∑ s, q s*menergy μ (vecMean (p s) (a s))) -
        menergy μ (vecMean (joint q p) (fun st x => a st.1 st.2 x)) := by
  let Z : σ → τ → ℂ := fun s t => mlin μ h (a s t)
  let m : σ → X → ℂ := fun s => vecMean (p s) (a s)
  have hmZ : (fun s => cmean (p s) (Z s)) = fun s => mlin μ h (m s) := by
    funext s
    exact (mlin_mean μ h (p s) (a s) hhm hh (ham s) (ha s)).symm
  have htot := variance_mixture_identity q p Z hq1 hp1
  rw [hmZ] at htot
  have hinside : (∑ s, q s * variance (p s) (Z s)) ≤ α^2/8 := by
    calc
      _ ≤ ∑ s, q s * (α^2/8) := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hwithin s) (hq s))
      _ = α^2/8 := by rw [← Finset.sum_mul, hq1, one_mul]
  have hout : α^2/2 ≤ variance q (fun s => mlin μ h (m s)) := by
    change α^2 < variance (joint q p) (fun st => Z st.1 st.2) at hparent
    rw [htot] at hparent
    nlinarith [sq_nonneg α]
  have hgain := measure_test_variance_gain μ h q m M hμM hhm hh hq hq1
    (fun s => meanM (p s) (a s) (ham s))
        (fun s x => vecMean_bound (p s) (a s) (hp s) (hp1 s) (ha s) x)
  rw [vecMean_joint]
  change α^2/(2*M) ≤ (∑ s, q s*menergy μ (m s))-menergy μ (vecMean q m)
  apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
  nlinarith only [hout,hgain]

section Partitions
variable {β : Type*} [Fintype β] [DecidableEq β] [DecidableEq τ]
theorem measure_select_heavy_bin (a : τ → X → ℂ) (S : Finset τ)
    (hS : S.Nonempty) (bin : τ → β) (h : X → ℂ)
    (M α bmass : ℝ) (hM : 0 < M) (hα : 0 < α) (hb : 0 ≤ bmass)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t)) (ha : ∀ t i, ‖a t i‖ ≤ 1)
    (hhm : Measurable h) (hh : ∀ i, ‖h i‖ ≤ 1)
    (hbad : α ^ 2 < variance (uniformOn S) (fun t => mlin μ h (a t)))
    (hdiam : ∀ t r, t ∈ S → r ∈ S → bin t = bin r →
      Complex.normSq (mlin μ h (a t) - mlin μ h (a r)) ≤ α ^ 2 / 8)
    (hbudget : (Fintype.card β : ℝ) * bmass * M ≤ (α ^ 2 / (2 * M)) / 4) :
    ∃ b : ↥(S.image bin), bmass ≤ childProb S bin b ∧
      menergy μ (vecMean (uniformOn S) a) + α^2/(4*M) ≤
      menergy μ (vecMean (uniformOn (child S bin b.val)) a) := by
  classical
  let q := childProb S bin
  let p : ↥(S.image bin) → τ → ℝ := fun b => uniformOn (child S bin b.val)
  let A : ↥(S.image bin) → τ → X → ℂ := fun _ => a
  let E : ↥(S.image bin) → ℝ := fun b => menergy μ (vecMean (p b) a)
  let parent := menergy μ (vecMean (uniformOn S) a)
  have hq : ∀ b, 0 ≤ q b := fun b => childProb_nonneg S bin b
  have hq1 : ∑ b, q b = 1 := childProb_sum S hS bin
  have hp1 : ∀ b, ∑ t, p b t = 1 := fun b =>
    uniformOn_sum _ (child_nonempty S bin b)
  have hwithin : ∀ b, variance (p b) (fun t => mlin μ h (A b t)) ≤ α^2/8 :=
    fun b => child_variance_bound S bin _ _ hdiam b
  have hbad' : α^2 < variance (joint q p) (fun st => mlin μ h (A st.1 st.2)) := by
    change α^2 < variance (joint (childProb S bin) (fun b => uniformOn (child S bin b.val)))
      (fun st => mlin μ h (a st.2))
    rw [child_joint_variance S hS bin (fun t => mlin μ h (a t))]
    exact hbad
  have hm : vecMean (joint q p) (fun st i => A st.1 st.2 i) = vecMean (uniformOn S) a := by
    funext i
    exact child_joint_mean S hS bin (fun t => a t i)
  have hg := measure_split_gain μ h q p A M α hM hμM hhm hh hq hq1 (fun b => uniformOn_nonneg _)
      hp1 (fun _ => ham) (fun _ => ha) hbad' hwithin
  rw [hm] at hg
  change α^2/(2*M) ≤ (∑ b, q b * E b) - parent at hg
  have hparent0 : 0 ≤ parent := menergy_nonneg μ _
  have hE (b : ↥(S.image bin)) : E b ≤ M :=
    menergy_bound μ _ M hμM (meanM (p b) a ham)
        (vecMean_bound (p b) a (uniformOn_nonneg _) (hp1 b) ha)
  have hg' : α^2/(2*M) ≤ ∑ b, q b*(E b-parent) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
    exact hg
  have hcard : (Fintype.card ↥(S.image bin):ℝ) ≤ (Fintype.card β:ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_le_univ (S.image bin)
  have hbudget' : (Fintype.card ↥(S.image bin):ℝ)*bmass*M ≤ (α^2/(2*M))/4 := by
    calc
      _ ≤ (Fintype.card β:ℝ)*bmass*M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hb) hM.le
      _ ≤ _ := hbudget
  obtain ⟨b,hbq,hbe⟩ := heavy_energetic_child q E parent M (α^2/(2*M)) bmass
    hq hq1 hparent0 hE hM.le (by positivity) hb hbudget' hg'
  refine ⟨b,hbq,?_⟩
  change parent + α^2/(4*M) ≤ E b
  have he : (α^2/(2*M))/2 = α^2/(4*M) := by ring
  rw [he] at hbe
  linarith

omit [DecidableEq β] in
/-- Full finite weak selection from a diameter-bounded finite binning
procedure. The next section supplies the actual square-grid procedure. -/
theorem measure_selection_from_bins (a : τ → X → ℂ)
    (S0 : Finset τ) (hS0 : S0.Nonempty)
    (M α bmass : ℝ) (hM : 0 < M) (hα : 0 < α)
    (hb0 : 0 ≤ bmass) (hb1 : bmass ≤ 1)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t)) (ha : ∀ t i, ‖a t i‖ ≤ 1)
    (hbin : ∀ h : X → ℂ, Measurable h → (∀ i, ‖h i‖ ≤ 1) →
      ∃ bin : τ → β, ∀ t r, bin t=bin r →
        Complex.normSq (mlin μ h (a t)-mlin μ h (a r)) ≤ α^2/8)
    (hbudget : (Fintype.card β:ℝ)*bmass*M ≤ (α^2/(2*M))/4)
    (N : ℕ) (hN : M < (N:ℝ)*(α^2/(4*M))) :
    ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧ mweak μ (uniformOn S) a (α^2) ∧
      bmass^N ≤ (S.card:ℝ)/(S0.card:ℝ) := by
  classical
  classical
  let State := {S : Finset τ // S⊆S0 ∧ S.Nonempty}
  let terminal : State → Prop := fun S => mweak μ (uniformOn S.val) a (α^2)
  let E : State → ℝ := fun S => menergy μ (vecMean (uniformOn S.val) a)
  let mass : State → ℝ := fun S => (S.val.card:ℝ)/(S0.card:ℝ)
  have hmass (S : State) : 0 ≤ mass S := by
    unfold mass
    positivity
  have hE (S : State) : E S ≤ M :=
    menergy_bound μ _ M hμM (meanM (uniformOn S.val) a ham) (vecMean_bound (uniformOn S.val) a
      (uniformOn_nonneg _) (uniformOn_sum _ S.property.2) ha)
  have hE0 (S : State) : 0 ≤ E S := menergy_nonneg μ _
  have hnext (S : State) : ¬terminal S → ∃ childS : State,
      E S + α^2/(4*M) ≤ E childS ∧ bmass*mass S ≤ mass childS := by
    intro hs
    change ¬mweak μ (uniformOn S.val) a (α^2) at hs
    rw [mweak_iff_variance μ _ _ _ ham ha (uniformOn_nonneg _) (uniformOn_sum _ S.property.2)] at hs
    push Not at hs
    obtain ⟨h,hhm,hh,hbad⟩ := hs
    obtain ⟨bin,hdiam⟩ := hbin h hhm hh
    obtain ⟨b,hbq,hbe⟩ := measure_select_heavy_bin μ a S.val S.property.2 bin h M α bmass
      hM hα hb0 hμM ham ha hhm hh hbad (fun t r _ _ => hdiam t r) hbudget
    let childSet := child S.val bin b.val
    have hsub : childSet⊆S.val := Finset.filter_subset _ _
    have hne : childSet.Nonempty := child_nonempty S.val bin b
    let childS : State := ⟨childSet,hsub.trans S.property.1,hne⟩
    refine ⟨childS,hbe,?_⟩
    have hs0 : (S0.card:ℝ) ≠ 0 := by exact_mod_cast hS0.card_ne_zero
    have hsS : (S.val.card:ℝ) ≠ 0 := by exact_mod_cast S.property.2.card_ne_zero
    change bmass*((S.val.card:ℝ)/(S0.card:ℝ)) ≤ (childSet.card:ℝ)/(S0.card:ℝ)
    change bmass ≤ (childSet.card:ℝ)/(S.val.card:ℝ) at hbq
    have hm' := mul_le_mul_of_nonneg_right hbq
      (by positivity : 0 ≤ (S.val.card:ℝ)/(S0.card:ℝ))
    refine hm'.trans_eq ?_
    field_simp
  let start : State := ⟨S0,Finset.Subset.rfl,hS0⟩
  have hN' : M < E start + (N:ℝ)*(α^2/(4*M)) := by linarith [hE0 start]
  obtain ⟨S,hterm,hfrac⟩ := bounded_greedy_descent terminal E mass M (α^2/(4*M))
    bmass hb0 hb1 hmass hE hnext N start hN'
  have hstart : mass start = 1 := by
    change (S0.card:ℝ)/(S0.card:ℝ) = 1
    exact div_self (by exact_mod_cast hS0.card_ne_zero)
  rw [hstart, mul_one] at hfrac
  exact ⟨S.val,S.property.1,S.property.2,hterm,hfrac⟩

end Partitions
omit [Fintype τ] in
theorem measure_grid_proc (a : τ → X → ℂ) (M α : ℝ) (N : ℕ)
    (hα : 0 < α) (hN : 4 * M / α < (N : ℝ))
    (hμM : μ.real Set.univ ≤ M)
    (ha : ∀ t i, ‖a t i‖ ≤ 1) :
    ∀ h : X → ℂ, Measurable h → (∀ i, ‖h i‖ ≤ 1) →
      ∃ bin : τ → (Fin (2*N+1) × Fin (2*N+1)), ∀ t r, bin t=bin r →
        Complex.normSq (mlin μ h (a t)-mlin μ h (a r)) ≤ α^2/8 := by
  intro h _hhm hh
  use fun t => complexBin N α (mlin μ h (a t))
  have hBound (t : τ) : ‖mlin μ h (a t)‖ ≤ M := by
    unfold mlin
    exact (norm_integral_le_of_norm_le_const (C:=1)
      (Filter.Eventually.of_forall (bounded_test_mul h (a t) hh (ha t)))).trans
        (by simpa using hμM)
  intro t r he
  exact complexBin_diameter N α M _ _ hα hN (hBound t) (hBound r) he

theorem measure_selection_explicit [DecidableEq τ] (a : τ → X → ℂ)
    (S0 : Finset τ) (hS0 : S0.Nonempty) (M α : ℝ)
    (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t i, ‖a t i‖ ≤ 1) :
    let G := ⌈4*M/α⌉₊ + 1
    let K : ℕ := (2*G+1)^2
    let b := α^2/(8*M^2*(K:ℝ))
    let N := ⌈4*M^2/α^2⌉₊ + 1
    ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧ mweak μ (uniformOn S) a (α^2) ∧
      b^N ≤ (S.card:ℝ)/(S0.card:ℝ) := by
  classical
  dsimp
  let G := ⌈4*M/α⌉₊ + 1
  let K := (2*G+1)^2
  let b := α^2/(8*M^2*(K:ℝ))
  let N := ⌈4*M^2/α^2⌉₊ + 1
  change ∃ S : Finset τ, S⊆S0 ∧ S.Nonempty ∧
    mweak μ (uniformOn S) a (α^2) ∧ b^N ≤ (S.card:ℝ)/(S0.card:ℝ)
  have hMp : 0 < M := by linarith
  have hG : 4*M/α < (G:ℝ) := by
    dsimp [G]
    push_cast
    linarith [Nat.le_ceil (4*M/α)]
  have hK : 1 ≤ (K:ℝ) := by
    have : 1 ≤ K := by dsimp [K]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*M^2*(K:ℝ))).2
    have hm2 : 1 ≤ M^2 := by nlinarith
    have ha2 : α^2 ≤ 1 := by nlinarith
    have hprod : 1 ≤ M^2*(K:ℝ) := calc
      1 ≤ (K:ℝ) := hK
      _ ≤ M^2*(K:ℝ) := by simpa using mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ (K:ℝ))
    nlinarith
  have hcard : Fintype.card (Fin (2*G+1) × Fin (2*G+1)) = K := by
    simp [K, pow_two]
  have hbudget : (Fintype.card (Fin (2*G+1) × Fin (2*G+1)):ℝ)*b*M ≤ (α^2/(2*M))/4 := by
    rw [hcard]
    dsimp [b]
    have hKp : 0 < (K:ℝ) := by linarith
    field_simp
    ring_nf
    norm_num
  have hN : M < (N:ℝ)*(α^2/(4*M)) := by
    have hn : 4*M^2/α^2 < (N:ℝ) := by
      dsimp [N]
      push_cast
      linarith [Nat.le_ceil (4*M^2/α^2)]
    have hp : 0 < α^2/(4*M) := by positivity
    have hh := mul_lt_mul_of_pos_right hn hp
    have heq : 4*M^2/α^2*(α^2/(4*M)) = M := by field_simp
    rw [heq] at hh
    exact hh
  exact measure_selection_from_bins μ a S0 hS0 M α b hMp hα hb0 hb1 hμM ham ha
    (measure_grid_proc μ a M α G hα hG hμM ha) hbudget N hN

end WeakMeasureSelection


end
end FourierBank
