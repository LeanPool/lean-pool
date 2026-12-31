/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Fresh.Main
import LeanPool.FPPFluctuations.Usable.Ann
import LeanPool.FPPFluctuations.Usable.Chernoff
import LeanPool.FPPFluctuations.Usable.Main.Annuli
import LeanPool.FPPFluctuations.Usable.Main.Counting
import LeanPool.FPPFluctuations.Usable.Main.Scales
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Lemma `usable` of the pinned manuscript (lines 689–728). -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal BigOperators

namespace FPPFluctuations.Usable

universe u

open Strip Gate Record Shift Exp Slab BoundJ

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem usable_weighted_tail {p : ℝ≥0∞} {a b : ℝ}
    (hp : p ≤ ENNReal.ofReal (Real.exp (-b))) (hab : a ≤ b) :
    ENNReal.ofReal (Real.exp a) * p ≤ 1 := by
  calc
    _ ≤ ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp (-b)) :=
      by gcongr
    _ = ENNReal.ofReal (Real.exp (a - b)) := by
      rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_nonpos.mpr hab))

private theorem usable_dyadic_records {I : Finset ℝ} {h C : ℝ} {k : ℕ}
    (hh₂ : 2 ≤ h) (hsep : ∀ s ∈ I, ∀ s' ∈ I, s < s' → 2 * s ≤ s')
    (hℓ : ∀ s ∈ I, 2 * h ≤ (k : ℝ) * s ∧ 4 * (C * ((k : ℝ) * s)) ≤ h ^ (5000 : ℝ)) :
    let ℓ := fun s : ℝ => (k : ℝ) * s
    (∀ {B : ℝ}, 1 ≤ B → B ≤ C → ∀ s ∈ I,
      1 ≤ B * ℓ s ∧ 4 * (B * ℓ s) ≤ h ^ (5000 : ℝ)) ∧
    (∀ {B : ℝ}, 1 ≤ B → B ≤ C →
      Set.InjOn (fun s => usableDyadicIndex (B * ℓ s)) (↑I : Set ℝ)) := by
  intro ℓ
  have hℓ₀ (s) (hs : s ∈ I) : 0 ≤ ℓ s :=
    (by positivity : 0 ≤ 2 * h).trans (hℓ s hs).1
  have hscale {B : ℝ} (hB : 1 ≤ B) (hBC : B ≤ C) (s) (hs : s ∈ I) :
      1 ≤ B * ℓ s ∧ 4 * (B * ℓ s) ≤ h ^ (5000 : ℝ) := by
    have hmul := le_mul_of_one_le_left (hℓ₀ s hs) hB
    refine ⟨?_, ?_⟩
    · have hlow := (hℓ s hs).1
      linarith only [hh₂, hmul, hlow]
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBC (hℓ₀ s hs))
        (by norm_num)).trans (hℓ s hs).2
  have hinj {B : ℝ} (hB : 1 ≤ B) (hBC : B ≤ C) :
      Set.InjOn (fun s => usableDyadicIndex (B * ℓ s)) (↑I : Set ℝ) := by
    intro s hs s' hs' he
    have hlt {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
        usableDyadicIndex (B * ℓ x) < usableDyadicIndex (B * ℓ y) := by
      apply usable_dyadicIndex_mono_of_two_mul (hscale hB hBC x hx).1
      have hh := mul_le_mul_of_nonneg_left (hsep x hx y hy hxy)
        (show 0 ≤ B * (k : ℝ) by positivity)
      dsimp [ℓ]
      linarith only [hh]
    rcases lt_trichotomy s s' with hlt' | he' | hgt'
    · exact False.elim ((hlt hs hs' hlt').ne he)
    · exact he'
    · exact False.elim ((hlt hs' hs hgt').ne he.symm)
  exact ⟨@hscale, @hinj⟩

private theorem usable_rank_injective {I : Finset ℝ} {j : ℕ}
    (T : Finset (ℝ ⊕ ℝ)) (f d : ℝ → ℕ)
    (hf : Set.InjOn f (↑I : Set ℝ)) (hd : Set.InjOn d (↑I : Set ℝ))
    (hleft : ∀ s, Sum.inl s ∈ T → s ∈ I ∧ f s = j)
    (hright : ∀ s, Sum.inr s ∈ T → s ∈ I ∧ j ≤ d s) :
    Set.InjOn (fun i : ℝ ⊕ ℝ => i.elim (fun _ => 0) (fun s => d s - j + 1))
      (↑T : Set (ℝ ⊕ ℝ)) := by
  intro i hi i' hi' he
  cases i with
  | inl s =>
    cases i' with
    | inl s' =>
      obtain ⟨hs, e⟩ := hleft s hi
      obtain ⟨hs', e'⟩ := hleft s' hi'
      exact congrArg Sum.inl (hf hs hs' (e.trans e'.symm))
    | inr s' =>
      change 0 = d s' - j + 1 at he
      omega
  | inr s =>
    cases i' with
    | inl s' =>
      change d s - j + 1 = 0 at he
      omega
    | inr s' =>
      obtain ⟨hs, hsle⟩ := hright s hi
      obtain ⟨hs', hsle'⟩ := hright s' hi'
      change d s - j + 1 = d s' - j + 1 at he
      exact congrArg Sum.inr (hd hs hs' (show d s = d s' by omega))

private theorem usable_failure_bound (X : Setting.{u} 1) {ι : Type*}
    (z : Pt 1) (R : ℝ) (J : Finset ℕ) (T : ℕ → Finset ι)
    (E : ℕ → ι → Set X.Ω) (rank : ℕ → ι → ℕ) (budget : ℕ) {t : ℝ} (ht : 0 < t)
    (hCard : ∀ j ∈ J, (T j).card ≤ budget + budget)
    (hEm : ∀ j ∈ J, ∀ i ∈ T j, MeasurableSet[X.info (usableTestAnnulus z j)] (E j i))
    (hrank : ∀ j, Set.InjOn (rank j) (↑(T j) : Set ι))
    (htail : ∀ j ∈ J, ∀ i ∈ T j, ENNReal.ofReal (Real.exp (t * (rank j i + 1))) * X.P (E j i) ≤ 1)
    (hRadius : ∀ j ∈ J, 4 * (2 : ℝ) ^ j ≤ R) :
    let N j := usableFailureCount (T j) (E j)
    (∀ j, Measurable (N j)) →
    let bad := {ω | (budget : ℝ) ≤ ∑ j ∈ J, (N j ω : ℝ)}
    MeasurableSet[X.info (closedBall z R)] bad ∧
      X.P bad ≤ ENNReal.ofReal (4 * Real.exp (-(t * budget / 4) + J.card * (2 * budget))) := by
  intro N hN₀ bad
  have hN j (hj : j ∈ J) : Measurable[X.info (usableTestAnnulus z j)] (N j) :=
    @usable_measurable_failureCount _ _ (X.info (usableTestAnnulus z j)) (T j) (E j) (hEm j hj)
  have hNB j (hj : j ∈ J) :
      Measurable[X.info (closedBall z R)] (N j) := by
    apply (hN j hj).mono _ le_rfl
    exact X.info_mono fun x hx => hx.2.trans (hRadius j hj)
  -- A weighted failure probability is at most one. This weaker moment bound
  -- suffices since the Chernoff penalty is O(log h) times the number of records.
  let ε : ℝ := 2 * budget
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hmom j (hj : j ∈ J) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * N j ω)) ∂X.P) ≤ ENNReal.ofReal (1 + ε) := by
    refine (usable_lintegral_exp_failureCount X.P (T j) (E j)
      (fun i hi => X.info_le _ _ (hEm j hj i hi)) (rank j) (hrank j) ht.le 1 (htail j hj)).trans ?_
    have hTc := hCard j hj
    rw [mul_one, ENNReal.ofReal_add zero_le_one hε, ENNReal.ofReal_one]
    apply add_le_add_right
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    dsimp [ε]
    rw [two_mul]
    exact_mod_cast hTc
  refine ⟨?_, ?_⟩
  · let _ : MeasurableSpace X.Ω := X.info (closedBall z R)
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun j hj =>
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hNB j hj))
  · simpa only [bad, ε, Nat.cast_ofNat] using
      measure_le_sum_le_of_iIndep X.P J 4 (by norm_num) N hN₀
        (fun r₀ => usable_iIndepFun_of_annuli X z J N hN r₀) ht hε hmom (budget : ℝ)

private theorem usable_passing_record {Ω : Type*} (I : Finset ℝ) (J : Finset ℕ)
    (T : ℕ → Finset (ℝ ⊕ ℝ)) (E : ℕ → (ℝ ⊕ ℝ) → Set Ω)
    (f : ℝ → ℕ) (active : ℕ → ℝ → Prop)
    (hfJ : ∀ s ∈ I, f s ∈ J)
    (hLeft : ∀ s ∈ I, Sum.inl s ∈ T (f s))
    (hRight : ∀ j s, s ∈ I → active j s → Sum.inr s ∈ T j) (ω : Ω)
    (hω : ¬ (I.card : ℝ) ≤ ∑ j ∈ J, (usableFailureCount (T j) (E j) ω : ℝ)) :
    ∃ s ∈ I, ω ∉ E (f s) (.inl s) ∧
      ∀ j ∈ J, active j s → ω ∉ E j (.inr s) := by
  classical
  by_contra! hbad
  have hfail : ∀ s ∈ I, ∃ j ∈ J, ∃ i ∈ (T j).filter (fun i => ω ∈ E j i),
      i.elim id id = s := by
    intro s hs
    by_cases hbadF : ω ∈ E (f s) (.inl s)
    · exact ⟨f s, hfJ s hs, .inl s, Finset.mem_filter.mpr
        ⟨hLeft s hs, hbadF⟩, rfl⟩
    · obtain ⟨j, hj, ha, hbadA⟩ := hbad s hs hbadF
      exact ⟨j, hj, .inr s, Finset.mem_filter.mpr
        ⟨hRight j s hs ha, hbadA⟩, rfl⟩
  -- Sending each failed test to its record covers the whole list.
  let F := J.sigma fun j => (T j).filter (fun i => ω ∈ E j i)
  have hcover : I ⊆ F.image (fun v => v.2.elim id id) := by
    intro s hs
    obtain ⟨j, hj, i, hi, he⟩ := hfail s hs
    exact Finset.mem_image.mpr ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨hj, hi⟩, he⟩
  have hle : I.card ≤ F.card :=
    (Finset.card_le_card hcover).trans Finset.card_image_le
  rw [Finset.card_sigma] at hle
  apply hω
  have hN_eq j :
      usableFailureCount (T j) (E j) ω = ((T j).filter fun i => ω ∈ E j i).card := by
    rw [usable_failureCount_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl
  simp_rw [hN_eq]
  exact_mod_cast hle

/-- The statement assumed as `hfresh` in
`usable_of_fresh_of_growth_of_regular_of_annTests_of_growth`. -/
private abbrev UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthHfresh (m M : ℝ)
    (X : Setting.{u} 1) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : Prop :=
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f c₀ : ℝ, 0 < c₀ ∧
      ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
      ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ s : ℝ, IsRecord X s → h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
        ∃ 𝒴 : Set X.Ω,
          MeasurableSet[X.info (annulus (label p) (P * (unitsK A h * s) / 2)
            (2 * P * (unitsK A h * s)))] 𝒴 ∧
          X.P 𝒴 ≤ ENNReal.ofReal (Real.exp (-(c₀ * unitsK A h))) ∧
          ∀ᵐ ω ∂X.P, ω ∉ 𝒴 → ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω

/-- The statement assumed as `hRegular` in
`usable_of_fresh_of_growth_of_regular_of_annTests_of_growth`. -/
private abbrev UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthHRegular (m M : ℝ)
    (X : Setting.{u} 1) (_hm : 0 < m) (_hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : Prop :=
    ∀ (m M : ℝ) (X : Setting.{u} 1) (_hnorm : X.IsNormalized)
      (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (_hS : CondS X M)
      (_hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C),
      ∀ c₁ : ℝ, 0 < c₁ → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₅ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ν : ℝ, 0 < ν ∧
      ∀ A : ℝ, 1 ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p → ∀ ω : X.Ω,
        (∀ j : ℕ, h ≤ 2 ^ j → (2 : ℝ) ^ j ≤ 2 ^ C₅ * (unitsK A h * s) →
          AnnTest X (label p) (2 ^ j) c₁
            (ν * (2 ^ C₅ * (unitsK A h * s) / 2 ^ j) ^ (rhoExp / 2) *
              (unitsK A h * envelope X (2 ^ j / unitsK A h))) ω) →
        Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
          (unitsK A h * envelope X s)

/-- The conclusion of `usable_of_fresh_of_growth_of_regular_of_annTests_of_growth`. -/
private abbrev UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthConclusion (m M : ℝ)
    (X : Setting.{u} 1) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : Prop :=
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
    ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
          Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
            (unitsK A h * envelope X s) ∧
          ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω

/-- The proof of `usable_of_fresh_of_growth_of_regular_of_annTests_of_growth`, stated with names
for its long hypotheses and its conclusion. -/
private theorem usable_of_fresh_of_growth_of_regular_of_annTests_of_growth_core (m M : ℝ)
    (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hfresh : UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthHfresh m M X hm hX)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C)
    (hRegular : UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthHRegular m M X hm hX) :
    UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthConclusion m M X hm hX := by
  unfold UsableOfFreshOfGrowthOfRegularOfAnnTestsOfGrowthConclusion
  classical
  have hM : 0 < M := hm.trans_le
    ((hX (Classical.choice (inferInstance : Nonempty X.Ω)) (0 : Pt 1)).1.trans
      (hX (Classical.choice (inferInstance : Nonempty X.Ω)) (0 : Pt 1)).2)
  let c := m / (4 * M)
  have hc : 0 < c := div_pos hm (by positivity)
  obtain ⟨c₁, p₁, hc₁, hp₁, hp₁', B₂, hB₂, P₀, cF, hcF, fresh⟩ := hfresh
  refine ⟨c₁, p₁, hc₁, hp₁, hp₁', B₂, hB₂, max P₀ 1, ?_⟩
  intro g hg hg' K hK P hP Λ hΛ δ hδ density hdensity
  have hP₁ : 1 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨AF, fresh⟩ := fresh g hg hg' K hK P ((le_max_left _ _).trans hP)
  obtain ⟨C₅, hregular⟩ := hRegular m M X hnorm hm hX hS hgrowth c hc Λ hΛ
  obtain ⟨ν, hν, hregular⟩ := hregular δ hδ
  obtain ⟨cν, hcν, AA, hann⟩ :=
    exists_annTest_event_of_growth m M X hnorm hm hX hgrowth c hc le_rfl ν hν
  let α := rhoExp / 2
  have hα : 0 < α := by norm_num [α, rhoExp]
  let q := min (1 / 2) (α * Real.log 2)
  have hq : 0 < q := lt_min (by norm_num) (mul_pos hα (Real.log_pos (by norm_num)))
  let θ := min cF (cν * ν * q)
  have hθ : 0 < θ := lt_min hcF (by positivity)
  let D : ℝ := 5000 / Real.log 2 + 1
  let AC := 4 / θ * (2 * D + (Real.log 4 + 1) / density)
  refine ⟨1, zero_lt_one, max (max AF AA) (max 1 AC), ?_⟩
  intro A hA
  have hA₁ : 1 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hAC : AC ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  obtain ⟨hF, fresh⟩ := fresh A ((le_max_left _ _).trans ((le_max_left _ _).trans hA))
  obtain ⟨hA', hann⟩ := hann A ((le_max_right _ _).trans ((le_max_left _ _).trans hA))
  obtain ⟨hR, hregular⟩ := hregular A hA₁
  let C : ℝ := max (2 ^ C₅) P
  have hC : 1 ≤ C := hP₁.trans (le_max_right _ _)
  let H₀ := max (max hF (max hA' hR)) (max (max 2 (Real.exp 1)) (4 * C * (A + 1)))
  refine ⟨H₀, ?_⟩
  intro h hh I hI hcard n a b hn hab p hp
  have hthreshold : max hF (max hA' hR) ≤ h := (le_max_left _ _).trans hh
  have hthreshold' : max (max 2 (Real.exp 1)) (4 * C * (A + 1)) ≤ h := (le_max_right _ _).trans hh
  have hh₂ : 2 ≤ h := (le_max_left _ _).trans ((le_max_left _ _).trans hthreshold')
  have hh₁ : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 2).trans hh₂
  have hCh : 4 * C * (A + 1) ≤ h := (le_max_right _ _).trans hthreshold'
  have hl : 1 ≤ Real.log h := Real.le_log_iff_exp_le (zero_lt_one.trans_le hh₁) |>.mpr
      ((le_max_right _ _).trans ((le_max_left _ _).trans hthreshold'))
  let k := unitsK A h
  let ℓ := fun s : ℝ => (k : ℝ) * s
  let r := fun j : ℕ => (2 : ℝ) ^ j
  -- Fresh events fit the same determining annulus when grouped by the radius Pℓ.
  let f := fun s : ℝ => usableDyadicIndex (P * ℓ s)
  let d := fun s : ℝ => usableDyadicIndex ((2 : ℝ) ^ C₅ * ℓ s)
  let J := usableRadialIndices h
  have hk := (usable_unitsK_bounds hA₁ hl hh₁).2.1
  have hℓ (s) (hs : s ∈ I) : 2 * h ≤ ℓ s ∧ 4 * (C * ℓ s) ≤ h ^ (5000 : ℝ) :=
    usable_selected_length_bounds hA₁ hl hh₂ hC hCh (hI.1 s hs).2.1 (hI.1 s hs).2.2
  obtain ⟨hscale, hinj⟩ := usable_dyadic_records hh₂ hI.2 hℓ
  have htwo : (1 : ℝ) ≤ 2 ^ C₅ := one_le_pow₀ (by norm_num)
  have hfscale := hscale hP₁ (le_max_right (2 ^ C₅) P)
  have hdscale := hscale htwo (le_max_left (2 ^ C₅) P)
  have hfJ (s) (hs : s ∈ I) : f s ∈ J := usable_mem_radialIndices hh₁ ((mul_le_mul_of_nonneg_left
      (usable_dyadicIndex_bounds (hfscale s hs).1).1 (by norm_num)).trans (hfscale s hs).2)
  have hannJ (s) (hs : s ∈ I) (j) (hj : r j ≤ 2 ^ C₅ * ℓ s) : j ∈ J := usable_mem_radialIndices
    hh₁ ((mul_le_mul_of_nonneg_left hj (by norm_num)).trans (hdscale s hs).2)
  let active := fun j s => h ≤ r j ∧ r j ≤ (2 : ℝ) ^ C₅ * ℓ s
  let U := fun j s => ν * ((2 : ℝ) ^ C₅ * ℓ s / r j) ^ α
  have hU (s j) (hj : active j s) : ν ≤ U j s := by
    have hr : 0 < r j := by dsimp [r]; positivity
    have hratio := (one_le_div hr).mpr hj.2
    exact le_mul_of_one_le_right hν.le (Real.one_le_rpow hratio hα.le)
  choose Y hYm hYtail hYae using fun s : ↑I =>
    fresh h ((le_max_left _ _).trans hthreshold) s (hI.1 s s.property).1
      (hI.1 s s.property).2.1 (hI.1 s s.property).2.2 n a b hn hab p hp
  choose Z hZm hZtail hZae using fun (j : ↑J) (s : {s : ↑I // active j s}) =>
    hann h ((le_max_left _ _).trans ((le_max_right _ _).trans hthreshold))
      (label p) (r j) s.property.1 (by
        have hj := (Finset.mem_filter.mp j.property).2
        have hr : 0 ≤ r j := by dsimp [r]; positivity
        change 4 * r j ≤ _ at hj
        linarith only [hr, hj])
      (U j s) (hU s j s.property)
  let T := fun j => (I.filter fun s => f s = j).disjSum (I.filter fun s => active j s)
  let E := fun (j : ℕ) (i : ℝ ⊕ ℝ) => match i with
    | .inl s => if hs : s ∈ I then Y ⟨s, hs⟩ else ∅
    | .inr s =>
      if hj : j ∈ J then
        if hs : s ∈ I then
          if ha : active j s then Z ⟨j, hj⟩ ⟨⟨s, hs⟩, ha⟩ else ∅
        else ∅
      else ∅
  have hleft {j s} (hs : s ∈ I) : E j (.inl s) = Y ⟨s, hs⟩ := by simp [E, hs]
  have hright {j s} (hj : j ∈ J) (hs : s ∈ I) (ha : active j s) :
      E j (.inr s) = Z ⟨j, hj⟩ ⟨⟨s, hs⟩, ha⟩ := by simp [E, hj, hs, ha]
  have hEm j (hj : j ∈ J) i (hi : i ∈ T j) :
      MeasurableSet[X.info (usableTestAnnulus (label p) j)] (E j i) := by
    cases i with
    | inl s =>
      have ⟨hs, he⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hi)
      rw [hleft (j := j) hs]
      apply X.info_mono _ _ (hYm ⟨s, hs⟩)
      intro x hx
      obtain ⟨hlo, hhi⟩ := usable_dyadicIndex_bounds (hfscale s hs).1
      change r (f s) ≤ P * ℓ s at hlo
      change P * ℓ s < (2 : ℝ) ^ (f s + 1) at hhi
      rw [he] at hlo hhi
      rw [pow_succ] at hhi
      change r j ≤ P * ℓ s at hlo
      change P * ℓ s < r j * 2 at hhi
      have hxhi : dist x (label p) ≤ 2 * P * ℓ s := hx.2
      exact ⟨(div_le_div_of_nonneg_right hlo (by norm_num)).trans hx.1,
        hxhi.trans (show 2 * P * ℓ s ≤ 4 * r j by linarith only [hhi])⟩
    | inr s =>
      have ⟨hs, ha⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)
      rw [hright hj hs ha]
      exact hZm ⟨j, hj⟩ ⟨⟨s, hs⟩, ha⟩
  -- Rank zero is reserved for the fresh test. The dyadic gaps rank the annular tests.
  let rank := fun j (i : ℝ ⊕ ℝ) => i.elim (fun _ => 0) (fun s => d s - j + 1)
  have hrank j : Set.InjOn (rank j) (↑(T j) : Set (ℝ ⊕ ℝ)) := by
    refine usable_rank_injective (T j) f d (hinj hP₁ (le_max_right _ _))
      (hinj htwo (le_max_left _ _)) (fun s hs => ?_) (fun s hs => ?_)
    · exact Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hs)
    · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hs)
      exact ⟨hs, usable_le_dyadicIndex (hdscale s hs).1 ha.2⟩
  let t := θ * (k : ℝ)
  have ht : 0 < t := mul_pos hθ (zero_lt_one.trans_le (usable_unitsK_bounds hA₁ hl hh₁).1)
  have htail j (hj : j ∈ J) i (hi : i ∈ T j) :
      ENNReal.ofReal (Real.exp (t * (rank j i + 1))) * X.P (E j i) ≤ 1 := by
    cases i with
    | inl s =>
      have hs := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hi)).1
      rw [hleft (j := j) hs]
      apply usable_weighted_tail (hYtail ⟨s, hs⟩)
      change θ * (k : ℝ) * (((0 : ℕ) : ℝ) + 1) ≤ _
      rw [Nat.cast_zero, zero_add, mul_one]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k)
    | inr s =>
      have ⟨hs, ha⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)
      rw [hright hj hs ha]
      apply usable_weighted_tail (hZtail ⟨j, hj⟩ ⟨⟨s, hs⟩, ha⟩)
      have hd := usable_le_dyadicIndex (hdscale s hs).1 ha.2
      have hratio : (2 : ℝ) ^ (d s - j) ≤ (2 : ℝ) ^ C₅ * ℓ s / r j := by
        apply (le_div_iff₀ (by dsimp [r]; positivity)).mpr
        change (2 : ℝ) ^ (d s - j) * 2 ^ j ≤ _
        rw [← pow_add, Nat.sub_add_cancel hd]
        exact (usable_dyadicIndex_bounds (hdscale s hs).1).1
      have hlin := usable_rpow_ge_linear hα.le hratio
      change θ * (k : ℝ) * (((d s - j + 1 : ℕ) : ℝ) + 1) ≤ cν * U j s * k
      push_cast
      rw [show ((d s - j : ℕ) : ℝ) + 1 + 1 = ((d s - j : ℕ) : ℝ) + 2 by ring]
      rw [mul_right_comm θ]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg k)
      calc
        _ ≤ (cν * ν * q) * (((d s - j : ℕ) : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (cν * ν) * (q * (((d s - j : ℕ) : ℝ) + 2)) := by ring
        _ ≤ _ := by
          unfold U
          rw [← mul_assoc cν ν]
          exact mul_le_mul_of_nonneg_left hlin (mul_nonneg hcν.le hν.le)
  let N := fun j => usableFailureCount (T j) (E j)
  have hN j (hj : j ∈ J) : Measurable[X.info (usableTestAnnulus (label p) j)] (N j) :=
    @usable_measurable_failureCount _ _ (X.info (usableTestAnnulus (label p) j))
      (T j) (E j) (hEm j hj)
  have hN₀ j : Measurable (N j) := by
    by_cases hj : j ∈ J
    · exact (hN j hj).mono (X.info_le _) le_rfl
    · apply usable_measurable_failureCount
      intro i hi
      cases i with
      | inl s =>
        have ⟨hs, he⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hi)
        exact (hj (he ▸ hfJ s hs)).elim
      | inr s => simp [E, hj]
  have hTc j (_hj : j ∈ J) : (T j).card ≤ I.card + I.card := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  let 𝒳 := {ω | (I.card : ℝ) ≤ ∑ j ∈ J, (N j ω : ℝ)}
  obtain ⟨h𝒳, hchern⟩ := usable_failure_bound X (label p) (h ^ (5000 : ℝ))
    J T E rank I.card ht hTc hEm hrank htail (fun j hj => (Finset.mem_filter.mp hj).2) hN₀
  refine ⟨𝒳, h𝒳, ?_, ?_⟩
  · refine hchern.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [one_mul, t] using
      usable_absorb_chernoff hθ hdensity hl hcard (usable_radialIndices_card hh₁ hl) hk hAC
  · have hYall := ae_all_iff.mpr hYae
    have hZall := ae_all_iff.mpr (fun j : ↑J => ae_all_iff.mpr (hZae j))
    filter_upwards [hYall, hZall] with ω hy hz hω
    have hsome := usable_passing_record I J T E f active hfJ
      (fun s hs => Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hs, rfl⟩))
      (fun _ _ hs ha => Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hs, ha⟩)) ω hω
    obtain ⟨s, hs, hFs, hAs⟩ := hsome
    refine ⟨s, hs, ?_, hy ⟨s, hs⟩ (by rwa [hleft hs] at hFs)⟩
    apply hregular h ((le_max_right _ _).trans ((le_max_right _ _).trans hthreshold))
      s (hI.1 s hs).2.1 (hI.1 s hs).2.2 n a b hn hab p hp ω
    intro j hj₁ hj₂
    have hj := hannJ s hs j hj₂
    have ha : active j s := ⟨hj₁, hj₂⟩
    exact hz ⟨j, hj⟩ ⟨⟨s, hs⟩, ha⟩ (by simpa only [hright hj hs ha] using hAs j hj ha)

/-- **Lemma `usable`** (l.689–728), packet USABLE-d, conditional on Lemma `fresh` (`hfresh`, the
exact conclusion of `Fresh.fresh_of_neg_of_growth`). Constant order (R3-01): the fresh constants,
then `g`, `K`, `P ≥ P_f`, `Λ`, `δ` (the gate's), the list density `c_I`, then (inside) `C₅`, `ν`,
then `A_*`, then `h`. Off `𝒳_p`, an event of the noise in `B(p, h^5000)` (R2-4), a.s. some selected
record satisfies `regular` and all the fresh tests at its scale. The statement of
USABLE-b is an explicit input until that packet lands. -/
theorem usable_of_fresh_of_growth_of_regular_of_annTests_of_growth
    (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hfresh : ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f c₀ : ℝ, 0 < c₀ ∧
      ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
      ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ s : ℝ, IsRecord X s → h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
        ∃ 𝒴 : Set X.Ω,
          MeasurableSet[X.info (annulus (label p) (P * (unitsK A h * s) / 2)
            (2 * P * (unitsK A h * s)))] 𝒴 ∧
          X.P 𝒴 ≤ ENNReal.ofReal (Real.exp (-(c₀ * unitsK A h))) ∧
          ∀ᵐ ω ∂X.P, ω ∉ 𝒴 → ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C)
    (hRegular : ∀ (m M : ℝ) (X : Setting.{u} 1) (_hnorm : X.IsNormalized)
      (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (_hS : CondS X M)
      (_hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C),
      ∀ c₁ : ℝ, 0 < c₁ → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₅ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ν : ℝ, 0 < ν ∧
      ∀ A : ℝ, 1 ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p → ∀ ω : X.Ω,
        (∀ j : ℕ, h ≤ 2 ^ j → (2 : ℝ) ^ j ≤ 2 ^ C₅ * (unitsK A h * s) →
          AnnTest X (label p) (2 ^ j) c₁
            (ν * (2 ^ C₅ * (unitsK A h * s) / 2 ^ j) ^ (rhoExp / 2) *
              (unitsK A h * envelope X (2 ^ j / unitsK A h))) ω) →
        Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
          (unitsK A h * envelope X s)) :
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
    ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
          Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
            (unitsK A h * envelope X s) ∧
          ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω :=
  usable_of_fresh_of_growth_of_regular_of_annTests_of_growth_core m M X hnorm hm hX hS hfresh
    hgrowth hRegular

/-- Lemma `usable` from Lemma `fresh`, the USABLE-b statement, and the two ARR hypotheses. -/
theorem usable_of_neg_of_growth_of_regular_of_annTests_of_growth
    (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C)
    (hRegular : ∀ (m M : ℝ) (X : Setting.{u} 1) (_hnorm : X.IsNormalized)
      (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (_hS : CondS X M)
      (_hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C),
      ∀ c₁ : ℝ, 0 < c₁ → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₅ : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ν : ℝ, 0 < ν ∧
      ∀ A : ℝ, 1 ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p → ∀ ω : X.Ω,
        (∀ j : ℕ, h ≤ 2 ^ j → (2 : ℝ) ^ j ≤ 2 ^ C₅ * (unitsK A h * s) →
          AnnTest X (label p) (2 ^ j) c₁
            (ν * (2 ^ C₅ * (unitsK A h * s) / 2 ^ j) ^ (rhoExp / 2) *
              (unitsK A h * envelope X (2 ^ j / unitsK A h))) ω) →
        Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
          (unitsK A h * envelope X s)) :
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
    ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
          Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
            (unitsK A h * envelope X s) ∧
          ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω :=
  usable_of_fresh_of_growth_of_regular_of_annTests_of_growth m M X hnorm hm hX hS
    (Fresh.fresh_of_neg_of_growth m M X hnorm hm hX hneg hgrowth) hgrowth hRegular

end FPPFluctuations.Usable
