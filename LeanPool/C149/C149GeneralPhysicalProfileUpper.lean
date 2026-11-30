/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralMovingProfileUpper
public import LeanPool.C149.C149FaithfulProfileDomain

/-! Actual finite-time prescribed-spectrum profiles: the universal moving
physical upper is uniformized over the full coherent supported exact/budget
domains before taking real suprema. The faithful domains are actual subsets.
Empty-domain sSup=0 and nonnegativity of the literal rate profile avoid any
all-times or eventual nonemptiness premise, including at xi=0. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralPhysicalProfileUpper
open C003B.QuantumEntropy C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile C149.GeneralMovingProfileUpper

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Real-time uniform all-pairs upper, derived by selecting hypothetical bad
pairs on a divergent time sequence. No maximizing pair, physical output limit,
or nonemptiness of the physical domain is assumed. -/
theorem physical_uniform_profile_upper_real
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      ∀ P ∈ admissiblePairs tau mode (x T),
        noisyOutputValue (sigma0 T) (sigma1 T) P/T ≤ profile tau c alpha beta xi+eps := by
  classical
  intro eps heps
  by_contra hn
  have hf : ∃ᶠ T : ℝ in atTop,
      ∃ P ∈ admissiblePairs tau mode (x T),
        profile tau c alpha beta xi+eps < noisyOutputValue (sigma0 T) (sigma1 T) P/T := by
    simpa only [Filter.not_eventually,not_forall,not_imp,not_le,exists_prop] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      ∃ P ∈ admissiblePairs tau mode (x T),
        profile tau c alpha beta xi+eps < noisyOutputValue (sigma0 T) (sigma1 T) P/T :=
    frequently_atTop.mp hf (max 1 (n:ℝ))
  choose time htimege P hP hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right 1 (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1 ≤ time n := (le_max_left 1 (n:ℝ)).trans (htimege n)
  have hu := physical_moving_profile_upper
    (fun n => (P n).comparison) (fun n => (P n).reference) tau
    (fun n => (P n).comparison_psd) (fun n => (P n).reference_psd)
    (fun n => (hP n).1) (fun n => (hP n).2.1) htau htauTrace
    time (x ∘ time) xi ht ht1 (hx.comp ht)
    (Eventually.of_forall (fun n => admissible_support_budget tau mode (x (time n)) (P n) (hP n)))
    alpha beta ha hab c hc hc1 kappa K hkappa hK
    (sigma0 ∘ time) (sigma1 ∘ time) (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn) (hbad n)

/-- A real supremum of an empty value set is zero. A nonnegative genuine
upper bound therefore controls both empty and nonempty physical domains. -/
lemma sSup_le_nonnegative_upper (s : Set ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ y ∈ s, y ≤ b) : sSup s ≤ b := by
  classical
  by_cases hne : s.Nonempty
  · exact csSup_le hne h
  · have hs : s=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simpa only [hs,Real.sSup_empty] using hb

/-- Both actual supported and faithful exact/budget physical profiles obey
H_tau(xi), with boundedness derived from the uniform all-pairs upper itself.
The input path is arbitrary with finite nonnegative limiting ratio; it need
not have a nonempty domain at early or late individual times. -/
theorem physical_profiles_upper_real
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)) ∧
      BddAbove (faithfulNoisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)) ∧
      noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T ≤ profile tau c alpha beta xi+eps ∧
      faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T ≤
        profile tau c alpha beta xi+eps := by
  have hprofile : 0 ≤ profile tau c alpha beta xi :=
    profile_nonneg tau c alpha beta xi htau.posSemidef hc.le hc1 ha.le (ha.le.trans hab) hxi
  intro eps heps
  filter_upwards [physical_uniform_profile_upper_real tau htau htauTrace
    alpha beta ha hab c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hx mode eps heps,
    eventually_gt_atTop (0:ℝ)] with T hT htime
  let b := (profile tau c alpha beta xi+eps)*T
  have hb : 0 ≤ b := mul_nonneg (by linarith) htime.le
  have hbound : ∀ y ∈ noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T), y ≤ b := by
    rintro y ⟨P,hP,rfl⟩
    exact (div_le_iff₀ htime).mp (hT P hP)
  have hfaith : ∀ y ∈ faithfulNoisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T), y ≤ b := by
    intro y hy
    exact hbound y (faithfulNoisyOutputValues_subset _ _ _ _ _ hy)
  refine ⟨⟨b,hbound⟩,⟨b,hfaith⟩,?_,?_⟩
  · apply (div_le_iff₀ htime).mpr
    exact sSup_le_nonnegative_upper _ b hb hbound
  · apply (div_le_iff₀ htime).mpr
    exact sSup_le_nonnegative_upper _ b hb hfaith

/-- Extended-real limsup upper follows from epsilon upper bounds without
extra normalized boundedness or existence of a physical profile limit. -/
lemma limsup_coe_le_of_eventual_upper (f : ℝ → ℝ) (B : ℝ)
    (h : ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop, f T ≤ B+eps) :
    Filter.limsup (fun T => (f T:EReal)) atTop ≤ (B:EReal) := by
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hytop : y=⊤
  · subst y
    exact Eventually.of_forall (fun _ => le_top)
  · lift y to ℝ using ⟨hytop,ne_bot_of_gt hy⟩
    have hy' : B < y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [h (y-B) (sub_pos.mpr hy')] with T hT
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Actual supported exact/budget profile limsup is at most the literal
compatible-rate H_tau, for every finite faithful helper and xi≥0. -/
theorem physical_profile_limsup
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop ≤
      (profile tau c alpha beta xi:EReal) := by
  apply limsup_coe_le_of_eventual_upper
  intro eps heps
  filter_upwards [physical_profiles_upper_real tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx mode eps heps] with T hT
  exact hT.2.2.1

/-- The same literal H_tau upper controls the actual faithful exact/budget
profile by its full coherent physical subdomain, including the xi=0 endpoint. -/
theorem faithful_profile_limsup
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) :
    Filter.limsup
      (fun T => (faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop ≤
      (profile tau c alpha beta xi:EReal) := by
  apply limsup_coe_le_of_eventual_upper
  intro eps heps
  filter_upwards [physical_profiles_upper_real tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx mode eps heps] with T hT
  exact hT.2.2.2

end C149.GeneralPhysicalProfileUpper
