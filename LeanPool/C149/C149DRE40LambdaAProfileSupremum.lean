/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40LambdaAMovingUpper
public import LeanPool.C149.C149PhysicalProfileSupremum

/-! C149/C003-B DRE40 (40.20)--(40.21), fixed a=3/4, intercept mu=108/2275: actual finite-time
physical profile upper. The accepted SAME-physical-extraction moving upper is
uniformized over NEW27's full coherent supported exact/budget domains before
taking their genuine sSup. The real-time wrapper allows any x(T)/T tending to
xi>=0, including xi=0, without an all-times nonemptiness premise. Empty-domain
real sSup is zero; any bad sampled value must therefore have a nonempty domain.
No desired upper premise, scalar H identity, lower, all-input equality, changing
helper spectrum/dimension, or inf-lambda/max-rank exchange is asserted. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE40LambdaA.ProfileSupremum
open C003B.QuantumEntropy C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.TwoEigenvalueGeometricWrapper
open C149.DRE44.PhysicalProfileSupremum C149.DRE40LambdaA.MovingUpper

/-- For every fixed repeated-helper rank N>0, the actual finite-time output
set is nonempty and bounded above eventually, and its exact/budget sSup/T has
the fixed a-slope upper a*xi+mu. Domain boundedness is a conclusion. Only this
sequence version asks for nonempty domains at every index. -/
theorem physical_profile_lambda_a_upper
    (N : ℕ) (hN : 0 < N)
    (mode : InputMode) (time budget : ℕ → ℝ) (ξ : ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 ξ))
    (hdom : ∀ k, (admissiblePairs (repeatedHelper N (4 / 5) (1 / 5)) mode (budget k)).Nonempty)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame (1 / 2)) 0‖ ≤ K * Real.exp (-time k * 1) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame (1 / 2)) 1‖ ≤ K * Real.exp (-time k * 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (noisyOutputValues (σ₀ k) (σ₁ k) (repeatedHelper N (4/5) (1/5)) mode (budget k)).Nonempty ∧
      BddAbove (noisyOutputValues (σ₀ k) (σ₁ k)
        (repeatedHelper N (4/5) (1/5)) mode (budget k)) ∧
      noisyProfile (σ₀ k) (σ₁ k) (repeatedHelper N (4/5) (1/5)) mode (budget k) / time k ≤
        ((3/4:ℝ)*ξ+108/2275) + ε := by
  classical
  let D (k : ℕ) := admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (budget k)
  let f (k : ℕ) (P : PSDPair (Fin N ⊕ Fin N)) :=
    noisyOutputValue (σ₀ k) (σ₁ k) P / time k
  let B := ((3/4:ℝ)*ξ+108/2275)
  have hselected (P : ℕ → PSDPair (Fin N ⊕ Fin N)) (hP : ∀ k, P k ∈ D k) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (P k) ≤ B+ε := by
    exact physical_moving_lambda_a_upper N hN
      (fun k => (P k).comparison) (fun k => (P k).reference)
      (fun k => (P k).comparison_psd) (fun k => (P k).reference_psd)
      (fun k => (hP k).1) (fun k => (hP k).2.1)
      time budget ξ htime htime1 hbudgetlim
      (Eventually.of_forall (fun k =>
        admissible_support_budget _ mode (budget k) (P k) (hP k)))
      κ K hκ hK σ₀ σ₁ hnoise
  have hu := eventual_uniform_upper_of_all_selections D f B hdom hselected
  intro ε hε
  filter_upwards [hu ε hε] with k hk
  have ht : 0 < time k := by linarith [htime1 k]
  have hne : (noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N (4/5) (1/5)) mode (budget k)).Nonempty := by
    obtain ⟨P,hP⟩ := hdom k
    exact ⟨_,P,hP,rfl⟩
  have hbound : ∀ y ∈ noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N (4/5) (1/5)) mode (budget k), y ≤ (B+ε)*time k := by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := hy
    exact (div_le_iff₀ ht).mp (hk P hP)
  refine ⟨hne,⟨(B+ε)*time k,hbound⟩,?_⟩
  apply (div_le_iff₀ ht).mpr
  exact csSup_le hne hbound

/-- Arbitrary real-time budget paths x(T)/T->xi>=0, fixed repeated helper and
actual source noise, including the xi=0 upper endpoint. No output boundedness,
profile continuity, optimizer, or all-times domain nonemptiness is assumed.
For possibly negative x(T), the actual NEW27 real empty-domain convention is
kept. On a physically nonnegative budget path this is the source profile upper. -/
theorem physical_profile_lambda_a_upper_real
    (N : ℕ) (hN : 0 < N) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T ≤
        ((3/4:ℝ)*ξ+108/2275)+eps := by
  classical
  intro eps heps
  by_contra hn
  have hfrequent : ∃ᶠ T : ℝ in atTop,
      ((3/4:ℝ)*ξ+108/2275)+eps <
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
    simpa only [Filter.not_eventually,not_le] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      ((3/4:ℝ)*ξ+108/2275)+eps <
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T :=
    frequently_atTop.mp hfrequent (max 1 (n:ℝ))
  choose time htimege hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right 1 (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1 ≤ time n := (le_max_left 1 (n:ℝ)).trans (htimege n)
  have hdom (n : ℕ) :
      (admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (x (time n))).Nonempty := by
    by_contra hne
    have hv : noisyOutputValues (sigma0 (time n)) (sigma1 (time n))
        (repeatedHelper N (4/5) (1/5)) mode (x (time n)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P,hP,_⟩
        exact (hne ⟨P,hP⟩).elim
      · intro hy
        exact hy.elim
    have hp : noisyProfile (sigma0 (time n)) (sigma1 (time n))
        (repeatedHelper N (4/5) (1/5)) mode (x (time n)) = 0 := by
      dsimp only [noisyProfile]
      rw [hv]
      simp
    have hb := hbad n
    rw [hp,zero_div] at hb
    have hnonneg : (0:ℝ) ≤ ((3/4:ℝ)*ξ+108/2275)+eps := by positivity
    exact (not_lt_of_ge hnonneg) hb
  have hu := physical_profile_lambda_a_upper N hN mode time (x ∘ time) ξ ht ht1
    (hx.comp ht) hdom kappa K hkappa hK (sigma0 ∘ time) (sigma1 ∘ time)
    (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn.2.2) (hbad n)

/-- Extended-real limsup upper for the actual finite-time physical exact or
budget supremum, with fixed N and arbitrary input path ratio xi>=0. This is
only the fixed a support line; it does not identify H or supply a lower bound. -/
theorem physical_profile_lambda_a_limsup
    (N : ℕ) (hN : 0 < N) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
        (((3/4:ℝ)*ξ+108/2275):EReal) := by
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hytop : y=⊤
  · subst y
    exact Eventually.of_forall (fun _ => le_top)
  · lift y to ℝ using ⟨hytop,ne_bot_of_gt hy⟩
    have hy' : ((3/4:ℝ)*ξ+108/2275) < y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [physical_profile_lambda_a_upper_real N hN mode sigma0 sigma1
      hkappa hK hnoise x ξ hξ hx (y-((3/4:ℝ)*ξ+108/2275)) (sub_pos.mpr hy')] with T hT
    change (((noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:ℝ):EReal) ≤ (y:EReal))
    exact EReal.coe_le_coe_iff.mpr (by linarith)

end C149.DRE40LambdaA.ProfileSupremum
