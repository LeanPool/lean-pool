/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46MovingUpper
public import LeanPool.C149.C149PhysicalProfileSupremum

/-! DRE46: actual exact/budget physical profile support upper for every fixed
N>0 and 0<=lam<3/4. Uniformization uses the full coherent supported domain.
The real-time theorem permits any x(T)/T->xi>=0 and assumes neither all-times
nonempty domains nor an output bound. Empty real sSup is handled explicitly.
No infimum/max-rank interchange, scalar evaluation, lower, or equality occurs. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE46SameWitness.ProfileSupremum
open C003B.QuantumEntropy C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.TwoEigenvalueGeometricWrapper
open C149.DRE44.PhysicalProfileSupremum C149.DRE46SameWitness.MovingUpper
open C149.DRE46Scalar

/-- For every fixed repeated-helper rank N>0, the actual finite-time output
set is nonempty and bounded above eventually, and its exact/budget sSup/T has
the support upper lam*xi+Phi lam. Domain boundedness is a conclusion. Only this
sequence version asks for nonempty domains at every index. -/
theorem physical_profile_support_upper
    (N : ℕ) (hN : 0 < N)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < (3 / 4 : ℝ))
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
        (lam*ξ+Phi lam) + ε := by
  classical
  let D (k : ℕ) := admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (budget k)
  let f (k : ℕ) (P : PSDPair (Fin N ⊕ Fin N)) :=
    noisyOutputValue (σ₀ k) (σ₁ k) P / time k
  let B := (lam*ξ+Phi lam)
  have hselected (P : ℕ → PSDPair (Fin N ⊕ Fin N)) (hP : ∀ k, P k ∈ D k) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (P k) ≤ B+ε := by
    exact physical_moving_support_upper N hN lam hlam0 hlam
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
theorem physical_profile_support_upper_real
    (N : ℕ) (hN : 0 < N)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < (3 / 4 : ℝ)) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T ≤
        (lam*ξ+Phi lam)+eps := by
  classical
  intro eps heps
  by_contra hn
  have hfrequent : ∃ᶠ T : ℝ in atTop,
      (lam*ξ+Phi lam)+eps <
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
    simpa only [Filter.not_eventually,not_le] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      (lam*ξ+Phi lam)+eps <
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
    have hnonneg : (0:ℝ) ≤ (lam*ξ+Phi lam)+eps := by
      have hp := Phi_nonneg lam
      positivity
    exact (not_lt_of_ge hnonneg) hb
  have hu := physical_profile_support_upper N hN lam hlam0 hlam mode time (x ∘ time) ξ ht ht1
    (hx.comp ht) hdom kappa K hkappa hK (sigma0 ∘ time) (sigma1 ∘ time)
    (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn.2.2) (hbad n)

/-- Extended-real limsup upper for the actual finite-time physical exact or
budget supremum, with fixed N and arbitrary input path ratio xi>=0. This is
a fixed-lambda support line; it does not identify H or supply a lower bound. -/
theorem physical_profile_support_limsup
    (N : ℕ) (hN : 0 < N)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < (3 / 4 : ℝ)) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ ((lam*ξ+Phi lam):EReal) := by
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hytop : y=⊤
  · subst y
    exact Eventually.of_forall (fun _ => le_top)
  · lift y to ℝ using ⟨hytop,ne_bot_of_gt hy⟩
    have hy' : (lam*ξ+Phi lam) < y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [physical_profile_support_upper_real N hN lam hlam0 hlam mode sigma0 sigma1
      hkappa hK hnoise x ξ hξ hx (y-(lam*ξ+Phi lam)) (sub_pos.mpr hy')] with T hT
    change (((noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:ℝ):EReal) ≤ (y:EReal))
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- The actual finite-time output set is bounded above eventually along any
real-time path with the stated finite input-ratio limit. Empty domains are
allowed at arbitrary times. This makes boundedness of the actual supremum a
conclusion independent of the real empty-sSup convention. -/
theorem physical_profile_support_bddAbove_real
    (N : ℕ) (hN : 0 < N)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < (3 / 4 : ℝ)) (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (ξ : ℝ)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)) := by
  classical
  by_contra hn
  have hfrequent : ∃ᶠ T : ℝ in atTop,
      ¬ BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)) := by
    simpa only [Filter.not_eventually] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      ¬ BddAbove (noisyOutputValues (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)) :=
    frequently_atTop.mp hfrequent (max 1 (n:ℝ))
  choose time htimege hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right 1 (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1 ≤ time n := (le_max_left 1 (n:ℝ)).trans (htimege n)
  have hdom (n : ℕ) :
      (admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (x (time n))).Nonempty := by
    by_contra hne
    apply hbad n
    have hv : noisyOutputValues (sigma0 (time n)) (sigma1 (time n))
        (repeatedHelper N (4/5) (1/5)) mode (x (time n)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P,hP,_⟩
        exact (hne ⟨P,hP⟩).elim
      · intro hy
        exact hy.elim
    rw [hv]
    exact bddAbove_empty
  have hu := physical_profile_support_upper N hN lam hlam0 hlam mode time (x ∘ time) ξ ht ht1
    (hx.comp ht) hdom kappa K hkappa hK (sigma0 ∘ time) (sigma1 ∘ time)
    (ht.eventually hnoise) 1 (by norm_num)
  obtain ⟨n,hn⟩ := hu.exists
  exact (hbad n) hn.2.1

end C149.DRE46SameWitness.ProfileSupremum
