/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.UniformEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.GapSuccess
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.EmpiricalPhase
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.GamblerLikelihood
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompleteDeterminism
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
## Lower bounds from stationary empirical laws

Finite log-wager bounds control one stationary profile under ordinary
success and every stationary profile under strong success.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section


namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators
noncomputable section

private theorem infinite_cutoffs_neBot {S : Set ℕ} (infinite : S.Infinite) :
    (atTop ⊓ Filter.principal S).NeBot := by
  rw [← Nat.cofinite_eq_atTop]
  exact infinite.cofinite_inf_principal_neBot

/-- At a fixed block length, pass the finite boundary-error estimate
through the profile limit on an infinite cutoff set. -/
private theorem entropy_ratio_le_of_cutoffs (S : Set ℕ) (infinite : S.Infinite)
    (estimate : ℕ → ℝ) (target c error : ℝ)
    (lim : Tendsto estimate (atTop ⊓ Filter.principal S) (𝓝 target))
    (bound : ∀ᶠ N in atTop ⊓ Filter.principal S, estimate N ≤ c + error / (N : ℝ)) :
    target≤c := by
  let := infinite_cutoffs_neBot infinite
  have vanishes : Tendsto (fun N : ℕ => error/(N:ℝ))
      (atTop ⊓ Filter.principal S) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat error).mono_left inf_le_left
  have rhs : Tendsto (fun N : ℕ => c+error/(N:ℝ))
      (atTop ⊓ Filter.principal S) (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=c)).add vanishes
  exact le_of_tendsto_of_tendsto lim rhs bound

/-- A profile's entropy rate is bounded after sending the block length
to infinity. The finite state cost is allowed to have either sign. -/
private theorem profile_rate_le_from_cutoffs (S : Set ℕ) (infinite : S.Infinite)
    (empirical : ℕ → ℕ → ℝ) (ratio : ℕ → ℝ) (rate c states : ℝ) (boundary : ℕ → ℝ)
    (profiles : ∀ m, 0 < m → Tendsto (empirical m)
      (atTop ⊓ Filter.principal S) (𝓝 (ratio m)))
    (rate_le : ∀ m, 0 < m → rate ≤ ratio m)
    (estimate : ∀ m, 0 < m → ∀ᶠ N in atTop ⊓ Filter.principal S,
      empirical m N ≤ c + states / (m : ℝ) + boundary m / (N : ℝ)) :
    rate ≤ c := by
  have point (m : ℕ) (hm : 0<m) : rate≤c+states/(m:ℝ) :=
    (rate_le m hm).trans (entropy_ratio_le_of_cutoffs S infinite (empirical m)
      (ratio m) (c+states/(m:ℝ)) (boundary m) (profiles m hm) (estimate m hm))
  have vanishes : Tendsto (fun m : ℕ => states/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat states
  have rhs : Tendsto (fun m : ℕ => c+states/(m:ℝ)) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=c)).add vanishes
  have eventually : ∀ᶠ m : ℕ in atTop, rate≤c+states/(m:ℝ) :=
    (eventually_ge_atTop (1:ℕ)).mono fun m h => point m (Nat.succ_le_iff.mp h)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds rhs eventually

private theorem profile_rate_le_from_good (S Good : Set ℕ) (infinite : S.Infinite)
    (good : ∀ᶠ N in atTop ⊓ Filter.principal S, N ∈ Good)
    (empirical : ℕ → ℕ → ℝ) (ratio : ℕ → ℝ) (rate c states : ℝ) (boundary : ℕ → ℝ)
    (profiles : ∀ m, 0 < m → Tendsto (empirical m)
      (atTop ⊓ Filter.principal S) (𝓝 (ratio m)))
    (rate_le : ∀ m, 0 < m → rate ≤ ratio m)
    (estimate : ∀ m, 0 < m → ∀ N, 0 < N → N ∈ Good →
      empirical m N ≤ c + states / (m : ℝ) + boundary m / (N : ℝ)) :
    rate ≤ c := by
  apply profile_rate_le_from_cutoffs S infinite empirical ratio rate c states boundary
    profiles rate_le
  intro m hm
  have late : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal S, 1≤N :=
    (eventually_ge_atTop (1:ℕ)).filter_mono inf_le_left
  exact (late.and good).mono fun N h => estimate m hm N (Nat.succ_le_iff.mp h.1) h.2

/-- The limsup success predicate supplies infinitely many scores
strictly above one, not merely a positive score at one time. -/
private theorem infinite_good_cutoffs (score : ℕ → ℝ)
    (success : ∀ (M : ℝ) (N : ℕ), ∃ k ≥ N, M < score k) :
    {N | 1<score N}.Infinite := by
  apply Nat.frequently_atTop_iff_infinite.mp
  rw [frequently_atTop]
  exact success 1

/-- Ordinary success extracts one profile supported on successful cutoffs. -/
private theorem one_profile_rate_le {P : Type*}
    (profile : Set ℕ → P → Prop) (empirical : ℕ → ℕ → ℝ)
    (ratio : P → ℕ → ℝ) (rate : P → ℝ) (c states : ℝ) (boundary : ℕ → ℝ)
    (score : ℕ → ℝ) (success : ∀ (M : ℝ) (N : ℕ), ∃ k ≥ N, M < score k)
    (extract : ∀ D : Set ℕ, D.Infinite → ∃ S⊆D, ∃ p, profile S p)
    (infinite : ∀ S p, profile S p → S.Infinite)
    (profiles : ∀ S p, profile S p → ∀ m, 0<m → Tendsto (empirical m)
      (atTop ⊓ Filter.principal S) (𝓝 (ratio p m)))
    (rate_le : ∀ p m, 0<m → rate p≤ratio p m)
    (estimate : ∀ m, 0<m → ∀ N, 0<N → 1<score N →
      empirical m N≤c+states/(m:ℝ)+boundary m/(N:ℝ)) :
    ∃ S p, profile S p ∧ rate p ≤ c := by
  let D := {N | 1<score N}
  obtain ⟨S, sub, p, prof⟩ := extract D (infinite_good_cutoffs score success)
  refine ⟨S,p,prof,?_⟩
  have initially : ∀ᶠ N in atTop ⊓ Filter.principal S, N∈S :=
    Filter.mem_inf_of_right (Filter.mem_principal_self S)
  have good : ∀ᶠ N in atTop ⊓ Filter.principal S, N∈D := initially.mono sub
  exact profile_rate_le_from_good S D (infinite S p prof) good empirical
    (ratio p) (rate p) c states boundary (profiles S p prof) (rate_le p) estimate

/-- For strong success, every infinite cutoff profile sees the tail
where the score exceeds one. -/
private theorem every_profile_rate_le {P : Type*}
    (profile : Set ℕ → P → Prop) (empirical : ℕ → ℕ → ℝ)
    (ratio : P → ℕ → ℝ) (rate : P → ℝ) (c states : ℝ) (boundary : ℕ → ℝ)
    (score : ℕ → ℝ) (success : Tendsto score atTop atTop)
    (infinite : ∀ S p, profile S p → S.Infinite)
    (profiles : ∀ S p, profile S p → ∀ m, 0 < m → Tendsto (empirical m)
      (atTop ⊓ Filter.principal S) (𝓝 (ratio p m)))
    (rate_le : ∀ p m, 0 < m → rate p ≤ ratio p m)
    (estimate : ∀ m, 0 < m → ∀ N, 0 < N → 1 < score N →
      empirical m N ≤ c + states / (m : ℝ) + boundary m / (N : ℝ)) :
    ∀ S p, profile S p → rate p ≤ c := by
  intro S p prof
  let D := {N | 1<score N}
  have tail : ∀ᶠ N in atTop ⊓ Filter.principal S, N∈D :=
    (success.eventually (eventually_gt_atTop (1:ℝ))).filter_mono inf_le_left
  exact profile_rate_le_from_good S D (infinite S p prof) tail empirical
    (ratio p) (rate p) c states boundary (profiles S p prof) (rate_le p) estimate

/-- Lower-bound order calculus for the ordinary and strong exponents. -/
private theorem inf_profiles_le_inf_exponents (rates succeeds : Set ℝ)
    (ratesBelow : BddBelow rates) (successExists : succeeds.Nonempty)
    (transfer : ∀ s ∈ succeeds, ∃ r ∈ rates, r ≤ s) :
    sInf rates ≤ sInf succeeds := by
  apply le_csInf successExists
  intro s hs
  obtain ⟨r,hr,le⟩ := transfer s hs
  exact (csInf_le ratesBelow hr).trans le

private theorem sup_profiles_le_inf_exponents (rates succeeds : Set ℝ)
    (ratesExist : rates.Nonempty) (successExists : succeeds.Nonempty)
    (transfer : ∀ s ∈ succeeds, ∀ r ∈ rates, r ≤ s) :
    sSup rates ≤ sInf succeeds := by
  exact le_csInf successExists fun s hs => csSup_le ratesExist (transfer s hs)

private def slidingEntropyRatio {b : ℕ} (x : ℕ → Fin b) (m N : ℕ) : ℝ :=
  finiteLawEntropy (empiricalLaw x N m)/(m:ℝ)

private theorem sliding_profile_ratio_tendsto {b : ℕ} (x : ℕ → Fin b)
    (S : Set ℕ) (μ : BlockFamily (Fin b)) (profile : IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n → Fin b) → ℝ => finiteLawEntropy p))
    (m : ℕ) :
    Tendsto (slidingEntropyRatio x m) (atTop ⊓ Filter.principal S)
      (𝓝 (μ.blockEntropy m/(m:ℝ))) := by
  have converge : Tendsto (fun N=>empiricalLaw x N m)
      (atTop ⊓ Filter.principal S) (𝓝 (μ.law m)) :=
    tendsto_pi_nhds.2 (profile.2 m)
  exact ((entContinuous m).tendsto (μ.law m) |>.comp converge).div_const _

private theorem sliding_block_entropy_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) : 0≤μ.blockEntropy n := by
  unfold BlockFamily.blockEntropy finiteLawEntropy Real.negMulLog
  apply Finset.sum_nonneg
  intro w _
  have H : μ.law n w ≤ 1 := calc
    _ ≤ ∑ v, μ.law n v := Finset.single_le_sum (fun v _=>μ.nonneg n v) (Finset.mem_univ w)
    _ = 1 := μ.normalized n
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (μ.nonneg n w))
    (Real.log_nonpos (μ.nonneg n w) H)

private theorem sliding_entropyRate_le_ratio {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m : ℕ) (hm : 0 < m) :
    μ.entropyRate ≤ μ.blockEntropy m/(m:ℝ) := by
  let f : ℕ→ℝ := fun j=>μ.blockEntropy (j+1)/((j+1:ℕ):ℝ)
  have below : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact div_nonneg (sliding_block_entropy_nonneg μ (j+1)) (Nat.cast_nonneg _)
  have L := ciInf_le below (m-1)
  have E : m-1+1=m := by omega
  simpa only [BlockFamily.entropyRate,f,E] using L

private theorem sliding_entropyRate_nonneg {C : Type*} [Fintype C] (μ : BlockFamily C) :
    0≤μ.entropyRate := by
  unfold BlockFamily.entropyRate
  apply le_ciInf
  intro j
  exact div_nonneg (sliding_block_entropy_nonneg μ (j+1)) (Nat.cast_nonneg _)

/-- Translate the log score bound into an entropy bound on a successful
cutoff. Above score one the log score has the correct strict sign. -/
private theorem entropy_ratio_at_large_gale {b : ℕ} (hb : 0 < b)
    {Q : Type*} [Fintype Q]
    (G : WeightedGambler (LetterDistribution.uniform b hb) Q)
    (x : ℕ → Fin b) (s : ℝ) (succeeds : G.GaleSucceeds s x) :
    ∃ L : ℝ, ∀ m, 0<m → ∀ N, 0<N →
      1<G.galeValue s G.start (prefixList x N) →
      slidingEntropyRatio x m N ≤ s*Real.log (b:ℝ) +
        Real.log (Fintype.card Q : ℝ)/(m:ℝ) + ((m:ℝ)*L)/(N:ℝ) := by
  obtain ⟨L,_,B⟩ := exists_uniform_gale_loss hb G x s succeeds
  refine ⟨L,?_⟩
  intro m hm N hN good
  have positive := div_pos (Real.log_pos good) (Nat.cast_pos.mpr hN)
  have up := positive.le.trans (B N m hN hm)
  have E : (∑ w : Fin m→Fin b, empiricalLaw x N m w * Real.log (empiricalLaw x N m w)) =
      -finiteLawEntropy (empiricalLaw x N m) := by
    simp [finiteLawEntropy, Real.negMulLog, Finset.sum_neg_distrib]
  rw [E,add_div,neg_div] at up
  unfold slidingEntropyRatio
  apply sub_nonneg.mp
  calc
    0 ≤ _ := up
    _ = _ := by ring

private theorem sliding_one_gale_profile {b : ℕ} (hb : 0 < b)
    {Q : Type*} [Finite Q] (G : WeightedGambler (LetterDistribution.uniform b hb) Q)
    (x : ℕ → Fin b) (s : ℝ) (succeeds : G.GaleSucceeds s x)
    (extract : ∀ D : Set ℕ, D.Infinite → ∃ S⊆D, ∃ μ : BlockFamily (Fin b), IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n → Fin b) → ℝ => finiteLawEntropy p)) :
    ∃ S μ, IsLimitProfile x S μ ∧ μ.entropyRate ≤ s*Real.log (b:ℝ) := by
  let := Fintype.ofFinite Q
  obtain ⟨L,E⟩ := entropy_ratio_at_large_gale hb G x s succeeds
  exact one_profile_rate_le (IsLimitProfile x) (slidingEntropyRatio x)
    (fun μ m=>μ.blockEntropy m/(m:ℝ)) BlockFamily.entropyRate
    (s*Real.log (b:ℝ)) (Real.log (Fintype.card Q : ℝ)) (fun m=>(m:ℝ)*L)
    (fun N=>G.galeValue s G.start (prefixList x N)) succeeds extract
    (fun _ _ P=>P.1)
    (fun S μ P m _=>sliding_profile_ratio_tendsto x S μ P entContinuous m)
    sliding_entropyRate_le_ratio E

private theorem sliding_every_gale_profile {b : ℕ} (hb : 0 < b)
    {Q : Type*} [Finite Q] (G : WeightedGambler (LetterDistribution.uniform b hb) Q)
    (x : ℕ → Fin b) (s : ℝ) (succeeds : G.GaleSucceedsStrongly s x)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n → Fin b) → ℝ => finiteLawEntropy p)) :
    ∀ S μ, IsLimitProfile x S μ → μ.entropyRate ≤ s*Real.log (b:ℝ) := by
  let := Fintype.ofFinite Q
  obtain ⟨L,E⟩ := entropy_ratio_at_large_gale hb G x s succeeds.succeeds
  exact every_profile_rate_le (IsLimitProfile x) (slidingEntropyRatio x)
    (fun μ m=>μ.blockEntropy m/(m:ℝ)) BlockFamily.entropyRate
    (s*Real.log (b:ℝ)) (Real.log (Fintype.card Q : ℝ)) (fun m=>(m:ℝ)*L)
    (fun N=>G.galeValue s G.start (prefixList x N)) succeeds
    (fun _ _ P=>P.1)
    (fun S μ P m _=>sliding_profile_ratio_tendsto x S μ P entContinuous m)
    sliding_entropyRate_le_ratio E

/-- The neutral one-state rational gambler succeeds strongly at scale
two. This witnesses that both success exponent sets are nonempty. -/
private theorem uniform_strong_exponents_nonempty (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b) :
    (finiteStateStrongSuccessExponents (LetterDistribution.uniform b (by omega)) x).Nonempty := by
  let α := LetterDistribution.uniform b (by omega)
  let G : WeightedGambler α Unit :=
    ⟨fun _ _=>(),(),fun _ _=>1,fun _ _=>zero_le_one,fun _=>by simp [α.sum_eq_one]⟩
  refine ⟨2,by norm_num,Unit,inferInstance,G,?_,?_⟩
  · intro q a
    refine ⟨((b:ℚ)⁻¹),?_⟩
    simp [WeightedGambler.wager,G,LetterDistribution.uniform]
  · have Cap (q : Unit) (w : List (Fin b)) : G.capital q w=1 := by
      induction w generalizing q with
      | nil => rfl
      | cons a w ih => simp [WeightedGambler.capital,G,ih]
    have Match (n : ℕ) : G.galeValue 2 G.start (prefixList x n)=(b:ℝ)^n := by
      unfold WeightedGambler.galeValue
      rw [Cap,mul_one]
      change ((LetterDistribution.uniform b (by omega)).wordMass (prefixList x n))^(1-(2:ℝ))=_
      rw [LetterDistribution.uniform_wordMass, show 1-(2:ℝ)=-1 by norm_num,Real.rpow_neg_one]
      simp [prefixList]
    unfold WeightedGambler.GaleSucceedsStrongly
    simp_rw [Match]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1<b by omega))

/-- Both lower inequalities for the exact rational finite-state exponents.
The reverse inequalities require a separate finite-rate coding construction. -/
private theorem empirical_dimension_lower
    (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b)
    (extract : ∀ D : Set ℕ, D.Infinite → ∃ S⊆D, ∃ μ : BlockFamily (Fin b), IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n → Fin b) → ℝ => finiteLawEntropy p)) :
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate/Real.log b}
    sInf rates ≤ finiteStateDimension α x ∧ sSup rates ≤ finiteStateStrongDimension α x := by
  dsimp only
  let α := LetterDistribution.uniform b (by omega)
  let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b}
  change sInf rates ≤ finiteStateDimension α x ∧ sSup rates ≤ finiteStateStrongDimension α x
  have logPos : 0<Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1<b by omega))
  have below : BddBelow rates := by
    refine ⟨0,?_⟩
    intro r rmem
    obtain ⟨S,μ,prof,rfl⟩ := rmem
    exact div_nonneg (sliding_entropyRate_nonneg μ) logPos.le
  have nonempty : rates.Nonempty := by
    obtain ⟨S,_,μ,prof⟩ := extract Set.univ Set.infinite_univ
    exact ⟨_,S,μ,prof,rfl⟩
  have strongNonempty : (finiteStateStrongSuccessExponents α x).Nonempty :=
    uniform_strong_exponents_nonempty b hb x
  have ordinaryNonempty : (finiteStateSuccessExponents α x).Nonempty := by
    obtain ⟨s,hs⟩ := strongNonempty
    obtain ⟨s0,Q,qFin,G,rat,win⟩ := hs
    exact ⟨s,s0,Q,qFin,G,rat,win.succeeds⟩
  constructor
  · apply inf_profiles_le_inf_exponents rates (finiteStateSuccessExponents α x)
      below ordinaryNonempty
    intro s hs
    obtain ⟨_,Q,qFin,G,_,win⟩ := hs
    obtain ⟨S,μ,prof,rate⟩ := sliding_one_gale_profile (by omega) G x s win extract entContinuous
    exact ⟨_,⟨S,μ,prof,rfl⟩,(div_le_iff₀ logPos).2 rate⟩
  · apply sup_profiles_le_inf_exponents rates (finiteStateStrongSuccessExponents α x)
      nonempty strongNonempty
    intro s hs r hr
    obtain ⟨_,Q,qFin,G,_,win⟩ := hs
    obtain ⟨S,μ,prof,rfl⟩ := hr
    exact (div_le_iff₀ logPos).2
      (sliding_every_gale_profile (by omega) G x s win entContinuous S μ prof)

/-- The two dimension lower bounds with the exact stationary profile
set, in alphabet-normalized entropy units. -/
theorem empiricalDimension_lower
    (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b) :
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate / Real.log b}
    sInf rates ≤ finiteStateDimension α x ∧ sSup rates ≤ finiteStateStrongDimension α x :=
  empirical_dimension_lower b hb x (Agafonov.exists_isLimitProfile_subset x)
    (Agafonov.Kamae1973.finiteLawEntropy_continuous (C:=Fin b))

end
end Agafonov.Algthermo

namespace Agafonov.Algthermo
open Filter
open scoped Topology BigOperators
noncomputable section

private theorem blockRatio_below_of_entropyRate_lt {b : ℕ} (μ : BlockFamily (Fin b))
    {U : ℝ} (hlt : μ.entropyRate < U) :
    ∃ m : ℕ, 0<m ∧ μ.blockEntropy m/(m:ℝ)<U := by
  let f : ℕ→ℝ := fun j=>μ.blockEntropy (j+1)/((j+1:ℕ):ℝ)
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact div_nonneg (sliding_block_entropy_nonneg μ _) (Nat.cast_nonneg _)
  obtain ⟨j,hj⟩ := (ciInf_lt_iff hbdd).mp (show (⨅ j,f j)<U from hlt)
  exact ⟨j+1,Nat.succ_pos _,hj⟩

private theorem empiricalLaw_entropy_eq {b : ℕ} (x : ℕ → Fin b) (N m : ℕ) :
    finiteLawEntropy (empiricalLaw x N m) =
      -(∑ w : Fin m→Fin b,empiricalLaw x N m w * Real.log (empiricalLaw x N m w)) := by
  simp [finiteLawEntropy, Real.negMulLog,Finset.sum_neg_distrib]

/-- A single profile of smaller entropy rate suffices for ordinary success. -/
private theorem ordinary_successExponent_of_profile
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (s : ℝ) (S : Set ℕ) (μ : BlockFamily (Fin b))
    (profile : IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n→Fin b)→ℝ => finiteLawEntropy p))
    (rate_lt : μ.entropyRate/Real.log b<s) :
    s ∈ finiteStateSuccessExponents (LetterDistribution.uniform b (by omega)) x := by
  have blog : 0<Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1<b by omega))
  let U := s*Real.log (b:ℝ)
  obtain ⟨m,hm,h_m⟩ := blockRatio_below_of_entropyRate_lt μ ((div_lt_iff₀ blog).mp rate_lt)
  let E := μ.blockEntropy m/(m:ℝ)
  let d := (U-E)/2
  have hd : 0<d := half_pos (sub_pos.mpr h_m)
  have Ed : E<U-d := by
    have he : E<U := h_m
    unfold d
    exact (lt_sub_iff_add_lt).mpr (by
      calc
        E+(U-E)/2 = E/2+U/2 := by ring
        _ < U/2+U/2 := add_lt_add_left (div_lt_div_of_pos_right he (by norm_num : (0:ℝ)<2)) _
        _ = U := add_halves _)
  have s0 : 0≤s := (div_nonneg (sliding_entropyRate_nonneg μ) blog.le).trans rate_lt.le
  let H := fun N=>finiteLawEntropy (empiricalLaw x N m)
  have pool (k N : ℕ) (_hk : 0<k) (hN : 0<N) :
      -(N:ℝ)*H N/(m:ℝ) ≤ (k:ℝ)/(m:ℝ) *
        (∑ j : Fin (N/phaseHorizon m k),∑ r : Fin m,phaseLocalScore (k:=k) x j r) := by
    simpa only [H,empiricalLaw_entropy_eq] using phase_empirical_pool hm x k N hN
  have conv := sliding_profile_ratio_tendsto x S μ profile entContinuous m
  have small : ∀ᶠ n : ℕ in atTop ⊓ Filter.principal S, H n/(m:ℝ)<U-d :=
    conv.eventually (eventually_lt_nhds Ed)
  have sf : ∃ᶠ n : ℕ in atTop, n∈S := Nat.frequently_atTop_iff_infinite.mpr profile.1
  have sb : NeBot ((atTop : Filter ℕ) ⊓ Filter.principal S) :=
    frequently_mem_iff_neBot.mp sf
  let := sb
  have frequently : ∃ᶠ n : ℕ in atTop, d≤U-H n/(m:ℝ) :=
    small.frequently.of_inf_principal.mono fun _ h =>
      (le_sub_comm.mp h.2.le)
  obtain ⟨k,hk,rat,win,_⟩ := exists_phaseGambler_of_margin (by omega) hm x s H d hd pool
  exact ⟨s0,ResetMemory (Fin b) (phaseHorizon m k),inferInstance,
    universalPhaseGambler (by omega) hm hk,rat,win frequently⟩

/-- Ordinary finite-state dimension is at most the infimum of profile entropy rates. -/
theorem empiricalDimension_ordinary_upper
    (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b)
    (extract : ∀ D : Set ℕ, D.Infinite → ∃ S⊆D, ∃ μ : BlockFamily (Fin b), IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n→Fin b)→ℝ=>finiteLawEntropy p)) :
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b}
    finiteStateDimension α x≤sInf rates := by
  let α := LetterDistribution.uniform b (by omega)
  let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b}
  change finiteStateDimension α x≤sInf rates
  have nonempty : rates.Nonempty := by
    obtain ⟨S,_,μ,prof⟩ := extract Set.univ Set.infinite_univ
    exact ⟨_,S,μ,prof,rfl⟩
  apply le_csInf nonempty
  rintro r ⟨S,μ,prof,rfl⟩
  apply le_of_not_gt
  intro bad
  obtain ⟨s,hs,hsdim⟩ := exists_between bad
  have hExp := ordinary_successExponent_of_profile hb x s S μ prof entContinuous hs
  have bdd : BddBelow (finiteStateSuccessExponents α x) := ⟨0,fun _ h=>h.1⟩
  exact (not_lt_of_ge (csInf_le bdd hExp)) hsdim

end
end Agafonov.Algthermo


namespace Agafonov.Algthermo

/-- Ordinary finite-state dimension is the infimum of normalized limit
profile entropy rates. -/
theorem empiricalDimension_ordinary (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b) :
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate / Real.log b}
    finiteStateDimension α x = sInf rates :=
  le_antisymm
    (empiricalDimension_ordinary_upper b hb x (Agafonov.exists_isLimitProfile_subset x)
      (Agafonov.Kamae1973.finiteLawEntropy_continuous (C:=Fin b)))
    (empiricalDimension_lower b hb x).1

end Agafonov.Algthermo

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

private theorem blockEntropy_zero {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    μ.blockEntropy 0 = 0 := by
  classical
  unfold BlockFamily.blockEntropy finiteLawEntropy
  have h := μ.normalized 0
  rw [Fintype.sum_unique] at h ⊢
  simp [h]

private theorem blockEntropy_mul_le {C : Type*} [Fintype C]
    (μ : BlockFamily C) (subadditive : ∀ a c, μ.blockEntropy (a + c) ≤
      μ.blockEntropy a + μ.blockEntropy c) (m k : ℕ) :
    μ.blockEntropy (m * k) ≤ (k : ℝ) * μ.blockEntropy m := by
  induction k with
  | zero =>
      simp [blockEntropy_zero]
  | succ k ih =>
      rw [Nat.mul_succ]
      calc
        μ.blockEntropy (m * k + m) ≤
            μ.blockEntropy (m * k) + μ.blockEntropy m :=
          subadditive (m * k) m
        _ ≤ (k : ℝ) * μ.blockEntropy m + μ.blockEntropy m := add_le_add_left ih _
        _ = ((k + 1 : ℕ) : ℝ) * μ.blockEntropy m := by
          rw [Nat.cast_succ]
          ring

private theorem blockEntropy_ratio_mul_le {C : Type*} [Fintype C]
    (μ : BlockFamily C) (subadditive : ∀ a c, μ.blockEntropy (a + c) ≤
      μ.blockEntropy a + μ.blockEntropy c) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    μ.blockEntropy (m * k) / ((m * k : ℕ) : ℝ) ≤
      μ.blockEntropy m / (m : ℝ) := by
  have hmk := blockEntropy_mul_le μ subadditive m k
  have hmReal : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkReal : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Nat.cast_mul]
  calc
    μ.blockEntropy (m * k) / ((m : ℝ) * (k : ℝ)) ≤
        ((k : ℝ) * μ.blockEntropy m) / ((m : ℝ) * (k : ℝ)) :=
      (div_le_div_iff_of_pos_right (mul_pos hmReal hkReal)).2 hmk
    _ = μ.blockEntropy m / (m : ℝ) := by
      field_simp [ne_of_gt hmReal, ne_of_gt hkReal]

private theorem blockEntropy_ratio_le_of_dvd {C : Type*} [Fintype C]
    (μ : BlockFamily C) (subadditive : ∀ a c, μ.blockEntropy (a + c) ≤
      μ.blockEntropy a + μ.blockEntropy c) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hdiv : m ∣ n) :
    μ.blockEntropy n / (n : ℝ) ≤ μ.blockEntropy m / (m : ℝ) := by
  rcases hdiv with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  exact blockEntropy_ratio_mul_le μ subadditive hm hk

private theorem profile_rates_bddAbove {b : ℕ} (bLog : 0 < Real.log (b : ℝ)) (x : ℕ → Fin b) :
    BddAbove {r : ℝ | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b} := by
  refine ⟨(Fintype.card (Fin 1→Fin b):ℝ)/Real.log (b:ℝ),?_⟩
  rintro r ⟨S,μ,_,rfl⟩
  apply div_le_div_of_nonneg_right _ bLog.le
  have L := sliding_entropyRate_le_ratio μ 1 (by decide)
  simp only [Nat.cast_one,div_one] at L
  apply L.trans
  unfold BlockFamily.blockEntropy finiteLawEntropy Real.negMulLog
  have per (p : ℝ) (p0 : 0≤p) : -p*Real.log p ≤ 1 := by
    by_cases hz : p=0
    · simp [hz]
    have pp := lt_of_le_of_ne p0 (Ne.symm hz)
    have li := Real.log_le_sub_one_of_pos (inv_pos.mpr pp)
    rw [Real.log_inv] at li
    have M := mul_le_mul_of_nonneg_left li p0
    rw [mul_sub,mul_inv_cancel₀ hz,mul_one] at M
    exact (by simpa only [neg_mul, mul_neg] using M.trans (sub_le_self 1 p0))
  calc
    _ ≤ ∑ _w : Fin 1→Fin b,(1:ℝ) :=
      Finset.sum_le_sum fun w _ => per _ (μ.nonneg _ w)
    _ = _ := by simp

/-- Strong finite-state dimension is bounded above by the supremum of
the normalized stationary profile rates. -/
theorem empiricalDimension_strong_upper
    (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b)
    (extract : ∀ D : Set ℕ, D.Infinite → ∃ S⊆D, ∃ μ : BlockFamily (Fin b), IsLimitProfile x S μ)
    (entContinuous : ∀ n, Continuous (fun p : (Fin n→Fin b)→ℝ=>finiteLawEntropy p))
    (subadditive : ∀ μ : BlockFamily (Fin b), ∀ a c,
      μ.blockEntropy (a+c) ≤ μ.blockEntropy a+μ.blockEntropy c) :
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b}
    finiteStateStrongDimension α x≤sSup rates := by
  let α := LetterDistribution.uniform b (by omega)
  let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r=μ.entropyRate/Real.log b}
  change finiteStateStrongDimension α x≤sSup rates
  have blog : 0<Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1<b by omega))
  have hbdd : BddAbove rates := profile_rates_bddAbove blog x
  obtain ⟨S,_,μ,prof⟩ := extract Set.univ Set.infinite_univ
  have cap0 : 0≤sSup rates := (div_nonneg (sliding_entropyRate_nonneg μ) blog.le).trans
    (le_csSup hbdd ⟨S,μ,prof,rfl⟩)
  apply le_of_not_gt
  intro bad
  obtain ⟨s,hs,hsdim⟩ := exists_between bad
  let cap := sSup rates*Real.log (b:ℝ)
  let up := s*Real.log (b:ℝ)
  have cu : cap<up := mul_lt_mul_of_pos_right hs blog
  obtain ⟨high,hh,hup⟩ := exists_between cu
  obtain ⟨low,hlo,hlh⟩ := exists_between hh
  have ratesBound (T : Set ℕ) (ν : BlockFamily (Fin b)) (hp : IsLimitProfile x T ν) :
      ν.entropyRate≤cap :=
    (div_le_iff₀ blog).mp (le_csSup hbdd ⟨T,ν,hp,rfl⟩)
  obtain ⟨m,hm,small⟩ := eventually_small_block_ratio (slidingEntropyRatio x)
    (fun (ν : BlockFamily (Fin b)) (j : ℕ)=>ν.blockEntropy j/(j:ℝ)) (IsLimitProfile x) extract
    (fun _ _ h=>h.1) (fun T ν h j=>sliding_profile_ratio_tendsto x T ν h entContinuous j)
    (fun ν _ _ hj hk hd=>blockEntropy_ratio_le_of_dvd ν (subadditive ν) hj hk hd)
    hlo hlh ratesBound
  let H := fun N=>finiteLawEntropy (empiricalLaw x N m)
  let d := up-high
  have hd : 0<d := sub_pos.mpr hup
  have pool (k N : ℕ) (_hk : 0<k) (hN : 0<N) :
      -(N:ℝ)*H N/(m:ℝ) ≤ (k:ℝ)/(m:ℝ) *
        (∑ j : Fin (N/phaseHorizon m k),∑ r : Fin m,phaseLocalScore (k:=k) x j r) := by
    simpa only [H,empiricalLaw_entropy_eq] using phase_empirical_pool hm x k N hN
  have gap : ∀ᶠ N in atTop, d≤up-H N/(m:ℝ) :=
    small.mono fun _ h => sub_le_sub_left h.le _
  obtain ⟨k,hk,rat,_,win⟩ := exists_phaseGambler_of_margin (by omega) hm x s H d hd pool
  have hx : s ∈ finiteStateStrongSuccessExponents α x :=
    ⟨cap0.trans hs.le,ResetMemory (Fin b) (phaseHorizon m k),inferInstance,
      universalPhaseGambler (by omega) hm hk,rat,win gap⟩
  have bdd : BddBelow (finiteStateStrongSuccessExponents α x) := ⟨0,fun _ h=>h.1⟩
  exact (not_lt_of_ge (csInf_le bdd hx)) hsdim

end
end Agafonov.Algthermo
