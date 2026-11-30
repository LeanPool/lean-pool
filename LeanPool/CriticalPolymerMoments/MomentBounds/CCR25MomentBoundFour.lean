/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25GaussianFourthSeries
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25RunExpansionBase
public import LeanPool.CriticalPolymerMoments.MomentBounds.CSZ25AssemblyLemmas
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25BoundaryVectorBoundMain
public import LeanPool.CriticalPolymerMoments.MomentBounds.AiiKCollisionWeight
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25InteractingOperatorBound
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25FreeOperatorBound
public import LeanPool.CriticalPolymerMoments.MomentBounds.AiiKDisorderMoment
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25PartitionSumWordRuns

/-! # Fourth-order CCR moment-bound assembly -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Critical2DKPZ.MomentBounds

/-- The conclusion of the word-run estimate at a fixed moment order. -/
def WordRunsBound (h : ℕ) : Prop :=
  ∀ (β lam : ℝ), 0 ≤ lam → ∀ (L : ℕ) (φ : Site → ℝ) (A : Finset Site),
    (∀ z, 0 ≤ φ z) → (∀ z ∉ A, φ z = 0) →
      |∫ ω, (profileP2Fun β 0 L φ (fun _ => 1) ω -
          ∫ ω', profileP2Fun β 0 L φ (fun _ => 1) ω' ∂disorderLaw) ^ h ∂disorderLaw| ≤
        Real.exp (lam * L) * ∑ n ∈ Finset.range L, ∑ J ∈ ccr25AdmissibleWords h n,
          (∏ j, |replicaPartitionDisorderMoment β (J j)|) *
            ccr25FiniteWordPairing (configBox h A L) L lam β J
              (fun I => hattedReplicaBoundaryVector L I A φ) collisionIndicator

/-- The full-support word-run estimate at the fourth moment order. -/
theorem wordRunsBound_four : WordRunsBound 4 := by
  intro β lam hlam L φ A hφ hA
  exact abs_centeredMoment_profileP2Fun_le_wordRuns
    (h := 4) (by norm_num) β lam hlam L φ A hφ hA

private lemma ccrMomentBoundFour_holderAlgebra {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 < p ∧ 1 < q ∧ p = q / (q - 1) ∧ p / (p - 1) = q ∧ 1 ≤ p * q := by
  have hp1 : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hq1 : 1 < q := by
    have hformula : q = p / (p - 1) :=
      (Real.holderConjugate_iff_eq_conjExponent hp1).mp hpq
    rw [hformula]
    apply (lt_div_iff₀ (sub_pos.mpr hp1)).2
    simpa only [one_mul] using sub_lt_self p zero_lt_one
  have hpqFormula : p = q / (q - 1) :=
    (Real.holderConjugate_iff_eq_conjExponent hq1).mp hpq.symm
  have hpOver : p / (p - 1) = q := by
    rw [hpqFormula]
    field_simp [ne_of_gt (sub_pos.mpr hq1)]
    ring
  have hHone : 1 ≤ p * q :=
    one_le_mul_of_one_le_of_one_le (le_of_lt hp1) (le_of_lt hq1)
  exact ⟨hp1, hq1, hpqFormula, hpOver, hHone⟩

private lemma ccrMomentBoundFour_timeScale (t ℓ : ℝ) (ht : 0 < t) (htL : t ^ 2 ≤ ℓ) :
    0 < ℓ ∧ 0 < t / Real.sqrt ℓ ∧ t / Real.sqrt ℓ ≤ 1 ∧
      (t / Real.sqrt ℓ) ^ 2 * ℓ = t ^ 2 := by
  have hℓpos : 0 < ℓ := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    exact lt_of_lt_of_le ht2 htL
  have htwpos : 0 < t / Real.sqrt ℓ := div_pos ht (Real.sqrt_pos.2 hℓpos)
  have htwLeOne : t / Real.sqrt ℓ ≤ 1 := by
    have hsqrtT : t ≤ Real.sqrt ℓ := by
      calc
        t = Real.sqrt (t ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]
        _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt htL
    exact (div_le_one (Real.sqrt_pos.2 hℓpos)).2 hsqrtT
  have htw2 : (t / Real.sqrt ℓ) ^ 2 * ℓ = t ^ 2 := by
    rw [div_pow, Real.sq_sqrt hℓpos.le]
    field_simp
  exact ⟨hℓpos, htwpos, htwLeOne, htw2⟩

private lemma ccrMomentBoundFour_lambdaScale (lam ℓ : ℝ) (hlam : 0 ≤ lam) (hℓ : 0 < ℓ) :
    0 ≤ lam / ℓ ∧ (lam / ℓ) * ℓ = lam := by
  constructor
  · exact div_nonneg hlam hℓ.le
  · field_simp [ne_of_gt hℓ]

private lemma ccrMomentBoundFour_constantAbsorption
    (cColl q H M : ℝ) (hcColl : 1 ≤ cColl) (hq1 : 1 < q)
    (hqleH : q ≤ H) (hM : 0 ≤ M) :
    q * cColl ^ ((3 : ℝ) / q) * M ≤ cColl ^ 3 * M * H := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq1
  have hnum : (3 : ℝ) ≤ 3 * q := by
    calc
      3 = 3 * 1 := by ring
      _ ≤ 3 * q := mul_le_mul_of_nonneg_left (le_of_lt hq1) (by norm_num)
  have hexp : (3 : ℝ) / q ≤ 3 := (div_le_iff₀ hqpos).2 hnum
  have hpowCollR : cColl ^ ((3 : ℝ) / q) ≤ cColl ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hcColl hexp
  have hpowColl : cColl ^ ((3 : ℝ) / q) ≤ cColl ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact hpowCollR
  have hpowNonneg : 0 ≤ cColl ^ ((3 : ℝ) / q) :=
    Real.rpow_nonneg (zero_le_one.trans hcColl) _
  have hHnonneg : 0 ≤ H := zero_le_one.trans (le_trans (le_of_lt hq1) hqleH)
  have hfactor : q * cColl ^ ((3 : ℝ) / q) ≤ cColl ^ 3 * H := by
    calc
      _ ≤ H * cColl ^ ((3 : ℝ) / q) :=
        mul_le_mul_of_nonneg_right hqleH hpowNonneg
      _ ≤ H * cColl ^ 3 := mul_le_mul_of_nonneg_left hpowColl hHnonneg
      _ = cColl ^ 3 * H := by ring
  calc
    _ = (q * cColl ^ ((3 : ℝ) / q)) * M := by ring
    _ ≤ (cColl ^ 3 * H) * M := mul_le_mul_of_nonneg_right hfactor hM
    _ = cColl ^ 3 * M * H := by ring

private lemma ccrMomentBoundFour_boundaryApplication
    {cB : ℝ}
    (hBop : ∀ (t : ℝ), 0 ≤ t → ∀ (L : ℕ) (p : ℝ), 1 < p →
      ∀ (A : Finset Site) (f : Site → ℝ), (∀ y, 0 ≤ f y) →
      ∀ (s : Finset (LatticeConfiguration 4)) (I : ReplicaPartition 4), I ≠ ⊥ →
        finiteLpNorm s p
          (fun x => hattedReplicaBoundaryVector L I A f x /
            replicaExponentialWeight t x) ≤
          cB * Real.exp (cB * t ^ 2 * L) * (p / (p - 1)) *
            (∑ y ∈ A, f y * Real.exp (t * ‖siteToPlane y‖)) *
            finiteLpNorm A p
              (fun y => f y * Real.exp (t * ‖siteToPlane y‖)) ^ 3)
    (tw : ℝ) (htw : 0 ≤ tw) (L : ℕ) (p q : ℝ) (hp : 1 < p) (A : Finset Site)
    (φ : Site → ℝ) (hφ : ∀ y, 0 ≤ φ y) (s : Finset (LatticeConfiguration 4))
    (I : ReplicaPartition 4) (hI : I ≠ ⊥)
    (hpOver : p / (p - 1) = q) :
    finiteLpNorm s p
      (fun x => hattedReplicaBoundaryVector L I A φ x /
        replicaExponentialWeight tw x) ≤
      cB * Real.exp (cB * tw ^ 2 * (L : ℝ)) * q *
        (∑ y ∈ A, φ y * Real.exp (tw * ‖siteToPlane y‖)) *
        finiteLpNorm A p
          (fun y => φ y * Real.exp (tw * ‖siteToPlane y‖)) ^ 3 := by
  have h := hBop tw htw L p hp A φ hφ s I hI
  rw [hpOver] at h
  exact h

private lemma ccrMomentBoundFour_collisionApplication
    {cColl : ℝ}
    (hColl : ∀ (h : ℕ) (t : ℝ), 0 < t → t ≤ 1 → ∀ q : ℝ, 1 ≤ q →
      ∀ (s : Finset (LatticeConfiguration h)) (J : ReplicaPartition h), J ≠ ⊥ →
        finiteLpNorm s q
          (fun x => replicaExponentialWeight t x * collisionIndicator J x) ≤
          (cColl / t ^ 2) ^ (((h : ℝ) - 1) / q))
    (tw : ℝ) (htw : 0 < tw) (htwLeOne : tw ≤ 1) (q : ℝ)
    (hq : 1 ≤ q) (s : Finset (LatticeConfiguration 4)) (I : ReplicaPartition 4)
    (hI : I ≠ ⊥) :
    finiteLpNorm s q
      (fun x => replicaExponentialWeight tw x * collisionIndicator I x) ≤
      (cColl / tw ^ 2) ^ ((3 : ℝ) / q) := by
  have h := hColl 4 tw htw htwLeOne q hq s I hI
  norm_num at h
  exact h

private lemma ccrMomentBoundFour_interactingApplication
    {cI : ℝ}
    (hIop : ∀ (t : ℝ), 0 ≤ t → ∀ (L : ℕ) (lam β : ℝ), 0 ≤ lam →
      (∀ I : ReplicaPartition 4, I ≠ ⊥ →
        |replicaPartitionDisorderMoment β I| ≤ Polymer.sigmaSq β) →
      Polymer.sigmaSq β * dampedOverlap lam L < 1 → ∀ q : ℝ, 1 < q →
      ∀ (s : Finset (LatticeConfiguration 4)) (I : ReplicaPartition 4), I ≠ ⊥ →
      ∀ f : LatticeConfiguration 4 → ℝ,
        finiteLpNorm s q (finiteKernelApply s
          (weightedKernel (replicaExponentialWeight t)
            (hattedInteractingReplicaKernelAbs L lam β I)) f) ≤
          (1 + cI * Real.exp (cI * t ^ 2 * L) *
            (Polymer.sigmaSq β * dampedOverlap lam L /
              (1 - Polymer.sigmaSq β * dampedOverlap lam L))) *
            finiteLpNorm s q f)
    (tw : ℝ) (htw : 0 ≤ tw) (L : ℕ) (lam β : ℝ) (hlam : 0 ≤ lam)
    (hMom : ∀ I : ReplicaPartition 4, I ≠ ⊥ →
      |replicaPartitionDisorderMoment β I| ≤ Polymer.sigmaSq β)
    (hsmall : Polymer.sigmaSq β * dampedOverlap lam L < 1) (q : ℝ)
    (hq : 1 < q) (s : Finset (LatticeConfiguration 4))
    (I : ReplicaPartition 4) (hI : I ≠ ⊥) (f : LatticeConfiguration 4 → ℝ) :
    finiteLpNorm s q (finiteKernelApply s
      (weightedKernel (replicaExponentialWeight tw)
        (ccr25LabelKernel L lam β (.interacting I))) f) ≤
      (1 + cI * Real.exp (cI * tw ^ 2 * L) *
        (Polymer.sigmaSq β * dampedOverlap lam L /
          (1 - Polymer.sigmaSq β * dampedOverlap lam L))) *
        finiteLpNorm s q f := by
  have h := hIop tw htw L lam β hlam hMom hsmall q hq s I hI f
  change finiteLpNorm s q (finiteKernelApply s
      (weightedKernel (replicaExponentialWeight tw)
        (hattedInteractingReplicaKernelAbs L lam β I)) f) ≤ _
  exact h

private lemma ccrMomentBoundFour_freeApplication
    {cQ : ℝ}
    (hQop : ∀ (t : ℝ), 0 ≤ t → ∀ (L : ℕ) (q : ℝ), 1 < q →
      ∀ (s : Finset (LatticeConfiguration 4)) (I J : ReplicaPartition 4),
        I ≠ ⊥ → J ≠ ⊥ → I ≠ J → ∀ f : LatticeConfiguration 4 → ℝ,
          finiteLpNorm s q (finiteKernelApply s
            (weightedKernel (replicaExponentialWeight t)
              (hattedFreeReplicaKernel L I J)) f) ≤
            cQ * Real.exp (cQ * t ^ 2 * L) * q * (q / (q - 1)) *
              finiteLpNorm s q f)
    (lam β tw : ℝ) (htw : 0 ≤ tw) (L : ℕ) (q p : ℝ) (hq : 1 < q)
    (hpqFormula : p = q / (q - 1)) (s : Finset (LatticeConfiguration 4))
    (I J : ReplicaPartition 4) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIJ : I ≠ J)
    (f : LatticeConfiguration 4 → ℝ) :
    finiteLpNorm s q (finiteKernelApply s
      (weightedKernel (replicaExponentialWeight tw)
        (ccr25LabelKernel L lam β (.free I J))) f) ≤
      cQ * Real.exp (cQ * tw ^ 2 * L) * (p * q) * finiteLpNorm s q f := by
  have h := hQop tw htw L q hq s I J hI hJ hIJ f
  change finiteLpNorm s q (finiteKernelApply s
      (weightedKernel (replicaExponentialWeight tw)
        (hattedFreeReplicaKernel L I J)) f) ≤
      cQ * Real.exp (cQ * tw ^ 2 * L) * (p * q) * finiteLpNorm s q f
  calc
    _ ≤ cQ * Real.exp (cQ * tw ^ 2 * L) * q * (q / (q - 1)) *
        finiteLpNorm s q f := h
    _ = cQ * Real.exp (cQ * tw ^ 2 * L) * (p * q) * finiteLpNorm s q f := by
      rw [← hpqFormula]
      ring

private lemma ccrMomentBoundFour_geometricRunSum
    (β lam lamw : ℝ) (hlamw : 0 ≤ lamw) (L : ℕ) (φ : Site → ℝ) (A : Finset Site)
    (hφ : ∀ z, 0 ≤ φ z) (hA : ∀ z ∉ A, φ z = 0)
    (left right A0 sig cQval : ℝ) (hW : WordRunsBound 4)
    (F : ℕ → ℝ) (hFnonneg : ∀ n, 0 ≤ F n)
    (hRun : Summable F ∧
      (∑' n, F n) ≤ left * right * A0 * sig ^ 2 +
        left * right * A0 ^ 2 * cQval * sig ^ 2 /
          (1 - (A0 * sig) * cQval))
    (hFiniteEq :
      (∑ n ∈ Finset.range L, ∑ J ∈ ccr25AdmissibleWords 4 n,
        (∏ j, |replicaPartitionDisorderMoment β (J j)|) *
          ccr25FiniteWordPairing (configBox 4 A L) L lamw β J
            (fun I => hattedReplicaBoundaryVector L I A φ) collisionIndicator) =
        ∑ n ∈ Finset.range L, F n)
    (hlamwL : lamw * (L : ℝ) = lam) :
    |∫ ω, (profileP2Fun β 0 L φ (fun _ => 1) ω -
        ∫ ω', profileP2Fun β 0 L φ (fun _ => 1) ω' ∂disorderLaw) ^ 4 ∂disorderLaw| ≤
      Real.exp lam * (left * right *
        (A0 * sig ^ 2 + A0 ^ 2 * cQval * sig ^ 2 /
          (1 - (A0 * sig) * cQval))) := by
  have hword := hW β lamw hlamw L φ A hφ hA
  have hsumle : ∑ n ∈ Finset.range L, F n ≤ ∑' n, F n :=
    hRun.1.sum_le_tsum (Finset.range L) (fun n hn => hFnonneg n)
  calc
    _ ≤ Real.exp (lamw * (L : ℝ)) *
        (∑ n ∈ Finset.range L, ∑ J ∈ ccr25AdmissibleWords 4 n,
          (∏ j, |replicaPartitionDisorderMoment β (J j)|) *
            ccr25FiniteWordPairing (configBox 4 A L) L lamw β J
              (fun I => hattedReplicaBoundaryVector L I A φ) collisionIndicator) := hword
    _ = Real.exp lam * ∑ n ∈ Finset.range L, F n := by rw [hlamwL, hFiniteEq]
    _ ≤ Real.exp lam * ∑' n, F n :=
      mul_le_mul_of_nonneg_left hsumle (Real.exp_nonneg _)
    _ ≤ Real.exp lam *
        (left * right *
          (A0 * sig ^ 2 + A0 ^ 2 * cQval * sig ^ 2 /
            (1 - (A0 * sig) * cQval))) := by
      have hrunShape :
          (∑' n, F n) ≤ left * right *
            (A0 * sig ^ 2 + A0 ^ 2 * cQval * sig ^ 2 /
              (1 - (A0 * sig) * cQval)) := by
        calc
          _ ≤ left * right * A0 * sig ^ 2 +
              left * right * A0 ^ 2 * cQval * sig ^ 2 /
                (1 - (A0 * sig) * cQval) := hRun.2
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_left hrunShape (Real.exp_nonneg _)

private theorem ccrMomentBound_four_profile_bound
    (cB : ℝ)
    (hcB : (1 : ℝ) ≤ cB)
    (cI : ℝ)
    (cQ : ℝ)
    (cColl : ℝ)
    (hcColl : (1 : ℝ) ≤ cColl) :
    let Bgauss : ℝ := max (1 : ℝ) (ccr25GaussianMomentUniformConstant (4 : ℕ)) ^ (4 : ℕ) * (2 : ℝ)
      ^ (16 : ℕ)
    ∀ (t : ℝ),
    ∀ (_ : (0 : ℝ) < t),
    let EU : ℝ := cI * Real.exp (cI * t ^ (2 : ℕ))
    let EQ : ℝ := cQ * Real.exp (cQ * t ^ (2 : ℕ))
    let Abar : ℝ := Bgauss * ((1 : ℝ) + EU)
    let K : ℝ := Abar * EQ
    let Cbase : ℝ := cB * Real.exp (cB * t ^ (2 : ℕ)) * cColl ^ (3 : ℕ) * (Abar + Abar ^ (2 : ℕ) *
      EQ)
    ∀ (_ : (1 : ℝ) ≤ EQ),
    ∀ (_ : (1 : ℝ) ≤ Abar),
    ∀ (lam : ℝ),
    let C : ℝ := Real.exp lam * Cbase
    ∀ (β : ℝ),
    ∀ (L : ℕ),
    ∀ (p : ℝ),
    ∀ (q : ℝ),
    ∀ (φ : Site → ℝ),
    ∀ (A : Finset Site),
    ∀ (_ : ∀ (z : Site), (0 : ℝ) ≤ φ z),
    let sig : ℝ := Polymer.sigmaSq β
    let D : ℝ := dampedOverlap (lam / (↑L : ℝ)) L
    let den : ℝ := (1 : ℝ) - sig * D
    let tw : ℝ := t / √(↑L : ℝ)
    let H : ℝ := p * q
    let y : ℝ := K * sig / den
    let xpos : ℝ := H * y
    ∀ (_ : (0 : ℝ) < (↑L : ℝ)),
    ∀ (_ : (t / √(↑L : ℝ)) ^ (2 : ℕ) * (↑L : ℝ) = t ^ (2 : ℕ)),
    ∀ (_ : (1 : ℝ) < p),
    ∀ (_ : (1 : ℝ) < q),
    ∀ (_ : (0 : ℝ) < H),
    let cU : ℝ := (1 : ℝ) + cI * Real.exp (cI * tw ^ (2 : ℕ) * (↑L : ℝ)) * (sig * D / den)
    let cQval : ℝ := cQ * Real.exp (cQ * tw ^ (2 : ℕ) * (↑L : ℝ)) * (p * q)
    let left : ℝ := (cB * Real.exp (cB * tw ^ (2 : ℕ) * (↑L : ℝ)) * q * ∑ z ∈ A, φ z * Real.exp (tw
      * ‖siteToPlane z‖)) *
        (finiteLpNorm A p fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) ^ (3 : ℕ)
    let right : ℝ := (cColl / tw ^ (2 : ℕ)) ^ ((3 : ℝ) / q)
    let A0 : ℝ := ccr25GaussianFiniteWordOperatorScale (4 : ℕ) cU
    ∀ (_ : (0 : ℝ) ≤ left),
    ∀ (_ : (0 : ℝ) ≤ right),
    ∀ (_ : |∫ (ω : Disorder),
            (profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω -
                ∫ (ω' : Disorder), profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω' ∂disorderLaw) ^
              (4 : ℕ) ∂disorderLaw| ≤
        Real.exp lam *
          (left * right * (A0 * sig ^ (2 : ℕ) + A0 ^ (2 : ℕ) * cQval * sig ^ (2 : ℕ) / ((1 : ℝ) -
            A0 * sig * cQval)))),
    ∀ (_ : (0 : ℝ) < (1 : ℝ) - xpos),
    ∀ (_ : A0 * sig ^ (2 : ℕ) ≤ Abar * H * y ^ (2 : ℕ) / ((1 : ℝ) - xpos)),
    ∀ (_ : A0 ^ (2 : ℕ) * cQval * sig ^ (2 : ℕ) / ((1 : ℝ) - A0 * sig * cQval) ≤
        Abar ^ (2 : ℕ) * EQ * H * y ^ (2 : ℕ) / ((1 : ℝ) - xpos)),
    |∫ (ω : Disorder),
            (profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω -
                ∫ (ω' : Disorder), profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω' ∂disorderLaw) ^
              (4 : ℕ) ∂disorderLaw| ≤
        (C *
                  (p * q * (K * Polymer.sigmaSq β / ((1 : ℝ) - Polymer.sigmaSq β * dampedOverlap
                    (lam / (↑L : ℝ)) L))) ^
                    ((↑(4 : ℕ) : ℝ) / (2 : ℝ)) /
                ((1 : ℝ) -
                  p * q * (K * Polymer.sigmaSq β / ((1 : ℝ) - Polymer.sigmaSq β * dampedOverlap
                    (lam / (↑L : ℝ)) L))) *
              ∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / √(↑L : ℝ))) *
            (finiteLpNorm A p fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / √(↑L : ℝ))) ^ ((4 : ℕ)
              - (1 : ℕ)) *
          ((↑L : ℝ) / t ^ (2 : ℕ)) ^ (((↑(4 : ℕ) : ℝ) - (1 : ℝ)) / q) := by
  intro Bgauss t ht EU EQ Abar K Cbase hEQone hAbarone lam C β L p q φ A hφ sig D den tw H y xpos
    hLpos htw2 hp1 hq1 hHpos cU cQval left right A0 hleftpos hrightpos hMomentBound hxden
    hAfirst hAsecond
  classical
  have hcoeff :
      A0 * sig ^ 2 + A0 ^ 2 * cQval * sig ^ 2 /
        (1 - (A0 * sig) * cQval) ≤
        (Abar + Abar ^ 2 * EQ) * H * y ^ 2 / (1 - xpos) := by
    calc
      _ ≤ Abar * H * y ^ 2 / (1 - xpos) +
          Abar ^ 2 * EQ * H * y ^ 2 / (1 - xpos) := add_le_add hAfirst hAsecond
      _ = _ := by ring
  have hleftEq : left = cB * Real.exp (cB * t ^ 2) * q *
      (∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) *
      finiteLpNorm A p
        (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) ^ 3 := by
    dsimp [left]
    have hargB : cB * tw ^ 2 * (L : ℝ) = cB * t ^ 2 := by
      calc
        cB * tw ^ 2 * (L : ℝ) = cB * (tw ^ 2 * (L : ℝ)) := by ring
        _ = cB * t ^ 2 := by rw [htw2]
    rw [hargB]
    have hexp (z : Site) : tw * ‖siteToPlane z‖ =
        t * ‖siteToPlane z‖ / Real.sqrt L := by
      dsimp [tw]
      ring
    have hfun : (fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) =
        (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) := by
      funext z
      rw [hexp z]
    have hsum : (∑ z ∈ A, φ z * Real.exp (tw * ‖siteToPlane z‖)) =
        (∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hexp z]
    have hnorm : finiteLpNorm A p
        (fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) =
        finiteLpNorm A p
          (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) := by
      rw [hfun]
    rw [hsum, hnorm]
  have htwSq : tw ^ 2 = t ^ 2 / (L : ℝ) := by
    apply (eq_div_iff (ne_of_gt hLpos)).2
    exact htw2
  have hrightEq : right = cColl ^ ((3 : ℝ) / q) *
      ((L : ℝ) / t ^ 2) ^ ((3 : ℝ) / q) := by
    dsimp [right]
    rw [htwSq]
    have ht0 : t ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ht)
    have hbase : cColl / (t ^ 2 / (L : ℝ)) = cColl * ((L : ℝ) / t ^ 2) := by
      field_simp [ne_of_gt hLpos, ht0]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  have hqleH : q ≤ H := by
    dsimp [H]
    have hq0 : 0 ≤ q := (lt_trans zero_lt_one hq1).le
    calc
      q = 1 * q := by ring
      _ ≤ p * q := mul_le_mul_of_nonneg_right (le_of_lt hp1) hq0
  calc
    |∫ ω, (profileP2Fun β 0 L φ (fun _ => 1) ω -
        ∫ ω', profileP2Fun β 0 L φ (fun _ => 1) ω' ∂disorderLaw) ^ 4 ∂disorderLaw|
      ≤ Real.exp lam * (left * right) *
          (Abar + Abar ^ 2 * EQ) * H * y ^ 2 / (1 - xpos) := by
        calc
          _ ≤ Real.exp lam * (left * right) *
              (A0 * sig ^ 2 + A0 ^ 2 * cQval * sig ^ 2 /
                (1 - (A0 * sig) * cQval)) := by
              simpa only [mul_assoc] using hMomentBound
          _ ≤ _ := by
            have hscale : 0 ≤ Real.exp lam * (left * right) :=
              mul_nonneg (Real.exp_nonneg _) (mul_nonneg hleftpos hrightpos)
            have hmul := mul_le_mul_of_nonneg_left hcoeff hscale
            calc
              _ ≤ Real.exp lam * (left * right) *
                  ((Abar + Abar ^ 2 * EQ) * H * y ^ 2 / (1 - xpos)) := hmul
              _ = Real.exp lam * (left * right) *
                  (Abar + Abar ^ 2 * EQ) * H * y ^ 2 / (1 - xpos) := by ring
    _ ≤ C * xpos ^ 2 / (1 - xpos) *
          (∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) *
          finiteLpNorm A p
            (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) ^ 3 *
          ((L : ℝ) / t ^ 2) ^ ((3 : ℝ) / q) := by
        let S : ℝ := ∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)
        let N : ℝ := finiteLpNorm A p
          (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L))
        let T : ℝ := ((L : ℝ) / t ^ 2) ^ ((3 : ℝ) / q)
        let E : ℝ := Real.exp lam * (cB * Real.exp (cB * t ^ 2)) * S * N ^ 3 * T
        have hS : 0 ≤ S := by
          dsimp [S]
          apply Finset.sum_nonneg
          intro z hz
          exact mul_nonneg (hφ z) (Real.exp_nonneg _)
        have hN : 0 ≤ N := by
          dsimp [N]
          exact finiteLpNorm_nonneg A p _
        have hT : 0 ≤ T := by
          dsimp [T]
          exact Real.rpow_nonneg
            (div_nonneg (by exact_mod_cast (Nat.zero_le L)) (sq_pos_of_pos ht).le) _
        have hE : 0 ≤ E := by
          dsimp [E]
          positivity
        have hMnonneg : 0 ≤ Abar + Abar ^ 2 * EQ :=
          add_nonneg (zero_le_one.trans hAbarone)
            (mul_nonneg (sq_nonneg Abar) (zero_le_one.trans hEQone))
        have hcoeffP := ccrMomentBoundFour_constantAbsorption cColl q H
          (Abar + Abar ^ 2 * EQ) hcColl hq1 hqleH hMnonneg
        have hcoeffPH : q * cColl ^ ((3 : ℝ) / q) *
            (Abar + Abar ^ 2 * EQ) * H ≤
            cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H ^ 2 := by
          calc
            _ = (q * cColl ^ ((3 : ℝ) / q) *
                (Abar + Abar ^ 2 * EQ)) * H := by ring
            _ ≤ (cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H) * H :=
              mul_le_mul_of_nonneg_right hcoeffP hHpos.le
            _ = cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H ^ 2 := by ring
        have hyDen : 0 ≤ y ^ 2 / (1 - xpos) := div_nonneg (sq_nonneg y) hxden.le
        have hcoeffFinal : q * cColl ^ ((3 : ℝ) / q) *
            (Abar + Abar ^ 2 * EQ) * H * (y ^ 2 / (1 - xpos)) ≤
            cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H ^ 2 * (y ^ 2 / (1 - xpos)) := by
          calc
            _ = (q * cColl ^ ((3 : ℝ) / q) * (Abar + Abar ^ 2 * EQ) * H) *
                (y ^ 2 / (1 - xpos)) := by ring
            _ ≤ (cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H ^ 2) *
                (y ^ 2 / (1 - xpos)) :=
              mul_le_mul_of_nonneg_right hcoeffPH hyDen
            _ = _ := by ring
        have hscaled := mul_le_mul_of_nonneg_left hcoeffFinal hE
        have hstart : Real.exp lam * (left * right) * (Abar + Abar ^ 2 * EQ) *
            H * y ^ 2 / (1 - xpos) =
            E * (q * cColl ^ ((3 : ℝ) / q) * (Abar + Abar ^ 2 * EQ) *
              H * (y ^ 2 / (1 - xpos))) := by
          rw [hleftEq, hrightEq]
          dsimp [E, S, N, T]
          ring
        have hend : C * xpos ^ 2 / (1 - xpos) * S * N ^ 3 * T =
            E * (cColl ^ 3 * (Abar + Abar ^ 2 * EQ) * H ^ 2 *
              (y ^ 2 / (1 - xpos))) := by
          dsimp [C, Cbase, xpos, y, H, K, E]
          ring
        rw [hstart, hend]
        exact hscaled
    _ = C * (p * q * (K * Polymer.sigmaSq β /
          (1 - Polymer.sigmaSq β * dampedOverlap (lam / L) L))) ^ ((4 : ℝ) / 2) /
          (1 - p * q * (K * Polymer.sigmaSq β /
            (1 - Polymer.sigmaSq β * dampedOverlap (lam / L) L))) *
          (∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) *
          finiteLpNorm A p
            (fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / Real.sqrt L)) ^ (4 - 1) *
          ((L : ℝ) / t ^ 2) ^ (((4 : ℝ) - 1) / q) := by
      have hmomentArg : xpos = p * q *
          (K * Polymer.sigmaSq β /
            (1 - Polymer.sigmaSq β * dampedOverlap (lam / L) L)) := by
        dsimp [xpos, y, H, sig, den, D]
      rw [hmomentArg]
      have hhalf : (4 : ℝ) / 2 = 2 := by norm_num
      have hnat : (4 : ℕ) - 1 = 3 := by norm_num
      have hreal : (4 : ℝ) - 1 = 3 := by norm_num
      rw [hhalf, hnat, hreal]
      rw [← Real.rpow_natCast]
      rfl

private theorem ccrMomentBound_four_word_run_assembly
    (hW : WordRunsBound (4 : ℕ))
    (cB : ℝ)
    (hcB : (1 : ℝ) ≤ cB)
    (cI : ℝ)
    (hcI : (1 : ℝ) ≤ cI)
    (cQ : ℝ)
    (hcQ : (1 : ℝ) ≤ cQ)
    (cColl : ℝ)
    (hcColl : (1 : ℝ) ≤ cColl) :
    let Bgauss : ℝ := max (1 : ℝ) (ccr25GaussianMomentUniformConstant (4 : ℕ)) ^ (4 : ℕ) * (2 : ℝ)
      ^ (16 : ℕ)
    ∀ (t : ℝ),
    ∀ (_ : (0 : ℝ) < t),
    let EU : ℝ := cI * Real.exp (cI * t ^ (2 : ℕ))
    let EQ : ℝ := cQ * Real.exp (cQ * t ^ (2 : ℕ))
    let Abar : ℝ := Bgauss * ((1 : ℝ) + EU)
    let K : ℝ := Abar * EQ
    let Cbase : ℝ := cB * Real.exp (cB * t ^ (2 : ℕ)) * cColl ^ (3 : ℕ) * (Abar + Abar ^ (2 : ℕ) *
      EQ)
    ∀ (_ : (0 : ℝ) ≤ EU),
    ∀ (_ : (1 : ℝ) ≤ EQ),
    ∀ (_ : (1 : ℝ) ≤ Abar),
    ∀ (_ : (1 : ℝ) ≤ K),
    ∀ (lam : ℝ),
    let C : ℝ := Real.exp lam * Cbase
    ∀ (β : ℝ),
    ∀ (L : ℕ),
    ∀ (_ : Polymer.sigmaSq β * dampedOverlap (lam / (↑L : ℝ)) L < (1 : ℝ)),
    ∀ (p : ℝ),
    ∀ (q : ℝ),
    ∀ (_ : p.HolderConjugate q),
    ∀ (φ : Site → ℝ),
    ∀ (A : Finset Site),
    ∀ (_ : ∀ (z : Site), (0 : ℝ) ≤ φ z),
    ∀ (_ : ∀ z ∉ A, φ z = (0 : ℝ)),
    let sig : ℝ := Polymer.sigmaSq β
    let D : ℝ := dampedOverlap (lam / (↑L : ℝ)) L
    let den : ℝ := (1 : ℝ) - sig * D
    let tw : ℝ := t / √(↑L : ℝ)
    let lamw : ℝ := lam / (↑L : ℝ)
    let H : ℝ := p * q
    let y : ℝ := K * sig / den
    let xpos : ℝ := H * y
    ∀ (_ : (0 : ℝ) < (↑L : ℝ)),
    ∀ (_ : (t / √(↑L : ℝ)) ^ (2 : ℕ) * (↑L : ℝ) = t ^ (2 : ℕ)),
    ∀ (_ : (0 : ℝ) ≤ sig),
    ∀ (_ : sig ≤ (1 : ℝ)),
    ∀ (_ : (0 : ℝ) < den),
    ∀ (_ : den ≤ (1 : ℝ)),
    ∀ (_ : sig * D < (1 : ℝ)),
    ∀ (_ : (1 : ℝ) < p),
    ∀ (_ : (1 : ℝ) < q),
    ∀ (_ : (1 : ℝ) ≤ p * q),
    ∀ (_ : (0 : ℝ) < H),
    ∀ (_ : (0 : ℝ) ≤ lam / (↑L : ℝ)),
    ∀ (_ : lam / (↑L : ℝ) * (↑L : ℝ) = lam),
    ∀ (_ : (0 : ℝ) ≤ xpos),
    ∀ (_ : xpos < (1 : ℝ)),
    let s : Finset (LatticeConfiguration (4 : ℕ)) := configBox (4 : ℕ) A L
    let W : LatticeConfiguration (4 : ℕ) → ℝ := replicaExponentialWeight tw
    let u : ReplicaPartition (4 : ℕ) → LatticeConfiguration (4 : ℕ) → ℝ := fun I x =>
      hattedReplicaBoundaryVector L I A φ x
    let v : ReplicaPartition (4 : ℕ) → LatticeConfiguration (4 : ℕ) → ℝ := fun I =>
      collisionIndicator I
    let cU : ℝ := (1 : ℝ) + cI * Real.exp (cI * tw ^ (2 : ℕ) * (↑L : ℝ)) * (sig * D / den)
    let cQval : ℝ := cQ * Real.exp (cQ * tw ^ (2 : ℕ) * (↑L : ℝ)) * (p * q)
    let left : ℝ := (cB * Real.exp (cB * tw ^ (2 : ℕ) * (↑L : ℝ)) * q * ∑ z ∈ A, φ z * Real.exp (tw
      * ‖siteToPlane z‖)) *
        (finiteLpNorm A p fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) ^ (3 : ℕ)
    let right : ℝ := (cColl / tw ^ (2 : ℕ)) ^ ((3 : ℝ) / q)
    let G : ℝ := max (1 : ℝ) (ccr25GaussianMomentUniformConstant (4 : ℕ)) ^ (4 : ℕ) * (2 : ℝ) ^ (16
      : ℕ)
    let _ : ℝ := ccr25GaussianFiniteWordOperatorScale (4 : ℕ) cU
    ∀ (_ : (0 : ℝ) < G),
    ∀ (_ : (0 : ℝ) ≤ cU),
    ∀ (_ : (0 : ℝ) ≤ cQval),
    ∀ (_ : (0 : ℝ) ≤ left),
    ∀ (_ : (0 : ℝ) ≤ right),
    ∀ (_ : ∀ x ∈ s, (0 : ℝ) < W x),
    ∀ (_ : ∀ (I : ReplicaPartition (4 : ℕ)), I ≠ ⊥ → (finiteLpNorm s p fun x => u I x / W x) ≤
      left),
    ∀ (_ : ∀ (I : ReplicaPartition (4 : ℕ)), I ≠ ⊥ → (finiteLpNorm s q fun x => W x * v I x) ≤
      right),
    ∀ (_ : ∀ (I : ReplicaPartition (4 : ℕ)) (x : LatticeConfiguration (4 : ℕ)), (0 : ℝ) ≤ u I x),
    ∀ (_ : ∀ (I : ReplicaPartition (4 : ℕ)) (x : LatticeConfiguration (4 : ℕ)), (0 : ℝ) ≤ v I x),
    ∀ (_ : ∀ (I : ReplicaPartition (4 : ℕ)),
        I ≠ ⊥ →
          ∀ (f : LatticeConfiguration (4 : ℕ) → ℝ),
            finiteLpNorm s q
                (finiteKernelApply s (weightedKernel W (ccr25LabelKernel L lamw β
                  (CCR25OperatorLabel.interacting I))) f) ≤
              cU * finiteLpNorm s q f),
    ∀ (_ : ∀ (I J : ReplicaPartition (4 : ℕ)),
        I ≠ ⊥ →
          J ≠ ⊥ →
            I ≠ J →
              ∀ (f : LatticeConfiguration (4 : ℕ) → ℝ),
                finiteLpNorm s q
                    (finiteKernelApply s (weightedKernel W (ccr25LabelKernel L lamw β
                      (CCR25OperatorLabel.free I J))) f) ≤
                  cQval * finiteLpNorm s q f),
    |∫ (ω : Disorder),
            (profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω -
                ∫ (ω' : Disorder), profileP2Fun β (0 : ℕ) L φ (fun _ => (1 : ℝ)) ω' ∂disorderLaw) ^
              (4 : ℕ) ∂disorderLaw| ≤
        (C *
                  (p * q * (K * Polymer.sigmaSq β / ((1 : ℝ) - Polymer.sigmaSq β * dampedOverlap
                    (lam / (↑L : ℝ)) L))) ^
                    ((↑(4 : ℕ) : ℝ) / (2 : ℝ)) /
                ((1 : ℝ) -
                  p * q * (K * Polymer.sigmaSq β / ((1 : ℝ) - Polymer.sigmaSq β * dampedOverlap
                    (lam / (↑L : ℝ)) L))) *
              ∑ z ∈ A, φ z * Real.exp (t * ‖siteToPlane z‖ / √(↑L : ℝ))) *
            (finiteLpNorm A p fun z => φ z * Real.exp (t * ‖siteToPlane z‖ / √(↑L : ℝ))) ^ ((4 : ℕ)
              - (1 : ℕ)) *
          ((↑L : ℝ) / t ^ (2 : ℕ)) ^ (((↑(4 : ℕ) : ℝ) - (1 : ℝ)) / q) := by
  intro Bgauss t ht EU EQ Abar K Cbase hEU hEQone hAbarone hKone lam C β L hσD p q hpq φ A hφ hA
    sig D den tw lamw H y xpos hLpos htw2 hsigmaNonneg hsigLeOne hden hdenLeOne hsigDltOne hp1
    hq1 hHone hHpos hlamw hlamwL hxpos hxlt s W u v cU cQval left right G A0 hGpos hcUpos
    hcQpos hleftpos hrightpos hWpos hleftBound hrightBound hu hv hUbound hQbound
  classical
  have hcUle : cU ≤ (1 + EU) / den := by
    have hfrac : sig * D / den ≤ 1 / den :=
      div_le_div_of_nonneg_right (le_of_lt hsigDltOne) hden.le
    have harg : cI * tw ^ 2 * (L : ℝ) = cI * t ^ 2 := by
      calc
        cI * tw ^ 2 * (L : ℝ) = cI * (tw ^ 2 * (L : ℝ)) := by ring
        _ = cI * t ^ 2 := by rw [htw2]
    have hcoef : cI * Real.exp (cI * tw ^ 2 * (L : ℝ)) = EU := by
      change cI * Real.exp (cI * tw ^ 2 * (L : ℝ)) = cI * Real.exp (cI * t ^ 2)
      rw [harg]
    dsimp [cU]
    rw [hcoef]
    have hinv : 1 ≤ 1 / den := (one_le_div₀ hden).2 hdenLeOne
    calc
      1 + EU * (sig * D / den) ≤ 1 + EU * (1 / den) := by
        simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hfrac hEU) 1
      _ ≤ 1 / den + EU / den := by
        rw [mul_one_div]
        simpa only [add_comm] using add_le_add_right hinv (EU / den)
      _ = (1 + EU) / den := by ring
  have hA0le : A0 ≤ (Abar / den) := by
    have hA0eq : A0 = cU * G := by
      dsimp [A0, G, ccr25GaussianFiniteWordOperatorScale]
      ring
    rw [hA0eq]
    have h := mul_le_mul_of_nonneg_right hcUle hGpos.le
    calc
      cU * G ≤ ((1 + EU) / den) * G := by simpa only [mul_comm] using h
      _ = Abar / den := by dsimp [Abar]; ring
  have hA0nonneg : 0 ≤ A0 := by
    rw [show A0 = cU * G by
      dsimp [A0, G, ccr25GaussianFiniteWordOperatorScale]; ring]
    exact mul_nonneg hcUpos hGpos.le
  have hQarg : cQ * tw ^ 2 * (L : ℝ) = cQ * t ^ 2 := by
    calc
      cQ * tw ^ 2 * (L : ℝ) = cQ * (tw ^ 2 * (L : ℝ)) := by ring
      _ = cQ * t ^ 2 := by rw [htw2]
  have hcQeq : cQval = EQ * H := by
    change cQ * Real.exp (cQ * tw ^ 2 * (L : ℝ)) * (p * q) =
      cQ * Real.exp (cQ * t ^ 2) * (p * q)
    rw [hQarg]
  have hcQeq' : cQval = EQ * (p * q) := by simpa only [H] using hcQeq
  have hA0run : (A0 * sig) * cQval ≤ xpos := by
    calc
      (A0 * sig) * cQval = (A0 * sig) * (EQ * H) := by rw [hcQeq]
      _ ≤ ((Abar / den) * sig) * (EQ * H) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA0le hsigmaNonneg)
        exact mul_nonneg (zero_le_one.trans hEQone) hHpos.le
      _ = xpos := by
        dsimp [xpos, y, H, K]
        field_simp [ne_of_gt hden]
  have hsmallRun : (A0 * sig) * cQval < 1 := lt_of_le_of_lt hA0run hxlt
  have hRun := ccr25GaussianFiniteWordRun_fourth_tsum_bound (h := 4) rfl s L lamw β W hWpos
    hpq u v cU cQval left right hcUpos hcQpos hleftpos hrightpos hleftBound hrightBound
    hUbound hQbound hu hv hsigLeOne hsmallRun
  let F : ℕ → ℝ := fun n => ccr25GaussianFiniteWordRun s L lamw β u v n
  have hFnonneg : ∀ n, 0 ≤ F n := by
    intro n
    exact ccr25GaussianFiniteWordRun_nonneg s L lamw β u v hu hv n
  have hFiniteEq :
      (∑ n ∈ Finset.range L, ∑ J ∈ ccr25AdmissibleWords 4 n,
        (∏ j, |replicaPartitionDisorderMoment β (J j)|) *
          ccr25FiniteWordPairing s L lamw β J
            (fun I => hattedReplicaBoundaryVector L I A φ) collisionIndicator) =
        ∑ n ∈ Finset.range L, F n := by
    apply Finset.sum_congr rfl
    intro n hn
    change
      (∑ J ∈ ccr25AdmissibleWords 4 n,
        (∏ j, |replicaPartitionDisorderMoment β (J j)|) *
          ccr25FiniteWordPairing (configBox 4 A L) L lamw β J
            (fun I => hattedReplicaBoundaryVector L I A φ) collisionIndicator) =
        ccr25GaussianFiniteWordRun s L lamw β u v n
    rfl
  have hMomentBound := ccrMomentBoundFour_geometricRunSum β lam lamw hlamw L φ A hφ hA
    left right A0 sig cQval hW F hFnonneg hRun hFiniteEq hlamwL
  have hxden : 0 < 1 - xpos := sub_pos.mpr hxlt
  have hdenCompare : 1 - xpos ≤ 1 - (A0 * sig) * cQval :=
    sub_le_sub_left hA0run 1
  have hdenRun : 0 < 1 - (A0 * sig) * cQval :=
    lt_of_lt_of_le hxden hdenCompare
  have hypos : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg (zero_le_one.trans hKone) hsigmaNonneg) hden.le
  have hyPow : sig ^ 2 / den ≤ y ^ 2 := by
    rw [div_le_iff₀ hden]
    dsimp [y]
    have hbase : sig ^ 2 * den ≤ K ^ 2 * sig ^ 2 := by
      have hkSq : 1 ≤ K ^ 2 := one_le_pow₀ hKone
      calc
        sig ^ 2 * den ≤ sig ^ 2 * K ^ 2 :=
          mul_le_mul_of_nonneg_left (hdenLeOne.trans hkSq) (sq_nonneg sig)
        _ = K ^ 2 * sig ^ 2 := by ring
    have hrhs : (K * sig / den) ^ 2 * den = K ^ 2 * sig ^ 2 / den := by
      rw [div_pow]
      field_simp [ne_of_gt hden]
    rw [hrhs]
    exact (le_div_iff₀ hden).2 hbase
  have hAfirst : A0 * sig ^ 2 ≤ Abar * H * y ^ 2 / (1 - xpos) := by
    have hfirst0 : A0 * sig ^ 2 ≤ Abar * (sig ^ 2 / den) := by
      calc
        A0 * sig ^ 2 ≤ (Abar / den) * sig ^ 2 :=
          mul_le_mul_of_nonneg_right hA0le (sq_nonneg sig)
        _ = Abar * (sig ^ 2 / den) := by ring
    have hdenLeOne' : 1 - xpos ≤ 1 := sub_le_self 1 hxpos
    have hinv : 1 ≤ 1 / (1 - xpos) := (one_le_div₀ hxden).2 hdenLeOne'
    calc
      _ ≤ Abar * (sig ^ 2 / den) := hfirst0
      _ ≤ Abar * y ^ 2 :=
        mul_le_mul_of_nonneg_left hyPow (zero_le_one.trans hAbarone)
      _ ≤ Abar * H * y ^ 2 := by
        have hAY : 0 ≤ Abar * y ^ 2 :=
          mul_nonneg (zero_le_one.trans hAbarone) (sq_nonneg y)
        calc
          Abar * y ^ 2 = (Abar * y ^ 2) * 1 := by ring
          _ ≤ (Abar * y ^ 2) * H := mul_le_mul_of_nonneg_left hHone hAY
          _ = Abar * H * y ^ 2 := by ring
      _ ≤ Abar * H * y ^ 2 / (1 - xpos) := by
        have hAHY : 0 ≤ Abar * H * y ^ 2 :=
          mul_nonneg (mul_nonneg (zero_le_one.trans hAbarone) hHpos.le) (sq_nonneg y)
        calc
          Abar * H * y ^ 2 = (Abar * H * y ^ 2) * 1 := by ring
          _ ≤ (Abar * H * y ^ 2) * (1 / (1 - xpos)) :=
            mul_le_mul_of_nonneg_left hinv hAHY
          _ = Abar * H * y ^ 2 / (1 - xpos) := by
            simp only [div_eq_mul_inv, one_mul]
  have hAsecond : A0 ^ 2 * cQval * sig ^ 2 / (1 - (A0 * sig) * cQval) ≤
      Abar ^ 2 * EQ * H * y ^ 2 / (1 - xpos) := by
    have hA0sq : A0 ^ 2 ≤ (Abar / den) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA0le 2
    have hnum : A0 ^ 2 * cQval * sig ^ 2 ≤
        (Abar / den) ^ 2 * (EQ * H) * sig ^ 2 := by
      rw [hcQeq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA0sq
          (mul_nonneg (zero_le_one.trans hEQone) hHpos.le)) (sq_nonneg sig)
    have hnum' : A0 ^ 2 * cQval * sig ^ 2 ≤
        Abar ^ 2 * EQ * H * sig ^ 2 / den ^ 2 := by
      calc
        _ ≤ (Abar / den) ^ 2 * (EQ * H) * sig ^ 2 := hnum
        _ = Abar ^ 2 * EQ * H * sig ^ 2 / den ^ 2 := by
          field_simp [ne_of_gt hden]
    have hdenRel : 1 - xpos ≤ 1 - (A0 * sig) * cQval := sub_le_sub_left hA0run 1
    have hnumNonneg : 0 ≤ Abar ^ 2 * EQ * H * sig ^ 2 / den ^ 2 := by positivity
    calc
      _ ≤ (Abar ^ 2 * EQ * H * sig ^ 2 / den ^ 2) /
          (1 - (A0 * sig) * cQval) :=
            div_le_div_of_nonneg_right hnum' (le_of_lt hdenRun)
      _ ≤ (Abar ^ 2 * EQ * H * sig ^ 2 / den ^ 2) / (1 - xpos) :=
        div_le_div_of_nonneg_left hnumNonneg hxden hdenRel
      _ = Abar ^ 2 * EQ * (H * sig ^ 2 / den ^ 2) / (1 - xpos) := by ring
      _ ≤ Abar ^ 2 * EQ * H * y ^ 2 / (1 - xpos) := by
        apply div_le_div_of_nonneg_right _ hxden.le
        have hcomp : H * sig ^ 2 / den ^ 2 ≤ H * y ^ 2 := by
          have hkSq : 1 ≤ K ^ 2 := one_le_pow₀ hKone
          have hbase : sig ^ 2 / den ^ 2 ≤ K ^ 2 * (sig ^ 2 / den ^ 2) :=
            by
              simpa only [one_mul] using
                (mul_le_mul_of_nonneg_right hkSq
                  (div_nonneg (sq_nonneg sig) (sq_nonneg den)))
          have hySq : y ^ 2 = K ^ 2 * (sig ^ 2 / den ^ 2) := by
            dsimp [y]
            rw [div_pow]
            field_simp [ne_of_gt hden]
          calc
            H * sig ^ 2 / den ^ 2 = H * (sig ^ 2 / den ^ 2) := by ring
            _ ≤ H * (K ^ 2 * (sig ^ 2 / den ^ 2)) :=
              mul_le_mul_of_nonneg_left hbase hHpos.le
            _ = H * y ^ 2 := by rw [← hySq]
        calc
          _ = Abar ^ 2 * EQ * (H * sig ^ 2 / den ^ 2) := by ring
          _ ≤ Abar ^ 2 * EQ * (H * y ^ 2) :=
            mul_le_mul_of_nonneg_left hcomp
              (mul_nonneg (sq_nonneg Abar) (zero_le_one.trans hEQone))
          _ = Abar ^ 2 * EQ * H * y ^ 2 := by ring
  exact ccrMomentBound_four_profile_bound cB hcB cI cQ cColl hcColl t ht hEQone hAbarone lam β L p
      q φ A hφ hLpos htw2 hp1 hq1 hHpos hleftpos hrightpos hMomentBound hxden hAfirst hAsecond

/-- The fourth-order word-run expansion implies the CSZ25 fourth-moment bound. -/
theorem ccrMomentBound_four_of_wordRuns (hW : WordRunsBound 4) : CCRMomentBound 4 := by
  classical
  obtain ⟨cB, hcB, hBop⟩ := finiteLpNorm_hattedReplicaBoundaryVector_le 4 (by omega)
  obtain ⟨cI, hcI, hIop⟩ := finiteLpNorm_weighted_hattedInteractingReplicaKernelAbs_le 4 (by omega)
  obtain ⟨cQ, hcQ, hQop⟩ := finiteLpNorm_weighted_hattedFreeReplicaKernel_le 4 (by omega)
  obtain ⟨σm, hσm, hMoments⟩ := abs_replicaPartitionDisorderMoment_le_sigmaSq 4
  obtain ⟨cColl, hcColl, hColl⟩ := finiteLpNorm_weight_mul_collisionIndicator_le
  let Bgauss : ℝ := (max 1 (ccr25GaussianMomentUniformConstant 4)) ^ 4 * (2 ^ 16 : ℝ)
  have hBgauss : 1 ≤ Bgauss := by
    dsimp [Bgauss]
    have h1 : 1 ≤ max 1 (ccr25GaussianMomentUniformConstant 4) := le_max_left _ _
    have hpow : 1 ≤ (max 1 (ccr25GaussianMomentUniformConstant 4)) ^ 4 :=
      one_le_pow₀ h1
    exact one_le_mul_of_one_le_of_one_le hpow (by norm_num)
  intro t ht
  let EU : ℝ := cI * Real.exp (cI * t ^ 2)
  let EQ : ℝ := cQ * Real.exp (cQ * t ^ 2)
  let Abar : ℝ := Bgauss * (1 + EU)
  let K : ℝ := Abar * EQ
  let σ₀ : ℝ := min σm 1
  let Cbase : ℝ := cB * Real.exp (cB * t ^ 2) * cColl ^ 3 *
    (Abar + Abar ^ 2 * EQ)
  have hEU : 0 ≤ EU := by dsimp [EU]; positivity
  have hEQone : 1 ≤ EQ := by
    dsimp [EQ]
    have hcQ1 : 1 ≤ cQ := hcQ
    have hexp : 1 ≤ Real.exp (cQ * t ^ 2) := by
      apply Real.one_le_exp_iff.mpr
      positivity
    exact one_le_mul_of_one_le_of_one_le hcQ1 hexp
  have hAbarone : 1 ≤ Abar := by
    dsimp [Abar]
    have hsum : 1 ≤ 1 + EU := by
      calc
        1 = 0 + 1 := by ring
        _ ≤ EU + 1 := add_le_add_left hEU 1
        _ = 1 + EU := by ring
    exact one_le_mul_of_one_le_of_one_le hBgauss hsum
  have hKone : 1 ≤ K := by
    dsimp [K]
    exact one_le_mul_of_one_le_of_one_le hAbarone hEQone
  have hσ₀pos : 0 < σ₀ := lt_min hσm (by norm_num)
  have hCbasepos : 0 < Cbase := by
    dsimp [Cbase]
    have hcBpos : 0 < cB := lt_of_lt_of_le (by norm_num) hcB
    have hcCollpos : 0 < cColl := lt_of_lt_of_le (by norm_num) hcColl
    positivity
  refine ⟨σ₀, K, hσ₀pos, lt_of_lt_of_le (by norm_num) hKone, ?_⟩
  intro lam hlam
  let C : ℝ := Real.exp lam * Cbase
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro β hβ L htL hσD p q hpq hsmall φ A hφ hA
  let sig : ℝ := Polymer.sigmaSq β
  let D : ℝ := dampedOverlap (lam / L) L
  let den : ℝ := 1 - sig * D
  let tw : ℝ := t / Real.sqrt L
  let lamw : ℝ := lam / L
  let H : ℝ := p * q
  let y : ℝ := K * sig / den
  let xpos : ℝ := H * y
  obtain ⟨hLpos, htwpos, htwLeOne, htw2⟩ :=
    ccrMomentBoundFour_timeScale t (L : ℝ) ht (by exact_mod_cast htL)
  have hsigmaNonneg : 0 ≤ sig := by
    dsimp [sig]
    exact sigmaSq_nonneg β
  have hsigLeMom : sig ≤ σm := by
    dsimp [sig]
    exact hβ.trans (min_le_left _ _)
  have hsigLeOne : sig ≤ 1 := by
    dsimp [sig]
    exact hβ.trans (min_le_right _ _)
  have hMom : ∀ I : ReplicaPartition 4, I ≠ ⊥ →
      |replicaPartitionDisorderMoment β I| ≤ sig := by
    intro I hI'
    exact hMoments β hsigLeMom I hI'
  have hDnonneg : 0 ≤ D := by
    dsimp [D, dampedOverlap]
    apply Finset.sum_nonneg
    intro n hn
    exact mul_nonneg (Real.exp_nonneg _) (srwKernel_nonneg (2 * n) 0)
  have hsigD : 0 ≤ sig * D := mul_nonneg hsigmaNonneg hDnonneg
  have hden : 0 < den := by
    dsimp [den, sig, D]
    exact sub_pos.mpr hσD
  have hdenLeOne : den ≤ 1 := by
    dsimp [den]
    exact sub_le_self 1 hsigD
  have hsigDltOne : sig * D < 1 := by
    have hd : 0 < 1 - sig * D := by simpa only [den] using hden
    exact (sub_pos.mp hd)
  obtain ⟨hp1, hq1, hpqFormula, hpOver, hHone⟩ :=
    ccrMomentBoundFour_holderAlgebra hpq
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hHone
  obtain ⟨hlamw, hlamwL⟩ :=
    ccrMomentBoundFour_lambdaScale lam (L : ℝ) hlam hLpos
  have hxpos : 0 ≤ xpos := by
    dsimp [xpos, H]
    exact mul_nonneg (mul_nonneg (le_of_lt (lt_trans zero_lt_one hp1))
        (le_of_lt (lt_trans zero_lt_one hq1)))
      (div_nonneg (mul_nonneg (zero_le_one.trans hKone) hsigmaNonneg) hden.le)
  have hxlt : xpos < 1 := by
    dsimp [xpos, y, H]
    simpa only [mul_assoc] using hsmall
  let s : Finset (LatticeConfiguration 4) := configBox 4 A L
  let W : LatticeConfiguration 4 → ℝ := replicaExponentialWeight tw
  let u : ReplicaPartition 4 → LatticeConfiguration 4 → ℝ :=
    fun I x => hattedReplicaBoundaryVector L I A φ x
  let v : ReplicaPartition 4 → LatticeConfiguration 4 → ℝ := fun I => collisionIndicator I
  let cU : ℝ := 1 + cI * Real.exp (cI * tw ^ 2 * (L : ℝ)) *
    (sig * D / den)
  let cQval : ℝ := cQ * Real.exp (cQ * tw ^ 2 * (L : ℝ)) * (p * q)
  let left : ℝ := cB * Real.exp (cB * tw ^ 2 * (L : ℝ)) * q *
    (∑ z ∈ A, φ z * Real.exp (tw * ‖siteToPlane z‖)) *
    finiteLpNorm A p (fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) ^ 3
  let right : ℝ := (cColl / tw ^ 2) ^ ((3 : ℝ) / q)
  let G : ℝ := (max 1 (ccr25GaussianMomentUniformConstant 4)) ^ 4 * (2 ^ 16 : ℝ)
  let A0 : ℝ := ccr25GaussianFiniteWordOperatorScale 4 cU
  have hG : G = Bgauss := by rfl
  have hGpos : 0 < G := lt_of_lt_of_le (by norm_num) hBgauss
  have hcUpos : 0 ≤ cU := by dsimp [cU]; positivity
  have hcQpos : 0 ≤ cQval := by dsimp [cQval]; positivity
  have hleftpos : 0 ≤ left := by
    have hsum : 0 ≤ ∑ z ∈ A, φ z * Real.exp (tw * ‖siteToPlane z‖) := by
      apply Finset.sum_nonneg
      intro z hz
      exact mul_nonneg (hφ z) (Real.exp_nonneg _)
    have hnorm : 0 ≤ finiteLpNorm A p
        (fun z => φ z * Real.exp (tw * ‖siteToPlane z‖)) :=
      finiteLpNorm_nonneg A p _
    dsimp [left]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (zero_le_one.trans hcB) (Real.exp_nonneg _)) (le_of_lt (lt_trans zero_lt_one hq1))) hsum)
      (pow_nonneg hnorm 3)
  have hrightpos : 0 ≤ right := by
    dsimp [right]
    positivity
  have hWpos : ∀ x ∈ s, 0 < W x := by
    intro x hx
    exact replicaExponentialWeight_pos tw x
  have hleftBound : ∀ I : ReplicaPartition 4, I ≠ ⊥ →
      finiteLpNorm s p (fun x => u I x / W x) ≤ left := by
    intro I hI'
    have h := ccrMomentBoundFour_boundaryApplication hBop tw (le_of_lt htwpos)
      L p q hp1 A φ hφ s I hI' hpOver
    simpa only [u, W, left] using h
  have hrightBound : ∀ I : ReplicaPartition 4, I ≠ ⊥ →
      finiteLpNorm s q (fun x => W x * v I x) ≤ right := by
    intro I hI'
    have h := ccrMomentBoundFour_collisionApplication hColl tw htwpos htwLeOne q
      (le_of_lt hq1) s I hI'
    simpa only [W, v, right] using h
  have hu : ∀ I x, 0 ≤ u I x := by
    intro I x
    exact hattedReplicaBoundaryVector_nonneg L I A φ (fun z hz => hφ z) x
  have hv : ∀ I x, 0 ≤ v I x := by
    intro I x
    by_cases hcoll : IsCollisionConfiguration I x
    · simp only [v, collisionIndicator, hcoll]
      norm_num
    · simp only [v, collisionIndicator, hcoll]
      norm_num
  have hUbound : ∀ I : ReplicaPartition 4, I ≠ ⊥ → ∀ f : LatticeConfiguration 4 → ℝ,
      finiteLpNorm s q
        (finiteKernelApply s
          (weightedKernel W (ccr25LabelKernel L lamw β (.interacting I))) f) ≤
        cU * finiteLpNorm s q f := by
    intro I hI' f
    have h := ccrMomentBoundFour_interactingApplication hIop tw (le_of_lt htwpos)
      L lamw β hlamw hMom hσD q hq1 s I hI' f
    simpa only [W, cU, sig, D, den, ccr25LabelKernel] using h
  have hQbound : ∀ I J : ReplicaPartition 4, I ≠ ⊥ → J ≠ ⊥ → I ≠ J →
      ∀ f : LatticeConfiguration 4 → ℝ,
        finiteLpNorm s q
          (finiteKernelApply s
            (weightedKernel W (ccr25LabelKernel L lamw β (.free I J))) f) ≤
          cQval * finiteLpNorm s q f := by
    intro I J hI' hJ' hIJ f
    have h := ccrMomentBoundFour_freeApplication hQop lamw β tw (le_of_lt htwpos)
      L q p hq1 hpqFormula s I J hI' hJ' hIJ f
    simpa only [W, cQval, ccr25LabelKernel] using h
  exact ccrMomentBound_four_word_run_assembly hW cB hcB cI hcI cQ hcQ cColl hcColl t ht hEU hEQone
      hAbarone hKone lam β L hσD p q hpq φ A hφ hA hLpos htw2 hsigmaNonneg hsigLeOne hden hdenLeOne
      hsigDltOne hp1 hq1 hHone hHpos hlamw hlamwL hxpos hxlt hGpos hcUpos hcQpos hleftpos hrightpos
      hWpos hleftBound hrightBound hu hv hUbound hQbound

end Critical2DKPZ.MomentBounds

end
