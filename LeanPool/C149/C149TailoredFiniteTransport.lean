/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredNativeSum
public import LeanPool.C149.C149GeneralProfileAttainment

/-!
Transport of feasible inputs, finite spectra and native interval values under index
equivalence.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.TailoredFiniteTransport
open C003B.BlockGap C149.GeneralRateProfile C149.NativeSumTransport
open C149.DRE41.SortedOutputLog
variable {H K : Type*} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

lemma feasible_reindex (e : H ≃ K) (tau C : Matrix H H ℂ) (alpha beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (A : Feasible tau alpha beta xi C F0 F1 g0 g1) :
    Feasible (Matrix.reindex e e tau) alpha beta xi (Matrix.reindex e e C)
      (reindexUnitary e F0) (reindexUnitary e F1) (g0 ∘ e.symm) (g1 ∘ e.symm) := by
  let phi := Matrix.reindexAlgEquiv ℂ ℂ e
  have hm (A B : Matrix H H ℂ) : Matrix.reindex e e A*Matrix.reindex e e B=
      Matrix.reindex e e (A*B) := (phi.map_mul A B).symm
  have hs : Matrix.reindex e e tau-Matrix.reindex e e C=Matrix.reindex e e (tau-C) :=
    (phi.map_sub tau C).symm
  refine ⟨A.c0_pos.submatrix e.symm,?_,(fun i => A.gamma0_nonneg _),
    (fun i => A.gamma1_nonneg _),(fun i => A.gamma0_cap _),(fun i => A.gamma1_cap _),?_,?_⟩
  · rw [hs]; exact A.c1_pos.submatrix e.symm
  · rw [rateMatrix_reindex,rateMatrix_reindex,hm,hm,A.compatible]
    exact phi.map_zero
  · rw [hs,rateMatrix_reindex,rateMatrix_reindex,hm,hm,rTr_reindex,rTr_reindex]
    exact A.budget

lemma rateValues_reindex (e : H ≃ K) (tau : Matrix H H ℂ) (c alpha beta xi y : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hy : y ∈ rateValues tau c alpha beta xi) :
    y∈rateValues (Matrix.reindex e e tau) c alpha beta xi := by
  obtain ⟨C,F0,F1,g0,g1,hF,he⟩ := hy
  refine ⟨Matrix.reindex e e C,reindexUnitary e F0,reindexUnitary e F1,
    g0 ∘ e.symm,g1 ∘ e.symm,feasible_reindex e tau C alpha beta xi F0 F1 g0 g1 hF,?_⟩
  rw [show Matrix.reindex e e tau-Matrix.reindex e e C=Matrix.reindex e e (tau-C) from
    ((Matrix.reindexAlgEquiv ℂ ℂ e).map_sub tau C).symm,
    physicalRateOutput_reindex e C (tau-C) c beta hc hc1]
  exact he

omit [Fintype H] [Fintype K] in
lemma interval_reindex (e : H ≃ K) (tau : Matrix H H ℂ) (lo hi : ℝ)
    (hlo : lo • (1 : Matrix H H ℂ) ≤ tau) (hhi : tau ≤ hi • (1 : Matrix H H ℂ)) :
    lo • (1 : Matrix K K ℂ)≤Matrix.reindex e e tau ∧
      Matrix.reindex e e tau≤hi • (1 : Matrix K K ℂ) := by
  have he (r : ℝ) : Matrix.reindex e e (r • (1 : Matrix H H ℂ))=r • (1 : Matrix K K ℂ) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.reindex_apply,hij,e.symm.injective.eq_iff]
  constructor
  · apply Matrix.le_iff.mpr
    have hp := (Matrix.le_iff.mp hlo).submatrix e.symm
    change (Matrix.reindex e e (tau-lo • (1 : Matrix H H ℂ))).PosSemidef at hp
    have hh : Matrix.reindex e e (tau-lo • (1 : Matrix H H ℂ))=
        Matrix.reindex e e tau-lo • (1 : Matrix K K ℂ) := by
      change Matrix.reindex e e tau-Matrix.reindex e e (lo • (1 : Matrix H H ℂ))=_
      rw [he]
    rwa [hh] at hp
  · apply Matrix.le_iff.mpr
    have hp := (Matrix.le_iff.mp hhi).submatrix e.symm
    change (Matrix.reindex e e (hi • (1 : Matrix H H ℂ)-tau)).PosSemidef at hp
    have hh : Matrix.reindex e e (hi • (1 : Matrix H H ℂ)-tau)=
        hi • (1 : Matrix K K ℂ)-Matrix.reindex e e tau := by
      change Matrix.reindex e e (hi • (1 : Matrix H H ℂ))-Matrix.reindex e e tau=_
      rw [he]
    rwa [hh] at hp

/-- Index normalization changes neither the actual helper spectrum bounds nor
its native achievable value. -/
theorem finite_package [Nonempty H] (tau : Matrix H H ℂ) (p q c alpha beta xi y scale : ℝ)
    (htau : tau.PosDef) (htrace : trace tau = 1) (hs : 0 < scale)
    (hlo : (q * scale) • (1 : Matrix H H ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix H H ℂ))
    (hc : 0 ≤ c) (hc1 : c < 1) (hy : y ∈ rateValues tau c alpha beta xi) :
    ∃ n : ℕ, 0<n ∧ ∃ tau' : Matrix (Fin n) (Fin n) ℂ,
      tau'.PosDef ∧ trace tau'=1 ∧ ∃ scale' : ℝ, 0<scale' ∧
      (q*scale') • (1 : Matrix (Fin n) (Fin n) ℂ)≤tau' ∧
      tau'≤(p*scale') • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      y∈rateValues tau' c alpha beta xi := by
  let e := Fintype.equivFin H
  have hi := interval_reindex e tau (q*scale) (p*scale) hlo hhi
  refine ⟨Fintype.card H,Fintype.card_pos,Matrix.reindex e e tau,
    htau.submatrix e.symm.injective,?_,scale,hs,hi.1,hi.2,
    rateValues_reindex e tau c alpha beta xi y hc hc1 hy⟩
  rw [C149.DRE26SpectralTransport.trace_reindex,htrace]

end C149.TailoredFiniteTransport
