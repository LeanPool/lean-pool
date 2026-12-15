/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.FixedPoint.Weighted.CanonicalGauge
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Schwarz.Basic
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.MixedMap.Basic

/-!
# Gauge rigidity for finite matrix families

An invertible gauge sends a modulus-one eigenvector of a mixed Kraus map to an eigenvector of
the gauged map. Weighted Kadison--Schwarz equality gives intertwining relations for the gauged
matrix families. The normal-tensor case is the equality argument in the proof of Lemma A.2
of Cirac, Pérez-García, Schuch, and Verstraete (arXiv:1606.00608v4, equations (A.5)–(A.6)).
Here the argument is adapted to finite matrix families through a block Kraus map. The resulting
intertwining also produces fixed points by matrix congruence.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator MatrixOrder ComplexOrder BigOperators

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace Kraus

variable {ι : Type*} [Fintype ι] {D D₁ D₂ : ℕ}

/-- Gauge a finite square matrix family by `S`.

The corresponding MPS notation is `Kraus.gaugeTensor`. -/
noncomputable def gaugeFamily (S : Matrix (Fin D) (Fin D) ℂ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) : ι → Matrix (Fin D) (Fin D) ℂ :=
  fun i ↦ S⁻¹ * A i * S

/-- Apply the two gauges to a rectangular matrix.

The corresponding MPS notation is `Kraus.gaugeEigenvector`. -/
noncomputable def gaugeMixedEigenvector
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) : Matrix (Fin D₁) (Fin D₂) ℂ :=
  SA⁻¹ * X * (SBᴴ)⁻¹

omit [Fintype ι] in
@[simp]
theorem gaugeFamily_apply (S : Matrix (Fin D) (Fin D) ℂ)
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (i : ι) :
    gaugeFamily S A i = S⁻¹ * A i * S :=
  rfl

@[simp]
theorem gaugeMixedEigenvector_eq
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) :
    gaugeMixedEigenvector SA SB X = SA⁻¹ * X * (SBᴴ)⁻¹ :=
  rfl

private lemma gaugeMixedEigenvector_ne_zero
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (hSA : IsUnit SA.det) (hSB : IsUnit (SBᴴ).det)
    (hX : X ≠ 0) : gaugeMixedEigenvector SA SB X ≠ 0 := by
  intro hz
  apply hX
  have hrecover : SA * gaugeMixedEigenvector SA SB X * SBᴴ = X := by
    simp only [gaugeMixedEigenvector, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hSA, Matrix.nonsing_inv_mul _ hSB, Matrix.mul_one]
  rw [← hrecover, hz, Matrix.mul_zero, Matrix.zero_mul]

/-- A modulus-one mixed-map eigenvector yields intertwining relations after canonical gauges.

This is the finite-family form of `Kraus.gauged_intertwining_core`. Its mixed-map
intertwining step adapts the proof of Lemma A.2 of arXiv:1606.00608v4. -/
theorem gauged_intertwining_of_mixedMapLM_eigenvector
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (SA : Matrix (Fin D₁) (Fin D₁) ℂ) (SB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (ρA : Matrix (Fin D₁) (Fin D₁) ℂ) (ρB : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hSA_det : SA.det ≠ 0) (hSB_det : SB.det ≠ 0)
    (hSA_mul : SA * SAᴴ = ρA) (hSB_mul : SB * SBᴴ = ρB)
    (hρA_fix : mapLM A ρA = ρA)
    (hρB_fix : mapLM B ρB = ρB)
    (hA_tp : IsTP A)
    (hB_tp : IsTP B)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hFX : mixedMapLM A B X = μ • X)
    (hμ : ‖μ‖ = 1) (hX : X ≠ 0) :
    IsUnital (gaugeFamily SA A) ∧
      IsUnital (gaugeFamily SB B) ∧
      gaugeMixedEigenvector SA SB X ≠ 0 ∧
      (∀ i : ι,
        gaugeMixedEigenvector SA SB X * (gaugeFamily SB B i)ᴴ =
          μ • ((gaugeFamily SA A i)ᴴ * gaugeMixedEigenvector SA SB X)) ∧
      (∀ i : ι,
        gaugeFamily SA A i * gaugeMixedEigenvector SA SB X =
          μ • gaugeMixedEigenvector SA SB X * gaugeFamily SB B i) := by
  classical
  change (∑ i : ι, (A i)ᴴ * A i) = 1 at hA_tp
  change (∑ i : ι, (B i)ᴴ * B i) = 1 at hB_tp
  have hSA_u : IsUnit SA.det := Ne.isUnit hSA_det
  have hSB_u : IsUnit SB.det := Ne.isUnit hSB_det
  have hSAh_u : IsUnit (SAᴴ).det := by simpa [Matrix.det_conjTranspose] using hSA_u.star
  have hSBh_u : IsUnit (SBᴴ).det := by simpa [Matrix.det_conjTranspose] using hSB_u.star
  let A' : ι → Matrix (Fin D₁) (Fin D₁) ℂ := gaugeFamily SA A
  let B' : ι → Matrix (Fin D₂) (Fin D₂) ℂ := gaugeFamily SB B
  let X' : Matrix (Fin D₁) (Fin D₂) ℂ := gaugeMixedEigenvector SA SB X
  have hA'unital : ∑ i : ι, A' i * (A' i)ᴴ = 1 := by
    simpa [A', gaugeFamily] using
      gauged_unital A SA ρA hSA_det hSA_mul (by simpa only [mapLM_apply] using hρA_fix)
  have hB'unital : ∑ i : ι, B' i * (B' i)ᴴ = 1 := by
    simpa [B', gaugeFamily] using
      gauged_unital B SB ρB hSB_det hSB_mul (by simpa only [mapLM_apply] using hρB_fix)
  have hX'ne : X' ≠ 0 := gaugeMixedEigenvector_ne_zero SA SB X hSA_u hSBh_u hX
  have hFXsum := hFX
  rw [mixedMapLM_apply] at hFXsum
  have hFX' : ∑ i : ι, A' i * X' * (B' i)ᴴ = μ • X' := by
    have hterm :
        ∀ i : ι,
          A' i * X' * (B' i)ᴴ = SA⁻¹ * (A i * X * (B i)ᴴ) * (SBᴴ)⁻¹ := by
      intro i
      have hBstar : (B' i)ᴴ = SBᴴ * (B i)ᴴ * (SBᴴ)⁻¹ := by
        change (SB⁻¹ * B i * SB)ᴴ = SBᴴ * (B i)ᴴ * (SBᴴ)⁻¹
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
          Matrix.mul_assoc]
      calc
        A' i * X' * (B' i)ᴴ
            = (SA⁻¹ * A i * SA) * (SA⁻¹ * X * (SBᴴ)⁻¹) *
                (SBᴴ * (B i)ᴴ * (SBᴴ)⁻¹) := by
                simp only [A', gaugeFamily, X', gaugeMixedEigenvector, hBstar]
        _ = SA⁻¹ * (A i * X * (B i)ᴴ) * (SBᴴ)⁻¹ := by
            simp only [Matrix.mul_assoc]
            rw [Matrix.mul_nonsing_inv_cancel_left _ _ hSA_u,
              Matrix.nonsing_inv_mul_cancel_left _ _ hSBh_u]
    simp_rw [hterm]
    simp_rw [← Matrix.sum_mul (s := (Finset.univ : Finset (ι)))
      (f := fun i : ι => SA⁻¹ * (A i * X * (B i)ᴴ)) (M := (SBᴴ)⁻¹)]
    simp_rw [← Matrix.mul_sum (s := (Finset.univ : Finset (ι)))
      (f := fun i : ι => A i * X * (B i)ᴴ) (M := SA⁻¹)]
    rw [hFXsum]
    have h1 : SA⁻¹ * (μ • X) = μ • (SA⁻¹ * X) := by
      simp only [Matrix.mul_smul]
    rw [h1]
    have h2 : (μ • (SA⁻¹ * X)) * (SBᴴ)⁻¹ = μ • ((SA⁻¹ * X) * (SBᴴ)⁻¹) := by
      simp only [Matrix.smul_mul]
    rw [h2]
    simp only [X', gaugeMixedEigenvector]
  let K : ι → Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) ℂ :=
    fun i => Matrix.fromBlocks (A' i) 0 0 (B' i)
  let M : Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) ℂ :=
    Matrix.fromBlocks 0 X' 0 0
  have hK_unital : IsUnital K := by
    change (∑ i, K i * (K i)ᴴ) = 1
    have hsum : ∑ i : ι, K i * (K i)ᴴ =
        Matrix.fromBlocks (∑ i, A' i * (A' i)ᴴ) 0 0 (∑ i, B' i * (B' i)ᴴ) := by
      ext a b
      rcases a with (a | a) <;> rcases b with (b | b) <;>
        simp [K, Matrix.sum_apply, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_conjTranspose]
    simp [hsum, hA'unital, hB'unital]
  have hEigM : map K M = μ • M := by
    have hmap : map K M =
        Matrix.fromBlocks 0 (∑ i : ι, A' i * X' * (B' i)ᴴ) 0 0 := by
      ext a b
      rcases a with (a | a) <;> rcases b with (b | b) <;>
        simp [Kraus.map, K, M, Matrix.sum_apply, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_conjTranspose]
    rw [hmap, hFX']
    change Matrix.fromBlocks 0 (μ • X') 0 0 = μ • Matrix.fromBlocks 0 X' 0 0
    simpa [zero_smul] using
      (Matrix.fromBlocks_smul μ
        (0 : Matrix (Fin D₁) (Fin D₁) ℂ) X'
        (0 : Matrix (Fin D₂) (Fin D₁) ℂ)
        (0 : Matrix (Fin D₂) (Fin D₂) ℂ)).symm
  let rhoT : Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) ℂ :=
    Matrix.fromBlocks (SAᴴ * SA) 0 0 (SBᴴ * SB)
  have hrhoT_pd : rhoT.PosDef := by
    let Sblock : Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) ℂ :=
      Matrix.fromBlocks SA 0 0 SB
    have hSblock_unit : IsUnit Sblock := by
      refine (isUnit_iff_exists_inv).2 ?_
      refine ⟨Matrix.fromBlocks SA⁻¹ 0 0 SB⁻¹, ?_⟩
      simp [Sblock, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hSA_u,
        Matrix.mul_nonsing_inv _ hSB_u]
    have hrhoT_strict : IsStrictlyPositive rhoT := by
      refine (CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self).2 ?_
      refine ⟨Sblock, hSblock_unit, ?_⟩
      simp [rhoT, Sblock, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
    exact Matrix.isStrictlyPositive_iff_posDef.mp hrhoT_strict
  have hrhoT_fix : adjointMap K rhoT = rhoT := by
    have hAblock : ∑ i : ι, (A' i)ᴴ * (SAᴴ * SA) * (A' i) = SAᴴ * SA := by
      have hterm :
          ∀ i : ι,
            (A' i)ᴴ * (SAᴴ * SA) * (A' i) = SAᴴ * ((A i)ᴴ * A i) * SA := by
        intro i
        calc
          (A' i)ᴴ * (SAᴴ * SA) * (A' i)
              = (SAᴴ * (A i)ᴴ * (SAᴴ)⁻¹) * (SAᴴ * SA) * (SA⁻¹ * A i * SA) := by
                  change
                    (SA⁻¹ * A i * SA)ᴴ * (SAᴴ * SA) * (SA⁻¹ * A i * SA) =
                      (SAᴴ * (A i)ᴴ * (SAᴴ)⁻¹) * (SAᴴ * SA) * (SA⁻¹ * A i * SA)
                  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
                    Matrix.mul_assoc]
          _ = SAᴴ * ((A i)ᴴ * A i) * SA := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.nonsing_inv_mul_cancel_left _ _ hSAh_u,
                Matrix.mul_nonsing_inv_cancel_left _ _ hSA_u]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hA_tp, Matrix.mul_one]
    have hBblock : ∑ i : ι, (B' i)ᴴ * (SBᴴ * SB) * (B' i) = SBᴴ * SB := by
      have hterm :
          ∀ i : ι,
            (B' i)ᴴ * (SBᴴ * SB) * (B' i) = SBᴴ * ((B i)ᴴ * B i) * SB := by
        intro i
        calc
          (B' i)ᴴ * (SBᴴ * SB) * (B' i)
              = (SBᴴ * (B i)ᴴ * (SBᴴ)⁻¹) * (SBᴴ * SB) * (SB⁻¹ * B i * SB) := by
                  change
                    (SB⁻¹ * B i * SB)ᴴ * (SBᴴ * SB) * (SB⁻¹ * B i * SB) =
                      (SBᴴ * (B i)ᴴ * (SBᴴ)⁻¹) * (SBᴴ * SB) * (SB⁻¹ * B i * SB)
                  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
                    Matrix.mul_assoc]
          _ = SBᴴ * ((B i)ᴴ * B i) * SB := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.nonsing_inv_mul_cancel_left _ _ hSBh_u,
                Matrix.mul_nonsing_inv_cancel_left _ _ hSB_u]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hB_tp, Matrix.mul_one]
    have hAdj : adjointMap K rhoT =
        Matrix.fromBlocks (∑ i, (A' i)ᴴ * (SAᴴ * SA) * (A' i)) 0 0
          (∑ i, (B' i)ᴴ * (SBᴴ * SB) * (B' i)) := by
      ext a b
      rcases a with (a | a) <;> rcases b with (b | b) <;>
        simp [Kraus.adjointMap, K, rhoT, Matrix.sum_apply, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_conjTranspose]
    rw [hAdj, hAblock, hBblock]
  have hKS_M : map K (Mᴴ * M) = (map K M)ᴴ * map K M :=
    ks_equality_of_peripheral_eigenvector_of_fixedPoint
      K hK_unital hrhoT_pd hrhoT_fix M μ hEigM hμ
  have hComm_M : ∀ i : ι, M * (K i)ᴴ = (K i)ᴴ * map K M :=
    kraus_commute_of_ks_equality K hK_unital M hKS_M
  have hInter1 : ∀ k : ι, X' * (B' k)ᴴ = μ • ((A' k)ᴴ * X') := by
    intro k
    have h' : M * (K k)ᴴ = (K k)ᴴ * (μ • M) := by
      rw [hComm_M k, hEigM]
    have hL : M * (K k)ᴴ = Matrix.fromBlocks 0 (X' * (B' k)ᴴ) 0 0 := by
      simp [M, K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
    have hR : (K k)ᴴ * (μ • M) = Matrix.fromBlocks 0 (μ • ((A' k)ᴴ * X')) 0 0 := by
      simp [M, K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_smul]
    have h_eq := hL ▸ hR ▸ h'
    exact (Matrix.fromBlocks_inj.1 h_eq).2.1
  have hμ_conj : ‖(starRingEnd ℂ) μ‖ = 1 := by
    simpa [Complex.norm_conj] using hμ
  have hEigMstar : map K Mᴴ = (starRingEnd ℂ μ) • Mᴴ := by
    calc
      map K Mᴴ = (map K M)ᴴ := by
        simpa using (map_conjTranspose (K := K) M).symm
      _ = (μ • M)ᴴ := by rw [hEigM]
      _ = (starRingEnd ℂ μ) • Mᴴ := by
        simp only [Matrix.conjTranspose_smul, starRingEnd_apply]
  have hKS_Ms : map K (Mᴴᴴ * Mᴴ) = (map K Mᴴ)ᴴ * map K Mᴴ :=
    ks_equality_of_peripheral_eigenvector_of_fixedPoint
      K hK_unital hrhoT_pd hrhoT_fix Mᴴ (starRingEnd ℂ μ) hEigMstar hμ_conj
  have hComm_Ms : ∀ i : ι, Mᴴ * (K i)ᴴ = (K i)ᴴ * map K Mᴴ :=
    kraus_commute_of_ks_equality K hK_unital Mᴴ hKS_Ms
  have hInter2h :
      ∀ k : ι, X'ᴴ * (A' k)ᴴ = (starRingEnd ℂ μ) • ((B' k)ᴴ * X'ᴴ) := by
    intro k
    have h' : Mᴴ * (K k)ᴴ = (K k)ᴴ * ((starRingEnd ℂ μ) • Mᴴ) := by
      rw [hComm_Ms k, hEigMstar]
    have hL : Mᴴ * (K k)ᴴ = Matrix.fromBlocks 0 0 (X'ᴴ * (A' k)ᴴ) 0 := by
      simp [M, K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
    have hR :
        (K k)ᴴ * ((starRingEnd ℂ μ) • Mᴴ) =
          Matrix.fromBlocks 0 0 ((starRingEnd ℂ μ) • ((B' k)ᴴ * X'ᴴ)) 0 := by
      simp [M, K, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_smul]
    have h_eq := hL ▸ hR ▸ h'
    exact (Matrix.fromBlocks_inj.1 h_eq).2.2.1
  have hInter2 : ∀ k : ι, A' k * X' = μ • X' * B' k := by
    intro k
    have h22 := congrArg Matrix.conjTranspose (hInter2h k)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, starRingEnd_apply, star_star] at h22
    simpa [smul_mul_assoc] using h22
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [IsUnital] using hA'unital
  · simpa only [IsUnital] using hB'unital
  · simpa [X', gaugeMixedEigenvector] using hX'ne
  · intro i
    simpa [A', B', X', gaugeFamily, gaugeMixedEigenvector] using hInter1 i
  · intro i
    simpa [A', B', X', gaugeFamily, gaugeMixedEigenvector] using hInter2 i

/-- If `A i * X = μ • X * B i` and `B` is unital, then `X * Xᴴ` is fixed by
`mapLM A`. The corresponding MPS statement is
`Kraus.self_mul_conjTranspose_fixed_of_intertwining`. -/
theorem mapLM_self_mul_conjTranspose_fixed_of_intertwining
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (μ : ℂ)
    (hB_unital : IsUnital B)
    (hInter : ∀ i : ι, A i * X = μ • X * B i)
    (hμ : ‖μ‖ = 1) :
    mapLM A (X * Xᴴ) = X * Xᴴ := by
  have hμ_star_mul : star μ * μ = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hμ] using
      (Complex.normSq_eq_conj_mul_self (z := μ)).symm
  have hterm :
      ∀ i : ι, A i * (X * Xᴴ) * (A i)ᴴ = X * (B i * (B i)ᴴ) * Xᴴ := by
    intro i
    have hAX : A i * X = μ • (X * B i) := by
      simpa [smul_mul_assoc] using hInter i
    calc
      A i * (X * Xᴴ) * (A i)ᴴ = (A i * X) * (A i * X)ᴴ := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = (μ • (X * B i)) * (μ • (X * B i))ᴴ := by
        simp only [hAX]
      _ = (X * B i) * (X * B i)ᴴ := by
        calc
          (μ • (X * B i)) * (μ • (X * B i))ᴴ =
              (star μ * μ) • ((X * B i) * (X * B i)ᴴ) := by
                simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul]
          _ = (X * B i) * (X * B i)ᴴ := by
                rw [hμ_star_mul]
                simp only [one_smul]
      _ = X * (B i * (B i)ᴴ) * Xᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc
    mapLM A (X * Xᴴ) = ∑ i : ι, A i * (X * Xᴴ) * (A i)ᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = ∑ i : ι, X * (B i * (B i)ᴴ) * Xᴴ := by
      simp only [hterm]
    _ = X * (∑ i : ι, B i * (B i)ᴴ) * Xᴴ := by
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = X * Xᴴ := by
      simp only [IsUnital] at hB_unital
      simp only [hB_unital, Matrix.mul_one]

/-- A fixed point for a gauged family gives a congruent fixed point for the original family.

The corresponding MPS statement is `Kraus.ungauge_transfer_fixedPoint`. -/
theorem mapLM_congruence_fixedPoint_of_gauge_fixedPoint
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (S σ : Matrix (Fin D) (Fin D) ℂ)
    (hS : IsUnit S.det)
    (hσ : mapLM (gaugeFamily S A) σ = σ) :
    mapLM A (S * σ * Sᴴ) = S * σ * Sᴴ := by
  let A' : ι → Matrix (Fin D) (Fin D) ℂ := gaugeFamily S A
  have hAiS : ∀ i : ι, A i * S = S * A' i := by
    intro i
    simpa [A', gaugeFamily, Matrix.mul_assoc] using
      (Matrix.mul_nonsing_inv_cancel_left (A := S) (B := A i * S) hS).symm
  have hShAiH : ∀ i : ι, Sᴴ * (A i)ᴴ = (A' i)ᴴ * Sᴴ := by
    intro i
    simpa only [Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose (hAiS i)
  have hterm :
      ∀ i : ι,
        A i * (S * σ * Sᴴ) * (A i)ᴴ = S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
    intro i
    calc
      A i * (S * σ * Sᴴ) * (A i)ᴴ = (A i * S) * σ * (Sᴴ * (A i)ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = (S * A' i) * σ * ((A' i)ᴴ * Sᴴ) := by
        rw [hAiS i, hShAiH i]
      _ = S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
        simp only [Matrix.mul_assoc]
  calc
    mapLM A (S * σ * Sᴴ) = ∑ i : ι, A i * (S * σ * Sᴴ) * (A i)ᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = ∑ i : ι, S * (A' i * σ * (A' i)ᴴ) * Sᴴ := by
      simp only [hterm]
    _ = S * (∑ i : ι, A' i * σ * (A' i)ᴴ) * Sᴴ := by
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = S * mapLM A' σ * Sᴴ := by
      simp only [mapLM_apply, map_apply]
    _ = S * σ * Sᴴ := by rw [hσ]

end Kraus
