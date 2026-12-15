/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.FiniteKraus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Common output support and the restriction of faithful noise for finite Kraus channels. -/

@[expose] public section

noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder Kronecker
namespace C149.FiniteKraus
variable {k d e a b : Type*} [Fintype k] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The image of the input identity under the Kraus channel. -/
def outputIdentity (V : k → Matrix e d ℂ) := channel V 1

omit [Fintype e] [DecidableEq e] in
lemma outputIdentity_posSemidef (V : k → Matrix e d ℂ) : (outputIdentity V).PosSemidef :=
  channel_posSemidef _ PosSemidef.one

/-- Explicit orthogonal projection onto supp N(I). -/
def outputSupport (V : k → Matrix e d ℂ) : Matrix e e ℂ :=
  1 - SchurGraph.K (outputIdentity_posSemidef V).isHermitian

/-- The matrix whose columns concatenate the Kraus operators. -/
def krausStack (V : k → Matrix e d ℂ) : Matrix e (k × d) ℂ := fun r j => V j.1 r j.2

omit [Fintype e] [DecidableEq e] in
lemma stack_gram (V : k → Matrix e d ℂ) :
    krausStack V * (krausStack V)ᴴ = outputIdentity V := by
  ext r s
  simp [krausStack, outputIdentity, channel, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, conjTranspose_apply]

lemma kernel_mul_kraus (V : k → Matrix e d ℂ) (j : k) :
    SchurGraph.K (outputIdentity_posSemidef V).isHermitian * V j = 0 := by
  have hz := SchurGraph.K_mul_F (outputIdentity_posSemidef V).isHermitian
  conv at hz => lhs; arg 2; rw [← stack_gram]
  have hs := (mul_self_mul_conjTranspose_eq_zero (krausStack V) _).mp hz
  ext r i
  have he := congrArg (fun X : Matrix e (k × d) ℂ => X r (j,i)) hs
  simpa [krausStack, Matrix.mul_apply] using he

lemma support_mul_kraus (V : k → Matrix e d ℂ) (j : k) :
    outputSupport V * V j = V j := by
  simp [outputSupport, Matrix.sub_mul, kernel_mul_kraus]

lemma support_hermitian (V : k → Matrix e d ℂ) : (outputSupport V)ᴴ = outputSupport V := by
  simp [outputSupport, SchurGraph.K_hermitian]

lemma support_idempotent (V : k → Matrix e d ℂ) :
    outputSupport V * outputSupport V = outputSupport V := by
  simp [outputSupport, Matrix.sub_mul, Matrix.mul_sub, SchurGraph.K_idempotent]

lemma rectangular_supported_left (V : k → Matrix e d ℂ)
    (X : Matrix (a × d) (b × d) ℂ) :
    lift a (outputSupport V) * rectangular V X = rectangular V X := by
  unfold rectangular
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, lift_mul, support_mul_kraus]

lemma rectangular_supported_right (V : k → Matrix e d ℂ)
    (X : Matrix (a × d) (b × d) ℂ) :
    rectangular V X * lift b (outputSupport V) = rectangular V X := by
  have he := congrArg Matrix.conjTranspose (rectangular_supported_left V Xᴴ)
  simpa only [conjTranspose_mul, ← rectangular_conjTranspose,
    conjTranspose_conjTranspose, lift_conjTranspose, support_hermitian] using he

theorem every_rectangular_output_supported (V : k → Matrix e d ℂ)
    (X : Matrix (a × d) (b × d) ℂ) :
    lift a (outputSupport V) * rectangular V X * lift b (outputSupport V) =
      rectangular V X := by
  rw [rectangular_supported_left, rectangular_supported_right]

omit [Fintype e] [DecidableEq e] in
lemma rectangular_one (V : k → Matrix e d ℂ) :
    rectangular (a := a) V (1 : Matrix (a × d) (a × d) ℂ) = lift a (outputIdentity V) := by
  simp only [rectangular, Matrix.mul_one, lift_conjTranspose, lift_mul]
  rw [lift_sum]
  congr 1
  simp [outputIdentity, channel]

omit [Fintype e] [DecidableEq e] in
lemma rectangular_noise_minorant (V : k → Matrix e d ℂ) (m : ℝ)
    {Ω : Matrix (a × d) (a × d) ℂ} (hΩ : (Ω - m • 1).PosSemidef) :
    (rectangular V Ω - m • lift a (outputIdentity V)).PosSemidef := by
  have hp := rectangular_posSemidef V hΩ
  change (channel (fun j => lift a (V j)) (Ω - m • 1)).PosSemidef at hp
  rw [channel_sub, channel_smul] at hp
  change (rectangular V Ω - m • rectangular V 1).PosSemidef at hp
  rwa [rectangular_one] at hp

/-- Nonzero spectral directions are concrete coordinates on the common output support. -/
abbrev SupportIndex (V : k → Matrix e d ℂ) :=
  {i : e // (outputIdentity_posSemidef V).isHermitian.eigenvalues i ≠ 0}

instance supportIndexFintype (V : k → Matrix e d ℂ) : Fintype (SupportIndex V) := by
  unfold SupportIndex
  infer_instance
instance supportIndexDecidableEq (V : k → Matrix e d ℂ) : DecidableEq (SupportIndex V) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- The embedding of the nonzero spectral coordinates into the output space. -/
def supportEmbedding (V : k → Matrix e d ℂ) : Matrix e (SupportIndex V) ℂ :=
  ((outputIdentity_posSemidef V).isHermitian.eigenvectorUnitary : Matrix e e ℂ).submatrix
    id Subtype.val

lemma supportEmbedding_isometry (V : k → Matrix e d ℂ) :
    (supportEmbedding V)ᴴ * supportEmbedding V = 1 := by
  unfold supportEmbedding
  rw [conjTranspose_submatrix,
    ← submatrix_mul _ _ Subtype.val id Subtype.val Function.bijective_id]
  have hu : ((outputIdentity_posSemidef V).isHermitian.eigenvectorUnitary : Matrix e e ℂ)ᴴ *
      ((outputIdentity_posSemidef V).isHermitian.eigenvectorUnitary : Matrix e e ℂ) = 1 := by
    exact Unitary.coe_star_mul_self _
  rw [hu]
  ext i j
  simp [Matrix.submatrix, Matrix.one_apply, Subtype.ext_iff]

/-- The support coordinates have exactly E as their ambient range projection. -/
lemma supportEmbedding_gram (V : k → Matrix e d ℂ) :
    supportEmbedding V * (supportEmbedding V)ᴴ = outputSupport V := by
  let hB := (outputIdentity_posSemidef V).isHermitian
  let J : Matrix e (SupportIndex V) ℂ := (1 : Matrix e e ℂ).submatrix id Subtype.val
  have hj : J * Jᴴ = diagonal (fun i => if hB.eigenvalues i = 0 then (0:ℂ) else 1) := by
    ext i j
    simp only [Matrix.mul_apply, J, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hi : hB.eigenvalues i = 0
    · have hne : ∀ q : SupportIndex V, i ≠ q.val := by
        intro q he
        exact q.property (he ▸ hi)
      simp [hne, diagonal, hi]
    · let ii : SupportIndex V := ⟨i,hi⟩
      rw [Finset.sum_eq_single ii]
      · by_cases hij : i = j
        · subst j; simp [ii, diagonal, hi]
        · simp [ii, diagonal, hij, Ne.symm hij]
      · intro q _ hq
        have hne : i ≠ q.val := by
          intro he
          apply hq
          exact Subtype.ext he.symm
        simp [hne]
      · simp
  have hs : supportEmbedding V = (hB.eigenvectorUnitary : Matrix e e ℂ) * J := by
    ext i j
    simp [supportEmbedding, J, Matrix.mul_apply, Matrix.one_apply]
  rw [hs, conjTranspose_mul]
  calc
    _ = (hB.eigenvectorUnitary : Matrix e e ℂ) * (J*Jᴴ) *
        (hB.eigenvectorUnitary : Matrix e e ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hj]
      have hd : diagonal (fun i => if hB.eigenvalues i = 0 then (0:ℂ) else 1) =
          1 - diagonal (fun i => if hB.eigenvalues i = 0 then (1:ℂ) else 0) := by
        ext i j
        by_cases hij : i = j
        · subst j
          by_cases hi : hB.eigenvalues i = 0 <;> simp [diagonal, hi]
        · simp [diagonal, hij]
      unfold outputSupport SchurGraph.K
      rw [← map_one (conjStarAlgAut ℂ _ hB.eigenvectorUnitary), ← map_sub, ← hd]
      rfl

lemma supported_identity_diagonal (V : k → Matrix e d ℂ) :
    (supportEmbedding V)ᴴ * outputIdentity V * supportEmbedding V =
      diagonal (fun i : SupportIndex V =>
        ((outputIdentity_posSemidef V).isHermitian.eigenvalues i.val : ℂ)) := by
  let hB := (outputIdentity_posSemidef V).isHermitian
  have hd : (hB.eigenvectorUnitary : Matrix e e ℂ)ᴴ * outputIdentity V *
      (hB.eigenvectorUnitary : Matrix e e ℂ) = diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    simpa [conjStarAlgAut_star_apply, star_eq_conjTranspose, Function.comp_def] using
      hB.conjStarAlgAut_star_eigenvectorUnitary
  change (((hB.eigenvectorUnitary : Matrix e e ℂ).submatrix id Subtype.val)ᴴ *
    outputIdentity V * (hB.eigenvectorUnitary : Matrix e e ℂ).submatrix id Subtype.val) = _
  rw [conjTranspose_submatrix]
  conv_lhs => arg 1; arg 2; rw [← submatrix_id_id (A := outputIdentity V)]
  rw [← submatrix_mul _ _ Subtype.val id id Function.bijective_id,
    ← submatrix_mul _ _ Subtype.val id Subtype.val Function.bijective_id, hd]
  ext i j
  simp [Matrix.submatrix, diagonal, Subtype.ext_iff]

/-- The restriction N(I)|supp N(I) is actually positive definite. -/
theorem outputIdentity_restricted_posDef (V : k → Matrix e d ℂ) :
    ((supportEmbedding V)ᴴ * outputIdentity V * supportEmbedding V).PosDef := by
  rw [supported_identity_diagonal]
  apply PosDef.diagonal
  intro i
  exact Complex.pos_iff.mpr ⟨lt_of_le_of_ne
    ((outputIdentity_posSemidef V).eigenvalues_nonneg i.val) (Ne.symm i.property), by simp⟩

/-- Compression into helper tensor common-support coordinates. -/
def restrictOutput (V : k → Matrix e d ℂ) (X : Matrix (a × e) (a × e) ℂ) :
    Matrix (a × SupportIndex V) (a × SupportIndex V) ℂ :=
  (lift a (supportEmbedding V))ᴴ * X * lift a (supportEmbedding V)

lemma restrictOutput_channel_trace (V : k → Matrix e d ℂ)
    (hTP : ∑ j, (V j)ᴴ * V j = 1) (X : Matrix (a × d) (a × d) ℂ) :
    trace (restrictOutput V (rectangular V X)) = trace X := by
  rw [restrictOutput, trace_mul_cycle, lift_conjTranspose, lift_mul,
    supportEmbedding_gram, rectangular_supported_left, rectangular_trace V hTP]

/-- Arbitrary common input noise above m I becomes faithful on the correct output support. -/
theorem output_noise_restricted_posDef (V : k → Matrix e d ℂ) {m : ℝ} (hm : 0 < m)
    {Ω : Matrix (a × d) (a × d) ℂ} (hΩ : (Ω - m • 1).PosSemidef) :
    (restrictOutput V (rectangular V Ω)).PosDef := by
  have hminor := (rectangular_noise_minorant V m hΩ).conjTranspose_mul_mul_same
    (lift a (supportEmbedding V))
  have hbase : (restrictOutput (a := a) V (lift a (outputIdentity V))).PosDef := by
    unfold restrictOutput
    rw [lift_conjTranspose, lift_mul, lift_mul]
    exact PosDef.one.kronecker (outputIdentity_restricted_posDef V)
  have he : (restrictOutput V (rectangular V Ω) -
      m • restrictOutput (a := a) V (lift a (outputIdentity V))).PosSemidef := by
    simpa [restrictOutput, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul] using hminor
  have hp := (hbase.smul hm).posSemidef_add he
  convert hp using 1
  abel

/-- Every finite faithful input noise has an actual scalar identity minorant. -/
lemma posDef_noise_minorant {f : Type*} [Finite f] [DecidableEq f] [Nonempty f]
    {Ω : Matrix f f ℂ} (hΩ : Ω.PosDef) : ∃ m : ℝ, 0 < m ∧ (Ω - m • 1).PosSemidef := by
  let := Fintype.ofFinite f
  have hs := hΩ.isStrictlyPositive
  obtain ⟨m,hm,hbound⟩ :=
    (CFC.exists_pos_algebraMap_le_iff Ω hs.isSelfAdjoint).mpr (fun x hx => hs.spectrum_pos hx)
  refine ⟨m,hm,?_⟩
  simpa only [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] using hbound

theorem faithful_common_noise (V : k → Matrix e d ℂ) [Nonempty a] [Nonempty d]
    {Ω : Matrix (a × d) (a × d) ℂ} (hΩ : Ω.PosDef) :
    (restrictOutput V (rectangular V Ω)).PosDef := by
  obtain ⟨m,hm,hbound⟩ := posDef_noise_minorant hΩ
  exact output_noise_restricted_posDef V hm hbound

end C149.FiniteKraus
