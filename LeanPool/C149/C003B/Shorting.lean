/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.Whitening
public import LeanPool.C149.C003B.BlockGap
public import LeanPool.C149.C003B.TensorVector
public import LeanPool.C149.C003B.SpectralMinorant

/-! Resolvent identities and the positive-definite shorting witness for faithful whitening. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C003B.Shorting

lemma sqrt_posDef {n : Type*} [Fintype n] {D : Matrix n n ℂ} (hD : D.PosDef) :
    open scoped Classical in (CFC.sqrt D).PosDef := by
  classical
  exact (CFC.sqrt_nonneg D).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff D hD.posSemidef.nonneg).mpr hD.isUnit)

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The difference between the scalar cap and the matrix. -/
def deficit (W : Matrix n n ℂ) (d : ℝ) : Matrix n n ℂ := d • 1 - W

/-- The rectangular factor formed from the matrix and deficit square roots. -/
def resolventFactor (W : Matrix n n ℂ) (d : ℝ) (J : Matrix n m ℂ) : Matrix m n ℂ :=
  Jᴴ * CFC.sqrt W * (CFC.sqrt (deficit W d))⁻¹

lemma sqrt_deficit_commute (W : Matrix n n ℂ) (d : ℝ) (hW : W.PosSemidef) :
    Commute (CFC.sqrt W) (deficit W d) := by
  have hs := CFC.sqrt_mul_sqrt_self W hW.nonneg
  change CFC.sqrt W * (d • 1-W) = (d • 1-W) * CFC.sqrt W
  have hcomm : CFC.sqrt W * W = W * CFC.sqrt W := by
    calc
      CFC.sqrt W * W = CFC.sqrt W * (CFC.sqrt W * CFC.sqrt W) := by rw [hs]
      _ = (CFC.sqrt W * CFC.sqrt W) * CFC.sqrt W := by rw [Matrix.mul_assoc]
      _ = W * CFC.sqrt W := by rw [hs]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hcomm]

lemma sqrt_deficit_inv_commute (W : Matrix n n ℂ) (d : ℝ)
    (hW : W.PosSemidef) (hD : (deficit W d).PosDef) :
    Commute (CFC.sqrt W) (deficit W d)⁻¹ := by
  let : Invertible (deficit W d) := hD.isUnit.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using (sqrt_deficit_commute W d hW).invOf_right

omit [Fintype m] [DecidableEq m] in
/-- The canonical inverse-square-root Gram has the exact channel resolvent form. -/
theorem resolventFactor_gram (W : Matrix n n ℂ) (d : ℝ) (J : Matrix n m ℂ)
    (hW : W.PosSemidef) (hD : (deficit W d).PosDef) :
    resolventFactor W d J * (resolventFactor W d J)ᴴ =
      Jᴴ * (W * (deficit W d)⁻¹) * J := by
  have hSD := sqrt_posDef hD
  have hSW := (CFC.sqrt_nonneg W).posSemidef.isHermitian
  have hSDi := hSD.inv.isHermitian
  have hsq : (CFC.sqrt (deficit W d))⁻¹ * (CFC.sqrt (deficit W d))⁻¹ =
      (deficit W d)⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg]
  have hcomm := (sqrt_deficit_inv_commute W d hW hD).eq
  unfold resolventFactor
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hSW.eq, hSDi.eq]
  calc
    Jᴴ * CFC.sqrt W * (CFC.sqrt (deficit W d))⁻¹ *
        ((CFC.sqrt (deficit W d))⁻¹ * (CFC.sqrt W * J)) =
        Jᴴ * (CFC.sqrt W *
          ((CFC.sqrt (deficit W d))⁻¹ * (CFC.sqrt (deficit W d))⁻¹) * CFC.sqrt W) * J := by
      simp only [Matrix.mul_assoc]
    _ = Jᴴ * (CFC.sqrt W * (deficit W d)⁻¹ * CFC.sqrt W) * J := by rw [hsq]
    _ = Jᴴ * (W * (deficit W d)⁻¹) * J := by
      have hc : CFC.sqrt W * (deficit W d)⁻¹ * CFC.sqrt W = W * (deficit W d)⁻¹ := by
        calc
          _ = CFC.sqrt W * ((deficit W d)⁻¹ * CFC.sqrt W) := by rw [Matrix.mul_assoc]
          _ = CFC.sqrt W * (CFC.sqrt W * (deficit W d)⁻¹) := by rw [hcomm]
          _ = (CFC.sqrt W * CFC.sqrt W) * (deficit W d)⁻¹ := by rw [Matrix.mul_assoc]
          _ = _ := by rw [CFC.sqrt_mul_sqrt_self W hW.nonneg]
      rw [hc]

omit [DecidableEq m] in
/-- Weighted Gram trace exactly cancels the true deficit square root. -/
theorem resolventFactor_weighted_trace (W : Matrix n n ℂ) (d : ℝ) (J : Matrix n m ℂ)
    (hW : W.PosSemidef) (hD : (deficit W d).PosDef) :
    Matrix.trace (deficit W d * ((resolventFactor W d J)ᴴ * resolventFactor W d J)) =
      Matrix.trace (Jᴴ * W * J) := by
  have hSD := sqrt_posDef hD
  let : Invertible (CFC.sqrt (deficit W d)) := hSD.isUnit.invertible
  have hSW := (CFC.sqrt_nonneg W).posSemidef.isHermitian
  have hSDi := hSD.inv.isHermitian
  have hcore : (CFC.sqrt (deficit W d))⁻¹ * deficit W d *
      (CFC.sqrt (deficit W d))⁻¹ = 1 := by
    calc
      _ = (CFC.sqrt (deficit W d))⁻¹ *
        (CFC.sqrt (deficit W d) * CFC.sqrt (deficit W d)) *
        (CFC.sqrt (deficit W d))⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg]
      _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_inv_of_invertible]
  rw [Matrix.trace_mul_comm]
  unfold resolventFactor
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hSW.eq, hSDi.eq]
  have hreassoc :
      ((CFC.sqrt (deficit W d))⁻¹ * (CFC.sqrt W * J)) *
        (Jᴴ * CFC.sqrt W * (CFC.sqrt (deficit W d))⁻¹) * deficit W d =
      (CFC.sqrt (deficit W d))⁻¹ *
        (CFC.sqrt W * J * Jᴴ * CFC.sqrt W * (CFC.sqrt (deficit W d))⁻¹ * deficit W d) := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc, Matrix.trace_mul_comm]
  have hreassoc' :
      CFC.sqrt W * J * Jᴴ * CFC.sqrt W * (CFC.sqrt (deficit W d))⁻¹ * deficit W d *
        (CFC.sqrt (deficit W d))⁻¹ =
      CFC.sqrt W * J * Jᴴ * CFC.sqrt W *
        ((CFC.sqrt (deficit W d))⁻¹ * deficit W d * (CFC.sqrt (deficit W d))⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc', hcore, Matrix.mul_one, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt W) (CFC.sqrt W), CFC.sqrt_mul_sqrt_self W hW.nonneg]
  calc
    _ = Matrix.trace ((J * Jᴴ) * W) := Matrix.trace_mul_comm W (J * Jᴴ)
    _ = Matrix.trace (J * (Jᴴ * W)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((Jᴴ * W) * J) := Matrix.trace_mul_comm J (Jᴴ * W)
    _ = _ := by rw [Matrix.mul_assoc]

omit [Fintype m] in
/-- Exact compressed resolvent identity, without any scalar budget premise. -/
theorem resolvent_identity (W : Matrix n n ℂ) (d : ℝ) (J : Matrix n m ℂ)
    (hW : W.PosSemidef) (hD : (deficit W d).PosDef) (hJ : Jᴴ * J = 1) :
    d • (Jᴴ * (deficit W d)⁻¹ * J) =
      1 + resolventFactor W d J * (resolventFactor W d J)ᴴ := by
  let : Invertible (deficit W d) := hD.isUnit.invertible
  have hid : d • (deficit W d)⁻¹ = 1 + W * (deficit W d)⁻¹ := by
    have h := Matrix.mul_inv_of_invertible (deficit W d)
    unfold deficit at h
    rw [sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.mp h
  rw [resolventFactor_gram W d J hW hD]
  calc
    d • (Jᴴ * (deficit W d)⁻¹ * J) = Jᴴ * (d • (deficit W d)⁻¹) * J := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = Jᴴ * (1+W*(deficit W d)⁻¹) * J := by rw [hid]
    _ = 1 + Jᴴ * (W*(deficit W d)⁻¹) * J := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hJ]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The actual strictly positive deficit of faithful whitening. -/
def faithfulDeficit (B : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  deficit (faithfulWhitening B) (Fintype.card κ : ℝ)

/-- The exact rectangular resolvent factor used in the independent shorting proof. -/
def faithfulFactor (B : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) : Matrix κ (ι × κ) ℂ :=
  resolventFactor (faithfulWhitening B) (Fintype.card κ : ℝ) (TensorVector.embed u)

/-- Genuine inverse compression of the faithful deficit. -/
def faithfulResolvent (B : Matrix (ι × κ) (ι × κ) ℂ) (u : ι → ℂ) : Matrix κ κ ℂ :=
  (TensorVector.embed u)ᴴ * (faithfulDeficit B)⁻¹ * TensorVector.embed u

lemma faithfulDeficit_eq (B : Matrix (ι × κ) (ι × κ) ℂ) :
    faithfulDeficit B = (Fintype.card κ : ℂ) • 1 - faithfulWhitening B := by
  unfold faithfulDeficit deficit
  congr 1

lemma faithfulDeficit_posDef {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) : (faithfulDeficit B).PosDef := by
  rw [faithfulDeficit_eq]
  exact faithfulWhitening_deficit_posDef hB hd

/-- The compressed trace budget one comes from the actual identity helper marginal. -/
theorem faithfulFactor_budget {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (u : ι → ℂ)
    (hu : star u ⬝ᵥ u = 1) :
    Matrix.trace (faithfulDeficit B * ((faithfulFactor B u)ᴴ * faithfulFactor B u)) = 1 := by
  rw [faithfulDeficit, faithfulFactor,
    resolventFactor_weighted_trace _ _ _ (faithfulWhitening_posDef hB (by omega)).posSemidef
      (faithfulDeficit_posDef hB hd), TensorVector.compression_trace,
    faithfulWhitening_partialTrace hB (by omega), Matrix.one_mulVec, hu]

/-- The exact faithful compressed resolvent formula. -/
theorem faithfulFactor_resolvent {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (u : ι → ℂ)
    (hu : star u ⬝ᵥ u = 1) :
    (Fintype.card κ : ℝ) • faithfulResolvent B u =
      1 + faithfulFactor B u * (faithfulFactor B u)ᴴ := by
  exact resolvent_identity _ _ _ (faithfulWhitening_posDef hB (by omega)).posSemidef
    (faithfulDeficit_posDef hB hd) (TensorVector.embed_isometry u hu)

/-- Actual Gram eigenvalue bound, with the channel trace deficit fully discharged. -/
theorem faithfulFactor_small_eigenvalue {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ∃ i, (isHermitian_mul_conjTranspose_self (faithfulFactor B u)).eigenvalues i ≤
      1 / ((Fintype.card κ : ℝ)^2 - Fintype.card ι) := by
  let : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hh : 0 < (Fintype.card κ : ℝ)^2 - Fintype.card ι := by
    have hk' : (Fintype.card ι : ℝ) < (Fintype.card κ : ℝ)^2 := by exact_mod_cast hk
    exact sub_pos.mpr hk'
  apply BlockGap.gram_has_small_eigenvalue (faithfulFactor B u) (faithfulWhitening B)
    (Fintype.card κ : ℝ) ((Fintype.card κ : ℝ)^2 - Fintype.card ι) hh
    (faithfulWhitening_posDef hB (by omega)).posSemidef
    (faithfulDeficit_posDef hB hd).posSemidef
  · have ht : BlockGap.rTr (faithfulWhitening B) = Fintype.card ι := by
      simp only [BlockGap.rTr, faithfulWhitening_trace hB (by omega), Complex.natCast_re]
    rw [ht]
    nlinarith
  · exact congrArg Complex.re (faithfulFactor_budget hB hd u hu)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
lemma embed_smul (z : ℂ) (x : ι → ℂ) :
    TensorVector.embed (κ := κ) (z • x) = z • TensorVector.embed (κ := κ) x := by
  ext ⟨i,a⟩ b
  simp [TensorVector.embed]

omit [DecidableEq ι] in
lemma lift_mul_embed (R : Matrix ι ι ℂ) (x : ι → ℂ) :
    (lift R : Matrix (ι × κ) (ι × κ) ℂ) * TensorVector.embed (κ := κ) x =
      TensorVector.embed (R *ᵥ x) := by
  ext ⟨i,a⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, lift_apply, TensorVector.embed,
    Matrix.mulVec, dotProduct]
  by_cases hab : a = b
  · subst b
    simp [mul_ite, ite_mul]
  · simp [mul_ite, ite_mul, hab, eq_comm]

lemma lift_inv (R : Matrix ι ι ℂ) :
    (lift R : Matrix (ι × κ) (ι × κ) ℂ)⁻¹ = lift R⁻¹ := by
  simpa [lift, Matrix.kronecker] using Matrix.inv_kronecker R (1 : Matrix κ κ ℂ)

lemma faithfulEndpoint_inv {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) :
    (endpoint B)⁻¹ = lift (κ := κ) (helperRoot B)⁻¹ *
      (((Fintype.card κ : ℂ)^2-1) • (faithfulDeficit B)⁻¹) * lift (κ := κ) (helperRoot B)⁻¹ := by
  have hD := faithfulDeficit_posDef hB hd
  let : Invertible (faithfulDeficit B) := hD.isUnit.invertible
  have hq := denominator_ne_zero hd
  have hinv : ((((Fintype.card κ : ℂ)^2-1)⁻¹ • faithfulDeficit B))⁻¹ =
      ((Fintype.card κ : ℂ)^2-1) • (faithfulDeficit B)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_inv_of_invertible,
      mul_inv_cancel₀ hq, one_smul]
  rw [faithfulWhitening_endpoint hB (by omega), ← faithfulDeficit_eq,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    lift_conjTranspose, (helperRoot_posDef hB (by omega)).isHermitian.eq,
    lift_inv, hinv]
  simp only [Matrix.mul_assoc]

/-- The original endpoint inverse compression is the exact normalized faithful resolvent. -/
theorem faithfulEndpoint_compression {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (x : ι → ℂ)
    (hxunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1)
    (hx : helperRankOne x ≤ partialTrace B) :
    BlockGap.inverseCompression (endpoint B) (TensorVector.embed (κ := κ) x) =
      ((((Fintype.card κ : ℝ)^2-1) * (helperRadius B x)^2 : ℝ) : ℂ) •
        faithfulResolvent B (normalizedWhitenedHelper B x) := by
  obtain ⟨hr, hrle, hu, hy⟩ := faithfulHelper_normalization hB (by omega) x hxunit hx
  have hTi : (lift (κ := κ) (helperRoot B)⁻¹ : Matrix (ι × κ) (ι × κ) ℂ).IsHermitian :=
    ((helperRoot_posDef hB (by omega)).inv.kronecker Matrix.PosDef.one).isHermitian
  have hJ : (lift (κ := κ) (helperRoot B)⁻¹ : Matrix (ι × κ) (ι × κ) ℂ) *
      TensorVector.embed (κ := κ) x =
      (helperRadius B x : ℂ) • TensorVector.embed (κ := κ) (normalizedWhitenedHelper B x) := by
    rw [lift_mul_embed]
    change TensorVector.embed (whitenedHelper B x) = _
    rw [hy, embed_smul]
  unfold BlockGap.inverseCompression
  rw [faithfulEndpoint_inv hB hd]
  have he :
      (TensorVector.embed (κ := κ) x)ᴴ *
        (lift (κ := κ) (helperRoot B)⁻¹ *
          (((Fintype.card κ : ℂ)^2-1) • (faithfulDeficit B)⁻¹) * lift (κ := κ) (helperRoot B)⁻¹) *
        TensorVector.embed (κ := κ) x =
      ((lift (κ := κ) (helperRoot B)⁻¹ * TensorVector.embed (κ := κ) x))ᴴ *
        (((Fintype.card κ : ℂ)^2-1) • (faithfulDeficit B)⁻¹) *
        (lift (κ := κ) (helperRoot B)⁻¹ * TensorVector.embed (κ := κ) x) := by
    rw [conjTranspose_mul, hTi.eq]
    simp only [Matrix.mul_assoc]
  rw [he, hJ, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, faithfulResolvent]
  congr 1
  push_cast
  ring

/-- Exact spectral matrix presented to the inverse-eigenvector lemma. -/
theorem faithfulEndpoint_spectral_form {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (x : ι → ℂ)
    (hxunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1)
    (hx : helperRankOne x ≤ partialTrace B) :
    BlockGap.inverseCompression (endpoint B) (TensorVector.embed (κ := κ) x) =
      (((Fintype.card κ : ℝ)^2-1) * (helperRadius B x)^2 / Fintype.card κ) •
        (1 + faithfulFactor B (normalizedWhitenedHelper B x) *
          (faithfulFactor B (normalizedWhitenedHelper B x))ᴴ) := by
  obtain ⟨hr, hrle, hu, hy⟩ := faithfulHelper_normalization hB (by omega) x hxunit hx
  have hu' : star (normalizedWhitenedHelper B x) ⬝ᵥ normalizedWhitenedHelper B x = 1 := by
    simpa only [PiLp.toLp_apply] using TensorVector.euclidean_unit_dot
      (WithLp.toLp 2 (normalizedWhitenedHelper B x) : EuclideanSpace ℂ ι) hu
  have hd0 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card κ ≠ 0 by omega)
  have hG := faithfulFactor_resolvent hB hd (normalizedWhitenedHelper B x) hu'
  have hG' : faithfulResolvent B (normalizedWhitenedHelper B x) =
      (Fintype.card κ : ℝ)⁻¹ •
        (1 + faithfulFactor B (normalizedWhitenedHelper B x) *
          (faithfulFactor B (normalizedWhitenedHelper B x))ᴴ) := by
    rw [← hG, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  rw [faithfulEndpoint_compression hB hd x hxunit hx, hG']
  change (((Fintype.card κ : ℝ)^2-1) * (helperRadius B x)^2) •
    ((Fintype.card κ : ℝ)⁻¹ •
      (1 + faithfulFactor B (normalizedWhitenedHelper B x) *
        (faithfulFactor B (normalizedWhitenedHelper B x))ᴴ)) = _
  rw [smul_smul, div_eq_mul_inv]

/-- The Schur minorant is instantiated at the actual endpoint and original unit helper. -/
theorem faithfulEndpoint_short_minorant {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (x : ι → ℂ)
    (hxunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1) :
    (endpoint B - TensorVector.embed (κ := κ) x *
      (BlockGap.inverseCompression (endpoint B) (TensorVector.embed (κ := κ) x))⁻¹ *
      (TensorVector.embed (κ := κ) x)ᴴ).PosSemidef := by
  have hx' : star x ⬝ᵥ x = 1 := by
    simpa only [PiLp.toLp_apply] using TensorVector.euclidean_unit_dot
      (WithLp.toLp 2 x : EuclideanSpace ℂ ι) hxunit
  exact BlockGap.isometric_inverseCompression_minorant _ _ (endpoint_posDef hB hd)
    (TensorVector.embed_isometry x hx')

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
lemma rectangular_rankOne_congruence (J : Matrix n m ℂ) (v : m → ℂ) :
    J * Matrix.vecMulVec v (star v) * Jᴴ =
      Matrix.vecMulVec (J *ᵥ v) (star (J *ᵥ v)) := by
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

omit [DecidableEq ι] in
/-- The actual positive-definite channel shorting witness for every admissible helper size.
The witness is a genuine Euclidean unit system vector and the budget is derived from B. -/
theorem definite_channel_shorting {B : Matrix (ι × κ) (ι × κ) ℂ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (x : ι → ℂ) (hxunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1)
    (hx : helperRankOne x ≤ partialTrace B) :
    ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧
      (endpoint B -
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2-Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2-1) * ((Fintype.card κ : ℝ)^2-Fintype.card ι+1))) •
        Matrix.vecMulVec (fun p : ι × κ => x p.1 * v p.2)
          (star (fun p : ι × κ => x p.1 * v p.2))).PosSemidef := by
  classical
  obtain ⟨hr, hrle, hu, hy⟩ := faithfulHelper_normalization hB (by omega) x hxunit hx
  let u := normalizedWhitenedHelper B x
  let C := faithfulFactor B u
  let H := C * Cᴴ
  have hu' : star u ⬝ᵥ u = 1 := by
    simpa only [u, PiLp.toLp_apply] using TensorVector.euclidean_unit_dot
      (WithLp.toLp 2 (normalizedWhitenedHelper B x) : EuclideanSpace ℂ ι) hu
  have hH : H.PosSemidef := posSemidef_self_mul_conjTranspose C
  obtain ⟨i, hi⟩ := faithfulFactor_small_eigenvalue hB hd hk u hu'
  have hd' : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast (show 0 < Fintype.card κ by omega)
  have hq : 0 < (Fintype.card κ : ℝ)^2-1 := denominator_pos hd
  have hh : 0 < (Fintype.card κ : ℝ)^2-Fintype.card ι := by
    have hk' : (Fintype.card ι : ℝ) < (Fintype.card κ : ℝ)^2 := by exact_mod_cast hk
    linarith
  have hR : 0 < (helperRadius B x)^2 := sq_pos_of_pos hr
  have hR1 : (helperRadius B x)^2 ≤ 1 := by nlinarith
  have hi' : hH.isHermitian.eigenvalues i ≤
      1 / ((Fintype.card κ : ℝ)^2-Fintype.card ι) := by
    simpa only [H, C] using hi
  obtain ⟨v, hv, heig, heinv, hminor⟩ := SpectralMinorant.spectral_shorting_minorant hH i
    hd' hq hh hR hR1 hi'
  refine ⟨v, hv, ?_⟩
  have hform := faithfulEndpoint_spectral_form hB hd x hxunit hx
  have hL :
      ((BlockGap.inverseCompression (endpoint B) (TensorVector.embed (κ := κ) x))⁻¹ -
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2-Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2-1) * ((Fintype.card κ : ℝ)^2-Fintype.card ι+1))) •
        Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))).PosSemidef := by
    rw [hform]
    simpa only [SpectralMinorant.shortingMatrix, SpectralMinorant.rankOne, H, C, u] using hminor
  have hcon := hL.mul_mul_conjTranspose_same (TensorVector.embed (κ := κ) x)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    rectangular_rankOne_congruence, TensorVector.embed_mulVec] at hcon
  have hshort := faithfulEndpoint_short_minorant hB hd x hxunit
  have hadd := hshort.add hcon
  convert hadd using 1; abel



end C003B.Shorting
