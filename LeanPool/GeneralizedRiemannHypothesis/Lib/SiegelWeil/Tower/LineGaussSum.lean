/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.EquivariantCoefficients

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tower property: constant term of a theta lift along an isotropic line (known result;
see Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Finite part of isotropic-line term for standard ramified data is a Gauss sum. -/

@[expose] public section

namespace GRH

open Matrix WeilData MeasureTheory SemilocalField Space Splitting Fintype MatMul Kronecker
variable {E n n' r r' b s s' t t'} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  [Fintype r] [Fintype r'] {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} [Finite b] (A : W'.Splitting W Unit) (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
attribute [local simp] stdColDatum stdForm adaptedFrame mulVec dotProduct iCoord sum_prod_type
  vecToMat matToVec mul_assoc Matrix.mul_apply

private abbrev LineCoordinates (n r : Type) :=
  (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit

section

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ}

private noncomputable def lineGaussTriangularForm (β : Bool) (c : F) (p : Matrix b n F)
    (y : Matrix r n F) (z : LineCoordinates n r → F) :
    Matrix (Unit ⊕ n ⊕ Unit) (Unit ⊕ n ⊕ Unit) F :=
  fromBlocks (cond β c (z (.inr 0)) • 1) (vecToMat (z ∘ .inl ∘ .inl)) 0
    (((p.fromRows y).submatrix σ.symm id).fromBlocks
      ((fromRows 0 (vecToMat (z ∘ .inl ∘ .inr))).submatrix σ.symm id) 0
      (cond β (z (.inr 0)) c • 1))

omit [Finite b] in
open scoped Classical in
/-- The standard datum at `lineGaussTriangularForm σ β c p y z`, times `ε`, is a product over the
coordinates of `z` times the standard datum `stdRowDatum σ χ p y`. Each coordinate contributes the
indicator function of `O`; the last one has the further factor `ε * χ⁻¹(c) * χ⁻¹(z i)` on units. -/
private lemma mul_stdColDatum_lineGaussTriangularForm (ε : ℂ) (β : Bool) (c : F) (p : Matrix b n F)
    (y : Matrix r n F) (z : LineCoordinates n r → F) :
    let f : LineCoordinates n r → F → ℂ :=
      1 ⊕ᵥ fun (_ : Unit × Unit) (x : F) ↦ ε * invOnUnits χ c * invOnUnits χ x
    ε * stdColDatum χ 1 (lineGaussTriangularForm σ β c p y z) =
      (∏ i : LineCoordinates n r, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by
  classical
  intro f
  let M : Matrix n n F := (p.fromRows y).submatrix σ.symm id
  have h_int : IsIntMatrix O (lineGaussTriangularForm σ β c p y z) ↔
      IsIntMatrix O M ∧ c ∈ O ∧ ∀ i, z i ∈ O := by
    cases β <;> simp [lineGaussTriangularForm, M, IsIntMatrix, reindex_equiv σ, Unique.forall_iff,
      vecToMat] <;> grind
  have h_det : (lineGaussTriangularForm σ β c p y z).det = c * z (.inr 0) * M.det := by
    cases β <;> simp [lineGaussTriangularForm, M] <;> ring
  have h_prod : (∏ i, if z i ∈ O then f i (z i) else 0) =
      if ∀ i, z i ∈ O then ε * invOnUnits χ c * invOnUnits χ (z (.inr 0)) else 0 := by
    simp [f, prod_ite_zero, prod_prod_type]
  -- It remains that `invOnUnits χ` is multiplicative on `O` and vanishes off `O`.
  simp only [h_prod, stdRowDatum, stdColDatum, Matrix.one_mul, h_int, h_det]
  grind [invOnUnits_mul, mul_mem, invOnUnits, IsIntMatrix.det_mem]


private noncomputable def lineGaussFrameMatrix
    (K L : Matrix r' Unit F) (I : Matrix r' r F) : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
  ((fromRows 0 K).fromCols
    (((fromBlocks 1 0 0 I).submatrix id σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id

omit [Fintype n'] [Fintype r'] in
private lemma lineGaussFrameProduct (K L : Matrix r' Unit F) (I : Matrix r' r F)
    (Rk Rl : Matrix Unit n' F) (Ri : Matrix n n' F) (β : Bool) (c : F)
    (p : Matrix b n F) (y : Matrix r n F) (z : LineCoordinates n r → F) :
    let firstColumns := vecToMat (z ∘ .inl ∘ .inl ∘ Prod.map id Sum.inl)
    let lastColumn := vecToMat (z ∘ .inl ∘ .inl ∘ Prod.map id Sum.inr)
    let lowerColumn := vecToMat (z ∘ .inl ∘ .inr)
    lineGaussFrameMatrix σ' σ K L I * lineGaussTriangularForm σ β c p y z *
      (Rk.fromRows (Ri.fromRows Rl)) =
      ((p * Ri).fromRows (cond β c (z (.inr 0)) • (K * Rk) +
        (K * firstColumns + I * y) * Ri +
        (K * lastColumn + I * lowerColumn + cond β (z (.inr 0)) c • L) * Rl)).submatrix
        σ'.symm id := by
  classical
  let := Fintype.ofFinite b
  intro firstColumns lastColumn lowerColumn
  have first (M : Matrix (b ⊕ r') (Unit ⊕ n ⊕ Unit) F)
      (N : Matrix (Unit ⊕ n ⊕ Unit) n' F) :
      M.submatrix σ'.symm id * N = (M * N).submatrix σ'.symm id :=
    (Matrix.submatrix_mul M N σ'.symm id id Function.bijective_id).symm
  rw [Matrix.mul_assoc, lineGaussFrameMatrix, first, lineGaussTriangularForm]
  have columns : vecToMat (z ∘ .inl ∘ .inl) = firstColumns.fromCols lastColumn := by
    ext i (j | j) <;> rfl
  rw [columns]
  simp only [fromBlocks_mul_fromRows, fromCols_mul_fromRows, fromRows_mul, ← Matrix.mul_assoc,
    submatrix_mul_equiv, submatrix_id_id, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]
  congr 1
  cases β <;> ext (i | i) j <;> simp [Finset.mul_sum, lowerColumn] <;> ring

private noncomputable def lineGaussAdelicFrame (X : V'.Splitting V Unit) (β : Bool) :
    Matrix (r' × n') ((LineCoordinates n r ⊕ LineCoordinates n r) ⊕ (r × n)) (𝔸 E) :=
  ((((X.lAdelic ⊗ₖ fromCols A.iCoordᵀ A.kCoordᵀ).fromCols (X.iAdelic ⊗ₖ A.kCoordᵀ)).fromCols
    (cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ))).fromCols
    (((X.kAdelic ⊗ₖ fromCols (A.iAdelicᴴ * stdForm E s')ᵀ A.lCoordᵀ).fromCols
      ((X.iAdelic * stdForm E t) ⊗ₖ A.lCoordᵀ)).fromCols
      (cond β (X.lAdelic ⊗ₖ A.lCoordᵀ) (X.kAdelic ⊗ₖ A.kCoordᵀ)))).fromCols
    (X.iAdelic ⊗ₖ A.iCoordᵀ)

private def LineGaussFrameIdentity (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X]
    {S : Set (FinPlace E)} {π : 𝔸f E →+* F} (rd : ReadsAt S π) (β : Bool) : Prop :=
  ∀ (a : 𝔸 E) (p : Matrix b n F) (y : Matrix r n F) (z : LineCoordinates n r → F),
    let Q := adaptedFrame rd A
    let R := Q.K'.fromRows (Q.I'.fromRows Q.L')
    let U := adaptedFrame rd X
    let G := lineGaussFrameMatrix σ' σ U.K U.L U.I
    let πf (c : 𝔸 E) : F := π c.2
    let w (i : LineCoordinates n r) : 𝔸 E := a * i.isRight.toNat
    ((p * Q.I').fromRows (vecToMat ((lineGaussAdelicFrame A X β).map πf *ᵥ
      ((πf ∘ w ⊕ᵥ z) ⊕ᵥ matToVec y)))).submatrix σ'.symm id =
      G * lineGaussTriangularForm σ β (π a.2) p y z * R

omit [WeilData E] in
private lemma lineGaussFrameIdentity_false (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
    (rd : ReadsAt S π) : LineGaussFrameIdentity A σ' σ X rd false := by
  intro a p y z
  dsimp only
  rw [lineGaussFrameProduct]
  simp +zetaDelta only [lineGaussAdelicFrame, adaptedFrame, RingHom.coe_comp, RingHom.coe_snd,
    iCoord, stdForm, diagonal, Matrix.mul_assoc, vecToMat, mulVec, dotProduct, map_apply,
    sum_sum_type,
    Sum.elim_inl, Function.comp_apply, Prod.snd_mul, Prod.snd_natCast, map_mul, map_natCast,
    Sum.isRight_inl, Bool.toNat_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
    Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, mul_one, sum_prod_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, zero_add, Sum.elim_inr, Finset.sum_add_distrib,
    matToVec, cond_eq_ite, Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq,
    Matrix.add_mul, smul_mul]
  congr 2
  ext i j
  simp only [fromCols_apply_inl, fromCols_apply_inr, kroneckerMap_apply, transpose_apply,
    Prod.snd_mul, map_mul, mul_assoc, Matrix.mul_apply, conjTranspose_apply, of_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.snd_star, mul_one, one_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq, Matrix.add_apply, Matrix.smul_apply, Finset.univ_unique,
    PUnit.default_eq_unit, map_apply, Function.comp_apply, Finset.sum_singleton, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [show (0 : Unit × Unit) = ((), ()) from Subsingleton.elim _ _]
  simp only [mul_left_comm, mul_comm]
  abel

omit [WeilData E] in
private lemma lineGaussFrameIdentity_true (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
    (rd : ReadsAt S π) : LineGaussFrameIdentity A σ' σ X rd true := by
  intro a p y z
  dsimp only
  rw [lineGaussFrameProduct]
  simp +zetaDelta only [lineGaussAdelicFrame, adaptedFrame, RingHom.coe_comp, RingHom.coe_snd,
    iCoord, stdForm, diagonal, Matrix.mul_assoc, vecToMat, mulVec, dotProduct, map_apply,
    sum_sum_type,
    Sum.elim_inl, Function.comp_apply, Prod.snd_mul, Prod.snd_natCast, map_mul, map_natCast,
    Sum.isRight_inl, Bool.toNat_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
    Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, mul_one, sum_prod_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, zero_add, Sum.elim_inr, Finset.sum_add_distrib,
    matToVec, cond_eq_ite, ↓reduceIte, Prod.map_apply, id_eq, Matrix.add_mul, smul_mul]
  congr 2
  ext i j
  simp only [fromCols_apply_inl, fromCols_apply_inr, kroneckerMap_apply, transpose_apply,
    Prod.snd_mul, map_mul, mul_assoc, Matrix.mul_apply, conjTranspose_apply, of_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.snd_star, mul_one, one_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq, Matrix.add_apply, Matrix.smul_apply, Finset.univ_unique,
    PUnit.default_eq_unit, map_apply, Function.comp_apply, Finset.sum_singleton, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [show (0 : Unit × Unit) = ((), ()) from Subsingleton.elim _ _]
  simp only [mul_left_comm, mul_comm]
  abel

end

/-- For adapted A, X there are units κ_β such that, for tame χ, some γ with |γ|² = vol(ϖO) has:
the term `lineTerm` at x = αa, α = `scaleIdele` E, of the standard datum of s·I′ with
I′ = (`adaptedFrame` r A).I', is κ_β γ χ⁻¹(a)χ(ϖā) times that
of s, and 0 unless a is integral off SBar and a, ϖā are units at S. -/
lemma exists_lineTerm_localDatum X [IsBaseAdapted A] [IsBaseAdapted X] : ∃ l : _ → ℂˣ,
  ∀ {F} [SemilocalField F] {S π} {χ : MulChar F _} (r : ReadsAt S π) (h : TameLocalChar χ),
  ∃ γ, ‖γ‖ ^ 2 = (Nat.card h.ResidueRing : ℝ)⁻¹ ∧ ∀ s β v x, let a := x * (scaleIdele
    E)⁻¹.val; lineTerm A X β x (localDatum _ V' v (stdRowDatum σ' χ (s * (adaptedFrame r A).I')) r)
    =
  (l β * γ * ite (idem S.conjClosureᶜ * a.2 ∈ Ô E) (invOnUnits χ (π a.2) / invOnUnits χ
    (π (star a.2) * ϖ.val)) 0) • localDatum W V (lineTermReal A X β a.1 v) (stdRowDatum σ χ s)
    r := by
  let := Fintype.ofFinite b
  choose e d l using (tsum_lineTerm A X · |>.2.choose_spec.choose_spec)
  use (vacuumFactor <| d ·)
  introv
  let Q := adaptedFrame r X
  let H (K L : type_of% Q.K) I := ((fromRows 0 K).fromCols (((fromBlocks 1 0 0 I).submatrix id
    σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id
  let G := H Q.K Q.L Q.I
  have j := (adaptedFrame r A).spec
  extract_lets P R at j
  obtain ⟨⟨j, j', p, q⟩, ⟨γ, _, Γ⟩, u, H', u', _⟩ := j, exists_local_gauss_sum h
    r.hasIntegralConductor_psi, (by use ?_, (H Q.K'ᵀ Q.L'ᵀ Q.I'ᵀ)ᵀ <;> simp [← ext_iff, G, H,
    eq_comm, ite_mem, IsIntMatrix, reindex_equiv σ, reindex_equiv σ', by simpa [← ext_iff,
    IsIntMatrix] using Q.blocks_spec] : IsPrimitiveMatrix O G)
  let ε := invOnUnits χ (R * G).det
  have K (T : type_of% (R * G)) : stdColDatum χ 1 (G * T * R) = ε * stdColDatum χ 1 T := by
    simpa [← det_comm' q p, ← Matrix.mul_assoc] using if_ctx_congr
      ⟨(by simpa [← H'.mul_assoc, *] using u'.mul <| ·.mul j),
      (u.mul · |>.mul j')⟩ (invOnUnits_mul (j'.mul u).det_mem ·.det_mem) (by simp)
  use ε * γ, by simpa [ε, invOnUnits, h.norm_eq_one, isPrimitiveMatrix_iff_isIntegralUnit_det.1
                  ((IsPrimitiveMatrix.mul_iff ⟨j', _, j, p⟩).2 ⟨u, by tauto⟩)]
  introv a
  rw [lineTermReal, e, (by simp [funext_iff, a, Units.smul_def, mul_comm x] : _ ⊕ᵥ _ =
    scaleIdele E • (a * ·.isRight.toNat)), mixedTerm_localDatum r (d β) (stdRowDatum_mem _ _) _ _
    (1 ⊕ᵥ fun (_ : Unit × Unit) t ↦ ε * invOnUnits χ (π a.2) * invOnUnits χ t) fun y
    z ↦ ((congrArg _ ?_).trans
      (K (lineGaussTriangularForm σ β (π a.2) s y z))).trans
      (mul_stdColDatum_lineGaussTriangularForm (χ := χ) σ ε β (π a.2) s y z)]
  · simp [volume_O, Measure.real, Γ, mul_comm (r.ψ _)]
    ring_nf
  · change _ = lineGaussFrameMatrix σ' σ Q.K Q.L Q.I *
      lineGaussTriangularForm σ β (π a.2) s y z * R
    rw [l]
    cases β
    · exact lineGaussFrameIdentity_false A σ' σ X r a s y z
    · exact lineGaussFrameIdentity_true A σ' σ X r a s y z

end GRH
