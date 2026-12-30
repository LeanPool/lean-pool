/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.PartnerAlgebra
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.NearTerms

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Agreeing characters force shared vectors up the flag. For a rational element under which the
Poincaré series' unipotent character agrees with its conjugate, a vector shared by the standard
frame and its image forces a normal form, and primes over g modulo which the frames meet divide a
two-by-two determinant of pairings, which sorts the terms of the unfolded second moment. Sorting
relevant double cosets by compatibility of unipotent characters is standard, also for Bessel
subgroups. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace formulae
toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values of degree
four L-functions for GSp(4), Mem. AMS 782, 2003.

Set-up for this proof: Incoherent and degenerate pairs are negligible. The second moment of the
Poincaré series expands over pairs of rational elements congruent mod g. Discriminant gains, lattice
counts and a weighted Schur test show that degenerate terms and pairs with different Levi parts are
negligible, and that the rest shrink where frames meet mod g; this isolates the main term. Related
work: Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman,
Local spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n),
2023.

Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Positive form on links, lifts to the lattice, dimension and isotropy of links. Primes
where agreeing frames meet divide a determinant; integral Eichler lifts. Integral Eichler
transformations give elements of the level-g unipotent group of a class. Covering lemmas for
weighted sums; counting bounded integral vectors; index of a scaled lattice. Definitions of indices,
discriminants, gauges and class representatives for the crude bounds. Boxed cutoffs for the
arithmetic unipotent group and packing count of boxed frames. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Fin Module Set AddSubgroup  ComplexOrder ENNReal Fintype Function IsAdelic Matrix
  NumberField Pointwise QuotientGroup

namespace Filling

variable {E : Type} [Field E] [CMType E] {σ τ : Type} {𝔰 : Shape} {τ' : Type} [Fintype τ']
  (S : Filling E 𝔰) (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ' E) {R : Type _} [CommRing R]
  [StarRing R] {T : 𝔰.Form R} {S' : Filling E 𝔰}

/-- Liouville inequality for Gram determinants: let Q be totally positive definite, det(aᴴQb) ≠
0, v, v' invertible finite adelic. If x ≥ 0 and x ≤ [det(vᴴaᴴQbv')], then x² ≤ [det v]²·|N
det(aᴴQa)|·|N det(bᴴQb)|·[det v']², N the norm to ℚ, [·] = `genIndex`. -/
lemma liouville_gram [Fintype σ] [Fintype τ] [StablyUnram E] {Q : Matrix τ τ E} (hQ : ∀ w,
    (Q.map (Φ w)).PosDef) (a b : Matrix τ σ E) (v v' : GL σ (𝔸f E)) (h : (aᴴ * Q * b).det ≠ 0) {x}
    (hx : 0 ≤ x) (i : let δ := (vᴴ * (finAdeleMat (aᴴ * Q * b) * v'.val)).det; IsUnit δ → x ≤
    genIndex δ) : x ^ 2 ≤ genIndex v.val.det ^ 2 * (|↑(Algebra.norm ℚ (aᴴ * Q * a).det)| *
  |↑(Algebra.norm ℚ (bᴴ * Q * b).det)| * genIndex v'.val.det ^ 2) := by
  have atPlace (w : InfinitePlace E) :
      ‖Φ w (aᴴ * Q * b).det‖ ^ 2 ≤ ‖Φ w (aᴴ * Q * a).det‖ * ‖Φ w (bᴴ * Q * b).det‖ := by
    have gram := (hQ w).posSemidef.conjTranspose_mul_mul_same ((a.fromCols b).map (Φ w))
    rw [← fromBlocks_toBlocks (_ * _)] at gram
    simpa [map_conjTranspose, RingHom.map_det] using! norm_det_sq_le_of_posSemidef gram
  have normBound : |↑(Algebra.norm ℚ (aᴴ * Q * b).det)| ^ 2 ≤
      |(Algebra.norm ℚ (aᴴ * Q * a).det : ℝ)| * |↑(Algebra.norm ℚ (bᴴ * Q * b).det)| := by
    simp only [abs_norm_eq_prod_norm_sq, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← mul_pow]
    grw [atPlace]
  have indexBound : x ≤ genIndex v.val.det *
      (|↑(Algebra.norm ℚ (aᴴ * Q * b).det)| * genIndex v'.val.det) := by
    simpa [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det] using i
  grw [indexBound, mul_pow, mul_pow, normBound]

/-- The matrix ½·diag(T,T) + N⁻¹·L*L on two copies of X₀⊕Ez, where L is `Filling.zFormPair` T and *
is the conjugate transpose. -/
def linkMetric := (2⁻¹ : E) • (S.ratMiddle E).fromBlocks 0 0 (S.ratMiddle E) + (S.N :
  E)⁻¹ • ((zFormPair (S.ratMiddle E))ᴴ * zFormPair (S.ratMiddle E))

/-- The number |N det(v*Q₁v)|·[det e]², N the norm to ℚ and Q₁ = `Filling.linkMetric`: the squared
discriminant of the lattice with adelic basis v e. -/
def linkDiscSq (e : GL τ' (𝔸f E)) :=
  |↑(Algebra.norm ℚ (vᴴ * S.linkMetric * v).det)| * genIndex e.val.det ^ 2

section

attribute [local simp] finAdeleMat_conjTranspose besselLatticeBasis Matrix.mul_apply
  Matrix.mul_assoc linkMatrix toBesselH

lemma framePair_last_eq_zFormPair_mul (k : T.G) :
  ((framePair k).submatrix id (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top))ᴴ * T.splitGram = zFormPair T *
  linkMatrix k := by
  have row (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (l : 𝔰.BesselIndex) :
      (T.splitGram * g) (𝔰.besselFrame 𝔰.top) l = (T.toRows₂ * g.toRows₂.toRows₁) () l := by
    simp [Shape.Form.splitGram.eq_1, Matrix.mul_apply]
  ext (j | j) l
  · simpa [framePair, Matrix.mul_apply, Matrix.one_apply, linkMatrix, zFormPair] using row 1 l
  · have mulInv := row k⁻¹.val.val l
    rw [U.form_mul_inv_eq k] at mulInv
    simpa [framePair, Matrix.mul_apply, linkMatrix, zFormPair] using mulInv

lemma classCoord_eq_fromBlocks {S : Filling E 𝔰} c : S.classCoord c = fromBlocks 1 0 0
    (((S.classCoordX₀ c).fromCols (fromRows 0 1)).fromBlocks 0 0 1) := by simp [classCoordX₀,
  classCoord, classBasis]

variable {σ τ : Type} {S : Filling E 𝔰} (c : S.Classes)
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E) {γ γ' : S.G E}
  {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} {c' : S.Classes}

/-- The columns of m are the images under `linkMatrix` γ of vectors of the lattice h_cΛ₀ that
are adelic combinations of rational vectors orthogonal to X and γX. -/
def HasIntegralLifts (γ : S.G E) m := ∃ ρ, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w :
  Matrix ρ τ (𝔸f E)), (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
  IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat t * w) ∧ finAdeleMat (linkMatrix γ * t) * w = m

lemma finrank_link (γ : S.G E) : finrank E (link γ) = 𝔰.k + 1 := by
  obtain ⟨v, ⟨⟩, e⟩ := exists_basis_matrix (link γ)
  have := (vᴴ * S.linkForm).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (⟨S.linkForm⁻¹ *ᵥ ‹_›ᴴ *ᵥ ·, by simp_all [middleGram, det_neg,
          ← conjTranspose_mul]⟩), (_ : LinearMap.ker _ = link γ)] at this
  · simp_all [← two_mul]
  · ext
    rw [mem_link_iff_orthogonal]
    simp [← e, star_mulVec_dotProduct]
    simp [star_dotProduct _ (_ *ᵥ _), dotProduct_eq_zero_iff]

lemma gram_classCoordX₀ : (S.classCoordX₀ c)ᴴ * S.latMiddle (𝔸f E) * S.classCoordX₀ c = 1 := by
  simpa [classCoord_eq_fromBlocks,
    splitGram] using! congr(submatrix $(classCoord_conj_splitGram c) 𝔰.indexX₀ 𝔰.indexX₀)

lemma classCoord_gram : (S.classCoord c * finAdeleMat t)ᴴ * (S.latMiddle (𝔸f E)).splitGram *
  (S.classCoord c * finAdeleMat t') = finAdeleMat (tᴴ * S.ratGram * t') := by
    simp [map_splitGram_ratMiddle, ← classCoord_conj_splitGram c]

lemma linkMetric_posDef w : (S.linkMetric.map (Φ w)).PosDef :=
  (by simp [linkMetric, middleGram, IsDiag, Pairwise] :
  S.linkMetric.IsDiag).diagonal_diag ▸ by simp [linkMetric, middleGram, map_ofNat, field, Ne.pos]

lemma gram_linkForm_eq_zero_of_le_link [Fintype σ] [Fintype τ]
    {u : Matrix _ σ E} (h : colSpan v ≤ link γ) (h' : colSpan u ≤
  link γ) : vᴴ * S.linkForm * u = 0 := by
  simp only [Matrix.mul_assoc]
  ext
  apply mem_link_iff_orthogonal.1 <;> solve_by_elim [Exists.intro, mulVec_single_one]

lemma det_gram_linkMetric_ne_zero [Fintype τ] : HasLeftInv v → (vᴴ * S.linkMetric * v).det ≠ 0
  | ⟨_, h⟩ => by apply_fun Φ Classical.ofNonempty; simpa [RingHom.map_det, map_conjTranspose] using
    ((linkMetric_posDef _).conjTranspose_mul_mul_same
    (HasLeftInv.mulVec_injective ⟨_, by simpa using congr(Matrix.map $h (Φ _))⟩)).det_pos.ne'

omit [CMType E] in
lemma card_eq_finrank_colSpan [Fintype σ] [Fintype τ]
    {v : Matrix σ τ E} (h : HasLeftInv v) : card τ =
  finrank E (colSpan v) := by simp [v.mulVecLin.finrank_range_of_inj h.mulVec_injective]

lemma gram_linkMatrix_mul {t : Matrix 𝔰.BesselIndex σ E} {t' : Matrix 𝔰.BesselIndex τ E} (h :
  (isotropicFramePair γ)ᴴ * S.ratGram * t = 0) (h' : (isotropicFramePair γ')ᴴ * S.ratGram * t' = 0)
  (a c : E) : (linkMatrix γ * t)ᴴ * (a • S.ratMiddle E).fromBlocks 0 0 (-c • S.ratMiddle E) *
  (linkMatrix γ' * t') =
  a • (tᴴ * S.ratGram * t') - c • (tᴴ * S.ratGram * ((γ * γ'⁻¹).val.val * t')) := by
  ext i j; obtain ⟨⟩ := isotropicFramePair_mulVec_eq_zero_iff.1 congr($hᵀ i),
    isotropicFramePair_mulVec_eq_zero_iff.1 congr($h'ᵀ j)
  change star (_ *ᵥ _) ᵥ* _ ⬝ᵥ _ *ᵥ _ = a * _ ᵥ* _ ⬝ᵥ _ - c * star (t · i) ᵥ* _ ⬝ᵥ _ *ᵥ _
  simp_all [↓← dotProduct_mulVec, ↓← U.form_mulVec_mulVec γ⁻¹ (t · i), ↓splitGram_mulVec,
    fromBlocks_mulVec, neg_mulVec, dotProduct, mul_add, Finset.mul_sum]; grind

lemma classCoord_mul_framePair {c} : S.classCoord c * finAdeleMat (framePair γ) =
  framePair (S.termPosition c c' γ) := by
  simp [← ext_iff, ↓frameImage_termPosition, classCoord_eq_fromBlocks, forall_fin_succ']

variable {c} {γ : S.G E}

lemma classCoord_mul_isotropicFramePair : S.classCoord c * finAdeleMat (isotropicFramePair γ) =
  isotropicFramePair (S.termPosition c c' γ) := congr(submatrix $classCoord_mul_framePair id _)

lemma isIntMatrix_framePair {k : T.G} {O} : IsIntMatrix O k.val.val → IsIntMatrix O (framePair k) :=
  (by simp [IsIntMatrix, ite_mem, · _])

end

private lemma map_eichlerMap_of_star_zero {A B ι : Type} [CommRing A] [StarRing A]
    [CommRing B] [Fintype ι] [DecidableEq ι] (f : A →+* B) {J : Matrix ι ι A}
    {x u : ι → A} {s : A} (vanish : ∀ i, f (star (x i)) = 0) :
    (eichlerMap J x u s).map f = 1 + vecMulVec (f ∘ x) (f ∘ (star u ᵥ* J)) := by
  have vanishing (j : ι) : f ((star x ᵥ* J) j) = 0 := by
    change f (∑ i, star (x i) * J i j) = 0
    simp only [map_sum, map_mul, vanish, zero_mul, Finset.sum_const_zero]
  ext i j
  simp only [eichlerMap, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, map_sub,
    map_add, Matrix.one_apply, apply_ite f, map_one, map_zero, vecMulVec_apply, map_mul,
    Function.comp_apply, vanishing, mul_zero, sub_zero]

private lemma exists_reduced_flag_eichler [StablyUnram E] (p : Σ i, S'.chosenPlaces i)
    (b : Bool) (r : Ô E) (o : ResField p.2.val → Ô E) (oZero : o 0 = 0)
    (starZero : ∀ q t, S'.reduceAboveG (q, b) (star (o t)) = 0)
    (a : Fin (𝔰.ϱ + 1)) (x : Fin (𝔰.ϱ + 1) → ResField p.2.val)
    (m : 𝔰.BesselIndex → ResField p.2.val)
    (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
    (hx : ∀ d ≥ a, x d = 0) (vanish : ∀ d < a, (m ᵥ* frameImage M) d = 0) :
    ∃ u : S'.latStabilizer, u.val ∈ besselU ∧ simpleRootSum u.val =
      r * (o ∘ (m ᵥ* frameImage M) ⬝ᵥ cons 0 (init (o ∘ x))) ∧
      ∀ q, let f := S'.reduceAboveG (q, b); (intGL.map f ⟨u, u.property⟩).val =
        1 + f r • vecMulVec (frameImage 1 *ᵥ f ∘ o ∘ x) (f ∘ o ∘ (m ᵥ* M)) := by
  obtain ⟨⟨v, Z⟩, _, _, τ, i, _, _, e⟩ :=
    exists_star_vecMul_eq (S'.latMiddle _).splitGram (o ∘ (m ᵥ* M)),
    exists_skew_unit (A := 𝔸f E)
  have : TraceOne (Ô E) := ⟨⟨τ, i⟩, Subtype.ext e⟩
  have ⟨u, n, w, e⟩ :=
    exists_mem_besselU_eq_eichlerMap a (o ∘ x) r Z
      (by simp [Function.comp_apply, hx · ·, oZero])
      (by simp_all [Function.comp_apply, vecMul])
  refine ⟨⟨U.map _ (by simp) (map_splitGram_latMiddle _) u, _, rfl⟩,
    Membership.mem.map_mem_unitriangularOn (f := (Ô E).subtype)
      (show u ∈ (S'.latMiddle (Ô E)).besselU from n),
    by simpa [simpleRootSum] using! congr($(w).val), fun q ↦ ?_⟩
  let f := S'.reduceAboveG (q, b)
  let frame : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) (Ô E) := frameImage 1
  let lift := r • frame *ᵥ o ∘ x
  have vanishes (i : Fin (𝔰.ϱ + 1)) : f (star (o (x i))) = 0 := starZero q (x i)
  have vanished (i : 𝔰.BesselIndex) : f (star (lift i)) = 0 := by
    simp only [lift, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      star_mul', star_sum, Function.comp_apply, map_mul, map_sum, vanishes,
      mul_zero, Finset.sum_const_zero]
  have frameMapped : frame.map f = frameImage 1 := by
    simp only [frame, ← submatrix_map]
    exact congrArg (fun M ↦ M.submatrix id 𝔰.besselFrame)
      (show (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)).map f = 1 by simp)
  have liftMapped : f ∘ lift = f r • (frameImage 1 *ᵥ f ∘ o ∘ x) := by
    funext i
    simp only [lift, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      RingHom.map_mulVec, frameMapped]
  change u.val.val.map f = _
  rw [e, map_eichlerMap_of_star_zero f vanished, liftMapped, Z]
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, f]

/-- Let k ∈ K have an agreeing reduction s with `Filling.FixesNormAtLeast` s x (x is a number), and
let two
integral forms vanish on X and kX. If the determinant δ of their pairings with z and kz is an idele,
then x ≤ [δ] = `genIndex` δ.

Here X is spanned by e₁, …, e_ϱ.

Agreeing characters force shared vectors up the flag. -/
lemma le_genIndex_det_of_fixesNormAtLeast [StablyUnram E] {k x} (s :
  S'.Agrees (S'.reduction k)) {t : Matrix 𝔰.BesselIndex τ' _} {P} (ht : IsIntMatrix (Ô E) t)
  (i : (framePair k.val)ᴴ * t = P) (z : P.submatrix (.map castSucc castSucc) id = 0) (ρ :
  τ' ≃ Unit ⊕ Unit) : let g := .map (fun _ ↦ 𝔰.top) (fun _ ↦ 𝔰.top) ∘ ρ
  IsUnit (P.submatrix g id).det → S'.FixesNormAtLeast (S'.reduction k) x → x ≤
    genIndex (P.submatrix g id).det := by
  intro g u ⟨A, F, G⟩; choose l H using S'.exists_reduceAboveG_eq
  let Q := @of _ _ (Ô E) (⟨_, ht.isInt_conjTranspose · ·⟩) * (frameImage 1).fromCols
    (frameImage (intGL.map (.id _) ⟨_, k.property⟩).val)
  obtain rfl : (Q.map (↑))ᴴ = P := by
    change (Q.map (Ô E).subtype)ᴴ = P
    rw [← i]
    have integralAdjoint : (of fun x y ↦ (⟨_, ht.isInt_conjTranspose x y⟩ : Ô E)).map
        (Ô E).subtype = tᴴ := rfl
    have integralFrame :
        (((frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E))).fromCols
          (frameImage (intGL.map (.id _) ⟨_, k.property⟩).val)).map (Ô E).subtype) =
          framePair k.val := by
      ext a (b | b) <;>
        simp [framePair, frameImage, intGL.map, Matrix.one_apply]; split_ifs <;> rfl
    rw [show Q.map (Ô E).subtype = tᴴ * framePair k.val from
      (Matrix.map_mul ..).trans (congrArg₂ (· * ·) integralAdjoint integralFrame)]
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  let δ : Ô E := (Q.submatrix id g).det
  have detEq : ((Q.map (Ô E).subtype)ᴴ.submatrix g id).det = star (δ : 𝔸f E) := by
    rw [← conjTranspose_submatrix, det_conjTranspose, submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Subring.subtype_apply]
  change IsUnit (((Q.map (Ô E).subtype)ᴴ.submatrix g id).det) at u
  change x ≤ genIndex (((Q.map (Ô E).subtype)ᴴ.submatrix g id).det)
  rw [detEq] at u ⊢
  have indexEq : genIndex (star (δ : 𝔸f E)) = Nat.card (Ô E ⧸ Ideal.span {δ}) := by
    simpa using genIndex_eq_card isOpen_Ô isCompact_Ô δ.property (by simpa using u)
  rw [indexEq, Nat.cast_le]
  let reduction := RingHom.pi fun w : A ↦ S'.reduceAboveG w.val
  have onto : Function.Surjective reduction := by
    intro t
    refine ⟨l fun w ↦ dite _ (t ⟨w, ·⟩) fun _ ↦ 0, ?_⟩
    ext w
    simp [reduction, H]
  have quotientFinite : Finite (Ô E ⧸ Ideal.span {δ}) := Nat.finite_of_card_ne_zero
    (Nat.cast_ne_zero.1 (indexEq.symm.trans_ne (genIndex_pos u.unit).ne'))
  have normCount : (∏ p ∈ A, S'.levelPrime p.1.1) =
      Nat.card (∀ w : A, ResField w.val.1.2.val) := by
    simp [Nat.card_pi, card_resField_eq_levelPrime, ← A.prod_attach]
  have zero (w : A) : reduction δ w = 0 := by
    rcases w with ⟨⟨p, b⟩, h⟩
    change S'.reduceAboveG (p, b) (Q.submatrix id g).det = 0
    rw [(S'.reduceAboveG (p, b)).map_det]
    by_contra n
    obtain ⟨x, fixed⟩ := G _ h
    apply x.property
    have vanish : ∀ a x y, frameImage 1 *ᵥ x =
        frameImage (intGL.map (S'.reduceAboveG (p, b)) ⟨_, k.property⟩).val *ᵥ y → x a = 0 := by
      refine wellFounded_gt.fix fun a ih x y h ↦ ?_
      simp only [← conjTranspose_submatrix, ← ext_iff, conjTranspose_apply, submatrix_apply,
        id_eq, map_apply, Matrix.zero_apply, star_eq_zero, ZeroMemClass.coe_eq_zero, Sum.forall,
        Sum.map_inl, Sum.map_inr] at z
      replace n := by simpa [g, funext_iff, reindex_equiv ρ.symm] using
        eq_zero_of_mulVec_eq_zero (v := (x ⊕ᵥ -y) ∘ g) n (by
          simpa [funext_iff, mulVec_eq_sum, sum_univ_castSucc, reindex_equiv ρ.symm, g, z] using
            (by simp [Q, ← mulVec_mulVec, ← submatrix_map, mulVec_neg, add_neg_eq_zero, h]; rfl :
              Q.map (S'.reduceAboveG _) *ᵥ (x ⊕ᵥ -y) = 0))
      cases a using lastCases
      · simp [n]
      rename_i a
      let o t := l (Pi.single (p, b) t) - l 0
      have G q t : S'.reduceAboveG (q, b) (star (o t)) = 0 := by
        cases b <;> simp_all [o, reduceAboveG]
      refine (exists_mulVec_eq_of_annihilator _ _ (.Iio a.succ) (.Iio 𝔰.top) (cons 0 (init x))
        (cons 0 (init y)) fun m c c' ↦ ?_
        ).elim fun x ⟨_, h, e, _⟩ ↦ (e a.succ (by simp) ▸ ih _ (by simp) _ _ h :)
      let A M x := o ∘ (m ᵥ* frameImage M) ⬝ᵥ cons 0 (init (o ∘ x))
      have' := (S'.inv_gIdele_smul_mem_iff (A 1 x - A _ y)).1
        ((S'.forall_selfDualChar_mul_eq_one_iff _).1 fun r ↦ _) (p, b)
      · simpa [A, dotProduct, sum_univ_succ, init, o, H] using this
      -- the Eichler map over Ô of a multiple of a vector of the flag and a form
      have zero : o 0 = 0 := by simp [o]
      obtain ⟨⟨u, hu, w, e⟩, u', hu', _⟩ :=
        exists_reduced_flag_eichler p b r o zero G _ x m 1 (ih · · x y h) c,
        exists_reduced_flag_eichler p b r o zero G _ y m _ (by simp [n]) c'
      have := s _ _ hu hu' ?_
      · simpa [unipotentChar, *, Units.smul_def, mul_sub, mul_left_comm r.val,
          AddChar.map_sub_eq_div, (S'.selfDualChar.val_isUnit _).div_eq_one_iff_eq]
      funext j v
      apply (S'.idOrInvAdjoint b).injective
      obtain rfl | hne := eq_or_ne ⟨j, v⟩ p
      · simp only [Pi.mul_apply, map_mul, ← intGL_map_reduceAboveG, Units.ext_iff,
          Units.val_mul, comp_def, o, map_sub, Pi.single_eq_same, Pi.zero_apply, sub_zero,
          Subgroup.subtype_apply, vecMul_one, add_mul, one_mul, Algebra.smul_mul_assoc,
          vecMulVec_mul, mul_add, mul_one, Algebra.mul_smul_comm, mul_vecMulVec,
          mulVec_mulVec, _root_.add_right_inj, *]
        erw [mul_inclMatrix]
      · simp only [Pi.mul_apply, map_mul, ← intGL_map_reduceAboveG, Units.ext_iff,
          Units.val_mul, comp_def, o, map_sub, ne_eq, Prod.mk.injEq, and_true, not_false_eq_true,
          Pi.single_eq_of_ne, Pi.zero_apply, sub_self, ← Pi.zero_def, mulVec_zero,
          vecMul_one, vecMulVec_zero, smul_zero, add_zero, one_mul, Subgroup.subtype_apply,
          mul_one, *]
    exact funext fun a ↦ vanish a _ _ (by
      simpa [← intGL_map_reduceAboveG, mul_inclMatrix, Units.smul_def] using! fixed.symm)
  have kernel : Ideal.span {δ} ≤ RingHom.ker reduction := by
    exact (Ideal.span_singleton_le_iff_mem _).2 (funext zero)
  exact (F.trans_eq normCount).trans
    (Nat.card_le_card_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ kernel onto))

variable {S : Filling E 𝔰} [StablyUnram E] {α ι E' : Type _} [Fintype ι] {A : Set α} [Field E']
  [NumberField E']

section

open MatMul

omit [StablyUnram E] in
private lemma conjTranspose_eichler_mul_mul {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    {J : Matrix n n E} (hJ : Jᴴ = J) {x u : Matrix n m E} {s : Matrix m m E} {g τ : E}
    (hxu : xᴴ * J * u = 0) (hxx : xᴴ * J * x = 0) (h_skew : sᴴ = -s) (hg : star g = g)
    (hτ : τ + star τ = g) :
    (1 + g • (x * (uᴴ * J) - (u + x * (τ • (uᴴ * J * u) - s)) * (xᴴ * J)))ᴴ * J *
      (1 + g • (x * (uᴴ * J) - (u + x * (τ • (uᴴ * J * u) - s)) * (xᴴ * J))) = J := by
  -- Expand: the products through `xᴴ J u`, `xᴴ J x`, `uᴴ J x` vanish, and the rest cancels.
  have hux : uᴴ * J * x = 0 := by
    simpa [Matrix.mul_assoc, hJ] using congrArg conjTranspose hxu
  have h_zero (v : Matrix m n E) : xᴴ * (J * (u * v)) = 0 ∧ xᴴ * (J * (x * v)) = 0 ∧
      uᴴ * (J * (x * v)) = 0 := by
    simp only [← Matrix.mul_assoc, hxu, hxx, hux, Matrix.zero_mul, and_self]
  simp [h_skew, hJ, hg, eq_sub_of_add_eq' hτ, h_zero, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add]
  module

omit [StablyUnram E] in
/-- Eichler maps along the columns `e_{p b}` are unitriangular. Let `J = S.ratGram` be the Gram
matrix over `E` of the filling-theorem data `S`. Let `x` have the columns `e_{p b}`. Let the columns
of `u` have coordinate `0` at the dual vector `e*_a` (index `eStar a`) whenever `a ≤ p b'` for some
`b'`. Then entry `(i, j)` of Eichler's matrix `x uᴴ J - (u + x (τ uᴴ J u - s)) xᴴ J` is `0` whenever
`FI.level j ≤ FI.level i`. -/
private lemma eichler_apply_eq_zero_of_level_le {m : Type} [Fintype m] {p : m → Fin 𝔰.ϱ}
    {u : Matrix 𝔰.BesselIndex m E} {x : Matrix 𝔰.BesselIndex m E} (s : Matrix m m E) (τ : E)
    (hu_zero : ∀ (a : Fin 𝔰.ϱ) (b b' : m), a ≤ p b' → u (eStar a) b = 0)
    (hx : inclMatrix E (fun b : m ↦ (Sum.inl (p b) : 𝔰.BesselIndex)) = x) :
    ∀ i j : 𝔰.BesselIndex, FI.level j ≤ FI.level i →
      (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram)) i j =
        0 := by
  classical
  have selected (i : 𝔰.BesselIndex) (b : m) : x i b = if Sum.inl (p b) = i then 1 else 0 := by
    rw [← hx]
    simp [inclMatrix, eq_comm]
  have dualRow (b : m) (j : 𝔰.BesselIndex) :
      (xᴴ * S.ratGram) b j = if eStar (p b) = j then 1 else 0 := by
    have entry := splitGram_eq_ite_oppositeIndex (T := S.ratMiddle E)
      (Sum.inl (p b)) j (.inl (p b).isLt)
    simp only [Matrix.mul_apply, conjTranspose_apply, selected, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, entry, oppositeIndex]
    rfl
  have uRow (b : m) (a : Fin 𝔰.ϱ) :
      (uᴴ * S.ratGram) b (Sum.inl a) = star (u (eStar a) b) := by
    simp [Matrix.mul_apply, conjTranspose_apply, mul_ite]
  intro i j order
  let W := τ • (uᴴ * S.ratGram * u) - s
  change (x * (uᴴ * S.ratGram)) i j - ((u + x * W) * (xᴴ * S.ratGram)) i j = 0
  have first : (x * (uᴴ * S.ratGram)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases position : Sum.inl (p b) = i
    · subst i
      rcases j with a | (a | a)
      · have bound : a ≤ p b := order
        rw [uRow, hu_zero a b b bound, star_zero, mul_zero]
      · simp only [FI.level, Sum.elim_inl, Sum.elim_inr] at order
        exact ((p b).isLt.not_ge order).elim
      · simp only [FI.level, Sum.elim_inl, Sum.elim_inr] at order
        omega
    · rw [selected, ite_eq_right position, zero_mul]
  have second : ((u + x * W) * (xᴴ * S.ratGram)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases position : eStar (p b) = j
    · subst j
      rcases i with a | (a | a)
      · simp only [FI.level, Sum.elim_inl, Sum.elim_inr] at order
        omega
      · simp only [FI.level, Sum.elim_inr, Sum.elim_inl] at order
        omega
      · have bound : a ≤ p b := by
          simp only [FI.level, Sum.elim_inr] at order
          omega
        have xZero (c : m) : x (eStar a) c = 0 := by simp [selected]
        have correctionZero : (x * W) (eStar a) b = 0 := by simp [Matrix.mul_apply, xZero]
        simp [Matrix.add_apply, hu_zero a b b bound, correctionZero]
    · rw [dualRow, ite_eq_right position, mul_zero]
  rw [first, second, sub_self]

omit [StablyUnram E] in
/-- Eichler maps have level `M = S.g`. Let `J = S.ratGram` be the Gram matrix. Let the columns of
`x` and `u` lie in the lattice of the class `c`, let the matrix `s` and the number `τ` be integral,
and let the rational isometry `γ` have the matrix `1 + M (x uᴴ J - (u + x (τ uᴴ J u - s)) xᴴ J)`.
Then `M⁻¹ (γ' - 1)` has entries in `Ô`, where `γ' = S.termPosition c c γ` is `γ` written in
the basis of the lattice and `S.gIdele` is `M` as a unit of the finite adeles. -/
private lemma isIntMatrix_ideleM_inv_smul_eichler (c : S.Classes) {m : Type} [Fintype m]
    {x u : Matrix 𝔰.BesselIndex m E} {s : Matrix m m E}
    (hx : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat x))
    (hu : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat u))
    (hs : IsIntMatrix (Ô E) (finAdeleMat s)) {τ : E} (hτ : algebraMap E (𝔸f E) τ ∈ Ô E)
    {γ : S.G E} (h_val : γ.val.val = 1 + (S.g : E) •
      (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram))) :
    IsIntMatrix (Ô E) (S.gIdele⁻¹ • ((S.termPosition c c γ).val.val - 1)) := by
  classical
  -- In the basis of the lattice this is the same expression in integral matrices, as
  -- `classCoord_conj_splitGram` moves `J` to that basis.
  have hJ : IsIntMatrix (Ô E) (S.latMiddle (𝔸f E)).splitGram :=
    S.isUnimodular_latMiddle.splitGram.isIntMatrix
  let J' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latMiddle (𝔸f E)).splitGram
  let X : Matrix 𝔰.BesselIndex m (𝔸f E) := S.classCoord c * finAdeleMat x
  let V : Matrix 𝔰.BesselIndex m (𝔸f E) := S.classCoord c * finAdeleMat u
  let W : Matrix m m (𝔸f E) := algebraMap E (𝔸f E) τ • (Vᴴ * (J' * V)) - finAdeleMat s
  have h_inner : IsIntMatrix (Ô E) W :=
    ((hu.isInt_conjTranspose.mul (hJ.mul hu)).smul hτ).sub hs
  have h_eq : S.gIdele⁻¹ • ((S.termPosition c c γ).val.val - 1) =
      (X * Vᴴ - (V + X * W) * Xᴴ) * J' := by
    simp [h_val, X, V, W, J', ↓inv_smul_eq_iff, coe_termPosition, Matrix.map_add,
      Matrix.map_sub, gIdele, Units.smul_def, ← classCoord_conj_splitGram c, Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, finAdeleMat_conjTranspose,
      map_splitGram_ratMiddle, classCoord, Matrix.mul_add]
  rw [h_eq]
  exact ((hx.mul hu.isInt_conjTranspose).sub
    ((hu.add (hx.mul h_inner)).mul hx.isInt_conjTranspose)).mul hJ

attribute [local simp] classCoord finAdeleMat_conjTranspose map_splitGram_ratMiddle
  IsHermUnit.conjTranspose_eq Matrix.mul_apply funext_iff inclMatrix

/-- Let x have columns e_{p(b)}, let u have columns in h_cΛ₀ orthogonal to all e_a with a ≤ max
p, and s be integral skew-hermitian. Then 1 + g(x u*J − (u + x(τ u*Ju − s)) x*J) lies in
𝐔_c(g) for some τ ∈ E, and fixes the frame if u is orthogonal to it. -/
lemma exists_mem_classUnip c {m} [Fintype m] (p : m → _) (u : Matrix 𝔰.BesselIndex m E) s {x}
    (h₀ : ∀ a b b', a ≤ p b' → u (eStar a) b = 0) (h : sᴴ = -s) (hu :
  IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat u)) (hs : IsIntMatrix (Ô E) (finAdeleMat s)) (e :
  inclMatrix E (.inl <| p · : _ → 𝔰.BesselIndex) = x) : ∃ γ ∈ S.classUnip c, ((∀ b a,
  (uᴴ * S.ratGram) b (𝔰.besselFrame a) = 0) → γ ∈ S.classUnip₀ c) ∧ ∃ τ : E, γ.val.val = 1 + (S.g :
  E) • (x * (uᴴ * S.ratGram) - (u + x * (τ • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram)) := by
  have ⟨_, τ, _, _, hτ, _⟩ := ‹StablyUnram E›.exists_i_c₀
  have orthogonal : xᴴ * S.ratGram * u = 0 := by
    ext b b'
    simp [← e, splitGram, Matrix.one_apply, h₀ (p b) b' b le_rfl]
  have isotropic : xᴴ * S.ratGram * x = 0 := by
    ext b b'
    simp [← e, splitGram, Matrix.one_apply]
  have frame (b : m) (a : Fin (𝔰.ϱ + 1)) : (xᴴ * S.ratGram) b (𝔰.besselFrame a) = 0 := by
    induction a using Fin.lastCases <;> simp [← e, splitGram, Matrix.one_apply]
  have integral : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMat x) := by
    simp [← e, IsIntMatrix, ↓classCoord_eq_fromBlocks, ite_mem, Matrix.one_apply]
  let A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E :=
    x * (uᴴ * S.ratGram) -
      (u + x * ((S.g * τ : E) • (uᴴ * S.ratGram * u) - s)) * (xᴴ * S.ratGram)
  have unitary : (1 + (S.g : E) • A)ᴴ * S.ratGram * (1 + (S.g : E) • A) = S.ratGram := by
    have scalar : star (S.g : E) = S.g := star_natCast _
    have trace : (S.g * τ : E) + star (S.g * τ : E) = S.g := by
      simp [← coe_star_ringOfIntegers, eq_sub_of_add_eq' hτ]
      ring
    exact conjTranspose_eichler_mul_mul IsHermUnit.conjTranspose_eq orthogonal isotropic
      h scalar trace
  let γ : S.G E := U.of IsHermUnit.isUnit _ unitary
  have triangular : ∀ i j : 𝔰.BesselIndex, FI.level j ≤ FI.level i →
      γ.val.val i j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) i j := by
    intro i j h
    have vanish : A i j = 0 := eichler_apply_eq_zero_of_level_le s _ h₀ e i j h
    simp [γ, ↓U.val_of_coe, vanish]
  have level : IsIntMatrix (Ô E) (S.gIdele⁻¹ • ((S.termPosition c c γ).val.val - 1)) :=
    isIntMatrix_ideleM_inv_smul_eichler c integral hu hs (coe_mem_Ô (S.g * τ : 𝓞 E))
      (by simp [γ, A])
  have member : γ ∈ S.classUnip c := ⟨mem_besselU.2 triangular,
    S.principalLevel_eq_unitaryLevel.ge
      (S.isUnimodular_latMiddle.splitGram.mem_unitaryLevel S.gIdele_mem level)⟩
  refine ⟨γ, member, fun fixed ↦ ⟨member, member.1, fun i ↦ forall_mem_range.2 fun a ↦ ?_⟩,
    S.g * τ, rfl⟩
  simp [γ, A, fixed, frame, Matrix.mul_assoc, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.one_apply]

lemma exists_eichler_classUnip c a {l} (h : ∀ j, ¬IsFreeEntry (a, j) → l j = 0) (k :
  algebraMap .. ∘ l ᵥ* (classBasis c).val ∈ intVectors (Ô E) _) (s : skewAdjoint (𝓞 E)) : ∃ γ :
  S.classUnip c, ∀ b j, j ≠ eStar a ∨ l = 0 → γ.val.val (.inl
  b) j = ite (.inl b = j) 1 0 + S.g * ite (b = a) (l j + ite (j = eStar a) s.val.val 0) 0 := by
  obtain ⟨u, rfl⟩ := S.ratGram.vecMul_surjective_iff_isUnit.2 IsHermUnit.isUnit l
  let X := inclMatrix E (fun i : Fin 1 ↦ (Sum.inl (![a] i) : 𝔰.BesselIndex))
  obtain ⟨γ, mem, _, τ, e⟩ := exists_mem_classUnip c ![a] (of ![u])ᴴ !![s.val]
    (x := X) (by aesop)
    (Matrix.ext (by simp [← coe_star_ringOfIntegers]))
    (S.isUnimodular_latMiddle.splitGram.isUnit_det_and_isIntMatrix_inv.rec fun _
    i ↦ by simpa [← classCoord_conj_splitGram c, *, -cons_mul] using
    (IsIntMatrix.mul (M := finAdeleMat (of ![u] * S.ratGram) * (classBasis c).val) (fun 0 ↦
    k) i).isInt_conjTranspose) (fun 0 0 ↦ coe_mem_Ô _) rfl
  have basisEntry (b : Fin 𝔰.ϱ) : X (.inl b) 0 = if b = a then 1 else 0 := by
    simp [X, inclMatrix, eq_comm]
  have dualEntry (j : 𝔰.BesselIndex) : (Xᴴ * S.ratGram) 0 j =
      if j = eStar a then 1 else 0 := by
    have entry := splitGram_eq_ite_oppositeIndex (T := S.ratMiddle E) (Sum.inl a) j (.inl a.isLt)
    simp [X, inclMatrix, Matrix.mul_apply, oppositeIndex, eq_comm]
  have rowEntry (j : 𝔰.BesselIndex) : ((of ![u])ᴴᴴ * S.ratGram) 0 j =
      (u ᵥ* S.ratGram) j := by
    rw [conjTranspose_conjTranspose, Matrix.mul_apply]
    rfl
  refine ⟨⟨γ, mem⟩, fun b j condition ↦ ?_⟩
  rw [e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one,
    basisEntry, rowEntry, dualEntry]
  obtain different | zero := condition
  · simp [different, ite_mul]
  · have uZero : u = 0 := by
      apply vecMul_injective_of_isUnit (IsHermUnit.isUnit (J := S.ratGram))
      exact zero.trans (zero_vecMul S.ratGram).symm
    subst u
    by_cases equal : j = eStar a
    · subst j
      simp [X, Matrix.add_apply, Matrix.mul_apply, ite_mul]
    · simp [equal]

end

/-- Colour A with at most N colours so that elements of one colour are R-related. If every
nonempty subset of A of pairwise R-related elements has total weight at most x, then A has
total weight at most Nx. -/
lemma tsum_le_of_encard_range_le {β} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞} {w : α → ℝ≥0∞} (φ :
  A → β) (h : encard (range φ) ≤ N) (r : ∀ a b, φ a = φ b → R a b) (H : ∀ B ⊆ A, ∀ _ ∈ B,
  (∀ a ∈ B, ∀ b ∈ B, R a b) → ∑' a : B, w a ≤ x) : ∑' a : A, w a ≤ N * x := by
  grw [← tsum_fiberwise _ (rangeFactorization φ), ← h, ← tsum_set_const, tsum_le_tsum]
  rintro ⟨_, b, ⟨⟩⟩
  let fiber : Set A := rangeFactorization φ ⁻¹' {rangeFactorization φ b}
  let B : Set α := Subtype.val '' fiber
  change (∑' a : fiber, w a.val.val) ≤ x
  have imageSum : (∑' a : B, w a.val) = ∑' a : fiber, w a.val.val :=
    tsum_image w Subtype.val_injective.injOn
  rw [← imageSum]
  apply H B (fun _ ⟨u, _, eq⟩ ↦ eq ▸ u.property) b
    (⟨b, by simp [fiber], rfl⟩ : (b : α) ∈ B)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact r u v ((congrArg Subtype.val (show rangeFactorization φ u = _ from hu)).trans
    (congrArg Subtype.val (show rangeFactorization φ v = _ from hv)).symm)

lemma tsum_le_of_colouring {β} [AddCommGroup β] (f : α → ι → β) {K K'} (k : relIndex K K' ≠ 0) (h :
  ∀ a ∈ A, ∀ i, f a i ∈ K') (w : α → ℝ≥0∞) x : (∀ B ⊆ A, ∀ _ ∈ B, (∀ a ∈ B, ∀ b ∈ B, ∀ i, f a
  i - f b i ∈ K) → ∑' a : B, w a ≤ x) → ∑' a : A, w a ≤ .ofReal (K.relIndex K' ^ card ι) * x := by
  have := fintypeOfIndexNeZero k
  apply tsum_le_of_encard_range_le (QuotientAddGroup.mk' (K.addSubgroupOf _) ⟨_, h _ ·.property ·⟩)
  · grw [encard_le_card]
    simp [relIndex, index]
  · simp [funext_iff, QuotientAddGroup.eq_iff_sub_mem, mem_addSubgroupOf]

/-- If f maps A injectively to vectors in E^ι whose entries are algebraic integers of absolute
value at most r at every infinite place, then A has at most (1 + 2r)^(2|ι|m) elements, m the
number of infinite places. -/
lemma encard_integral_le [PlaceEmbedding E'] {r} (f : α → ι → E') (o : 0 ≤ r)
    (h : ∀ a ∈ A, ∀ i, IsIntegral ℤ (f a i) ∧ ∀ v, ‖Φ v (f a i)‖ ≤ r) (j : InjOn f A) :
    A.encard ≤ ENNReal.ofReal ((1 + 2 * r) ^ (card ι * numInfPlaces E' * 2)) := by
  grw [encard_le_of_separated (f := fun x (i, v) ↦ Φ v (f x i)) _root_.one_pos o fun _ a _ b ↦ by
    simpa [← not_lt, pi_norm_lt_iff] using (j a b ∘ funext ∘ forall_imp fun _ ↦ eq_of_sub_eq_zero ∘
      eq_zero_of_norm_Φ (by grind [IsIntegral.sub])).mt] <;> simp_all [pi_norm_le_iff_of_nonneg]

variable [IsCMField E'] [StablyUnram E'] {c : (𝔸f E')ˣ} (j : Fin (𝔰.ϱ + 2))

lemma submoduleIndex_smul_intVectors (hc : ↑c ∈ Ô E') : submoduleIndex (c • intVectors (Ô E') ι)
  (intVectors ..) = genIndex c.val ^ card ι := by simpa [colLattice,
  c.smul_def] using! submoduleIndex_colLattice_intVectors (n := ι) (M := c • 1) (.smul hc .one)

omit [Fintype ι] in
lemma submoduleIndex_smul_ne_zero [Finite ι] (hc : ↑c ∈ Ô E') :
    submoduleIndex (c • intVectors (Ô E') ι) (intVectors ..) ≠ 0 := by
  let _ := Fintype.ofFinite ι
  exact_mod_cast (submoduleIndex_smul_intVectors hc).trans_ne (pow_pos (genIndex_pos c) _).ne'


/-- The set of indices a in {0,…,ϱ−1} with a < j. -/
abbrev IndexBelow := {a : Fin 𝔰.ϱ // a.val < j}

variable {E : Type} [Field E] [CMType E] [StablyUnram E] {𝔰 : Shape} (S : Filling E 𝔰)
  (c : S.Classes) {R : Type*} (j : Fin (𝔰.ϱ + 2)) (Z : Matrix _ (Fin (𝔰.ϱ + 1)) R) [CommRing R]
  (c' γ γ') (k : S.GFin)

/-- The submatrix of the first ϱ rows of Z, with all columns; for Z = Z(γ), the products of γf
with the basis of X. -/
abbrev xRows {𝔰 : Shape} {R : Type*} (Z : Matrix _ (Fin (𝔰.ϱ + 1)) R) :=
  Z.submatrix (@castSucc 𝔰.ϱ) id

/-- The square matrix whose rows a < j are those of Z and whose other rows are those of the
identity matrix. -/
def paddedLeading := of fun a b ↦ ite (a.val < ↑j) (Z a b) (ite (a = b) 1 0)

@[simp] lemma det_paddedLeading {j Z} : (@paddedLeading 𝔰 R j Z _).det = leadingMinor Z j := by
  erw [paddedLeading, leadingMinor,
    (Z.submatrix (↑) (↑)).det_submatrix_equiv_self (castLEquiv j.is_le)]
  convert! Z.det_piecewise_one_eq_submatrix_det {a | a.val < j} <;> aesop

/-- For a matrix γ on V, the submatrix of rows in the X₀⊕Ez block and columns at the frame
indices: the middle coordinates of γf. -/
abbrev frameMiddle γ := (@frameImage R 𝔰 γ).toRows₂.toRows₁

/-- For a class c, the function sending a subspace V of X₀ to the discriminant
`Filling.sublatticeDisc` of L_c ∩ V, L_c the part in X₀ of the lattice of c. -/
def latticeDisc := sublatticeDisc (S.gram_classCoordX₀ c)

/-- The index [M : M ∩ aM'] (0 if infinite): M consists of the (h(kf_l, y))_l for integral y in
h_c⁻¹(V ⊗ 𝔸_f), V ⊂ X₀; M' is spanned by the (h(kf_l, e_i))_l. -/
def frameValueIndex (a : (𝔸f E)ˣ) V := submoduleIndex (a • colLattice _
  (xRows ((S.latMiddle _).frameGram k))ᴴ) (colLattice (Ô E) ((frameMiddle k.val.val)ᴴ * S.latMiddle
  (𝔸f E) * (S.classCoordX₀ c * (sublatticeBasis (gram_classCoordX₀ c) V).val)))

/-- For j and adelic k, the index of the Ô-span of the conjugated first min(j,ϱ) rows of Z(k) in the
Ô-span of the conjugated first ϱ rows (0 if infinite). -/
def xRowsIndex := submoduleIndex (colLattice (Ô E) (((S.latMiddle _).frameGram k).submatrix
  (·.val.castSucc : IndexBelow j → _) id)ᴴ) (colLattice _ (xRows ((S.latMiddle _).frameGram k))ᴴ)

variable (c : S.Classes) (c' : S.Classes) (γ : ↥(S.G E)) (γ₁ : ↥(S.G E)) {S₁ : Filling E 𝔰}
  {j' : Fin (𝔰.ϱ + 2)} {γ₂ : ↥(S₁.G E)}

/-- The index of the Ô-span of the e_a and ke_a in Λ₀ ∩ (X + kX), all adelic. -/
def saturationIndex := submoduleIndex (colLattice (Ô E) (isotropicFramePair k))
  (intVectors .. ⊓ (colSpan (isotropicFramePair k)).restrictScalars _)

/-- The product disc(L_c ∩ T)·o·𝔡, where T = `commonLink` γ γ', k = h_c⁻¹γh_c', o =
`Filling.frameValueIndex` for k, a = 1, V = T, and 𝔡 = `Filling.saturationIndex` k. -/
def pairInvariant c c' γ γ' := S.latticeDisc c (commonLink γ γ') * S.frameValueIndex c
  (S.termPosition c c' γ) 1 (commonLink γ γ') * S.saturationIndex (S.termPosition c c' γ)

/-- For a class c and a pair p = (c',γ), the finite adelic element h_c⁻¹γh_{c'}. -/
abbrev termElem (p : S.Classes × S.G E) := S.termPosition c p.1 p.2

/-- For j ≤ ϱ+1 and γ, the absolute norm to ℚ of the leading minor D_j of Z(γ), divided by
N^{2f} when j = ϱ+1. -/
def minorNorm := |(Algebra.norm ℚ (leadingMinor (S.frameProducts γ₁) j) : ℝ)| / S.N ^
  (2 * (j - 𝔰.ϱ) * numInfPlaces E)

/-- The gauge 𝐠* = max(∏_v|𝐠(γ)|_v, N^f·`Filling.minorNorm` j γ)/(i(k)·i(k⁻¹)), where k = h_c⁻¹γh_c'
and i = `Filling.xRowsIndex` j. -/
def classGauge := (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) /
  (S.xRowsIndex j (S.termPosition c c' γ) * S.xRowsIndex j (S.termPosition c c' γ)⁻¹)

/-- γ is near (`Filling.IsNear`) and is the chosen representative of its double coset 𝐔⁰_c(g) γ
𝐔⁰_c'(g). -/
def IsNearRep := S.IsNear γ ∧ (DoubleCoset.mk (S.classUnip₀ c) (S.classUnip₀ c') γ).out = γ

/-- For p = (c', γ) and a function n with natural values, the weight n(h_c⁻¹γh_c')^(−k), k =
|κ|, in [0, ∞], with the inverse of 0 read as 0. -/
def invPowWeight (n : _ → ℕ) p := ENNReal.ofReal (n (S.termElem c p) ^ 𝔰.k)⁻¹

/-- The weight M_i⁻¹·disc(L_c ∩ V)^(−k−1)·([Ô : gÔ]^min(j,ϱ)·o)^(−k)·𝔡^(−k), with M_i =
`Filling.countWeight` i, o = `Filling.frameValueIndex` (a = 1) at the term p, 𝔡 =
`Filling.saturationIndex` at the term p'. -/
def termWeight i c (p p' : S.Classes × S.G E) V :=
  .ofReal (S.countWeight i)⁻¹ * (.ofReal (S.latticeDisc c V ^ (𝔰.k + 1))⁻¹ *
  (S.invPowWeight c (submoduleIndex (S.gIdele • intVectors (Ô E) (IndexBelow j)) (intVectors ..) *
  S.frameValueIndex c · 1 V) p * S.invPowWeight c S.saturationIndex p'))

/-- For congruent kept terms γ, γ' (`Filling.IsNearRep`) of level j, the weight `Filling.termWeight`
of (γ, γ') for the space T° = `commonLink` γ γ' and its codimension; otherwise 0. -/
def pairWeight c c' γ γ' := ite (S.CongruentTerms c c' γ γ' ∧
  (S.IsNearRep c c' γ ∧ S.HasLevel j γ) ∧ S.IsNearRep c c' γ' ∧ S.HasLevel
  j γ') (S.termWeight j (𝔰.k - finrank E (commonLink γ γ')) c (c', γ) (c', γ') (commonLink γ γ')) 0

/-- For p = (c', γ): `Filling.IsNearRep` holds, γ has level j, and γ lies over (c, s, c') for some s
with SBar-component t in a fixed decomposition 𝐆 ≃ 𝐆/SBar × SBar. -/
def IsLabelledTerm (t : S.reducedImage besselS) (p : S.Classes × S.G E) :=
  (S.IsNearRep c p.1 p.2 ∧ S.HasLevel j p.2) ∧ ∃ s, p.2 ∈ S.termsOver c
  s p.1 ∧ (Subgroup.groupEquivQuotientProdSubgroup s).2 = t

section

omit [StablyUnram E]

lemma HasLevel.minorNorm_pos (h : S₁.HasLevel j' γ₂) : 0 < S₁.minorNorm j' γ₂ := by simp [minorNorm,
  h.2, _root_.pos_iff_ne_zero]

lemma HasLevel.inv {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {γ} (h : S.HasLevel j γ) : S.HasLevel j
  γ⁻¹ := by
  have gram : S.frameProducts γ⁻¹ = (S.frameProducts γ)ᴴ := by
    simpa only [← Matrix.coe_units_inv, ← InvMemClass.coe_inv] using
      (Filling.frameGram_inv (T := S.ratMiddle E) (γ := γ))
  have lead (l : Fin (𝔰.ϱ + 2)) : leadingMinor (S.frameProducts γ⁻¹) l =
      star (leadingMinor (S.frameProducts γ) l) := by
    simp only [gram, leadingMinor, ← conjTranspose_submatrix, det_conjTranspose]
  have disc : S.termDisc γ⁻¹ = S.termDisc γ := by
    change frameDisc (S.N : E) (S.frameProducts γ⁻¹) = frameDisc (S.N : E) (S.frameProducts γ)
    simp only [frameDisc, lead]
    rw [gram, det_conjTranspose, star_star, star_star]
    ring
  exact ⟨h.1.inv, (lead j).trans_ne (star_ne_zero.2 h.2.1), disc.symm ▸ h.2.2⟩

lemma HasLevel.paddedLeading_mul_inv (h : S₁.HasLevel j' γ₂) : paddedLeading j'
  (S₁.frameProducts γ₂) * (paddedLeading j' (S₁.frameProducts γ₂))⁻¹ = 1 := by simp [h.2]

/-- Shared vectors: if γ has level j and b ≥ j (indices from 0), the combination of the frame γf
given by column b of the inverse of `Filling.paddedLeading` j Z(γ) lies in the span of the frame
f. -/
lemma HasLevel.exists_shared_frame_vector (h : S₁.HasLevel j' γ₂) {b} (h₀ : ↑j' ≤ b.val) : ∃ w,
  frameImage 1 *ᵥ w = frameImage γ₂.val.val *ᵥ col (paddedLeading j' (S₁.frameProducts γ₂))⁻¹ b :=
  (exists_frameImage_eq_of_isNormalForm h.1 (col 1 b)).imp fun w ⟨x, s, r⟩ ↦ by simp [r,
  ← mulVec_single_one, h.2, show Pi.single b 1 = paddedLeading j' (S₁.frameProducts γ₂) *ᵥ x by
  have := frameProducts_mulVec_of_frameImage_eq r; simp_all [paddedLeading, mulVec_eq_sum,
    funext_iff]; grind]

end

/-- Let the columns of n be orthogonal to both frames f and kf. Then the adjoint of the first ϱ
rows of Z(k), times minus the e_a-coordinates of n, equals the matrix of T-products of the
middle parts of kf and of n. -/
lemma xRows_conjTranspose_mul_eq {R σ} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {k :
  T.G} {n : Matrix 𝔰.BesselIndex σ R} : (isotropicFramePair k)ᴴ * T.splitGram * n = 0 →
  zFormPair T * linkMatrix k * n = 0 → (xRows (T.frameGram k))ᴴ * -n.toRows₁ = (frameMiddle
  k.val.val)ᴴ * T * n.toRows₂.toRows₁ := by
  intro isotropic last
  have topRow (a : Fin 𝔰.ϱ) (j : σ) :
      (T.splitGram * n) (.inl a) j = n (eStar a) j := by
    simp [Shape.Form.splitGram, Matrix.mul_apply, sum_sum_type]
  have bottomRow (a : Fin 𝔰.ϱ) (j : σ) :
      (T.splitGram * n) (eStar a) j = n (.inl a) j := by
    simp [Shape.Form.splitGram, Matrix.mul_apply, sum_sum_type]
  have middleRow (a : 𝔰.MiddleIndex) (j : σ) :
      (T.splitGram * n) (.inr (.inl a)) j = (T * n.toRows₂.toRows₁) a j := by
    simp [Shape.Form.splitGram, Matrix.mul_apply, sum_sum_type]
  have vanish (a : Fin 𝔰.ϱ) (j : σ) : n (eStar a) j = 0 := by
    have h := congrArg (fun M : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) σ R ↦ M (.inl a) j) isotropic
    rw [Matrix.mul_assoc, Matrix.mul_apply] at h
    rw [← topRow a j]
    simpa [isotropicFramePair, framePair, conjTranspose_apply, Matrix.one_apply,
      Shape.besselFrame, apply_ite star, ite_mul] using h
  have orthogonal (a : Fin (𝔰.ϱ + 1)) (j : σ) :
      ((frameImage k.val.val)ᴴ * T.splitGram * n) a j = 0 := by
    induction a using Fin.lastCases with
    | last =>
      rw [← framePair_last_eq_zFormPair_mul k, Matrix.mul_assoc] at last
      have h := congrArg (fun M : Matrix (Unit ⊕ Unit) σ R ↦ M (.inr ()) j) last
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Matrix.mul_apply] at h
      simpa only [framePair, Matrix.submatrix_apply, Matrix.fromCols_apply_inr,
        Sum.map_inr, conjTranspose_apply, id_eq, Matrix.zero_apply, Shape.top] using h
    | cast a =>
      have h := congrArg (fun M : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) σ R ↦ M (.inr a) j) isotropic
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [Matrix.mul_assoc, Matrix.mul_apply] at h
      simpa only [isotropicFramePair, framePair, Matrix.submatrix_apply, Matrix.fromCols_apply_inr,
        Sum.map_inr, conjTranspose_apply, id_eq, Matrix.zero_apply] using h
  have coordinate (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
      xRows (T.frameGram k) a b = k.val.val (eStar a) (𝔰.besselFrame b) := by
    change (T.splitGram * k.val.val) (𝔰.besselFrame a.castSucc) (𝔰.besselFrame b) = _
    rw [show 𝔰.besselFrame a.castSucc = Sum.inl a by simp [Shape.besselFrame]]
    simp [Shape.Form.splitGram, Matrix.mul_apply, sum_sum_type]
  rw [Matrix.mul_assoc]
  ext a j
  have h := orthogonal a j
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_sum_type, sum_sum_type] at h
  simp only [topRow, vanish, mul_zero, Finset.sum_const_zero, zero_add, bottomRow, middleRow,
    conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.neg_apply, conjTranspose_apply, coordinate, Matrix.toRows₂_apply,
    Matrix.toRows₁_apply, Matrix.submatrix_apply, id_eq, mul_neg, Finset.sum_neg_distrib]
  apply neg_eq_of_add_eq_zero_left
  exact h


attribute [-simp] AddSubgroupClass.coe_norm Set.indicator_of_mem Set.indicator_of_notMem

attribute [local cases_eliminator] lastCases

attribute [local simp] boxedPoints classBasis besselLatticeBasis single_apply entrywise funext_iff
  toBesselH mul_assoc pi_norm_le_iff_of_nonempty

variable {E : Type} [Field E] [CMType E] [StablyUnram E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible] {γ γ' : S.G E} (c : S.Classes) (y : NumberField.InfinitePlace E → ↥𝔰.G₁)

omit [StablyUnram E] [S.IsAdmissible] in
lemma frameVector_sub_eq_sum (h : (frameImage γ.val.val).toRows₂ = toRows₂ (frameImage γ')) y v b :
  frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b = ∑ a, (Φ v
  ((γ.val.val - γ') (.inl a) (𝔰.besselFrame b)) * (S.basisScale v (𝔰.besselFrame b) / S.basisScale v
  (𝔰.besselFrame a.castSucc))) • frameVector y
  a.castSucc := by ext; simp_all [frameVector, sub_mul]; grind

open Norms.L2Operator

private lemma exists_bounded_frame_entries {t : InfinitePlace E → 𝔰.G₁}
    (ht : ∀ v, t v ∈ besselU) (s : Finset (Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1))) :
    ∃ u : S.classUnip c, ∀ v p, p ∈ s →
      ‖frameMatrix (t v * S.ratToInf u v) p.1 p.2‖ ≤ S.b ^ (60 * 𝔰.ϱ + 91) := by
  have := S.thousand_le_b
  have m (u : S.classUnip c) := Membership.mem.ratToInf_mem_unitriangularOn u.property.1
  refine s.induction_on_min_value (·.1) (by simp) fun ⟨k, b⟩ s n hs ⟨w, H⟩ ↦ by
    have T v := frameMatrix_unitriangular (mul_mem (ht v) (m w v))
    if h : b ≤ k then
      use w
      simp_all only [ge_iff_le, Subgroup.mem_subgroupOf, mem_agreeWithOneOn, ratToInf_apply,
        Matrix.one_apply, Sum.forall, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_eq_zero,
        map_eq_zero, _root_.div_eq_zero_iff, basisScale_ne_zero, or_self, or_false,
        Sum.inr.injEq, Std.le_refl, ne_eq, not_false_eq_true, div_self, mul_one, forall_const,
        Subtype.forall, Prod.forall, Subtype.exists, exists_prop, Finset.mem_insert,
        forall_eq_or_imp, apply_ite norm, norm_one, norm_zero, Prod.mk.eta, implies_true,
        and_true]
      bound else
      cases k using Fin.lastCases
      · grind
      rename_i k
      let ratio (v : InfinitePlace E) :=
        S.g * S.N * (S.basisScale v (𝔰.besselFrame b) / S.basisScale v (.inl k))
      obtain ⟨x, o, hx⟩ := exists_rat_near_of_mem_differentIdeal
        (E := E) (mod_cast S.varpi_ne_zero) (by simp [S.span_ϖ])
        (fun v ↦ frameMatrix (t v * S.ratToInf w v) k.castSucc b / ratio v) (0 : 𝔸f E)
      simp only [Matrix.one_apply, zero_sub, neg_mem_iff, algebraMap_mem_Ô] at T o
      choose u e using exists_eichler_classUnip c k (l :=
        (if · = 𝔰.besselFrame b then -x * S.N else 0)) (by clear * - h; cases b <;> aesop)
        (by cases b <;> simp [intVectors, vecMul, ite_mem, mul_mem, o, apply_ite (algebraMap ..),
        (_ * star S.piBar).mul_inv_of_eq S.piBar_mul_star, -_root_.mul_inv_rev]) 0
      use w * u, fun v ↦ ?_
      let r := ratio v
      have distinctLast {i : Fin 𝔰.ϱ} (h : last 𝔰.ϱ = i.castSucc) : False := by
        have ord := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at ord
        exact (i.isLt.ne ord.symm).elim
      have update : frameMatrix (S.ratToInf u v) =
          1 - .single k.castSucc b (r * Φ v x) := by
        cases b
        · simp only [frameMatrix, mul_assoc, Nat.cast_mul, isValue, besselFrame_last,
          entrywise, submatrix_apply, ratToInf_apply, Matrix.sub_apply, Matrix.one_apply,
          single_apply, forall_fin_succ', besselFrame_castSucc, and_true, ne_eq, reduceCtorEq,
          not_false_eq_true, neg_mul, funext_iff, Pi.zero_apply, ite_eq_right_iff,
          neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero, N_prime, Nat.Prime.ne_zero, or_false,
          forall_eq, true_or, e, Sum.inl.injEq, ↓reduceIte, add_zero, ite_self, mul_zero,
          apply_ite (Φ v), map_one, map_zero, ite_mul, one_mul, zero_mul, castSucc_inj,
          Sum.inr.injEq, mul_ite, mul_neg, zero_add, map_neg, map_mul, map_natCast,
          castSucc_ne_last, zero_sub, implies_true, apply_inr_of_mem_besselU u.property.1,
          false_and,
          sub_zero, right_eq_ite_iff, _root_.zero_ne_one, imp_false, basisScale_ne_zero,
          div_self, mul_one, r, ratio]
          clear * - distinctLast
          repeat' first | (constructor) | (intro) | (split_ifs)
          all_goals
            try subst_vars
            (simp_all only [castSucc_inj, imp_false, forall_eq', and_false, not_false_eq_true,
               ne_eq, basisScale_ne_zero, div_self, sub_zero, sub_self, isValue, neg_inj,
               mul_eq_mul_left_iff, Nat.cast_eq_zero, levelPrime_prime, Nat.Prime.ne_zero,
               or_false, not_true_eq_false, neg_zero])
          ring
        · simp only [frameMatrix, mul_assoc, Nat.cast_mul, isValue, besselFrame_castSucc,
          entrywise, submatrix_apply, ratToInf_apply, Matrix.sub_apply, Matrix.one_apply,
          single_apply, forall_fin_succ', castSucc_inj, besselFrame_last, castSucc_ne_last,
          and_false, ↓reduceIte, sub_zero, ne_eq, reduceCtorEq, not_false_eq_true, neg_mul,
          funext_iff, Pi.zero_apply, ite_eq_right_iff, neg_eq_zero, mul_eq_zero,
          Nat.cast_eq_zero, N_prime, Nat.Prime.ne_zero, or_false, forall_eq, true_or, e,
          Sum.inl.injEq, add_zero, mul_ite, mul_neg, mul_zero, map_add, apply_ite (Φ v),
          map_one, map_zero, map_neg, map_mul, map_natCast, Sum.inr.injEq, ite_self, zero_mul,
          and_true, implies_true, apply_inr_of_mem_besselU u.property.1, false_and,
          right_eq_ite_iff,
          _root_.zero_ne_one, imp_false, basisScale_ne_zero, div_self, mul_one, r, ratio]
          clear * - distinctLast
          repeat' first | (constructor) | (intro) | (split_ifs)
          all_goals
            try subst_vars
            (simp_all only [imp_false, and_self, isValue, ne_eq, basisScale_ne_zero,
               not_false_eq_true, div_self, mul_one, one_mul, not_true_eq_false, true_and,
               add_zero, sub_zero, not_and, zero_add, neg_mul, mul_assoc, zero_sub, neg_inj,
               mul_eq_mul_left_iff, Nat.cast_eq_zero, levelPrime_prime, Nat.Prime.ne_zero,
               or_false, zero_mul, sub_self, castSucc_inj, forall_eq'])
          all_goals ring
      erw [map_mul, ← mul_assoc, frameMatrix_mul (m u v), update, mul_sub]
      simp only [Prod.forall, Finset.mem_insert, mul_one, Matrix.sub_apply, entrywise,
        single_apply, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, forall_eq_or_imp, Std.le_refl, T, one_mul] at H ⊢
      use ?_, by grind
      grw [← mul_div_cancel₀ (frameMatrix ..), ← mul_sub, norm_mul, hx v,
        S.f_le_b] <;>
        simp only [mul_assoc, Nat.cast_mul, isValue, ↓basisScale_besselFrame, basisScale,
          Complex.ofReal_div, Complex.ofReal_pow, tsub_self, pow_zero, one_div,
          Complex.ofReal_inv, Sum.elim_inl, Complex.norm_mul, RCLike.norm_natCast,
          Complex.norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, r, ratio, ne_eq,
          mul_eq_zero, Nat.cast_eq_zero, levelPrime_prime, Nat.Prime.ne_zero, N_prime,
          _root_.div_eq_zero_iff, pow_eq_zero_iff', Complex.ofReal_eq_zero, kappa_ne_zero,
          false_and, Nat.cast_nonneg, Real.sqrt_eq_zero, or_self, not_false_eq_true]
      grw [div_le_one_of_le₀ (by gcongr <;> grind [one_le_abs_kappa]), levelPrime_le, levelPrime_le,
        N_le, IsAdmissible.ϖ_le]
      all_goals ring_nf; field_simp; repeat bound

/-- Under the standing hypotheses, a weight in the sense of `Filling.IsBoxPartition` exists for the
class c: the function chosen by Hilbert's ε has all the properties required there. -/
lemma isBoxPartition_epsilon :
  S.IsBoxPartition c (Classical.epsilon (S.IsBoxPartition c)) := have := S.thousand_le_b
  have m (u : S.classUnip c) := Membership.mem.ratToInf_mem_unitriangularOn u.property.1
  let θ := MonoidHom.toHomUnits ⟨⟨fun (u : S.classUnip c) v ↦ frameMatrix (S.ratToInf u v), by
    simp [frameMatrix, submatrix_one, besselFrame_injective]⟩, by simp [← frameMatrix_mul (m _ _)]⟩
  have := (mk'_surjective θ.ker).countable
  let I y := {q | ∀ v b, ‖∑ a, (kerLift θ q).val v a b • frameVector (y v) a‖ ≤
    S.b ^ (60 * 𝔰.ϱ + 92) * besselSize (y v)}.indicator (M := ℝ≥0∞) 1
  have _ q : Measurable (I · q) := by apply Measurable.ite <;> measurability
  Classical.epsilon_spec ⟨(I · 1) * (∑' q, I · q)⁻¹, by fun_prop, fun y v h r a ↦ by
    simp_all only [Pi.mul_apply, Pi.inv_apply, ne_eq, mul_eq_zero, indicator_apply_eq_zero,
      mem_ofPred_eq, map_one, Units.val_one, Pi.one_apply, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_ne_zero, imp_false,
      not_forall, not_le, ENNReal.inv_eq_zero, not_or, not_exists, not_lt, ge_iff_le, I]
    grw [h.1, r, boxSize, ← pow_add]
    gcongr <;> nlinarith [S.ϱ_le], fun y a ha ↦ by
  have f u y v b : ∑ a, (θ u).val v a b • frameVector y a =
    frameVector ((S.ratToInf u v)⁻¹ * y) b := by simp [frameVector_eq_sum b (m u v), θ]
  rw [show Subgroup.subgroupOf .. = θ.ker by ext u; simp_all [θ, classUnip₀, frameMatrix,
    Subgroup.mem_inf.1 u.property, mem_besselU0_iff, apply_ite, map_eq_one_iff,
    RingHom.injective]] at ha
  have shift (u : S.classUnip c) (q : S.classUnip c ⧸ θ.ker) :
      I (S.ratToInf u * y) q = I y (u⁻¹ * q) := by
    obtain ⟨z, rfl⟩ := mk_surjective q
    have vector (v : InfinitePlace E) (b : Fin (𝔰.ϱ + 1)) :
        frameVector (S.ratToInf u v * y v) b =
          ∑ a, (θ u⁻¹).val v a b • frameVector (y v) a := by
      have inverse : (S.ratToInf (↑u⁻¹) v)⁻¹ = S.ratToInf (↑u) v := by
        change (S.ratToInf (u.val⁻¹) v)⁻¹ = _
        rw [map_inv, Pi.inv_apply, inv_inv]
      exact (congrArg (fun g ↦ frameVector (g * y v) b) inverse).symm.trans
        (f u⁻¹ (y v) v b).symm
    have series (v : InfinitePlace E) (b : Fin (𝔰.ϱ + 1)) :
        (∑ a, (θ z).val v a b • frameVector (S.ratToInf u v * y v) a) =
          ∑ a, (θ (u⁻¹ * z)).val v a b • frameVector (y v) a := by
      simp only [vector, Finset.smul_sum, smul_smul, map_mul, Units.val_mul, Pi.mul_apply,
        Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm ((θ z).val v _ b)]
    let B (y : InfinitePlace E → 𝔰.G₁) := {q | ∀ v b,
      ‖∑ a, (kerLift θ q).val v a b • frameVector (y v) a‖ ≤
        S.b ^ (60 * 𝔰.ϱ + 92) * besselSize (y v)}
    have membership : (QuotientGroup.mk z : S.classUnip c ⧸ θ.ker) ∈ B (S.ratToInf u * y) ↔
        (u⁻¹ * (QuotientGroup.mk z : S.classUnip c ⧸ θ.ker)) ∈ B y := by
      simp only [B, Pi.mul_apply, mem_ofPred_eq, ← mk_mul, kerLift_mk, series,
        besselSize_besselS_mul (mem_unitriGroup_of_mem_besselU (m _ _))]
    change (B (S.ratToInf u * y)).indicator (M := ℝ≥0∞) 1 _ = (B y).indicator 1 _
    by_cases hz : (QuotientGroup.mk z : S.classUnip c ⧸ θ.ker) ∈ B (S.ratToInf u * y)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (membership.mp hz), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt membership.mpr hz)]
  simp only [Pi.mul_apply, shift, mul_one, Pi.inv_apply, ← image_univ, image_mul_left,
    preimage_univ, subset_univ, (mul_right_injective _).tsum_eq (f := I y),
    ← (cosetProdEquiv θ.ker).tsum_eq, Equiv.coe_fn_mk, _root_.mul_inv_rev, inv_inv,
    inv_mem_iff, SetLike.coe_mem, mk_mul_of_mem, Quotient.out_eq, tsum_prod',
    ENNReal.tsum_mul_right, ha, one_mul]
  choose w hw r using (exists_norm_le_of_besselSize_le (y := y ·) le_rfl)
  apply ENNReal.mul_inv_cancel _ (mt (tsum_subtype ..).trans _)
  · simp only [ne_eq, tsum_eq_zero_iff, indicator_apply_eq_zero, mem_ofPred_eq, Pi.one_apply,
      one_ne_zero, imp_false, not_forall, not_le, not_exists, not_lt]
    exact (exists_bounded_frame_entries c hw .univ).imp' (↑) fun u H v b ↦ by
      grw [kerLift_mk, f, pow_succ', frameVector_eq_sum b (mul_mem (hw v) (m _ _)), norm_sum_le,
        norm_smul_le, H v (_, b) (Finset.mem_univ _), norm_frameVector_le, ← r,
        ← succ_le_b]; simp
  · simp only [Pi.one_apply, tsum_one, ENat.card_coe_set_eq, ENat.toENNReal_eq_top,
      encard_eq_top_iff, not_infinite]
    exact ((S.finite_classUnip_inter_compact c _ (isCompact_univ_pi fun v ↦
      (isCompact_closedBall 0 _).matrix)).preimage (Units.val_injective.comp (kerLift_injective
      θ)).injOn).subset (forall_mk.2 fun u h ↦ ⟨fun v _ a b ↦ by
      simpa [besselFrame_injective.eq_iff] using! ((norm_sum_le_mul_norm_sum_frameVector (s := 1)
        (·) _ (𝔰.besselFrame a)).trans (by grw [h v b])), u, rfl⟩)
  , fun _ ↦ div_le_of_le_mul (by simp [le_tsum]), by
      simp_all [I, frameVector_mul, besselSize_besselS_mul (besselU0_sup_besselH_le_besselS _)]⟩

lemma tsum_classCutoff_eq_one : ∑' u : S.classUnip c, S.classCutoff c (S.ratToInf u * y) = 1 := by
  simp [classCutoff, (isBoxPartition_epsilon c).2, (S.exists_cutoff_classUnip _).choose_spec.2.1]

omit [StablyUnram E] [S.IsAdmissible] in
private lemma dualFrameEntry (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) {g : S.G E}
    (h : ∀ a b, S.frameProducts g b a = S.frameProducts 1 b a) :
      g.val.val (eStar a) (𝔰.besselFrame b) = 0 := by
  cases b using Fin.lastCases with
  | last =>
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise, Matrix.one_apply]
      using h (Fin.last 𝔰.ϱ) a.castSucc
  | cast index =>
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise, Matrix.one_apply]
      using h index.castSucc a.castSucc

omit [StablyUnram E] [S.IsAdmissible] in
private lemma lastFrameEntry (b : Fin (𝔰.ϱ + 1)) {g : S.G E}
    (h : ∀ a b, S.frameProducts g b a = S.frameProducts 1 b a) :
      g.val.val 𝔰.z (𝔰.besselFrame b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) 𝔰.z
        (𝔰.besselFrame b) := by
  have entry := h b (Fin.last 𝔰.ϱ)
  have nz : (S.N : E) ≠ 0 := by exact_mod_cast S.N_prime.ne_zero
  cases b using Fin.lastCases <;>
    simpa [frameGram, splitGram, hyperbolicGram, middleGram, entrywise,
      Matrix.one_apply, nz] using entry

omit [StablyUnram E] [S.IsAdmissible] in
private lemma middleFrameNormLast {g : S.G E}
    (dual : ∀ a : Fin 𝔰.ϱ, g.val.val (.inr (.inr a)) 𝔰.z = 0)
    (last : g.val.val (.inr (.inl (.inr ()))) 𝔰.z = 1) :
    let u : 𝔰.MiddleIndex → E := (g.val.val - 1).col 𝔰.z ∘ Sum.inr ∘ Sum.inl
    star u ⬝ᵥ (S.ratMiddle E) *ᵥ u = 0 := by
  let u : 𝔰.MiddleIndex → E := (g.val.val - 1).col 𝔰.z ∘ Sum.inr ∘ Sum.inl
  have diagonal := congrFun₂ g.property 𝔰.z 𝔰.z
  have norm : (∑ a : 𝔰.κ, star (g.val.val (.inr (.inl (.inl a))) 𝔰.z) *
      g.val.val (.inr (.inl (.inl a))) 𝔰.z) = 0 := by
    simpa [splitGram, hyperbolicGram, middleGram, entrywise, Matrix.one_apply, dual, last]
      using diagonal
  simpa [u, middleGram, entrywise, Matrix.one_apply, last] using norm

omit [StablyUnram E] [S.IsAdmissible] in
private lemma middleFrameNormCast {g : S.G E} (index : Fin 𝔰.ϱ)
    (dual : ∀ a : Fin 𝔰.ϱ, g.val.val (.inr (.inr a)) (.inl index) = 0)
    (last : g.val.val (.inr (.inl (.inr ()))) (.inl index) = 0) :
    let u : 𝔰.MiddleIndex → E := (g.val.val - 1).col (.inl index) ∘ Sum.inr ∘ Sum.inl
    star u ⬝ᵥ (S.ratMiddle E) *ᵥ u = 0 := by
  let u : 𝔰.MiddleIndex → E := (g.val.val - 1).col (.inl index) ∘ Sum.inr ∘ Sum.inl
  have diagonal := congrFun₂ g.property (.inl index) (.inl index)
  have norm : (∑ a : 𝔰.κ, star (g.val.val (.inr (.inl (.inl a))) (.inl index)) *
      g.val.val (.inr (.inl (.inl a))) (.inl index)) = 0 := by
    simpa [splitGram, hyperbolicGram, middleGram, entrywise, Matrix.one_apply, dual, last]
      using diagonal
  simpa [u, middleGram, entrywise, Matrix.one_apply, last] using norm

omit [StablyUnram E] [S.IsAdmissible] in
private lemma frameImage_eq_one_of_gram {g : S.G E}
    (h : ∀ a b, S.frameProducts g b a = S.frameProducts 1 b a) :
    ∀ (row : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) b,
      frameImage g.val.val (.inr row) b = frameImage 1 (.inr row) b := by
  have dual (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) := dualFrameEntry a b h
  have last (b : Fin (𝔰.ϱ + 1)) := lastFrameEntry b h
  intro row b
  rcases row with ((a | a) | a)
  · let u : 𝔰.MiddleIndex → E :=
      (g.val.val - 1).col (𝔰.besselFrame b) ∘ Sum.inr ∘ Sum.inl
    have zeroLast : u (.inr ()) = 0 := by
      exact sub_eq_zero.2 (last b)
    have normZero : star u ⬝ᵥ (S.ratMiddle E) *ᵥ u = 0 := by
      cases b using Fin.lastCases with
      | last =>
        simpa only [u, besselFrame_last] using middleFrameNormLast
          (fun a ↦ besselFrame_last (𝔰 := 𝔰) ▸ dual a (Fin.last 𝔰.ϱ))
          (by simpa [Matrix.one_apply] using last (Fin.last 𝔰.ϱ))
      | cast index =>
        simpa only [u, besselFrame_castSucc] using middleFrameNormCast index
          (fun a ↦ besselFrame_castSucc index ▸ dual a index.castSucc)
          (by simpa [Matrix.one_apply] using last index.castSucc)
    have zero := S.eq_zero_of_ratMiddle_form_eq_zero u zeroLast normZero
    exact sub_eq_zero.1 (congrFun zero (.inl a))
  · exact last b
  · cases b using Fin.lastCases with
    | last => simpa [frameImage, Matrix.one_apply] using dual a (Fin.last 𝔰.ϱ)
    | cast index => simpa [frameImage, Matrix.one_apply] using dual a index.castSucc

omit [StablyUnram E] in
private lemma frameImage_eq_one_of_close {g : S.G E} {c c' : S.Classes} {s : S.GRes}
    (levelG : g ∈ S.termsOver c s c') (hB : y ∈ S.boxedPoints)
    (close : ∀ v b, ‖frameVector ((S.ratToInf g v)⁻¹ * y v) b - frameVector (y v) b‖ <
      (S.N * S.boxSize)⁻¹) : frameImage g.val.val = frameImage 1 :=
    S.of_size_bounds fun _ _ _ _ ↦ by
  intros
  have ε : 0 < (S.N : ℝ) * S.boxSize := by simp [boxSize, *]
  let F (u : S.G E) (v : InfinitePlace E) := frameVector ((S.ratToInf u v)⁻¹ * y v)
  have levelOne : (1 : S.G E) ∈ S.termsOver c 1 c :=
    (S.classUnip c).one_mem.2
  have J {f : _ → E} (z : ∀ {s c γ}, γ ∈ S.termsOver _ s c → IsIntegral ℤ (f γ)) a (h : ∀ v, _ ≤ _
    * ‖F g v a - F 1 v a‖) := sub_eq_zero.1 (eq_zero_of_norm_Φ ((z levelG).sub (z levelOne))
      fun v ↦ (h v).trans_lt
    ((lt_div_iff₀' ε).1 (by simpa [F] using close v a)))
  have h a b := J (isIntegral_frameProducts · b a) a fun v ↦ by
    grw [mul_assoc, ← (hB v).1 b, ← norm_inner_J₁_le, map_sub, map_sub, inner_sub_right]
    let distance := ‖Φ v (S.frameProducts g b a) - Φ v (S.frameProducts 1 b a)‖
    suffices distance ≤ distance * |S.kappa v| ^ (𝔰.ϱ - ↑b + (𝔰.ϱ - ↑a)) by
      simpa [distance, F, ↓← realFrameGram_eq_inner, ↓realFrameGram_ratToInf, ← mul_sub,
        ← pow_add, field] using this
    dsimp only [distance]
    bound [S.one_le_abs_kappa]
  suffices _ from Matrix.ext (Sum.rec (WellFoundedGT.fix fun a I b ↦ J (f := (·.val _ _))
    (by have := termsOver.isIntMatrix_termPosition · (.inl a) (𝔰.besselFrame b); cases b <;>
    simpa [coe_termPosition]) b fun v ↦ by
    choose w hw r using exists_norm_le_of_besselSize_le (hB v).2
    grw [frameVector_sub_eq_sum (Matrix.ext this),
      ← (div_le_iff₀' _).2 (norm_sum_le_mul_norm_sum_frameVector _ _ (.inl a)),
      r, sum_eq_single a (by
        intro j different
        rcases lt_or_gt_of_ne different with less | greater
        · have entry := mem_besselU.1 hw (.inl a) (.inl j) (by simpa [FI.level] using less.le)
          have zero : w.val.val (.inl a) (.inl j) = 0 := by
            simpa [Matrix.one_apply, different.symm] using entry
          have col : 𝔰.besselFrame j.castSucc = Sum.inl j := by simp [Shape.besselFrame]
          rw [col, zero, mul_zero]
        · have entry := I j greater b
          have zero : (g.val.val - (1 : S.G E).val.val) (.inl j) (𝔰.besselFrame b) = 0 := by
            change g.val.val (.inl j) (𝔰.besselFrame b) =
              (1 : S.G E).val.val (.inl j) (𝔰.besselFrame b) at entry
            exact sub_eq_zero.2 entry
          rw [zero, map_zero, zero_mul, zero_mul])]
    all_goals try (solve | simp [mem_besselU.1 hw, ↓basisScale_besselFrame, field, ↓Units.norm_pos])
    let distance :=
      ‖Φ v (g.val.val (.inl a) (𝔰.besselFrame b)) - if Sum.inl a = 𝔰.besselFrame b then 1 else 0‖
    suffices distance * |S.kappa v| ^ (𝔰.ϱ - ↑a) * S.b ^ (6 * 𝔰.n + 2) ≤
        distance * S.N * S.boxSize * |S.kappa v| ^ (𝔰.ϱ - ↑b) by
      simpa [distance, mem_besselU.1 hw, ↓basisScale_besselFrame, field, ↓Units.norm_pos]
        using this
    dsimp only [distance]
    grw [abs_kappa_le, ← one_le_abs_kappa, ← pow_mul, boxSize, ← S.N_prime.one_le, Nat.sub_le]
    case ha =>
      have boxPos : 0 ≤ S.boxSize := (pow_pos (zero_lt_one.trans_le S.one_le_b) _).le
      positivity
    simp only [mul_assoc, Nat.cast_one, mul_one, one_pow, ← pow_add]
    gcongr
    nlinarith [S.ϱ_le]) this)
  exact frameImage_eq_one_of_gram h

omit [StablyUnram E] in
private lemma framePackingBound (S : Filling E 𝔰) [S.IsAdmissible] (d : ℕ) :
    ENNReal.ofReal ((1 + 2 * (S.boxSize + S.boxSize) / (S.N * S.boxSize)⁻¹) ^ d) ≤
      ENNReal.ofReal (S.b ^ (6 * 𝔰.n ^ 2 * d)) := S.of_size_bounds fun _ _ _ o ↦ by
  intros
  have bPos : 0 < S.b := (zero_lt_one.trans_le S.one_le_b)
  have boxPos : 0 < S.boxSize := pow_pos bPos _
  have primePos : 0 < (S.N : ℝ) := by exact_mod_cast S.N_prime.pos
  grw [pow_mul, N_le, boxSize, ← two_mul, o, o]
  simp only [div_eq_mul_inv, inv_inv, ← pow_add, ← pow_succ']
  grw [one_le_pow₀ ‹_›, ← two_mul, o, ← pow_succ']
  gcongr
  nlinarith [S.ϱ_le]

/-- Frame count: let w_p ≤ β_{k_p}(δ_p⁻¹y')·x, with p ↦ (k_p, δ_p) injective. If, where w_p ≠ 0,
γ_p ∈ δ_p𝐔_{k_p}(g) lies over (c,s,k_p), γ_p⁻¹y ∈ `Filling.boxedPoints`, and the frames y⁻¹γ_pf
differ in a real subspace V, then ∑w_p ≤ b^(6(ϱ+1)² dim V)·x. -/
lemma tsum_classCutoff_box_le {c s α y y' x} {k γ δ w : α → _} (hi : ∀ {p q}, k p = k q → δ p = δ
  q → p = q) (H : ∀ p ∈ w.support, γ p ∈ S.termsOver c s (k p) ∧ (δ p)⁻¹ * γ p ∈ S.classUnip (k p) ∧
  (S.ratToInf (γ p))⁻¹ * y ∈ S.boxedPoints ∧ w p ≤ S.classCutoff (k p) ((S.ratToInf (δ p))⁻¹ * y') *
  x) {V : Submodule ℝ _} (hV : let F p v := frameVector ((S.ratToInf (γ p) v)⁻¹ * y v);
    ∀ p ∈ w.support, ∀ q ∈ w.support, F p - F q ∈ V) :
  ∑' p, w p ≤ .ofReal (S.b ^ (6 * 𝔰.n ^ 2 * finrank ℝ V)) * x := by
  rw [← tsum_subtype_support]
  have r : 0 < S.boxSize := pow_pos (lt_of_lt_of_le zero_lt_one S.one_le_b) _
  have ε : 0 < (S.N : ℝ) * S.boxSize := mul_pos (by exact_mod_cast S.N_prime.pos) r
  generalize w.support = A at *; choose K hδ hB h using Subtype.forall'.1 H
  refine (exists_image_eq_injOn_of_subset_range le_rfl).elim fun u ⟨e, i⟩ ↦
    tsum_le_of_encard_range_le _ (e ▸ i.encard_image ▸ .trans' ?_ (encard_le_of_separated (f :=
    fun p ↦ (⟨_, hV _ (Classical.choice ⟨p⟩).property _ p.property⟩ : V))
    (inv_pos.2 ε) (add_pos r r).le (fun p a q b ↦
    Not.imp_symm fun n ↦ i a b (frameImage_inv_mul_eq_iff.1 ?_)) (by simp_all [norm_sub_le_of_le,
    frameBox]))) (K · |> termsOver.eq_and_mem_classUnip₀ <| K ·)
    (R := fun p q ↦ k p = k q ∧ (γ p)⁻¹ * γ q ∈ S.classUnip₀ (k p)) fun B H p a o ↦ by
    grw [← one_mul x, ← tsum_classCutoff_eq_one (k p) (S.ratToInf (γ p)⁻¹ * y'),
      ← tsum_comp_le_tsum_of_injective
      (f := fun q ↦ ⟨_, (o q q.property p a).1 ▸
      mul_mem (hδ ⟨_, H q.property⟩) (o q q.property p a).2.1⟩)
      fun q r this ↦ Subtype.ext (hi (o _ q.property _ r.property).1 (by simpa)),
      ← ENNReal.tsum_mul_right]
    gcongr with q; simpa [o q _ p a] using h ⟨_, H q.property⟩
  · exact framePackingBound S _
  · let g : S.G E := (γ p)⁻¹ * γ q
    have levelG : g ∈ S.termsOver (k p) (s⁻¹ * s) (k q) :=
      termsOver.mul (termsOver.inv (K p)) (K q)
    apply frameImage_eq_one_of_close _ levelG (hB p)
    intro v b
    have close : ‖(fun v ↦ frameVector ((S.ratToInf (γ q) v)⁻¹ * y v)) -
          (fun v ↦ frameVector ((S.ratToInf (γ p) v)⁻¹ * y v))‖ <
        (S.N * S.boxSize)⁻¹ := by
      simpa [← Submodule.norm_coe, not_le] using n
    have positive : 0 < (S.N * S.boxSize : ℝ)⁻¹ := inv_pos.2 ε
    exact (by simpa [g] using (pi_norm_lt_iff positive).1 ((pi_norm_lt_iff positive).1 close v) b)

lemma exists_classUnip_mul_mem_boxedPoints {y} (h : ∀ v, InCut (y v) S.b) : ∃ u ∈ S.classUnip c,
  S.ratToInf u * y ∈ S.boxedPoints :=
  (CompleteLattice.summable.tsum_ne_zero_iff.1
    (tsum_classCutoff_eq_one c y ▸ one_ne_zero)).imp' (↑) fun u _ ↦ by
    simp_all [classCutoff, ↓(isBoxPartition_epsilon c).2, besselSize_besselS_mul
      (mem_unitriGroup_of_mem_besselU (Membership.mem.ratToInf_mem_unitriangularOn u.property.1 _))]

@[fun_prop] lemma measurable_classCutoff : Measurable (S.classCutoff c) :=
  classCutoff.eq_1 S _ ▸ (exists_cutoff_classUnip ..).choose_spec.1.mul (isBoxPartition_epsilon c).1

end Filling

end

end GRH
