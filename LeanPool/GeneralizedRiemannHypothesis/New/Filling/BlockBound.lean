/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.OpenCellBound
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.ThinClasses

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Sum of inverse discriminant powers over classes and subspaces.
Colouring count of kept near frames weighted by inverse index powers. Weighted count of near
congruent pairs of terms, summed over classes, is bounded. Block amplitude bounded by a sum of
  sizes
over kept near terms. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open AddSubgroup Module DoubleCoset ENNReal Fintype MatMul Matrix MeasureTheory Submodule

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Under `Filling.IsAdmissible`, the sum of d^(−(k+1)), d = `Filling.latticeDisc` c T, over all
classes c and all subspaces T of X₀ of codimension s is at most #{c}·N^(−kf)·τ^(s+1), where k =
  |κ|
and f counts infinite places, τ = `Filling.tailScale`. -/
lemma sum_latticeDisc_inv_le [StablyUnram E]
    [ok : S.IsAdmissible] s : ∑ c, ∑' T : {T : Submodule E _ // finrank E
  T + s = 𝔰.k}, ENNReal.ofReal (S.latticeDisc c T.val ^ (𝔰.k + 1))⁻¹ ≤ .ofReal
  (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (s + 1)) := S.of_size_bounds (by
  intros; rw [mul_comm_div]; set b : ℝ := _ / _
  set f := fun _ ↦ _; let A := Kf .. ⧸ (S.latStabilizer.comap S.inclHFin).subgroupOf _
  have := Subgroup.fintypeOfIndexNeZero (Nat.cast_pos.1 (ok.le_relIndex.trans_lt' (by bound))).ne'
  have hB u : ∑ φ : A, f ⟦u * φ.out⟧ ≤ .ofReal (Nat.card A * b) := by
    choose g hη k hk h using fun φ : A ↦ mk_out_eq_mul stdRatPoints S.columnLevel (u * φ.out)
    let y (φ : A) := φ.out * ⟨_, S.hasFiniteType_columnLevel.le (hk φ)⟩
    have hy φ : ↑(y φ) = φ := .trans (QuotientGroup.mk_mul_of_mem _
      (S.principalLevel_eq_unitaryLevel.le (ok.columnLevel_eq.le (hk φ))).1) φ.out_eq
    let r φ := replicateRow Unit ((y φ).val⁻¹.val.val 𝔰.k₀); rw [← Finset.univ.tsum_subtype']
    refine (ENNReal.tsum_mul_left.trans_le
      ((mul_le_mul_right (tsum_sublatticeDisc_inv_le u s) _).trans ?_)).trans'
      (.trans (_root_.tsum_le_tsum fun φ ↦ ?_) (_root_.tsum_comm.trans_le (_root_.tsum_le_tsum
      fun T ↦ if h : _ + s = _ then ENNReal.tsum_mul_right.trans_le (mul_left_mono
      (tsum_inv_index_pow_le_of_congr S.piBar_mem r (fun φ _ _ ↦ (y φ).property.isIntMatrix_inv _)
      (sublatticeBasis u.val.val_inv T).property.1 (equivOfCardEq (by
      simpa)) (K := .comap (.proj ()) (_ ∙ _))
      (fun | _, ⟨_, h, rfl⟩ => mem_span_singleton_iff_exists_mul.2 ⟨_, h (), rfl⟩) _ (fun
      _ _ ↦ dvd_rfl) (𝔰.k + 1) (by simp; lia) fun B _ a h H ↦ (tsum_eq_single ⟨a, h⟩ fun ⟨b, k⟩ ↦
      absurd (Subtype.mk_eq_mk.2 (hy b ▸ hy a ▸ QuotientGroup.eq.2 (S.inclHFin_mem_latStabilizer.2
      ⟨(_ * y a).property, fun _ i ↦ (by
        let A : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y a).val.val.val
        let row := (Aᵀ i)
        have integral : ∀ k, row k ∈ Ô E := (y a).property.isIntMatrix.isInt_transpose i
        have member := H _ k _ h ⟨row, integral, rfl⟩
        change ((r b - r a).mulVec row ()) ∈ Ô E ∙ S.piBar.val at member
        have equal : ((r b - r a).mulVec row ()) =
            (((y b)⁻¹ * y a).val.val.val - 1) 𝔰.k₀ i := by
          rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.sub_apply]
          simp only [r, mulVec, dotProduct, replicateRow_apply, row, Matrix.transpose_apply,
            ← Matrix.mul_apply]
          change (((y b).val.val⁻¹ * (y a).val.val).val) 𝔰.k₀ i -
            (((y a).val.val⁻¹ * (y a).val.val).val) 𝔰.k₀ i = _
          rw [inv_mul_cancel, Units.val_one]
          rfl
        exact equal ▸ member)⟩)))).le)) else by simp [h])))
    · grw [show genIndex _ = _ by simpa [genIndex_natCast, genIndex_pos,
        le_of_lt] using congr(√(genIndex $S.piBar_mul_star)), mul_one, ← ofReal_mul (by bound),
        ← Subgroup.index_eq_card, ← Subgroup.relIndex, ← ok.le_relIndex]
      apply ofReal_le_ofReal (le_of_pow_le_pow_left₀ (NeZero.ne 1000) (by bound) _)
      simp only [card_unique, pow_one, pow_mul, div_pow, fieldLe, pow_right_comm _ _ 1000]
      grw [N_le, S.size_le, pow_mul S.tailScale 4 250, tailScale_pow_four, ← Shape.k,
        ← Nat.add_sub_of_le S.ϱ_le_k]
      simp only [← pow_mul, ← pow_add]; gcongr; lia
    obtain ⟨η, hη⟩ := inv_mem (hη φ)
    let P := η.val.toLin.toLinearEquiv
    refine .trans (_root_.tsum_le_tsum fun ⟨T, b⟩ ↦ ?_) (tsum_comp_le_tsum_of_injective
      ((map_injective_of_injective P.injective).comp Subtype.val_injective) _)
    erw [latticeDisc, sublatticeDisc]; obtain ⟨q, ⟨V, -⟩, x, a, -, hx, e⟩ := sublatticeBasis _ T
    by_cases d : genIndex (qᴴ * q).det = 0
    · simp [d]
    erw [classCoordX₀, h] at V
    simp only [_root_.mul_inv_rev, ← hη, Gf.coe_mul, Gf.coe_inv, stdSpace_embFin, Units.val_mul,
      coe_units_inv, GeneralLinearGroup.val_map_apply, Matrix.mul_assoc, e,
      isIntMatrix_middleBaseChange_mul, mem_span_singleton_iff_exists_mul] at V
    obtain ⟨w, p, z⟩ := sublatticeDisc_mul_index_sq_le u.val.val_inv _ (r φ)
      (P.finrank_map_eq T).symm
      (fun | _, ⟨v, rfl⟩ => ⟨_, hx.le ⟨v, rfl⟩, mulVec_mulVec ..⟩) a (by
      simp [e, ← genIndex_det_conj,
      finAdeleMat_conjTranspose, by simpa using U.gram_invariant η x x])
      d (by simpa [y] using (y φ).property.isIntMatrix.mul V.1) (K := .comap (.proj ()) (_ ∙ _)) (by
      simpa [r, y, ← Matrix.mul_assoc] using! V.2)
    grw [← Real.le_sqrt_of_sq_le w]; simp [*, mul_pow, P.finrank_map_eq]
  lift f to S.Classes → NNReal using Quot.ind (div_mul_cancel · _ ▸
    sum_ne_top.1 ((hB _).trans_lt coe_lt_top).ne ⟦1⟧ (by simp)) with f
  let φ g := b - f (⟦g⟧)
  have e γ a k h g : φ _ = φ g := congr(b - f $((eq ..).2 ⟨γ, a, k, h, rfl⟩)).symm
  have r : S.columnLevel ≤ rightStab φ := by simpa [LE.le] using e 1
  simp (disch := finiteness) only [← ofNNReal_finsetSum, le_ofReal_iff_toReal_le, coe_toReal] at *
  simpa [↓classIntegral_eq_classSum r, classSum_eq_sum, φ, NeZero.pos,
    ← sum_congr _ f (congrArg f ·.out_eq)] using (classIntegral_sum (K :=
    S.columnLevel) Finset.univ (fun _ : A ↦ .id ℝ) _ (fun _ ↦ ⟨(by simpa using e · · 1),
    Subgroup.isOpen_mono r S.hasFiniteType_columnLevel.isOpen⟩) (congrFun rfl) :).le.trans'
    (mul_nonneg (by simp) (finsum_nonneg (mul_nonneg (by simp) <| by simpa [φ] using hB ·.out))))

variable [S.IsAdmissible] {c} {γ : ↥(S.G E)} {j : Fin (𝔰.ϱ + 2)} {A : Set (S.Classes × S.G E)}

section

open Norms.L2Operator

attribute [-simp] MulMemClass.coe_mul Nat.cast_mul Prod.forall Subgroup.coe_mul sup_of_le_right

attribute [local simp ←] pow_add pow_mul pow_succ'

attribute [local simp] Finset.mul_sum IsIntMatrix Matrix.mul_apply splitGram funext_iff inclMatrix
  mul_assoc mul_pow sub_mul

/-- Shared vectors of a near γ of level j are short: for b ≥ j, D_j times the e_a-coordinate of
γf applied to column b of the inverse of `Filling.paddedLeading` j Z(γ) has absolute value below
q₀^((ϱ+1)⁴)/2 at every infinite place, q₀ = `Filling.levelPrime` 0. -/
lemma HasLevel.norm_shared_vector_lt (h : S.IsNear γ ∧ S.HasLevel j γ) {u b Y} (U :
  u ∈ besselU0) (hb : ↑j ≤ b.val) (H : paddedLeading j (S.frameProducts γ) = Y) v a : 2 * ‖Φ v
  ((frameImage (u * γ).val.val *ᵥ Y.det • Y⁻¹ᵀ b) (.inl a))‖ < S.levelPrime 0 ^ 𝔰.n ^ 4 := by
  obtain ⟨⟨w, e⟩, t : 2 ≤ S.b, y, p, q⟩ :=
    H ▸ h.2.exists_shared_frame_vector hb, by grind [thousand_le_b], h.1
  have ⟨A, hu, r⟩ :=
    (mul_right_surjective (y v)⁻¹).exists.1 (exists_norm_le_of_besselSize_le (p v).2)
  let g {z} (_ : z ∈ S.boxedPoints) := of fun k c ↦ S.basisScale v (𝔰.besselFrame k) /
    S.basisScale
    v (𝔰.besselFrame c) * A.val.val (𝔰.besselFrame k) ⬝ᵥ frameVector (z v) c
  let M := S.b ^ (5 * 𝔰.n ^ 2)
  have G z h k c : ‖@g z h k c‖ ≤ M := by
    simp only [fieldLe, funext_iff, fieldEq, Sum.forall, mul_assoc, inv_mul_cancel, mul_one,
      basisScale_besselFrame, of_apply, Complex.norm_mul, Complex.norm_div, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, g, M] at *
    have positive : 0 < (S.N : ℝ) :=
      S.of_size_bounds fun _ _ _ _ _ _ positive _ _ _ _ ↦ by exact_mod_cast positive
    have rootPositive : 0 < |Real.sqrt (S.N : ℝ)| :=
      abs_pos.2 (Real.sqrt_pos.2 positive).ne'
    have root := rootPositive.ne'
    grw [show ‖_ ⬝ᵥ _‖ ≤ _ from (PiLp.norm_apply_le ..).trans (A.val.val.l2_opNorm_mulVec _),
      r, (h v).1 c, boxSize, ← one_le_abs_kappa, abs_kappa_le]
    simp only [one_pow, mul_assoc, ← pow_add, ← pow_mul, mul_one]
    have combine (x y : ℝ) :
        x * (|Real.sqrt (S.N : ℝ)| * y) / |Real.sqrt (S.N : ℝ)| = x * y := by
      rw [← mul_assoc, mul_right_comm x, mul_div_cancel_right₀ _ root]
    rw [combine, ← pow_add]
    gcongr <;> nlinarith [S.ϱ_le, 𝔰.ϱ.sub_le k]
  have k := by
    simpa [det_eq_one_of_unitriangular (Z :=
      g p) fun _ _ h ↦ congr(_ * $(frameMatrix_unitriangular hu _ _ h)).trans (by
      aesop)] using ((g p).fromBlocks (-g q) 0 (Y.map (Φ v))).det_updateCol_sum (.inl a.castSucc)
  have E k : ∑ c, Φ v (w c) * g p k c = ∑ c, Φ v (Y⁻¹ c b) * g q k c := by
    convert congr(S.basisScale v (𝔰.besselFrame k) * A.val (𝔰.besselFrame k) ⬝ᵥ (y v)⁻¹ *ᵥ (Φ v ∘ $e
      /
      S.basisScale v)) <;> simp [g, entrywise, Finset.sum_div, Subgroup.coe_mul, frameVector,
      ite_div, apply_ite, -sum_sum_type, @Finset.sum_comm (Fin _)] <;> grind [basisScale_ne_zero]
  erw [mulVec_smul, map_mul, ← mulVec_mulVec, ← e, ← frameImage_mulVec, ← one_mul u,
    frameImage_mul_of_mem_besselU0 U, frameImage_one_mulVec,
    RingHom.map_det, mul_comm (det _), ← k (_ ∘ (w ⊕ᵥ Y⁻¹ᵀ b))]
  grw [← le_levelPrime, norm_det_le_norm_pow, l2_opNorm_le_of_apply (M := M) (by
    simp [updateCol_apply, E, by simpa [H] using congr(Φ v ∘ $(h.2.paddedLeading_mul_inv)ᵀ b)]
    simp [← H, paddedLeading]
    grind [norm_one, norm_zero, one_le_pow₀, one_le_b, IsNear.norm_frameProducts_le]), ← sq,
    card_sum, card_fin, Nat.cast_add, S.succ_le_b, ← two_mul, t, t]
  simp only [mul_pow, ← pow_add, Nat.reduceAdd, ← pow_mul, ← pow_succ', M]
  gcongr <;> clear * - t <;> grind [S.ϱ_le]

private lemma upperRows_difference_skew {R upper middle cols : Type*} [CommRing R]
    [StarRing R] [Fintype upper] [Fintype middle] {cross : Matrix upper middle R}
    {gram : Matrix middle middle R} {left right : Matrix upper cols R}
    {lower : Matrix middle cols R}
    (equal : (fromRows right lower)ᴴ * fromBlocks 0 cross crossᴴ gram * fromRows right lower =
      (fromRows left lower)ᴴ * fromBlocks 0 cross crossᴴ gram * fromRows left lower) :
    (right - left)ᴴ * (cross * lower) = (cross * lower)ᴴ * -(right - left) := by
  simp only [Matrix.mul_assoc, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    Matrix.mul_add, conjTranspose_sub, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_neg,
    Matrix.mul_sub] at equal ⊢
  let common := lowerᴴ * (gram * lower)
  have eq₁ : rightᴴ * (cross * lower) + lowerᴴ * (crossᴴ * right) + common =
      leftᴴ * (cross * lower) + lowerᴴ * (crossᴴ * left) + common := by
    convert equal using 1 <;> dsimp only [common] <;> abel
  have eq₂ := add_right_cancel eq₁
  calc
    _ = rightᴴ * (cross * lower) + lowerᴴ * (crossᴴ * right) -
          leftᴴ * (cross * lower) - lowerᴴ * (crossᴴ * right) := by abel
    _ = _ := by rw [eq₂]; abel

open Pointwise in
omit [S.IsAdmissible] in
private lemma HasLevel.exists_classUnip_align_lower_rows [StablyUnram E]
    {c c' c'' γ γ' j} (level : S.HasLevel j γ) (level' : S.HasLevel j γ')
    (products : S.frameProducts γ' = S.frameProducts γ)
    (columns : ∀ r, (frameMiddle (S.termPosition c c'' γ') -
        frameMiddle (S.termPosition c c' γ))ᴴ.col r ∈
      S.gIdele • colLattice (Ô E) (finAdeleMat (xRows (S.frameProducts γ)))ᴴ ⊔
        preimageLattice _ (finAdeleMat
          (((S.g : E)⁻¹ • (paddedLeading j (S.frameProducts γ))⁻¹)ᴴ))) :
    ∃ u ∈ S.classUnip₀ c, ∀ i a,
      (u * γ).val (.inr i) (𝔰.besselFrame a) = γ'.val (.inr i) (𝔰.besselFrame a) := by
  obtain ⟨l, integral, rows⟩ := level.exists_frameImage_toRows₂_eq_add (.refl _)
    (by simp) level' products (by exact columns)
  exact (S.exists_mem_classUnip c id (-fromRows 0 ((l.fromRows 0).fromRows 0)) 0
    (by simp) (by simp) (by simpa only [IsIntMatrix, classCoord_eq_fromBlocks, fromRows_neg,
      neg_zero, fromRows_map, map_zero,
    Matrix.map_zero, Matrix.mul_apply, sum_sum_type, fromRows_apply_inl, Matrix.zero_apply,
      mul_zero,
    Finset.sum_const_zero, fromRows_apply_inr, map_apply, Matrix.neg_apply, map_neg, mul_neg,
      Finset.sum_neg_distrib,
    Finset.univ_unique, PUnit.default_eq_unit, add_zero, zero_add, neg_mem_iff, Sum.forall,
      fromBlocks_apply₁₂,
    zero_mul, zero_mem, implies_true, fromBlocks_apply₂₂, fromBlocks_apply₁₁, fromCols_apply_inl,
      fromBlocks_apply₂₁,
    and_true, true_and] using integral) (by simp) rfl).imp
    (by clear * - rows; simp_all only [splitGram, frameGram, middleGram, submatrix_submatrix,
      CompTriple.comp_eq, ← ext_iff,
    toRows₂_apply, submatrix_apply, id_eq, Matrix.add_apply, Fin.forall_fin_succ',
      besselFrame_castSucc,
    besselFrame_last, Sum.forall, fromRows_apply_inl, Matrix.smul_apply, Matrix.mul_apply,
      Function.comp_apply,
    Function.Embedding.refl_apply, sum_sum_type, fromBlocks_apply₁₁, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero,
    fromBlocks_apply₁₂, fromCols_apply_inl, fromCols_apply_inr, Matrix.one_apply, ite_mul,
      one_mul, Finset.sum_ite_eq,
    ↓reduceIte, zero_add, nsmul_eq_mul, Finset.mul_sum, fromRows_apply_inr, add_zero,
      fromRows_neg, neg_zero,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero, conjTranspose_neg,
      Matrix.neg_apply,
    conjTranspose_apply, neg_mul, Finset.sum_neg_distrib, Finset.univ_unique,
      PUnit.default_eq_unit, neg_eq_zero,
    fromBlocks_apply₂₁, mul_zero, implies_true, fromBlocks_apply₂₂, and_self, forall_const,
      one_classical, inclMatrix,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero, mul_one, Matrix.zero_mul,
      Matrix.mul_one,
    mul_fromCols, Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_zero, Matrix.mul_smul,
      conjTranspose_submatrix,
    conjTranspose_one, Matrix.add_mul, fromRows_mul, smul_mul, Matrix.mul_assoc, Matrix.sub_apply,
      Finset.mem_univ,
    Finset.sum_ite_irrel, smul_eq_mul, mul_ite, ite_self, zero_sub, mul_neg, Finset.sum_ite_eq',
      neg_add_rev,
    Sum.inl.injEq, reduceCtorEq, Sum.inr.injEq, exists_and_right, Subgroup.coe_mul, Units.val_mul,
      Finset.sum_singleton,
    mul_assoc])

private lemma equal_of_coloured_class_terms [StablyUnram E] {t}
    {B : Set (S.Classes × S.G E)} {p₀ p₁ p q : S.Classes × S.G E}
    (F : ∀ {p : S.Classes × S.G E}, p ∈ B →
      S.IsLabelledTerm j c t p ∧ S.frameProducts p.2 = S.frameProducts p₀.2)
    (D : leadingMinor (S.frameProducts p₀.2) j ≠ 0 ∧
      (𝔰.ϱ < ↑j ↔ S.termDisc p₀.2 ≠ 0))
    {s₀ : S.GRes} (term : p₀.2 ∈ S.termsOver c s₀ p₀.1)
    (f : S.frameProducts p₁.2 = S.frameProducts p₀.2)
    (u : S.Classes × S.G E → S.G E)
    (hu : ∀ p ∈ B, u p ∈ S.classUnip₀ c)
    (eu : ∀ p ∈ B, ∀ (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)),
      (u p * p.2).val (.inr i) (𝔰.besselFrame a) = p₁.2.val (.inr i) (𝔰.besselFrame a))
    (a : p ∈ B) (b : q ∈ B)
    (iY : IsIntMatrix ((Ô E).comap (algebraMap E _)) (paddedLeading j (S.frameProducts p₀.2)))
    (X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E)
    (iX : IsIntMatrix ((Ô E).comap (algebraMap E _)) X)
    (x : let Y := paddedLeading j (S.frameProducts p₀.2)
      let M := S.levelPrime 0 ^ 𝔰.n ^ 4
      (frameImage (u q * q.2).val.val - frameImage (u p * p.2).val.val).toRows₁ =
        (M • S.g • (Y * Yᴴ).det) • X) : p = q := by
  let O := (Ô E).comap (algebraMap E _)
  have : IsStarStable O := ⟨(by simpa [O] using star_mem_Ô ·)⟩
  let Y := paddedLeading j (S.frameProducts p₀.2)
  let M := S.levelPrime 0 ^ 𝔰.n ^ 4
  let ξ := (frameImage (u q * q.2).val.val - frameImage (u p * p.2).val.val).toRows₁
  change ξ = (M • S.g • (Y * Yᴴ).det) • X at x
  have iy := nsmul_mem (iY.mul iY.isInt_conjTranspose).det_mem S.g
  have n0 : M • S.g • (Y * Yᴴ).det ≠ 0 := by simp [M, Y, D]
  let P := xRows (S.frameProducts p₁.2)
  let α := (xRows Y.adjugateᵀ)ᵀ
  let T := X * α
  have equalGram :
      (frameImage (u q * q.2).val.val)ᴴ * S.ratGram * frameImage (u q * q.2).val.val =
        (frameImage (u p * p.2).val.val)ᴴ * S.ratGram * frameImage (u p * p.2).val.val := by
    have equality := congrArg (fun A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E ↦
      A.submatrix 𝔰.besselFrame 𝔰.besselFrame)
      ((u q * q.2).property.trans (u p * p.2).property.symm)
    simp_rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id] at equality
    simpa only [Matrix.mul_assoc, Matrix.submatrix_id_id, Matrix.conjTranspose_submatrix]
      using equality
  let lower := (frameImage p₁.2.val.val).toRows₂
  have lower_eq r (hr : r ∈ B) : (frameImage (u r * r.2).val.val).toRows₂ = lower :=
    Matrix.ext (eu r hr)
  have form r (hr : r ∈ B) : frameImage (u r * r.2).val.val =
      fromRows (frameImage (u r * r.2).val.val).toRows₁ lower := by
    rw [← lower_eq r hr, fromRows_toRows]
  have rows : (fromCols (0 : Matrix (Fin 𝔰.ϱ) 𝔰.MiddleIndex E) 1) * lower = P := by
    let cross : Matrix (Fin 𝔰.ϱ) (𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) E := fromCols 0 1
    let mulLeft (Z : Matrix (𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) :
        Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := cross * Z
    calc
      _ = mulLeft (fromRows lower.toRows₁ lower.toRows₂) :=
        congrArg mulLeft (fromRows_toRows lower).symm
      _ = (0 : Matrix (Fin 𝔰.ϱ) 𝔰.MiddleIndex E) * lower.toRows₁ +
          (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E) * lower.toRows₂ :=
        fromCols_mul_fromRows _ _ _ _
      _ = lower.toRows₂ := by rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
      _ = P := by
        ext1 i k
        simp only [P, frameGram, splitGram, xRows, Matrix.submatrix_apply, Shape.besselFrame,
          Fin.snoc_castSucc, hyperbolicGram, Matrix.mul_apply, Fintype.sum_sum_type,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero,
          zero_add, fromCols_apply_inl, fromCols_apply_inr, lower, toRows₂, id_eq, of_apply]
        simp [Matrix.one_apply]
  have skew : ξᴴ * P = Pᴴ * -ξ := by
    rw [form q b, form p a] at equalGram
    rw [← rows]
    apply upperRows_difference_skew
      (cross := fromCols (0 : Matrix (Fin 𝔰.ϱ) 𝔰.MiddleIndex E) 1)
      (gram := (S.ratMiddle E).fromBlocks 0 0 0)
      (right := (frameImage (u q * q.2).val.val).toRows₁)
      (left := (frameImage (u p * p.2).val.val).toRows₁)
      (lower := lower)
    have crossAdjoint : (fromCols (0 : Matrix (Fin 𝔰.ϱ) 𝔰.MiddleIndex E) 1)ᴴ =
        (fromRows 0 1 : Matrix (𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E) := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero, conjTranspose_one]
    rw [crossAdjoint]
    exact equalGram
  have s : Tᴴ * P = -(P * α)ᴴ * X := (smul_right_inj n0).1 (by
    simpa [x, T, mul_comm Y.det] using congr(αᴴ * $skew))
  have z i k (J : ↑j ≤ k.val) : (X * Y.adjugate) i k = 0 := (mul_eq_zero_iff_left (by simp [D])).1
    (eq_zero_of_norm_Φ (algebraMap_mem_Ô.1 ((iX.mul iY.adjugate).smul iy i k)) fun v ↦ by
    have t p h := (F h).2 ▸ HasLevel.norm_shared_vector_lt ((F h).1.1.imp And.left id) (hu
      p h).2 J rfl v i
    have := congr(‖Φ v (($x * Y.adjugate) i k)‖).ge
    simp only [det_paddedLeading, inv_def, Ring.inverse_eq_inv', transpose_smul, entrywise,
      submatrix_apply,
    id_eq, Pi.smul_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, ne_eq, D,
      not_false_eq_true,
    mul_inv_cancel_left₀, map_sum, map_mul, Fin.isValue, det_mul, det_conjTranspose, nsmul_eq_mul,
      Nat.cast_pow,
    mul_assoc, ← Finset.mul_sum, map_pow, map_natCast, map_star_complex, RCLike.star_def,
    Complex.norm_mul, norm_pow, RCLike.norm_natCast, RCLike.norm_conj, toRows₁_apply,
    Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib, map_sub, gt_iff_lt, M, Y, ξ] at t this ⊢
    by_contra! h; grw [← h, norm_sub_le] at this
    linarith [t _ b, t _ a])
  let σ := (M : E) • (Yᴴ.det • T - Y.det • Tᴴ - (P * α)ᴴ * T)
  have k : S.g • (σ * P) =
    ξ := by cases ((lt_or_ge 𝔰.ϱ j).imp (by simpa [P, α, Y, ← ext_iff, paddedLeading,
    f, ·.trans'] using (congr(submatrix $Y.mul_adjugate Fin.castSucc Fin.castSucc))) fun J ↦
    Matrix.ext fun a b ↦ sum_of_injective _ Fin.castSuccEmb.inj' _ _ (by simp +contextual [z,
      J.trans])
    fun c ↦ mul_eq_mul_left_iff.2 ((em' _).imp (by simp +contextual [Y, P, paddedLeading, f]) (z a
    _)) : P * α = Y.det • 1 ∨ T * P = X * Y.adjugate * Y) <;> simp [σ, adjugate_mul, *] <;> module
  have adjugateIntegral (i k : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (Y.adjugate i k) :=
    algebraMap_mem_Ô.1 (iY.adjugate i k)
  have ⟨r, _, hr, τ, er⟩ := S.exists_mem_classUnip c id 0 _ (by simp) (by simp [σ, s]; module)
    (by simp) (show IsIntMatrix O σ by apply_rules (transparency := .reducible) [IsIntMatrix.smul,
    IsIntMatrix.sub, IsIntMatrix.mul, IsIntMatrix.isInt_conjTranspose, IsIntMatrix.det_mem] <;>
    simp [α, adjugateIntegral, O, P, isIntegral_frameProducts term, f]) rfl
  apply (F a).1.eq_of_frameImage_eq (mul_mem (hr (by simp)) (hu _ a)) (hu _ b) (F b).1
  simpa [↓frameImage_mul (s := r), ← ext_iff, er, eu, a, b, P, frameGram, ξ,
    eq_sub_iff_add_eq'] using k

/-- Under `Filling.IsAdmissible`, let A consist of pairs (c',γ) with `Filling.IsLabelledTerm` j c
  t,
and let T ⊂ X₀ have codimension ≤ s. If on A the index `Filling.frameValueIndex` (a = g, V = T) of
  k
= h_c⁻¹γh_c' divides n(k), then ∑_A n(k)^(−|κ|) ≤ b^(2000(ϱ+1)⁶(s+1)f). -/
lemma tsum_invPowWeight_le_of_codim_le [StablyUnram E]
    {t} s (h : A ⊆ {p | S.IsLabelledTerm j c t p}) T {n : _ → ℕ}
    (hQ : ∀ p ∈ A, S.frameValueIndex c (S.termElem c p) S.gIdele T ∣ n (S.termElem c p)) (hT : 𝔰.k
      ≤
  finrank E T + s) : ∑' p : A, S.invPowWeight c n p ≤
  .ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (s + 1) * numInfPlaces E)) := S.of_size_bounds fun _ _ _ o ↦ by
  obtain ⟨l, hl⟩ := T.finrank_le.dest
  simp only [finrank_fintype_fun_eq_card] at hl
  intros; have K {p} a := (@h p a).2.choose_spec.1
  grw [tsum_le_of_encard_range_le (R := (S.frameProducts ·.2 = S.frameProducts ·.2)) _
    (encard_integral_le Function.uncurry (by bound) (Set.forall_mem_range.2 fun p i ↦
    ⟨isIntegral_frameProducts (K p.property) .., ((h p.property).1.1.1.norm_frameProducts_le · ..)⟩)
    Function.uncurry_injective.injOn) (by tauto) fun A hA p₀ h₀ e ↦ ?_]; rotate_right
  focus
    obtain ⟨⟨⟨⟨N⟩, -, D⟩⟩, F⟩ := h (hA h₀), fun {p} a ↦ And.intro (h (hA a)) (e p a _ h₀)
    let O := (Ô E).comap (algebraMap E _)
    have : IsStarStable O := ⟨(by simpa [O] using star_mem_Ô ·)⟩
    let Y := paddedLeading j (S.frameProducts p₀.2)
    have iY :
      IsIntMatrix O Y := by simp [O, Y, paddedLeading, ite_mem, isIntegral_frameProducts (K (hA
        h₀))]
    let M := S.levelPrime 0 ^ 𝔰.n ^ 4
    have iy := nsmul_mem (iY.mul iY.isInt_conjTranspose).det_mem S.g
    have n0 : M • S.g • (Y * Yᴴ).det ≠ 0 := by simp [M, Y, D]
    let d := principalIdele n0.isUnit.unit
    have hd : ↑d ∈ Ô E := nsmul_mem iy M
    have nd : genIndex d.val ≤ _ := (genIndex_algebraMap _).trans_le (by
      simp only [Fin.isValue, det_mul, det_paddedLeading, det_conjTranspose, nsmul_eq_mul,
        Nat.cast_pow,
      IsUnit.unit_spec, map_mul, map_pow, Rat.cast_mul, Rat.cast_pow, abs_mul, abs_pow,
        abs_norm_eq_prod_norm_sq,
      map_natCast, RCLike.norm_natCast, Finset.prod_const, Finset.card_univ, ← pow_mul, mul_assoc,
        map_star_complex,
      RCLike.star_def, RCLike.norm_conj, ← sq, M, Y]; grw [g_le_b_pow, N.norm_map_leadingMinor_le,
        levelPrime_le])
    have := genIndex_pos d; simp only [frameValueIndex, splitGram, frameGram_termPosition,
      conjTranspose_submatrix, Matrix.mul_assoc,
      invPowWeight, ge_iff_le] at hQ ⊢
    grw [tsum_inv_index_pow_le_of_congr hd (fun p ↦ (frameMiddle (S.termElem c p).val.val)ᴴ)
      (fun p h _ _ ↦ (termsOver.isIntMatrix_termPosition (K (hA h))).isInt_conjTranspose
      _ _) ((isPrimitiveMatrix_iff.2 S.isUnimodular_latMiddle.2).mul_iff.2
      (sublatticeBasis (gram_classCoordX₀ c) T).property.1) (equivOfCardEq
      (by simp [← hl, add_assoc]; rfl)) (le_sup_of_le_right _) (n <| S.termElem c ·) (fun p h ↦
        .trans
      (submoduleIndex_dvd_of_le .id le_sup_left (by simp)) ((F h).2 ▸ hQ p (hA h))) _ (by simp [←
        hl])
      fun B hB p₁ h₁ e ↦ (F (hB h₁)).elim fun G' f ↦ ?_, nd]
  rotate_left 2
  focus
    choose! u hu eu using fun p h ↦ (@F p (hB h)).elim fun a b ↦
      a.1.2.exists_classUnip_align_lower_rows G'.1.2 (b ▸ f)
        (by simpa [b] using! e _ h₁ p h <| col_mem_colLattice ·)
    grw [tsum_le_of_colouring (fun p ↦ (frameImage (S.termPosition c p.1 (u p *
      p.2)).val.val).toRows₁)
      (submoduleIndex_smul_ne_zero hd) (fun _ a _ _ ↦ termsOver.isIntMatrix_termPosition
      (termsOver.mul (hu _ a).1.2 (K (hA (hB a)))) _ _) (fun _ ↦ 1) 1,
        submoduleIndex_smul_intVectors hd, nd]
    focus
      simp only [AddSubgroup.mem_mk, Submodule.mem_toAddSubmonoid, tsum_one, ENat.card_coe_set_eq]
      norm_cast
      simp only [Set.encard_le_one_iff]
    focus
      intro C hC _ _ H' p q a b
      let ξ := (frameImage (u q * q.2) - frameImage (u p * p.2).val.val).toRows₁
      have ⟨X, x, iX⟩ : ∃ X, ξ = _ • X ∧ IsIntMatrix O X := ⟨_, (smul_inv_smul₀ n0 _).symm, (by
        simpa [ξ, O, d, frameImage_termPosition, classCoord_eq_fromBlocks, Units.smul_def,
          intVectors] using Set.mem_smul_set_iff_inv_smul_mem (a := d).1 <| H' _ b _ a ·)⟩
      grw [hC] at a b
      exact equal_of_coloured_class_terms (fun h ↦ F (hB h)) D (K (hA h₀)) f u hu eu a b iY X iX x
  focus
    grw [one_le_two, add_le_mul le_rfl, o, o]
    focus
      simp (disch := bound) only [← pow_succ', card_prod, card_fin, mul_assoc, ← pow_mul,
        ofReal_pow,
        Finset.prod_const, Finset.card_univ, ← pow_add, mul_one]
      gcongr
      · simpa
      · grw [show l ≤ s by lia]
        lia
  case b2 => bound
  rintro _ ⟨v, h, rfl⟩
  simpa [d, Y, preimageLattice, inv_def, smul_smul, D, mul_left_comm _⁻¹, -map_mul] using
    (iY.adjugate.isInt_conjTranspose.smul (nsmul_mem iY.det_mem M)).mulVec (M := finAdeleMat _) h

end

open Pointwise Set

omit [S.IsAdmissible] in
lemma submoduleIndex_gIdele_smul {n} {M N : Submodule (Ô E) (n → 𝔸f E)} (h : 1 ≤ submoduleIndex N
  M)
  (i : N ≤ M) : submoduleIndex (S.gIdele • M) M = submoduleIndex (S.gIdele • N) N :=
  Nat.eq_of_mul_eq_mul_right h (by erw [relIndex_mul_relIndex (hKL := i), mul_comm,
    submoduleIndex,
  ← relIndex_pointwise_smul S.gIdele, relIndex_mul_relIndex (hHK := smul_set_mono
  i)] <;> first | rfl | apply smul_le_self_of_tower (⟨_, S.gIdele_mem⟩ : Ô E))

variable [StablyUnram E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Set ↥(S.G E)}

omit [S.IsAdmissible] [StablyUnram E] in
private lemma exists_isotropicFramePair_mul_eq_of_commonLink {γ y : S.G E} {ι : Type}
    (p : Matrix 𝔰.κ ι E) (localLink : ∀ i, pᵀ i ∈ commonLink γ y)
    (φ : let P : Matrix 𝔰.BesselIndex ι E := fromRows 0 ((p.fromRows 0).fromRows 0)
      (frameImage γ.val.val)ᴴ * S.ratGram * P = 0) :
    let P : Matrix 𝔰.BesselIndex ι E := fromRows 0 ((p.fromRows 0).fromRows 0)
    ∃ w : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) ι E, isotropicFramePair y * w = y.val.val *
        (γ⁻¹.val.val * P) - P :=
      by
  let P : Matrix 𝔰.BesselIndex ι E := fromRows 0 ((p.fromRows 0).fromRows 0)
  refine exists_mul_eq_of_col_mem_range (x := isotropicFramePair y) (y :=
    y.val.val * (γ⁻¹.val.val * P) - P) fun i ↦ by
    obtain ⟨z, ⟨⟨h, h'⟩, hq⟩, e⟩ := localLink i
    obtain ⟨w, a, e'⟩ := congr(($(U.form_mul_inv_eq _) *ᵥ _) ∘ 𝔰.besselFrame).trans congr($φᵀ i),
      mem_link.1 h'
    rw [← mulVec_mulVec] at w; set u := γ⁻¹.val.val *ᵥ _
    simp only [middleGram, SetLike.mem_coe, LinearMap.mem_ker, mulVecBilin_apply, mulVec_eq_sum,
      op_smul_eq_smul,
  sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, funext_iff,
    Pi.add_apply,
  Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, Pi.zero_apply, Sum.forall,
    fromBlocks_apply₁₁,
  toRows₂_apply, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    fromBlocks_apply₂₂, of_apply,
  mul_neg, zero_add, fromBlocks_apply₁₂, add_zero, neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
    N_prime,
  Nat.Prime.ne_zero, or_false, forall_const, LinearMap.funLeft_apply, Function.comp_apply,
    splitGram,
  conjTranspose_submatrix, Matrix.mul_assoc, transpose_zero, Fin.forall_fin_succ',
    besselFrame_castSucc,
  fromCols_apply_inl, fromCols_apply_inr, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ,
  ↓reduceIte, besselFrame_last, fromRows_apply_inl] at hq e w
    have l := (link γ).sub_mem ⟨_, isotropicFramePair_mulVec_eq_zero_iff.2 ⟨fun _ ↦ rfl, w.1⟩,
      rfl⟩ h
    have f := by simpa [funext_iff] using
      eq_zero_of_ratMiddle_form_eq_zero (u ∘ .inr ∘ .inl - z ∘ .inr) (by simp [*]) (by
      simpa [-Finset.sum_add_distrib, dot_mulVec_eq_sum_sum, u, P, *, ← neg_add,
        -neg_add_rev] using mem_link_iff_orthogonal.1 l _ l)
    use (y.val.val *ᵥ (a ⊕ᵥ (z ∘ .inr ⊕ᵥ 0))) ∘ .inl ⊕ᵥ (u ∘ .inl - a); change _ = _ *ᵥ u - _
    simp [funext_iff, mulVec_eq_sum, sub_mul, P, w.1] at e' ⊢; grind-linarith only

omit [S.IsAdmissible] in
private lemma frameValueIndex_dvd_saturation_of_congruence {c} {γ : S.G E}
    {y : S.Classes × S.G E} {T : Submodule E (𝔰.κ → E)}
    (congruent : S.CongruentTerms c y.1 γ y.2) (f : commonLink γ y.2 = T) :
    S.frameValueIndex c (S.termElem c y) S.gIdele
        (T ⊓ (frameMiddle γ.val).toRows₁ᴴ.mulVecLin.ker) ∣ S.saturationIndex (S.termElem c y) := by
  obtain ⟨s, ⟨k, rk, ek⟩, k', rk', ek'⟩ := congruent
  refine submoduleIndex_dvd_of_le (S.gIdele • ((frameImage (S.termElem c y).val.val)ᴴ *
    (S.latMiddle (𝔸f E)).splitGram).mulVecLin) (colLattice_le (Sum.rec (⟨_, col_mem_colLattice ·,
      by
    ext1
    simp [frameGram, splitGram, mulVec_eq_sum, Units.smul_def]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]⟩) fun a ↦
    ⟨0, by simp, congrArg _ (funext fun i ↦ .trans (by cases i using Fin.lastCases <;> simp)
    (congrFun₂ (termElem ..).property ..).symm)⟩)) (le_sup_of_le_left ?_)
  · let L := T ⊓ (frameMiddle γ.val).toRows₁ᴴ.mulVecLin.ker
    obtain ⟨_, ⟨hb, -⟩, p, a, -, hp, rfl⟩ := sublatticeBasis _ L
    rintro _ ⟨r, hy, rfl⟩
    let P : Matrix 𝔰.BesselIndex (Fin (finrank E L)) E := fromRows 0 ((p.fromRows 0).fromRows 0)
    have φ : (frameImage γ.val.val)ᴴ * S.ratGram * P = 0 := .trans (by
        simp [P, splitGram, entrywise,
      middleGram]) (mul_eq_zero_of_range_le_ker (hp.le.trans inf_le_right))
    obtain ⟨w, hw⟩ := exists_isotropicFramePair_mul_eq_of_commonLink p
      (fun i ↦ f.ge (hp.le ⟨_, p.mulVec_single_one i⟩).1) φ
    refine ⟨_, ⟨((S.principalLevel_eq_unitaryLevel.le ⟨k' * k⁻¹, by simp [*], rfl⟩).2.mul (N :=
      S.classCoord c * (finAdeleMat P * a.val)) (by simpa [IsIntMatrix, P,
      classCoord_eq_fromBlocks] using hb)).neg.mulVec hy, -(S.gIdele⁻¹ • finAdeleMat w * a.val) *ᵥ
        r,
      ?_⟩, ?_⟩ <;> simp only [conjTranspose_submatrix, mulVecLin_mul,
        LinearMap.restrictScalars_comp, Subgroup.subtype_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv, Units.val_mul, coe_units_inv, smul_mul, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.one_mul, LinearMap.smul_apply, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply, mulVecBilin_apply, mulVec_mulVec,
        Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_sub] <;> congr
    · have mapped := congrArg (fun M ↦ finAdeleMat M) hw
      have map_subtraction (A B : Matrix 𝔰.BesselIndex (Fin (finrank E L)) E) :
          finAdeleMat (A - B) = finAdeleMat A - finAdeleMat B := by
        apply Matrix.ext
        intro i j
        exact map_sub (algebraMap E (𝔸f E)) (A i j) (B i j)
      rw [map_subtraction] at mapped
      simp only [Matrix.map_mul] at mapped
      have inverse : (γ⁻¹.val.val).map (algebraMap E (𝔸f E)) =
          ((GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.val)⁻¹ :
            GL 𝔰.BesselIndex (𝔸f E)).val :=
        congrArg Units.val (GeneralLinearGroup.map_inv (algebraMap E (𝔸f E)) γ.val)
      erw [inverse] at mapped
      simpa [↓← classCoord_mul_isotropicFramePair, ek, ek', coe_termPosition, P,
        classCoord, ← (classBasis _).val.mul_assoc, ← GeneralLinearGroup.val_map_apply,
        coe_units_inv]
        using! congr(S.classCoord c * $mapped * a.val)
    have gramInvariant := (U.gram_invariant (k' * k⁻¹).val
      (frameImage k) (S.classCoord c * finAdeleMat P)).trans (by
        erw [ek, frameImage_termPosition, classCoord_gram, φ])
    have gramColumns := congrArg (fun M ↦ M * a.val) gramInvariant
    simp only [← ek', by simpa [↓← frameImage_mul] using gramColumns, zero_sub, smul_neg,
      neg_neg, smul_mulVec, smul_inv_smul]
    congr 1
    apply Matrix.ext
    intro i j
    simp [entrywise, P, classCoord_eq_fromBlocks, splitGram]
    rfl

private abbrev PairTermIndices (S : Filling E 𝔰) (j : Fin (𝔰.ϱ + 2)) :=
  Σ (i : ℕ) (t : ↥(S.reducedImage besselS)) (c : S.Classes),
    Σ (T : {T : Submodule E (𝔰.κ → E) // finrank E T + i = 𝔰.k})
      (q : ofPred (S.IsLabelledTerm j c t)),
      {p | S.IsLabelledTerm j c t p ∧ S.CongruentTerms c p.1 q.val.2 p.2 ∧ commonLink q.val.2 p.2 =
          T}

omit [S.IsAdmissible] in
private lemma sum_pairWeight_le_labelled_terms : ∑ c, ∑ c', ∑' (γ) (γ'), S.pairWeight j c c' γ γ'
  ≤
    ∑' entry : PairTermIndices S j, (let ⟨i, _, c, T, q, p⟩ := entry
      S.termWeight j i c q p T) := by
  refine (_root_.tsum_fiberwise (fun (⟨i, _, c, T, q, p⟩ : PairTermIndices S j) ↦
    S.termWeight j i c q p T) (fun ⟨_, _, c, _, q, p⟩ ↦ (c, p.val.1, q.val.2, p.val.2))).le.trans'
        ?_
  simp -iota only [pairWeight, mem_ofPred_eq, _root_.tsum_prod', tsum_fintype]
  gcongr
  split_ifs with h
  · have ⟨h@⟨s, o, o'⟩, m, m'⟩ := h
    exact .trans (by rfl) (_root_.le_tsum _ ⟨⟨_, _, _, ⟨commonLink .., by simp [(finrank_le
      _).trans]⟩, ⟨(_, _), m, s, o, rfl⟩, (_, _), ⟨m', s, o', rfl⟩, h, rfl⟩, rfl⟩)
  · simp

/-- Under the standing hypotheses, for each level j the pair weights `Filling.pairWeight`, summed
over all classes c, c' and all pairs p of terms, total at most 2τ², where τ = b^(kf/4). -/
lemma sum_pairWeight_le : ∑ c, ∑ c', ∑' (γ) (γ'), S.pairWeight j c c' γ γ' ≤
  .ofReal (2 * S.tailScale ^ 2) := by
  apply S.of_size_bounds
  intros
  refine (sum_pairWeight_le_labelled_terms (S := S) (j := j)).trans ?_
  dsimp only [PairTermIndices]
  simp only [mem_ofPred_eq, termWeight, _root_.mul_inv_rev, Nat.card_eq_fintype_card, inv_div,
    tsum_sigma',
    ENNReal.tsum_mul_left, tsum_fintype, Nat.ofNat_nonneg, ofReal_mul, ofReal_ofNat]
  grw [_root_.tsum_le_tsum (g := (.ofReal <| 2⁻¹ ^ · * S.tailScale ^ 2)) fun m ↦ ?_]
  all_goals try solve | simp [-inv_pow]
  grw [tsum_invPowWeight_le_of_codim_le (m + 𝔰.ϱ + 1) (by exact fun _ hx ↦ hx.1) ?T ?A ?C,
    ENNReal.tsum_mul_right.le,
    tsum_invPowWeight_le_of_codim_le m (by rfl) _ (by
      exact fun p h ↦
        (relIndex_dvd_of_le_left _ inf_le_left).trans
          ((relIndex_inf_mul_relIndex _ (toAddSubgroup _) _).symm.dvd.trans
            (mul_dvd_mul
              ((submoduleIndex_dvd_of_le (K' := _ ⊓ _) .id le_rfl (by simp)).trans
                ((submoduleIndex_gIdele_smul
                  (one_le_xRowsIndex_and_saturationIndex h.2.choose_spec.1 h.1.2).1
                  (colLattice_le (col_mem_colLattice ·.val))).dvd.trans
                  (submoduleIndex_dvd_of_le _ (fun
                    | _, ⟨v, hv, rfl⟩ => ⟨_, ⟨_, hv, rfl⟩, by simp⟩)
                    le_sup_left))) dvd_rfl))) (by exact i.property.ge)]
  case T T =>
    exact T.val ⊓ (frameMiddle i.val.2.val).toRows₁ᴴ.mulVecLin.ker
  case' C T => rw [← map_comap_subtype, ← LinearMap.ker_domRestrict]
  · set N := (mulVecLin _).domRestrict T.val
    obtain ⟨e : _ = _⟩ := T.property, N.finrank_range_add_finrank_ker, N.range.finrank_le
    simp_all [SubmoduleElem]; omega
  case A c _ T =>
    exact fun y ⟨_, h, f⟩ ↦ frameValueIndex_dvd_saturation_of_congruence h f
  conv_lhs => simp [ENat.card_eq_coe_natCard, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  grw [sum_latticeDisc_inv_le, ← ofReal_natCast]
  simp (disch := positivity) only [mul_pow, ← ofReal_mul, ofReal_le_ofReal_iff, inv_pow, field]
  rw [← pow_succ, sq S.tailScale, mul_pow]; nth_grw 3 [← pow_le_tailScale le_rfl]
  simp only [mul_assoc, ← pow_add, Nat.reducePow, ← pow_mul]
  gcongr
  lia

attribute [local instance] IsFiniteMeasure.toSigmaFinite

/-- For the cut Bessel functions and stable T with 𝐠 ≠ 0 on T, ‖A_T(c,s,c')‖ is at most the sum of
ν·`classSize` ⊤ (∏_v|𝐠(γ)|_v) over the near terms γ of T over (c,s,c') that are the chosen
representatives of 𝐔⁰_c(g)γ𝐔⁰_c'(g); ν = `Filling.unipCovolume`, 𝐠 = `Filling.termDisc`. -/
lemma enorm_amplitudeSum_le_classSize_top (hT : S.IsStable T) (h : ∀ γ ∈ T,
  S.termDisc γ ≠ 0) c s c' : ‖S.amplitudeSum (σ := .cut) T c s c'‖ₑ ≤ ∑' γ : ↥(T ∩ S.termsOver c
    s c'),
  ite (S.IsNearRep c c' γ) (.ofReal (S.unipCovolume * S.classSize ⊤ (S.termDiscNorm γ))) 0 := by
  choose ω ωm ωs ωt ω1 ωS using Exists.intro _ (isBoxPartition_epsilon c')
  choose ρ R using (exists_maximalFor_of_wellFoundedGT _ (S.IsNearRep c c') <|
    @Quot.exists_rep _ (setoid (S.classUnip c) (S.classUnip₀ c')) ·)
  choose G F C using (hasSum_amplitudeSum_change_of_weight (side := ·) hT c s c'
    (fun γ y ↦ ite (ρ ⟦γ⟧ = γ) 1 0 * ω ((S.ratToInf γ)⁻¹ * y))
    (hm := fun γ ↦ measurable_const.mul (ωm.comp (measurable_const_mul _))) fun γ o y ↦ by
    simp only [InvMemClass.coe_inv, mul_assoc, mk_mem_mul, map_mul, map_inv, _root_.mul_inv_rev,
      inv_inv, inv_mul_cancel_left, _root_.tsum_prod', _root_.tsum_comm, ENNReal.tsum_mul_right]
    apply ωt; intro x
    let g := γ * x⁻¹
    choose u k v m e using (eq (a := g)).1 (R ⟦g⟧).1.symm
    rw [← _root_.tsum_prod]
    refine .trans (tsum_congr fun (b, a) ↦ if_congr
      (((congrArg ρ ((eq (b := g)).2 ⟨_,
      one_mem _, _, b.property, by simp [g, mul_assoc]⟩)).trans e).congr_left.trans ⟨fun f ↦ ?_,
      by simp_all [g, mul_assoc]⟩) rfl rfl) (tsum_ite_eq ⟨⟨⟨v, m.1⟩, m⟩⁻¹, u, k⟩ 1)
    obtain ⟨⟨w, l⟩, ⟨⟩⟩ := mul_left_surjective ⟨u, k⟩ a
    have e' := by simpa [mul_assoc] using congr($f * b)
    have gT : g ∈ T := by
      simpa using! (hT 1 (by simp) _ x⁻¹.property.1 _).2 o.1
    have nonsingular := (hasLevel_last (h g gT)).2.1.isUnit
    cases eq_one_of_mem_besselU_of_fix (B := frameImage g.val.val *
      (S.frameProducts g)⁻¹.submatrix id _) l.1 (by
        erw [← Matrix.mul_assoc, ← frameImage_mul, ← e', frameImage_mul_of_mem_besselU0
          (mul_mem m b.property).2]) (by
        simpa [frameGram, splitGram, entrywise] using
          congr($(mul_nonsing_inv _ nonsingular).submatrix .castSucc .castSucc))
    clear * - e'; simp_all [g, Subtype.ext_iff, mul_eq_one_iff_eq_inv'])
  grw [← (G _).tsum_eq, eNorm_tsum_le_tsum_eNorm]; gcongr with γ
  split_ifs with e n <;> try solve | simp
  · simp only [one_mul]
    obtain ⟨_, C, ⟨_, p, q⟩, N⟩ := S.unipCovolume_pos, C .full, n.1,
      n.1.le_classSize_and_cellMass_le (one_le_prod_norm_Φ (by
      apply_rules [IsIntegral.det, fun _ _ ↦ isIntegral_frameProducts γ.property.2 ..,
          IsIntegral.pow,
        isIntegral_natCast, map_isIntegral_int, IsIntegral.mul, IsIntegral.sub]) (h _ γ.property.1))
    choose B l m τ hB hτ H hm hlm hl ht using fun v ↦
      (S.besselSys v).open_cell (by simp [gramDiscReal_realFrameGram_ratToInf, Finset.prod_pos,
      γ.property.1, *]) (p v).1 (q v).1 (le_self_pow₀ S.one_le_b nofun)
    have (v : NumberField.InfinitePlace E) : IsProbabilityMeasure (m v) := hm v
    have (v : NumberField.InfinitePlace E) : SigmaFinite (l v) := (hlm v).toSigmaFinite
    have finiteOnCells (v : NumberField.InfinitePlace E) :
        IsFiniteMeasure ((volume : Measure 𝔰.G₁).restrict (B v)) :=
      isFiniteMeasure_restrict.2 (hB v).measure_lt_top.ne
    have cellSigmaFinite (v : NumberField.InfinitePlace E) :
        SigmaFinite ((volume : Measure 𝔰.G₁).restrict (B v)) :=
      (finiteOnCells v).toSigmaFinite
    have contractionBound := IsL2Contraction.pi
      (μ := fun v ↦ (volume : Measure 𝔰.G₁).restrict (B v))
      (by fun_prop) (fun _ _ _ ↦ ContinuousOn.integrableOn_compact (hB _) (by fun_prop))
      H (ω · |>.toReal) 1 (by fun_prop) (by simp [toReal_le_of_le_ofReal, *])
    have chooseFromBound
        {f : (∀ _ : NumberField.InfinitePlace E,
          ↥(GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) × ↥((𝔰.middleGram (1 : ℂ)).besselU0)) → ENNReal}
        {bound : ENNReal} (comparison : ∫⁻ x, f x ∂Measure.pi m ≤ bound) (measurable : Measurable
          f) :=
      (exists_notMem_null_le_lintegral measurable.aemeasurable
        (Measure.ae_pi_le_pi (Filter.eventually_pi ht))).imp fun _ ↦
          And.imp of_not_not (·.trans comparison)
    choose x ht T using chooseFromBound contractionBound (by fun_prop)
    have I σ := ((F σ γ).comp_mul_left (S.ratToInf γ * fun v ↦ τ v (x v))).restrict (s := univ.pi
      B)
    grw [← _root_.le_tsum _ γ, N.1, ← lintegral_mul_left_eq_self, ← enorm_toReal_smul_le,
      ← setLIntegral_le_lintegral, ← eNorm_integral_le_lintegral_eNorm] at C
    focus
      simp only [e, ↓reduceIte, one_mul, smul_sub] at C I
      grw [← integral_mul_left_eq_self, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y ↦ Not.imp_symm fun z ↦ ?_, ← sub_eq_iff_comm.1 (integral_sub (I _) (I _)).symm,
        ← add_halves (S.unipCovolume * _), eNorm_sub_le, C, ofReal_add,
          ENNReal.add_le_add_iff_right,
        ← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ofReal_pow, ← N.2, ← hl,
        euclidean_enorm_sq_eq_sum, ← (Equiv.arrowProdEquivProdArrow ..).sum_comp]
      focus
        simp only [mul_assoc, Finset.prod_mul_distrib, ← ofReal_norm, Complex.norm_real,
          Real.norm_eq_abs, abs_toReal,
          ↓eval_integral_piLp (I _).eval_piLp, volume_pi, Measure.restrict_pi_pi,
            inv_mul_cancel_left, ht _, implies_true, ωS,
          besselKernel, besselFn, Pi.mul_apply, Pi.inv_apply, star_prod, RCLike.star_def,
            Equiv.arrowProdEquivProdArrow_apply,
          PiLp.smul_apply, Complex.real_smul] at T ⊢
        grw [T, ofReal_toReal_le, ω1]; simp [Measure.pi_univ, ofReal_prod_of_nonneg]
      all_goals try solve | rw [classSize]; finiteness
    simp only [smul_eq_zero, toReal_eq_zero_iff, not_or] at z
    let hy := inCut_of_besselKernel_ne_zero z.2
    exact fun v _ ↦
      (ht v).2 _ (by simpa [mul_assoc, frameBox, frameVector_mul, ht _] using ωs _ v z.1.1 (hy
        v).2)
      ((hy v).1.trans (pow_right_mono₀ S.one_le_b (by nlinarith [S.ϱ_le])))
  · simp only [one_mul, nonpos_iff_eq_zero, eNorm_eq_zero]
    refine Not.imp_symm exists_ne_zero_of_integral_ne_zero fun ⟨a, z⟩ ↦ ?_
    simp only [ne_eq, smul_eq_zero, toReal_eq_zero_iff, not_or] at z
    let hy := inCut_of_besselKernel_ne_zero z.2
    choose u H B using exists_classUnip_mul_mem_boxedPoints c (hy · |>.1)
    choose a A b B' o using mk_out_eq_mul (S.classUnip₀ c) _ (u * γ)
    exact n (e ▸ (R _).2 ((eq ..).2 ⟨_, mul_mem A.1 H, b, B', o.trans (by group)⟩).symm
      (fun h ↦ (n (e ▸ h)).elim) ⟨o ▸
      .mul_of_mem_besselU0 ⟨_, B, by simp [boxedPoints, *, -Pi.mul_apply]⟩ A.2 B'.2, by simp⟩)

private lemma enorm_amplitudeSum_le_classSize_of_minor_le (hT : S.IsStable T) {j}
    (h : ∀ γ ∈ T, S.HasLevel j γ)
    (minor : ∀ γ ∈ T, S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm j γ)
    (c : S.Classes) (s : S.GRes) (c' : S.Classes) :
    ‖S.amplitudeSum (σ := .cut) T c s c'‖ₑ ≤
      ∑' γ : {γ ∈ T ∩ S.termsOver c s c' | S.IsNearRep c c' γ},
        .ofReal (S.unipCovolume * S.classSize j (S.classGauge j c c' γ)) := by
  grw [amplitudeSum, eNorm_tsum_le_tsum_eNorm, enorm_amplitude_le,
    tsum_setElem_eq_tsum_setElem_sdiff (f := fun δ ↦ S.amplitudeAbs (σ := .cut) c c' δ)
      _ {δ | S.amplitudeAbs (σ := .cut) c c' δ = 0} (fun _ hy ↦ hy),
    tsum_mono_subtype
      (t := ⋃ δ ∈ {δ ∈ T ∩ S.termsOver c s c' | S.IsNearRep c c' δ},
        doubleCoset δ (S.classUnip₀ c) (S.classUnip₀ c')),
    tsum_biUnion_le_tsum]
  · exact _root_.tsum_le_tsum fun ⟨γ, t, k⟩ ↦
      tsum_amplitudeAbs_class_le t.2 (h γ t.1) (minor γ t.1)
  · intro γ hγ
    obtain ⟨⟨t, w⟩, z⟩ := hγ
    obtain ⟨u, a, v, b, o⟩ := mk_out_eq_mul _ _ γ
    exact mem_biUnion ⟨o ▸
      ⟨(hT u⁻¹ (inv_mem a.1.1) _ b.1.1 _).2 t, by
        simpa using termsOver.mul (termsOver.mul a.1.2 w) b.1.2⟩,
      o ▸ .mul_of_mem_besselU0 (((pow_ne_zero 2 z).pos.trans_le amplitudeAbs_sq_le).ne'.imp_symm
        (by simp +contextual [schurIntegral, schurWeight, boxCutoff, indicator, IsNear,
          -mul_ite]))
        a.2 b.2, by simp⟩ ((mem_quotToDoubleCoset_iff ..).2 rfl)

/-- For the cut Bessel functions and stable T of level j, ‖A_T(c,s,c')‖ is at most the sum of
ν·`Filling.classSize` j (`Filling.classGauge`) over near terms of T over (c,s,c') that represent
their classes 𝐔⁰_c(g)γ𝐔⁰_c'(g), and is 0 unless s agrees. -/
lemma enorm_amplitudeSum_le_classSize (hT : S.IsStable T) {j} (h : ∀ γ ∈ T, S.HasLevel j γ) c s
  c' : ‖S.amplitudeSum (σ := .cut) T c s c'‖ₑ ≤ ∑' γ : {γ ∈ T ∩ S.termsOver c s c' | S.Agrees s ∧
  S.IsNearRep c c' γ}, .ofReal (S.unipCovolume * S.classSize j (S.classGauge j c c' γ)) := by
  by_cases hs : S.Agrees s
  swap
  · rw [amplitudeSum_eq_zero_of_not_agrees c s c' hT hs]
    simp
  let K : Set (S.G E) := {γ | S.N ^ numInfPlaces E * S.minorNorm j γ < S.termDiscNorm γ}
  let terms := S.termsOver c s c'
  let near (U : Set (S.G E)) : Set (S.G E) := {γ ∈ U ∩ terms | S.IsNearRep c c' γ}
  let f (γ : S.G E) := ENNReal.ofReal
    (S.unipCovolume * S.classSize j (S.classGauge j c c' γ))
  have sK : S.IsStable (T ∩ Kᶜ) := by
    simp_all [IsStable, K, minorNorm, termDiscNorm, frameDisc_frameGram_besselU_mul,
      leadingMinor_frameGram_besselU_mul]
  have alsoStable : S.IsStable (T ∩ K) := by
    simp_all [IsStable, K, minorNorm, termDiscNorm, frameDisc_frameGram_besselU_mul,
      leadingMinor_frameGram_besselU_mul]
  have rowIndex k : S.xRowsIndex ⊤ k = 1 :=
    relIndex_eq_one.2 (colLattice_le (col_mem_colLattice <| Subtype.mk · (by simp)))
  have disc : ∀ γ ∈ T ∩ K, S.termDisc γ ≠ 0 := by
    intro γ hγ ev
    have hk := hγ.2
    change _ < S.termDiscNorm γ at hk
    simp only [termDiscNorm, ev, map_zero, norm_zero, Finset.prod_const, Finset.card_univ,
      ne_eq, card_ne_zero, not_false_eq_true, zero_pow] at hk
    exact (not_lt_of_ge (mul_nonneg (by positivity) (h γ hγ.1).minorNorm_pos.le)) hk
  have smallSide : ‖S.amplitudeSum (σ := .cut) (T ∩ Kᶜ) c s c'‖ₑ ≤ ∑' γ : near (T ∩ Kᶜ), f γ :=
    enorm_amplitudeSum_le_classSize_of_minor_le sK (fun γ hγ ↦ h γ hγ.1)
      (fun _ hγ ↦ not_lt.1 hγ.2) c s c'
  have largeSide : ‖S.amplitudeSum (σ := .cut) (T ∩ K) c s c'‖ₑ ≤ ∑' γ : near (T ∩ K), f γ := by
    let V := (T ∩ K) ∩ terms
    refine (enorm_amplitudeSum_le_classSize_top alsoStable disc c s c').trans ?_
    calc
      _ ≤ ∑' γ : V, if S.IsNearRep c c' γ then f γ else 0 := by
        apply _root_.tsum_le_tsum
        intro γ
        have level := (h γ.val γ.property.1.1).2.2.2 (disc γ.val γ.property.1)
        have top : j = ⊤ := Fin.ext (by
          have := Fin.is_lt j
          simp only [Fin.val_top]
          omega)
        have hk := γ.property.1.2
        change S.N ^ numInfPlaces E * S.minorNorm j γ < S.termDiscNorm γ at hk
        rw [top] at hk
        simp [f, top, classGauge, rowIndex, max_eq_left hk.le]
      _ = ∑' γ : near (T ∩ K), f γ := by
        let e : {γ : V | S.IsNearRep c c' γ} ≃ near (T ∩ K) :=
          ⟨fun γ ↦ ⟨γ.val.val, γ.val.property, γ.property⟩, fun γ ↦ ⟨⟨γ.val, γ.property.1⟩,
              γ.property.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        refine Eq.trans ?_ (e.tsum_eq (fun γ : near (T ∩ K) ↦ f γ))
        exact (tsum_subtype {γ : V | S.IsNearRep c c' γ} (fun γ : V ↦ f γ)).symm
  have disjointSides : Disjoint (near (T ∩ Kᶜ)) (near (T ∩ K)) :=
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₁.1.1.2 h₂.1.1.2
  calc
    _ ≤ ‖S.amplitudeSum (σ := .cut) (T ∩ Kᶜ) c s c'‖ₑ +
        ‖S.amplitudeSum (σ := .cut) (T ∩ K) c s c'‖ₑ := by
      rw [amplitudeSum_split T K]
      exact eNorm_add_le _ _
    _ ≤ (∑' γ : near (T ∩ Kᶜ), f γ) + ∑' γ : near (T ∩ K), f γ := add_le_add smallSide largeSide
    _ = ∑' γ : ↥(near (T ∩ Kᶜ) ∪ near (T ∩ K)), f γ :=
      (_root_.tsum_union_of_disjoint (f := f) disjointSides).symm
    _ ≤ _ := by
      apply tsum_mono_subtype f
      intro γ hγ
      rcases hγ with hγ | hγ
      · exact ⟨⟨hγ.1.1.1, hγ.1.2⟩, hs, hγ.2⟩
      · exact ⟨⟨hγ.1.1.1, hγ.1.2⟩, hs, hγ.2⟩

end Filling

end GRH
