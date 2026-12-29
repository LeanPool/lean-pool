/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.CrudeBoundDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Invariance of link, level and discriminant under unipotent groups; link is Lagrangian
(`link`: classes of the pairs (y, γ⁻¹y), y orthogonal to X and γX, X spanned by e₁, …, e_ϱ). -/

@[expose] public section

namespace GRH

open Matrix Fin Fintype Sum Function
attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def


variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}

omit [StarRing F] in
lemma splitGram_mulVec v : T.splitGram *ᵥ v =
  (v <| eStar ·) ⊕ᵥ (T *ᵥ (v <| inr <| inl ·) ⊕ᵥ (v <| inl ·)) := funext (by simp [splitGram])

@[simp↓]
lemma linkMatrix_mulVec t : linkMatrix γ *ᵥ t = (t <| inr <| inl ·) ⊕ᵥ
    (γ⁻¹.val.val *ᵥ t <| inr <| inl ·) := funext (by simp [mulVec_eq_sum, linkMatrix])

@[simp↓]
lemma isotropicFramePair_mulVec_eq_zero_iff {t} :
  t ∈ ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker ↔ (∀ a, t (eStar a) = 0) ∧
    ∀ a, (γ⁻¹.val.val *ᵥ t) (eStar a) = 0 := by
  have rows : ((isotropicFramePair γ)ᴴ * T.splitGram) *ᵥ t =
      (fun a : Fin 𝔰.ϱ ↦ (T.splitGram *ᵥ t) (inl a)) ⊕ᵥ
        fun a : Fin 𝔰.ϱ ↦ ((γ.val.valᴴ * T.splitGram) *ᵥ t) (inl a) := by
    simp only [← mulVec_mulVec]
    ext (a | a) <;> simp [mulVec_apply_eq_sum, Matrix.one_apply]
  rw [LinearMap.mem_ker, mulVecLin_apply, rows, ← U.form_mul_inv_eq γ, ← mulVec_mulVec]
  simp [-mulVec_mulVec, splitGram_mulVec, funext_iff]

attribute [local simp ↓] SetLike.mem_coe

lemma mem_link {p} : p ∈ link γ ↔ ∃ a, (γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0))) ∘ inr =
    p ∘ inl ⊕ᵥ 0 := by
  constructor
  · rintro ⟨t, orthogonal, rfl⟩
    obtain ⟨ht, hγt⟩ := isotropicFramePair_mulVec_eq_zero_iff.1 orthogonal
    change ∃ a, (γ.val.val *ᵥ (a ⊕ᵥ ((linkMatrix γ *ᵥ t) ∘ inr ⊕ᵥ 0))) ∘ inr =
      (linkMatrix γ *ᵥ t) ∘ inl ⊕ᵥ 0
    have blocks : (fun a : Fin 𝔰.ϱ ↦ (γ⁻¹.val.val *ᵥ t) (inl a)) ⊕ᵥ
        ((linkMatrix γ *ᵥ t) ∘ inr ⊕ᵥ 0) = γ⁻¹.val.val *ᵥ t := by
      ext (a | b | a)
      exacts [rfl, by simp, (hγt a).symm]
    refine ⟨fun a ↦ (γ⁻¹.val.val *ᵥ t) (inl a), ?_⟩
    rw [blocks]
    ext (b | a) <;> simp [ht]
  · rintro ⟨a, ha⟩
    refine ⟨γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0)), isotropicFramePair_mulVec_eq_zero_iff.2
      ⟨fun a' ↦ congrFun ha (inr a'), by simp⟩, ?_⟩
    ext (b | b)
    exacts [by simpa using congrFun ha (inl b), by simp]

lemma IsNormalForm.inv : IsNormalForm j γ → IsNormalForm j γ⁻¹ := .imp' star fun c h ↦
  h.imp (by simp [mul_comm]) (forall₂_imp fun _ _ ⟨x, y, _⟩ ↦ ⟨star c • y, star c • x, by
    simp_all [↓frameImage_mulVec (Units.val _), mul_comm]⟩)

lemma Filling.exists_frameImage_eq_of_isNormalForm {j : Fin (𝔰.ϱ + 2)} (h : IsNormalForm j γ) (y :
  _ → F) : ∃ x y', (∀ a, ↑j ≤ a.val → y' a = y a) ∧ frameImage 1 *ᵥ x =
  frameImage γ.val.val *ᵥ y' := by
  choose! _ _ X Y _ using h
  induction j using reverseInduction with
  | last => exact ⟨0, 0, by grind, by simp⟩
  | cast j inductionHypothesis =>
    choose x z _ using inductionHypothesis (by grind)
    use x + (y - z) j • X j, z + (y - z) j • Y j
    simp
    grind

lemma IsNormalForm.besselU_mul (h : u ∈ besselU) : IsNormalForm j γ → IsNormalForm j (u * γ) :=
  .imp fun _ ↦ .imp_right (forall₂_imp fun a _ ⟨x, y, _⟩ ↦ ⟨frameMatrix u *ᵥ x,
  y, by simp_all [← submatrix_mul_besselFrame, frameImage_mulVec u.val.val]; rfl, by
    grind [mulVec_apply_eq_sum, sum_eq_single a, Matrix.one_apply, frameMatrix_unitriangular]⟩)

lemma Filling.link_besselU_mul (a : u ∈ besselU) (b : u' ∈ besselU) : link (u⁻¹ * γ * u') = link
  γ := have l {u w γ} : u ∈ _ → w ∈ _ → link γ ≤ link (u * γ * w⁻¹) := fun _ _ _ ↦
    .imp' (u *ᵥ ·) (by simp_all [apply_inr_of_mem_besselU, ← mulVec_mulVec, inv_mulVec_eq_vec rfl,
    mulVec_apply_eq_sum (Units.val _)])
  (l (inv_mem a) (inv_mem b)).antisymm' ((l a b).trans_eq (by group))

lemma Filling.frameDisc_frameGram_besselU_mul (a : u ∈ besselU) (b : u' ∈ besselU) N :
  frameDisc N (T.frameGram (u⁻¹ * γ * u').val.val) = frameDisc
  N (T.frameGram γ) := by erw [frameDisc, leadingMinor_frameGram_besselU_mul,
  @id (det _ = _) (leadingMinor_frameGram_besselU_mul a b ⊤)] <;> tauto

variable {E} [Field E] [CMType E] {S : Filling E 𝔰}

lemma Filling.isStable_hasLevel j : S.IsStable {γ | S.HasLevel j γ} := fun _ a _ b _ ↦ .and ⟨(by
  simpa [mul_assoc] using ·.besselU_mul a |>.inv.besselU_mul b |>.inv),
  (·.besselU_mul (inv_mem a) |>.inv.besselU_mul (inv_mem b)
  |>.inv)⟩ (by simp [leadingMinor_frameGram_besselU_mul, frameDisc_frameGram_besselU_mul, *])

/-- The link of a rational γ in the unitary group of the filling data is Lagrangian: with T =
diag(1, …, 1, −N), p lies in it iff p is orthogonal for T ⊕ (−T) to every q in the link. -/
lemma mem_link_iff_orthogonal {γ : S.G E} {p} : p ∈ link γ ↔ ∀ q ∈ link γ,
  star q ⬝ᵥ S.linkForm *ᵥ p = 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
    have identity := U.form_mulVec_mulVec γ⁻¹ s t
    simp_all [↓splitGram_mulVec, dotProduct]
  · intro h
    let left : Fin 𝔰.ϱ → 𝔰.BesselIndex := inl
    let I : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := 1
    have condition (f : 𝔰.BesselIndex → E) (a : ∀ b ∈ Set.range left, (f ᵥ* I) b = 0)
        (b : ∀ b ∈ Set.range left, (f ᵥ* γ.val.val) b = 0) :
        f ᵥ* I ⬝ᵥ (0 ⊕ᵥ (p ∘ inl ⊕ᵥ 0)) =
          f ᵥ* γ.val.val ⬝ᵥ (0 ⊕ᵥ (p ∘ inr ⊕ᵥ 0)) := by
      obtain ⟨t, rfl⟩ := exists_star_vecMul_eq S.ratGram f
      have rows : (star t ᵥ* S.ratGram) ᵥ* γ.val.val = star (γ⁻¹.val.val *ᵥ t) ᵥ* S.ratGram := by
        erw [vecMul_vecMul, U.form_mul_inv_eq γ⁻¹, ← vecMul_vecMul, ← star_mulVec]
      rw [rows] at b ⊢
      have orthogonal : t ∈ ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker := by
        apply isotropicFramePair_mulVec_eq_zero_iff.2
        constructor
        · intro i
          simpa [I, left, vecMul_eq_sum, splitGram, Matrix.one_apply] using a (left i) ⟨i, rfl⟩
        · intro i
          simpa [I, left, vecMul_eq_sum, splitGram, Matrix.one_apply] using b (left i) ⟨i, rfl⟩
      let mid (z : 𝔰.BesselIndex → E) : 𝔰.MiddleIndex → E := z ∘ inr ∘ inl
      have pairing (z : 𝔰.BesselIndex → E) (v : 𝔰.MiddleIndex → E) :
          (star z ᵥ* S.ratGram) ⬝ᵥ (0 ⊕ᵥ (v ⊕ᵥ 0)) =
            star (mid z) ⬝ᵥ ((S.ratMiddle E) *ᵥ v) := by
        rw [← dotProduct_mulVec, splitGram_mulVec]
        simp only [mid, dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, Function.comp_apply, mul_zero, Finset.sum_const_zero,
          zero_add, add_zero]
      have product : S.linkForm *ᵥ p = ((S.ratMiddle E) *ᵥ (p ∘ inl)) ⊕ᵥ
          -((S.ratMiddle E) *ᵥ (p ∘ inr)) := by
        conv_lhs => rw [show p = (p ∘ inl) ⊕ᵥ (p ∘ inr) by ext (i | i) <;> rfl]
        simp only [Filling.linkForm, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
          neg_mulVec]
        rfl
      have equality := h (linkMatrix γ *ᵥ t) ⟨t, orthogonal, rfl⟩
      rw [product, linkMatrix_mulVec] at equality
      have difference : star (mid t) ⬝ᵥ ((S.ratMiddle E) *ᵥ (p ∘ inl)) -
          star (mid (γ⁻¹.val.val *ᵥ t)) ⬝ᵥ ((S.ratMiddle E) *ᵥ (p ∘ inr)) = 0 := by
        simpa only [mid, dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl,
          Sum.elim_inr, Function.comp_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
          sub_eq_add_neg] using equality
      simpa only [I, Matrix.vecMul_one, pairing] using sub_eq_zero.mp difference
    obtain ⟨x, y, equation, xOutside, yOutside⟩ := exists_mulVec_eq_of_annihilator I γ
      (.range left) (.range left) (0 ⊕ᵥ (p ∘ inl ⊕ᵥ 0)) (0 ⊕ᵥ (p ∘ inr ⊕ᵥ 0)) condition
    have outside (b : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : inr b ∉ Set.range left := by
      rintro ⟨i, hi⟩
      change (Sum.inl i : 𝔰.BesselIndex) = Sum.inr b at hi
      cases hi
    have xRight : x ∘ inr = p ∘ inl ⊕ᵥ 0 := funext fun b ↦ xOutside (inr b) (outside b)
    have ySplit : y = (y ∘ inl) ⊕ᵥ (p ∘ inr ⊕ᵥ 0) := by
      ext (i | b)
      · rfl
      · exact yOutside (inr b) (outside b)
    refine mem_link.2 ⟨y ∘ inl, ?_⟩
    rw [← ySplit, ← equation]
    simpa only [I, Matrix.one_mulVec] using xRight

variable {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A} {σ τ :
  T.G} {p q : ℕ → Aˣ}

/-- For σ in the unitary group of the middle space, t = h(z, σz) and d the product of the first
ϱ units of p, `frameDisc` N of Z(w_p σ) is d dBar (t tBar − N²); Z = `Shape.Form.frameGram`,
w_p = `weylElem` ϱ p. -/
lemma Filling.frameDisc_weylElem_mul (hσ : σ ∈ GT 𝔰.ϱ) N :
    let t := T.frameGram σ 𝔰.top 𝔰.top; let d := ∏ a : Fin 𝔰.ϱ, (p a).val
      frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).val.val) =
        d * star d * (t * star t - N ^ 2) := by simp [field, ↓frameGram_weylElem_mul hσ, frameDisc,
  leadingMinor, submatrix_diagonal, castLE_injective, prod_univ_castSucc, snoc]

/-- Over a field with involution, let σ, τ fix all e_a, e*_a,
and let w_p, w_q be Weyl elements of length ϱ. Then w_pσ and w_qτ have the same link if and
only if σ = τ. -/
lemma Filling.link_big_cell_eq_iff (hσ : σ ∈ GT 𝔰.ϱ) (hτ : τ ∈ GT 𝔰.ϱ) :
    link (weylElem 𝔰.ϱ p * σ) = link (weylElem 𝔰.ϱ q * τ) ↔ σ = τ := by
  rw [SetLike.ext_iff, forall_sum, forall_comm, ← mul_right_inj (weylElem 𝔰.ϱ p), Subtype.ext_iff]
  simp [*, ↓Units.ext_iff, mem_link, ↓coe_weylElem_mul, elim_eq_iff, ← elim_add_add,
    ← ext_iff_mulVec, (⟨_, mulVec_zero _⟩ : ∃ x, _ = _)]

end GRH
