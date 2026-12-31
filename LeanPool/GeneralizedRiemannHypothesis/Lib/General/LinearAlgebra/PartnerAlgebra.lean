/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Topology.LocalDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Witt.SpaceOperations

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

This file: Primitive matrices extend to bases; partner data and their laws under integral
matrices. -/

@[expose] public section

namespace GRH

noncomputable section


open Matrix Function MatMul
variable {R a b n : Type} [CommRing R] [Fintype b] [Fintype n] (O : Subring R)
  {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-- For k in GL_n(R) and the indices split as b ⊔ a, the rows of k⁻¹ indexed by a. -/
abbrev invLastRows := k⁻¹.val.submatrix (e ∘ .inr) id

/-- For k in GL_n(R) and the indices split as b ⊔ a, the columns of k indexed by b. -/
abbrev firstCols := k.val.submatrix id (e ∘ .inl)

/-- Φ vanishes off the matrices x_k, Ψ off the y_k (k in GL_n(O); `invLastRows`, `firstCols`), and
Φ(x_k) = χ(det k)Ψ(y_k) for all such k. -/
structure IsPartner (χ : MulChar R ℂ) (Φ Ψ : _ → ℂ) where
  supp_left x : Φ x ≠ 0 → ∃ k ∈ intGL n O, x = invLastRows e k
  supp_right y : Ψ y ≠ 0 → ∃ k ∈ intGL n O, y = firstCols e k
  apply_eq : ∀ k ∈ intGL n O, Φ (invLastRows e k) = χ k.val.det * Ψ (firstCols e k)

variable {O}
attribute [local simp ←] submatrix_mul ext_iff map_inv
attribute [local simp] mem_intGL liftIntegralFn extend

/-- For an invertible matrix k and a splitting of the indices into two blocks, the rows of k⁻¹
indexed by the first block. -/
abbrev invFirstRows := k⁻¹.val.submatrix (e ∘ .inl) id

omit [Fintype b] in
lemma invFirstRows_mul_firstCols : invFirstRows e k * firstCols e k = 1 := by simp

omit [Fintype b] in
lemma hasLeftInv_invLastRows_transpose : HasLeftInv (invLastRows e k)ᵀ :=
  ⟨_, invFirstRows_mul_firstCols (.trans (.sumComm ..) e) (invTransposeGL k)⟩

lemma IsPrimitiveMatrix.mul_iff {x : Matrix b a R} : IsPrimitiveMatrix O y →
  (IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x) := by
  use fun ⟨i, s, r, _⟩ ↦ .and ⟨(cast ?_ <| r.mul ·), i.mul⟩ ⟨.imp' (· * y) ?_, .imp' (· * s)
    ?_⟩ <;> simp +contextual [← s.mul_assoc, IsIntMatrix.mul, *]

lemma isPrimitiveMatrix_iff_mem_intGL : IsPrimitiveMatrix O k.val ↔
  k ∈ intGL n O := by simp [isPrimitiveMatrix_iff, Units.val_inj]

omit [Fintype b] in
lemma isPrimitiveMatrix_firstCols {k} (hk : k ∈ intGL n O) :
  IsPrimitiveMatrix O (firstCols e k) := by use ?_, invFirstRows e k <;> aesop_cat

omit [Fintype b] in
lemma exists_invLastRows_iff_transpose {x} : (∃ k ∈ intGL n O, x = invLastRows e k) ↔
  ∃ k ∈ intGL n O, xᵀ = firstCols (.trans (.sumComm ..) e) k :=
  invTransposeGL.exists_congr' (invTransposeGL_mem_intGL · |>.and transpose_inj)

lemma det_fromRows_invLastRows s :
  ((fromRows s (invLastRows e k)).submatrix e.symm id).det * k.val.det =
      (s * firstCols e k).det := by
  let : Fintype a := Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let lastCols : Matrix n a R := k.val.submatrix id (e ∘ Sum.inr)
  have lastBlock : invLastRows e k * lastCols = 1 := by
    simp [lastCols, Matrix.one_apply]
  have blocks : ((fromRows s (invLastRows e k)).submatrix e.symm id * k.val).submatrix e e =
      fromBlocks (s * firstCols e k) (s * lastCols) 0 1 := by
    have columns : k.val.submatrix id e = fromCols (firstCols e k) lastCols := by
      ext i (j | j) <;> rfl
    have firstBlock : invLastRows e k * firstCols e k = 0 := by simp
    simp [submatrix_mul _ _ e id e bijective_id, columns, firstBlock, lastBlock]
  have detBlocks := det_fromBlocks_zero₂₁ (s * firstCols e k) (s * lastCols) (1 : Matrix a a R)
  rw [det_one, mul_one] at detBlocks
  let : DecidableEq (b ⊕ a) := instDecidableEqSum
  have detReindex :=
    det_submatrix_equiv_self e ((fromRows s (invLastRows e k)).submatrix e.symm id * k.val)
  rw [blocks] at detReindex
  rw [← det_mul, ← detReindex]
  exact detBlocks

omit [Fintype b] in
lemma invLastRows_mul_firstCols : invLastRows e k * firstCols e k = 0 := by simp

variable [Fintype a]

omit [Fintype a] in
lemma firstCols_mul_invFirstRows (h : invLastRows e k * y = 0) :
    firstCols e k * (invFirstRows e k * y) = y := by
  let : Fintype a := Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let lastCols : Matrix n a R := k.val.submatrix id (e ∘ Sum.inr)
  have blocks : firstCols e k * invFirstRows e k + lastCols * invLastRows e k = 1 := by
    apply (Matrix.ext fun i j ↦ ?_).trans k.mul_inv
    simp only [Matrix.add_apply, Matrix.mul_apply, lastCols, Matrix.submatrix_apply,
      Function.comp_apply, id_eq]
    rw [← e.sum_comp (fun t ↦ k.val i t * k⁻¹.val t j), Fintype.sum_sum_type]
  simpa [Matrix.add_mul, Matrix.mul_assoc, h] using congrArg (· * y) blocks

lemma exists_firstCols_eq_mul O g (hg : g ∈ intGL b O) f (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
  ∃ j ∈ intGL n O, firstCols e j = firstCols e k * g.val ∧ invLastRows e j = f.val *
      invLastRows e k ∧
  j.val.det * f.val.det = k.val.det * g.val.det := by
  let d : GL n R := reindexGL e (blockGL (g, f⁻¹))
  have hd : d ∈ intGL n O := by simp_all [d, reindex_equiv e]
  refine ⟨k * d, mul_mem hk hd, ?_, ?_, by simp [d, mul_assoc, Ring.inverse_mul_cancel]⟩
  · ext i j
    change (k.val * d.val) i (e (Sum.inl j)) = (firstCols e k * g.val) i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply]
    simp [d, firstCols]
  · ext i j
    change (d⁻¹.val * k⁻¹.val) (e (Sum.inr i)) j = (f.val * invLastRows e k) i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply]
    simp [d, invLastRows]

namespace IsPartner

attribute [scoped grind] IsPartner
attribute [scoped grind =] Units.val_one det_one coe_units_inv invFirstRows_mul_firstCols
  firstCols_mul_invFirstRows invLastRows_mul_firstCols isPrimitiveMatrix_iff
attribute [scoped grind .] isUnits_det_units one_mem isPrimitiveMatrix_firstCols

attribute [scoped grind =_] det_fromRows_invLastRows isPrimitiveMatrix_iff_mem_intGL

omit [Fintype a] [Fintype b] in
/-- If the subring O of R satisfies `IsValuationPair`, an n × b matrix y is the block of b-columns
of an element of GL_n(O) exactly when y has entries in O and a left inverse over O. -/
lemma _root_.GRH.IsValuationPair.exists_firstCols_iff (val : IsValuationPair O) :
    (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  let : Fintype a := Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  let : Fintype b := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact isPrimitiveMatrix_firstCols e hk
  obtain ⟨k, hk, D, -, rfl : y = firstCols e k * D, -⟩ :=
    val.hermite (Embedding.inl.trans e.toEmbedding) y
  obtain ⟨g, hg, rfl⟩ := isPrimitiveMatrix_iff.1 ((isPrimitiveMatrix_firstCols e hk).mul_iff.1 hy)
  obtain ⟨j, hj, cols, -⟩ := exists_firstCols_eq_mul e k O g hg 1 (one_mem _) hk
  exact ⟨j, hj, cols.symm⟩

variable {e χ Φ Ψ F} [CommRing F] (h : IsPartner O e χ Φ Ψ)

lemma lift_of_reduction {O : Subring F} (π : O →+* R) (_ : IsLocalHom π) (hπ : Surjective π) {χ'}
  (hχ : ∀ u, IsUnit u → χ' u = χ (π u)) (h : IsPartner ⊤ e χ Φ Ψ) :
  IsPartner O e χ' (liftIntegralFn π Φ) (liftIntegralFn π Ψ) :=
  have L {a b y} {e : b ⊕ a ≃ n} : (∃ k ∈ intGL n ⊤, map y π = firstCols e k) → ∃ m ∈ intGL n O,
    y.map (↑) = firstCols e m | ⟨k, _⟩ => ⟨_, ⟨(isUnit_of_mapMatrix π (M := of fun i ↦ extend
    (e ∘ .inl) (y i) (surjInv hπ ∘ k i))
    (by convert k.isUnit; aesop (add simp surjInv_eq))).unit, rfl⟩, by simp⟩
  ⟨by simpa [↓exists_invLastRows_iff_transpose] using! fun _ _ ↦
    L ∘ (exists_invLastRows_iff_transpose e).1 ∘ h.supp_left _, by
        simpa using! fun _ _ ↦ L ∘ h.supp_right _,
    fun | _, ⟨k, rfl⟩ => by
          simpa [hχ,
            ↓← GeneralLinearGroup.val_det_apply, k.map_det,
            -coe_units_inv] using! h.apply_eq (k.map π)⟩

include h

omit [Fintype b] in
/-- If Φ, Ψ are partners for χ, then χ(det g)·Φ(gx) = Φ(x) for all g in GL_a(O) and all a × n
matrices x. -/
lemma left_mul {g x} (m : g ∈ intGL a O) : χ g.val.det * Φ (g.val * x) = Φ x := by
  let : Fintype b := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  grind +splitImp
    [inv_mem m, (exists_firstCols_eq_mul e · O 1), Matrix.mul_one, nonsing_inv_mul_cancel_left]

omit [Fintype a] in
lemma right_mul g (m : g ∈ intGL b O) y : Ψ (y * g.val) * χ g.val.det = Ψ y := by
  let : Fintype a := Fintype.ofInjective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  grind +splitImp
    [χ.apply_ne_zero_iff, inv_mem m, exists_firstCols_eq_mul e (f := 1), Matrix.one_mul,
      mul_nonsing_inv_cancel_right]

end IsPartner

end

end GRH
