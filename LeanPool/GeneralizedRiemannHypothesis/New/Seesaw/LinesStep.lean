/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.EdgePair
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Periods.UnfoldingStep
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.EqualLinesOrbit

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Support of unfolded periods: lattice lines move at most one step per lift. -/

@[expose] public section

namespace GRH

open Matrix Gf WithZero Space Kronecker Valued Fintype WeilData MatMul Algebra
variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
  {s s' N ε ε'} {V : Space E ι ε} {V' : Space E ι' ε'} {Y : Grading V N X s}
attribute [local simp] gradedGram ite_apply division_def v_inv smul_smul atPlace

/-- Let E be stably unramified, b an adapted basis at x with string diagonal β, and N = ππBar
split along P. For odd s assume that for no n in `Grading.besselFin` and w in P is (nx)⁻¹K_w(X)nx ⊂
K_w(V). Then ord_w β_i + ord_{wBar} β_{s−1−i} ≥ 0 for all i, w. -/
lemma Grading.IsAdaptedAt.ideleLogVal_add_rev_nonpos {x b β P π} [Fintype X] [StablyUnram E] (h :
  Y.IsAdaptedAt x b β) (q : IsSplitSquarefree P N π) (hg : Odd s → ∀ n ∈ Y.besselFin, ∀ (w : P),
  ¬∀ a ∈ maxCompactAt X w, (n * x)⁻¹ * (Y.inclXFin a * (n * x)) ∈ maxCompactAt ι w)
  i w : ideleLogVal (β i) w + ideleLogVal (β i.rev) (star w) ≤ 0 := by
  have G {x b β} (h : Y.IsAdaptedAt x b β) i := by
      simpa [apply_ite, -ite_mul, Y.gram_eq, q.1, smul_def,
             ← log_le_log, ← ideleLogVal.eq_1] using mem_Ô.1 (h.gram_string_entry i _ le_rfl ▸
    h.integral.isIntMatrix_inv.isInt_conjTranspose.mul h.integral.isIntMatrix_inv _ _ :)
  have K w : ideleLogVal π w = ite (w ∈ P) (-1) 0 := by simp [ideleLogVal, q.2, apply_ite]
  wlog p : star w ≠ w ∧ Odd s ∧ i.rev = i ∧ w ∈ P generalizing w
  · grind [star_star, q.2 w]
  have L a w : ideleLogVal (star β⁻¹ a) w = -ideleLogVal (β a) (star w) := by simp [ideleLogVal]
  let γ a := ite (a ≤ i) (β a) (star β⁻¹ a.rev)
  let d := diagGL ((1 ⊕ᵥ γ) ∘ Y.indexEquiv.symm)
  have D : Y.IsAdaptedBasis d d γ := by constructor <;> simp [d]
  have ⟨y, o, e⟩ : ∃ y ∈ supportedOn ι {w}, d.map (evalAt w) = (V.xFin * ↑(y * x)).map (evalAt w) :=
    ⟨atSplit p.1 (.map (evalAt w) (V.xFin⁻¹ * d / x)), by simp +contextual [atSplit,
    evalAt_star_locGL, p]⟩
  have ⟨_, _, h'⟩ := Y.exists_isAdaptedAt (y * x); contrapose! hg
  obtain := D.ideleLogVal_eq h' e, (h.ideleLogVal_eq
    h' <| by simpa using mem_supportedOn.1 o · · ·), h'.ideleLogVal_le D (w := star w) (by
    simp_rw [GeneralLinearGroup.val_map_apply, Units.val_mul, coe_units_inv, inv_eq_left_inv
      (gram_mul_of_gram_eq gram_xFin (y * x).property), Matrix.map_mul,
      @id (_ᴴ.map _ = _) (evalAt_star_GL rfl _), ← e]
    simp [d, reindex_equiv Y.indexEquiv, Y.gram_eq, apply_ite, -evalAt_apply, q.1, IsIntMatrix,
      v.mem_integer_iff]
    simp [← log_le_log, ← ideleLogVal.eq_1]; grind [star_star])
  refine (h.exists_mem_besselFin h' (by grind [star_star, q.2 w])).elim fun _ ⟨k, r⟩ ↦ ⟨p.2.1, _, r,
    ⟨w, p.2.2.2⟩, fun A ⟨⟨B, a⟩, l⟩ ↦ (and_congr_left mem_Kf_iff_of_supportedOn).2 ⟨?_,
    mem_supportedOn.2 fun u b c ↦ by simpa [mul_eq_one_iff_eq_inv] using
    (Units.ext (congr($(Y.ratCoordMatrixFin_inclXFin A).map _).trans (by simp_all [-evalAt_apply,
    Units.ext_iff, ← submatrix_map])) : (V.xFin * _ * _).map _ = 1)⟩⟩
  simpa [e, mul_assoc] using mem_intGL_Ô.1 (mul_mem (inv_mem k) (mul_mem (a := MulAut.conj (d⁻¹ *
    V.xFin) _) ⟨reindexGL Y.indexEquiv (blockGL (B, 1)), by simp [Units.ext_iff, ← ext_iff, d,
    reindex_equiv Y.indexEquiv, diagGL, ← ratCoordMatrixFin.eq_1, -Matrix.mul_assoc, -coe_units_inv,
    ratCoordMatrixFin_inclXFin, ← @id (_ = A.val) a, apply_ite]⟩ k)) w

private lemma Grading.gradeOf_le_of_flagOrder_le {a b : ι}
    (ordered : flagOrder Y.indexEquiv a ≤ flagOrder Y.indexEquiv b) :
    Y.gradeOf b ≤ Y.gradeOf a := by
  obtain ⟨a, rfl⟩ := Y.indexEquiv.surjective a
  obtain ⟨b, rfl⟩ := Y.indexEquiv.surjective b
  cases a <;> cases b <;>
    simp only [flagOrder, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Grading.gradeOf_inl, Grading.gradeOf_inr] at ordered ⊢ <;> omega

attribute [-simp] coe_units_inv in
/-- One step of `Grading.HasNearLines`: from Y, x, m, k to Y', x', m', k + 1, where s' + 1 = s and m
= m' (s odd) or m' + 1 (s even). Assume (c) = (aā), b | conj(α/a)∏_Q w, ϱ_f(b·Ô-vectors) fixes
f, `Grading.constTermAtT` of t ⊗ f is non-zero at (x, x'), and adapted bases at x' have ord_w β_i +
ord_{wBar} β_{s'−1−i} ≥ 0. Here c is the constant of the grading Y and α = `WeilData.α`. -/
lemma Grading.HasNearLines.step {Y' : Grading V' N X' s'} [WeilData E] {μ f a m m' Q k x x' t} (hx :
  Y.HasNearLines a Q m k x.2) (hm : m = m' + ite (Odd s) 0 1) (hs : s' + 1 = s) (ha : ∀ w, v ((Y.c :
  𝔸f E) w) = v ((a * star a.val) w)) (n : Y.constTermAtT Y' μ (integrated _ t f) x x' ≠ 0) b (hb :
  ∀ w, ideleLogVal (star (α / a)) w ≤ ideleLogVal b w + ite (w ∈ Q) 1 0) (hf : ∀ y ∈ stdLattice E _,
  finHeisOp _ (b.val • y) f = f) (hg : ∀ {b β}, Y'.IsAdaptedAt x'.2 b β → ∀ i w,
  ideleLogVal (β i) w +
  ideleLogVal (β i.rev) (star w) ≤ 0) : Y'.HasNearLines a Q m' (k + 1) x'.2 := by
  let _ : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  obtain ⟨⟨B, γ, p, _⟩, rfl, rfl⟩ := hx, hs, hm
  obtain ⟨B', γ', q⟩ := Y'.exists_isAdaptedAt x'.2
  refine ⟨B', γ', q, ?_⟩
  have H i : ite (Odd s' ↔ i ≤ Fin.rev i) Y.c.val 1 • (star (b / γ i.rev.succ) / α /
    γ' i).val ∈ Ô E := ?_
  · simp only [division_def, star_mul', star_inv, smul_def, ne_eq,
      IsDedekindDomain.FiniteAdeleRing.algebraMap_apply,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
      valuedCompletion_apply, WithVal.valued_toVal, finAdele_mul_apply, finAdele_star_apply,
      map_mul, v_conjLoc, Order.lt_add_one_iff, mul_ite, mul_one, apply_ite ideleLogVal, ite_apply,
      ↓ite_smul, Units.val_mul, Units.coe_star, Units.coe_star_inv, map_one, one_mul, ite_mem,
      mem_Ô, v_inv, map_inv₀, Nat.cast_add, Nat.cast_one] at *
    unfold ideleLogVal at *
    simp [ha, ← log_le_log, ← ideleLogVal.eq_1, abs_le] at *
    grind [star_star]
  · choose _ _ _ D _ P L using Y.exists_splitting_constTerm Y'.gradeOf_stringReversal
    let g := (G.onHom (x, x')).2
    obtain ⟨l, hl, e⟩ := zeroTermFin_support D (b.val • g) (star b⁻¹.val • g) (n <| by
      simp only [L, pairWeil, pairChar_apply, MonoidHom.coe_mk, OneHom.coe_mk, _root_.smul_apply,
        omega_integrated, map_smul, θ_apply, smul_eq_mul, mul_eq_zero, Circle.coe_ne_zero,
        inv_eq_zero, or_self, false_or]; rw [((zeroTermFin_spec D).2 ..).choose_spec, ·]
      simp) (by simp [← U.inv_val_eq_conjTranspose]) (by simpa using congrArg (ω _ g) <| hf · ·)
    rw [show _ᴴ = (D.kᴴ * (V.hom V').J).map (algebraMap _ (𝔸f E)) * (V.hom V').xFin.val by
      simp only [Splitting.kAdelic, ← RingHom.coe_snd, Matrix.map_mul, map_map, conjTranspose_mul, ←
        gram_inv_of_gram_eq gram_xFin, mul_one, Matrix.mul_assoc, Units.inv_mul_cancel_right]
      congr with; simp, ← mulVec_mulVec, (rfl : (xFin _).val = V'.xFin ⊗ₖ V.xFin⁻¹.valᵀ),
      finCoord_homAtPoint, G.onHom_snd, smul_mulVec, mulVec_sub, mulVec_smul] at e
    have h i j (h : Y'.gradeOf i < Y.gradeOf j) := by
      simpa [← Matrix.map_mul, ↓P, matToVec, ↓vecToMat_matToVec, coe_units_inv, ← mul_assoc,
        ← star_mul, mul_sub, h, ↓kronecker_mulVec_eq_matToVec] using congr(star b *
        (((V.hom V').J⁻¹ * D.k).map (↑) *ᵥ $e) (i, j))
    generalize o : V'.xFin.val * (_ : Matrix ι' ι (𝔸f E)) = W at h
    convert (by simpa [← o, coe_units_inv, ← U.inv_val_eq_conjTranspose, inv_eq_left_inv gram_xFin,
      ← Matrix.map_mul, ← (V.J.map _).mul_assoc] using (q.integral.isIntMatrix.mul (N :=
      vecToMat l) (hl ⟨·, ·⟩)).mul p.integral.isIntMatrix.isInt_conjTranspose : IsIntMatrix _
                  (B'⁻¹.val * W *
      (V.J⁻¹.map (↑) * B⁻¹.valᴴ))) (Y'.indexEquiv (.inr i)) (Y.indexEquiv (.inr i.rev.succ))
    clear * - h p q
    rw [Y.J_inv_eq_gradedGram]
    change _ = (((B'⁻¹.val : Matrix ι' ι' (𝔸f E)) * W) *
      ((gradedGram Y.indexEquiv N⁻¹).map (algebraMap E (𝔸f E)) *
        (B⁻¹.val : Matrix ι ι (𝔸f E))ᴴ)) (Y'.indexEquiv (.inr i)) (Y.indexEquiv (.inr i.rev.succ))
    rw [Matrix.mul_apply]
    simp_rw [Y.map_gradedGram_mul_apply, Matrix.mul_apply, Finset.sum_mul]
    have firstGrade : Y.gradeOf (Y.indexEquiv (.inr i.castSucc)) =
        Y'.gradeOf (Y'.indexEquiv (.inr i)) + 1 := by
      simp only [Grading.gradeOf_inr, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      omega
    have reversed : Y.stringReversal (Y.indexEquiv (.inr i.rev.succ)) =
        Y.indexEquiv (.inr i.castSucc) := by
      simp only [stringReversal, Equiv.symm_apply_apply, Sum.map_inr, Fin.rev_succ, Fin.rev_rev]
    rw [← sum_prod_type', sum_eq_single (Y.indexEquiv (.inr i.castSucc), Y'.indexEquiv (.inr i)) (by
      intro j distinct
      by_cases row : flagOrder Y'.indexEquiv j.2 <
          flagOrder Y'.indexEquiv (Y'.indexEquiv (.inr i))
      · rw [q.inv.triangular row, zero_mul, zero_mul]
      by_cases col : flagOrder Y.indexEquiv (Y.stringReversal j.1) <
          flagOrder Y.indexEquiv (Y.indexEquiv (.inr i.rev.succ))
      · rw [conjTranspose_apply, p.inv.triangular col, star_zero, mul_zero, mul_zero]
      have rowGrade := Y'.gradeOf_le_of_flagOrder_le (le_of_not_gt row)
      have colGrade := Y.gradeOf_le_of_flagOrder_le (le_of_not_gt col)
      simp only [Grading.gradeOf_stringReversal] at colGrade
      have targetGrade := Y.gradeOf_stringReversal (Y.indexEquiv (.inr i.rev.succ))
      rw [reversed, firstGrade] at targetGrade
      have rise : Y'.gradeOf j.2 < Y.gradeOf j.1 := by omega
      rw [← h j.2 j.1 rise]
      obtain ⟨a, ha⟩ := Y.indexEquiv.surjective j.1
      obtain ⟨b, hb⟩ := Y'.indexEquiv.surjective j.2
      have vanishes : Y.stringMap Y' j.2 j.1 = 0 := by
        rw [← ha, ← hb]
        rw [← ha] at colGrade
        rw [← hb] at rowGrade
        cases a <;> cases b <;>
          simp only [stringMap, Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, map_zero]
        rename_i a b
        have complement : (b : ℕ) ≠ a := by
          intro equal
          simp only [Grading.gradeOf_inr, Nat.cast_add, Nat.cast_one] at colGrade rowGrade
          simp only [Grading.gradeOf_inr, Nat.cast_add, Nat.cast_one] at targetGrade
          have ax : (a : ℕ) = i := by omega
          have bx : b = i := Fin.ext (equal.trans ax)
          have ax' : a = i.castSucc := Fin.ext ax
          exact distinct (Prod.ext (ha.symm.trans (congrArg Y.indexEquiv (congrArg Sum.inr ax')))
            (hb.symm.trans (congrArg Y'.indexEquiv (congrArg Sum.inr bx))))
        rw [ite_eq_right complement, map_zero]
      simp only [vanishes, Prod.snd_zero, mul_zero, zero_mul])]
    have entries := h (Y'.indexEquiv (.inr i)) (Y.indexEquiv (.inr i.castSucc)) (by omega)
    simp [stringReversal, algebraMap_eq_smul_one, ← entries, stringMap]
    grind [Y.N_spec, p.inv.diag_eq, q.inv.diag_eq, Pi.inv_apply]

end GRH
