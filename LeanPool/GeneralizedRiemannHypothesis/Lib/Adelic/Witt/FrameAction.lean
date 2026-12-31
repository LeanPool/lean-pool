/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ColumnLattices

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Left invertible and primitive matrices, hermitian symmetry, quasi-reflections. Hermite
normal form over valuation-like pairs of rings; primitive bases of flags. Witt's extension theorem
for hermitian forms over a field, by quasi-reflections. Action of the unipotent subgroups on the
frame; transformation of the Gram matrix. -/

@[expose] public section

namespace GRH

section

open IsLocalRing Matrix Finset ValuationRing MatMul

section

variable {R n k} [CommRing R] [Fintype n] (O : Subring R) (X : Matrix n k R) [StarRing R]
  {J : Matrix n n R} (hJ : Jᴴ = J)

/-- The n × k matrix X over R has a left inverse over R. -/
abbrev HasLeftInv := ∃ L : Matrix k n R, L * X = 1

/-- The submodule of R^n spanned by the columns of the matrix X. -/
abbrev colSpan [Fintype k] := X.mulVecLin.range

/-- The matrix X has entries in the subring O and a left inverse with entries in O. -/
def IsPrimitiveMatrix := IsIntMatrix O X ∧ ∃ L : Matrix k n R, IsIntMatrix O L ∧ L * X = 1

noncomputable instance residueFieldStarRing [IsLocalRing R] : StarRing (ResidueField R) := by
  refine { star := (.mapEquiv starRingAut), star_involutive := ?_, star_mul := ?_, star_add := ?_ }
  all_goals simp [Function.Involutive, residue_surjective.forall, mul_comm]

lemma star_form (hJ : Jᴴ = J) u v : star (star u ⬝ᵥ J *ᵥ v) = star v ⬝ᵥ J *ᵥ u := by
  grind [star_dotProduct, star_mulVec_dotProduct]

/-- The quasi-reflection x ↦ x − v σ⁻¹ h(v, x) in U(J), where h(v, x) = vᴴJx, J is hermitian,
and σ is a unit with σ + σBar = h(v, v). -/
noncomputable def quasiReflection (hJ' : IsUnit J) v (σ : Rˣ) (h : σ + star ↑σ =
  star v ⬝ᵥ J *ᵥ v) := U.of hJ' (1 - σ⁻¹.val • vecMulVec v (star v ᵥ* J)) (by
  simp [sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, star_vecMul, vecMulVec_mulVec, ← ext_iff]
  grind [Units.mul_inv, star_mul, star_one, dotProduct_mulVec])

variable {A} {n k : _} [CommRing A] {R : _} [Fintype n] [Fintype k] (val :
  @IsValuationPair A _ R) (M : Matrix k n A) (ι : k ↪ n)

lemma transvectionGL_mem_intGL {i j a} (h : i ≠ j) : a ∈ R → transvectionGL h a ∈ intGL n R := by
  aesop (add simp [mem_intGL, single, transvection, transvectionGL])

lemma isValuationPair_top [IsDomain A] [ValuationRing A] : @IsValuationPair A _ ⊤ := by
  simp [IsValuationPair, mul_left_eq_self₀, ← dvd_def, dvd_total]

include val

/-- Hermite form: if (A, R) satisfies `IsValuationPair` and ι embeds k in n, an n × k matrix y over
A is U_ι D with U ∈ GL_n(R), U_ι its columns at ι, and D = (rows ι of U⁻¹)·y block upper
triangular for wt. -/
lemma IsValuationPair.hermite y (wt : k → ℕ := 0) : ∃ U ∈ intGL n R, ∃ (D : Matrix k k A),
    D.BlockTriangular wt ∧ y = U.val.submatrix id ι * D ∧ U⁻¹.val.submatrix ι id * y = D :=
  let P s U := U ∈ intGL .. ∧ ∀ j ∈ s, ∀ i ∉ (filter (wt · ≤ wt j) s).map ι, (U.val * y) i j = 0
  have ⟨U, u, e⟩ : Exists (P univ) := univ.induction_on_max_value wt (by aesop) fun a s _ _ h ↦
    (((insert a s).map ι)ᶜ.induction_on' (motive := (∃ U, P s U ∧ ∀ i ∈ ·, (U.val * y) i a = 0))
    (by simpa) fun i _ _ _ _ ⟨U, ⟨u, h⟩, _⟩ ↦ by
  obtain ⟨_, _, ⟨_, x, _⟩, _, _, z, _⟩ := by
    simpa using val ((-U.val * y) (ι a) a) ((-U.val * y) i a)
  exists _, ⟨mul_mem (transvectionGL_mem_intGL (.symm ?x) z) (mul_mem (transvectionGL_mem_intGL
    (?x : ι a ≠ i) (add_mem R.one_mem x)) u), ?_⟩ <;> simp at h ⊢ <;> grind +splitImp
    [mem_compl, transvection_mul_apply_same, transvection_mul_apply_of_ne]).imp (by aesop)
  ⟨_, inv_mem u, _, fun _ _ _ ↦ by apply e <;> simp [*], .symm (.trans (ext fun _ _ ↦ by
    apply sum_of_injOn _ ι.inj'.injOn <;> aesop) (U.val.invOf_mul_cancel_left y)), rfl⟩

/-- If (A, R) satisfies `IsValuationPair` and the n × k matrix X over A has a left inverse, there is
an invertible b, block upper triangular for wt, such that X b has entries in R and a left
inverse with entries in R. -/
lemma IsValuationPair.exists_isPrimitiveMatrix_mul {X : Matrix n k A} (h : HasLeftInv X) (wt :
  k → ℕ := 0) : ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  obtain ⟨⟨L, _⟩, U, _, D, _, e, f⟩ := h, val.hermite .inr (X.fromRows 0) wt
  cases (congr(toRows₁ $e) : X = U.val.toBlocks₁₂ * D)
  obtain ⟨b, ⟨⟩⟩ := IsUnit.of_mul_eq_one_right _ (by rwa [L.mul_assoc])
  let left : Matrix k n A := U⁻¹.val.submatrix Sum.inr Sum.inl
  have cancel : left * U.val.toBlocks₁₂ = 1 := by
    have e' : U⁻¹.val.submatrix (Function.Embedding.inr : k ↪ n ⊕ k) id *
        (U.val.toBlocks₁₂.fromRows (0 : Matrix k k A)) = 1 := by
      have hEq := congrArg (fun Z : Matrix k k A ↦ Z * b⁻¹.val) f
      simpa [fromRows_mul, Matrix.mul_assoc] using hEq
    rw [← e']
    ext a c
    simp [left, Matrix.mul_apply, Fintype.sum_sum_type]
  refine ⟨b⁻¹, ?_, ?_, left, ?_, ?_⟩
  · simp_all [blockTriangular_inv_of_blockTriangular]
  · simp_all [IsIntMatrix, mem_intGL, toBlocks₁₂, Matrix.mul_assoc]
  · simp_all [left, IsIntMatrix, mem_intGL]
  · simp_all [Matrix.mul_assoc]

omit [Fintype k] in
/-- Hermite form: if the subring R of A satisfies `IsValuationPair`, then for a k×n matrix M over A
and an injection ι: k → n, some V in GL_n(R) makes the columns of MV outside the image of ι
vanish. -/
lemma IsValuationPair.exists_mul_clear_cols [Finite k] : ∃ V ∈ intGL n R, ∀ a, ∀ j ∉ Set.range ι,
    (M * V.val) a j = 0 := by
  let := Fintype.ofFinite k
  obtain ⟨g, hg, D, _, h, _⟩ := val.hermite ι Mᵀ
  have eq : g⁻¹.val * Mᵀ = (1 : Matrix n n A).submatrix id ι * D :=
    h ▸ (g.inv.mul_assoc ..).symm.trans congr(submatrix $g.inv_mul _ ι * D)
  refine ⟨transposeGL g⁻¹, ?_, fun a j hj ↦ ?_⟩
  · apply mem_intGL.2
    change (∀ i j, g⁻¹.val j i ∈ R) ∧ ∀ i j, g.val j i ∈ R
    exact ⟨fun i j ↦ (mem_intGL.1 hg).2 j i, fun i j ↦ (mem_intGL.1 hg).1 j i⟩
  · change (M * (g⁻¹.val)ᵀ) a j = 0
    rw [← transpose_transpose M, ← transpose_mul, eq]
    change ((1 : Matrix n n A).submatrix id ι * D) j a = 0
    simp only [Matrix.mul_apply, submatrix_apply]
    apply Finset.sum_eq_zero
    intro i _
    change (1 : Matrix n n A) j (ι i) * D i a = 0
    rw [Matrix.one_apply_ne (fun h ↦ hj ⟨i, h.symm⟩), zero_mul]

end

variable {R n k} [Field R] [Fintype n] [Fintype k] {X Y : Matrix n k R}

lemma HasLeftInv.mulVec_injective : HasLeftInv X →
  X.mulVec.Injective | ⟨l, _⟩ => .of_comp (f := l.mulVec) (by aesop_cat)

lemma HasLeftInv.of_ker_le_bot : X.mulVecLin.ker ≤ ⊥ → HasLeftInv X := by
  simpa using exists_mul_add_mul_eq (y := diagonal 0) (x := X)

lemma HasLeftInv.of_ne_zero {x : n → R} (h : x ≠ 0) : HasLeftInv (replicateCol Unit x) :=
  .of_ker_le_bot (by simp_all [LE.le, mulVec, funext_iff]; grind)

lemma Filling.exists_basis_matrix (L : Submodule R _) : ∃ x : Matrix n (Fin (Module.finrank R L)) R,
  HasLeftInv x ∧ colSpan x = L := by
  let e : (Fin (Module.finrank R L) → R) ≃ₗ[R] L := LinearEquiv.ofFinrankEq _ _ (by simp)
  refine ⟨(L.subtype ∘ₗ e.toLinearMap).toMatrix', ?_, ?_⟩
  · apply HasLeftInv.of_ker_le_bot
    rw [LinearMap.mulVecLin_toMatrix']
    exact le_of_eq (LinearMap.ker_eq_bot_of_injective (L.subtype_injective.comp e.injective))
  · rw [colSpan, LinearMap.mulVecLin_toMatrix']
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]

/-- The quasi-reflection along `v` with parameter `σ` sends `x` to `x − σ⁻¹ h(v, x) v`. -/
lemma quasiReflection_mulVec [StarRing R] {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (v : n → R) (σ : Rˣ)
    (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) (x : n → R) :
    quasiReflection hJ hJ' v σ hσ *ᵥ x = x - ((↑σ⁻¹ : R) * star v ⬝ᵥ J *ᵥ x) • v := by
  simp [quasiReflection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec, smul_smul]

open scoped Classical in
omit [Fintype k] in
/-- If `A` is invertible and `X` has a left inverse, then for each column index `j` some linear form
`x ↦ a ⬝ᵥ A *ᵥ x` is `1` on column `j` of `X` and `0` on the other columns. -/
lemma HasLeftInv.exists_dotProduct_mulVec_col_eq_ite (hX : HasLeftInv X)
    {A : Matrix n n R}
    (hA : IsUnit A) (j : k) :
    ∃ a : n → R, ∀ i : k, a ⬝ᵥ A *ᵥ X.col i = if j = i then 1 else 0 := by
  obtain ⟨L, hL : L * X = 1⟩ := hX
  obtain ⟨a, ha : a ᵥ* A = L j⟩ := vecMul_surjective_iff_isUnit.2 hA (L j)
  refine ⟨a, fun i ↦ ?_⟩
  calc a ⬝ᵥ A *ᵥ X.col i = L j ⬝ᵥ X.col i := by rw [dotProduct_mulVec, ha]
    _ = (L * X) j i := rfl
    _ = if j = i then 1 else 0 := congrFun₂ hL j i

/-- In a field with an involution that is not the identity, every `c` fixed by the involution is
the trace `σ + star σ` of a unit `σ`. -/
lemma exists_units_add_star_eq [StarRing R] (hz : ∃ z : R, IsUnit (z - star z)) {c : R}
    (hc : star c = c) :
    ∃ σ : Rˣ, (σ : R) + star (σ : R) = c := by
  -- Take `σ = z (c - star z) / (z - star z)`. Both factors of the numerator are nonzero because
  -- `z ≠ star z`, while `0` and `c` are fixed by the involution.
  obtain ⟨z, hz⟩ := hz
  have h_skew : z - star z ≠ 0 := hz.ne_zero
  have hz_ne : z ≠ 0 := by grind [star_eq_zero]
  have hc_ne : c - star z ≠ 0 := by grind [star_star]
  refine ⟨.mk0 (z * (c - star z) / (z - star z)) (div_ne_zero (mul_ne_zero hz_ne hc_ne) h_skew), ?_⟩
  have h_trace : z * (c - star z) / (z - star z) + star z * (c - z) / (star z - z) = c := by grind
  simpa [hc] using h_trace

/-- Let `J` be hermitian and invertible, with form h(u, v) = uᴴ J v. If h(x, x) = h(y, y) and
h(y, y − x) ≠ 0, then a quasi-reflection along `x − y` sends `x` to `y`. -/
lemma exists_quasiReflection_mulVec_eq [StarRing R] {J : Matrix n n R}
    (hJ : Jᴴ = J) (hJ' : IsUnit J)
    {x y : n → R} (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y)
    (h_ne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) :
    ∃ (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y)),
      quasiReflection hJ hJ' (x - y) σ hσ *ᵥ x = y := by
  -- Take `σ = h(y, y - x)`, which is also `h(x - y, x)`.
  obtain ⟨σ, hσ : (σ : R) = star y ⬝ᵥ J *ᵥ (y - x)⟩ := h_ne.isUnit
  have h_form : star (x - y) ⬝ᵥ J *ᵥ x = σ := by simp [hσ, mulVec_sub, hxy]
  have h_trace : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y) := by
    simp only [hσ, star_form hJ, star_sub, sub_dotProduct, mulVec_sub,
      dotProduct_sub, hxy]
    ring
  exact ⟨σ, h_trace, by rw [quasiReflection_mulVec, h_form, σ.inv_mul, one_smul, sub_sub_cancel]⟩

variable [StarRing R] (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J)
  (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y) (h : Xᴴ * J * X = Yᴴ * J * Y)

lemma HasLeftInv.of_isUnit_gram : IsUnit (Xᴴ * J * X) → HasLeftInv X :=
  (⟨_, (Matrix.mul_assoc ..).trans ·.unit.inv_val⟩)

include hz hJ hJ' hX hY h

omit [Fintype k] in
/-- Witt's theorem by quasi-reflections: over a field with involution having some z ≠ zBar, for
invertible hermitian J and a subgroup H of U(J) containing all quasi-reflections, left
invertible X, Y with XᴴJX = YᴴJY satisfy gX = Y for some g in H. -/
lemma witt_of_quasiReflection_mem [Finite k] (H : Subgroup _) (hH : ∀ v σ h,
  quasiReflection hJ hJ' v σ h ∈ H) : ∃ g ∈ H,
  g.val.val * X = Y := by
  let := Fintype.ofFinite k
  classical
  -- Match the columns one at a time. Write `h(u, v) = star u ⬝ᵥ J *ᵥ v`; the columns in `s` are
  -- matched by `g`, and `g *ᵥ X.col j` is to be sent to `Y.col j` by quasi-reflections fixing them.
  have h_col (i j : k) : star (X.col i) ⬝ᵥ J *ᵥ X.col j = star (Y.col i) ⬝ᵥ J *ᵥ Y.col j := by
    rw [dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h i j
  have mul_act (g₁ g₂ : U J) (x : n → R) :
      (g₁ * g₂ : U J) *ᵥ x = (g₁ : Matrix n n R) *ᵥ (g₂ : Matrix n n R) *ᵥ x := by simp
  suffices h_cols : ∀ s : Finset k, ∃ g ∈ H, ∀ i ∈ s, g *ᵥ X.col i = Y.col i by
    obtain ⟨g, hg, h_all⟩ := h_cols univ
    refine ⟨g, hg, ?_⟩
    ext i j
    exact congrFun (h_all j (mem_univ j)) i
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => ?_
  -- If `h(Y j, Y j - g X j) ≠ 0`, a quasi-reflection along `g X j - Y j` does it.
  have reflect (g : U J) (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
      (h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0) :
      ∃ g' ∈ H, ∀ i ∈ insert j s, g' *ᵥ X.col i = Y.col i := by
    obtain ⟨σ, hσ, h_map⟩ :=
      exists_quasiReflection_mulVec_eq hJ hJ' (by rw [U.form_mulVec_mulVec, h_col]) h_ne
    refine ⟨quasiReflection hJ hJ' _ σ hσ * g, mul_mem (hH _ σ hσ) hg,
      (forall_mem_insert ..).2 ⟨by rw [mul_act, h_map], fun i hi ↦ ?_⟩⟩
    have h_orth : star (g *ᵥ X.col j - Y.col j) ⬝ᵥ J *ᵥ g *ᵥ X.col i = 0 := by
      rw [star_sub, sub_dotProduct, U.form_mulVec_mulVec, h_col, hs i hi, sub_self]
    rw [mul_act, quasiReflection_mulVec, h_orth, mul_zero, zero_smul, sub_zero, hs i hi]
  obtain ⟨g, hg, hs⟩ := ih
  by_cases! h_zero : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0
  · exact reflect g hg hs h_zero
  -- Otherwise first apply a quasi-reflection along `star u`, where `h(star u, x) = u ⬝ᵥ J *ᵥ x`
  -- kills the matched columns but neither `Y j` nor `g X j`. Left inverses give `a`, `b` with forms
  -- dual to column `j` of `g X` and of `Y`, and one of `a`, `b`, `a + b` serves as `u`.
  obtain ⟨a, ha⟩ : ∃ a : n → R, ∀ i : k, a ⬝ᵥ J *ᵥ g *ᵥ X.col i = if j = i then 1 else 0 := by
    simpa using hX.exists_dotProduct_mulVec_col_eq_ite (hJ'.mul (g : GL n R).isUnit) j
  obtain ⟨b, hb⟩ := hY.exists_dotProduct_mulVec_col_eq_ite hJ' j
  obtain ⟨u, hu_s, hu_Y, hu_X⟩ : ∃ u : n → R, (∀ i ∈ s, u ⬝ᵥ J *ᵥ Y.col i = 0) ∧
      u ⬝ᵥ J *ᵥ Y.col j ≠ 0 ∧ u ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0 := by
    have ⟨ha_s, hb_s⟩ : (∀ i ∈ s, a ⬝ᵥ J *ᵥ Y.col i = 0) ∧ ∀ i ∈ s, b ⬝ᵥ J *ᵥ Y.col i = 0 := by
      grind
    by_cases! ha_j : a ⬝ᵥ J *ᵥ Y.col j ≠ 0
    · exact ⟨a, ha_s, ha_j, by grind⟩
    by_cases! hb_j : b ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0
    · exact ⟨b, hb_s, by simp [hb], hb_j⟩
    exact ⟨a + b, by grind [add_dotProduct]⟩
  obtain ⟨σ, hσ⟩ := exists_units_add_star_eq hz (star_form hJ (star u) (star u))
  have hρ (x : n → R) : quasiReflection hJ hJ' (star u) σ hσ *ᵥ x =
      x - ((↑σ⁻¹ : R) * u ⬝ᵥ J *ᵥ x) • star u := by rw [quasiReflection_mulVec, star_star]
  set ρ : U J := quasiReflection hJ hJ' (star u) σ hσ
  refine reflect (ρ * g) (mul_mem (hH (star u) σ hσ) hg) (fun i hi ↦ ?_) ?_
  · rw [mul_act, hs i hi, hρ, hu_s i hi, mul_zero, zero_smul, sub_zero]
  · -- by `h_zero` only the term along `star u` is left
    have h_value : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) =
        ↑σ⁻¹ * u ⬝ᵥ J *ᵥ g *ᵥ X.col j * star (u ⬝ᵥ J *ᵥ Y.col j) := by
      rw [mul_act, hρ, ← sub_add, mulVec_add, dotProduct_add, h_zero, zero_add, mulVec_smul,
        dotProduct_smul, ← star_form hJ (star u), star_star, smul_eq_mul]
    rw [h_value]
    exact mul_ne_zero (mul_ne_zero σ⁻¹.ne_zero hu_X) (star_ne_zero.2 hu_Y)

omit [Fintype k] in
/-- Witt's theorem: over a field with involution having some z − zBar ≠ 0, for invertible
hermitian J, left invertible X, Y with XᴴJX = YᴴJY satisfy g X = Y for some g in U(J).

Known result: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa
decomposition. -/
lemma witt [Finite k] : ∃ g : U J, g.val.val * X =
  Y := by simpa using witt_of_quasiReflection_mem hz hJ hJ' hX hY h ⊤

end

open Matrix Fin Sum Function FI
variable {A} [CommRing A] {𝔰 : Shape} {T : 𝔰.Form A} [StarRing A] {x x' γ : T.G} {m n}
  (hx' : x' ∈ besselU)

attribute [local simp] forall_fin_succ' level frameMatrix mem_besselU Matrix.mul_apply frameGram

@[simp] lemma besselFrame_castSucc a : 𝔰.besselFrame a.castSucc = inl a := by simp [besselFrame]

@[simp] lemma besselFrame_last : 𝔰.besselFrame 𝔰.top = 𝔰.z := snoc_last ..

lemma level_besselFrame : ∀ a, level (𝔰.besselFrame a) = a := by simp

lemma besselFrame_injective : 𝔰.besselFrame.Injective := by simp [Injective]

lemma frameMatrix_unitriangular : x ∈ besselU → ∀ a, ∀ b ≤ a, frameMatrix x a b =
  (1 : Matrix ..) a b := by simp; grind

lemma mem_besselU0_iff : x ∈ besselU0 ↔ x ∈ besselU ∧
  frameMatrix x = 1 := by simp [besselU0, ← ext_iff]; grind

include hx'

/-- For x' in 𝐔, the entries in rows outside the first block and columns outside the last block
are those of the identity: x' keeps the span X of the e_a and is trivial on X^⊥/X. -/
lemma apply_inr_of_mem_besselU i j :
    (∀ a, j ≠ eStar a) → x'.val (inr i) j = ite (inr i = j) 1 0 := by
  simp_all; grind

/-- An element of the unipotent group 𝐔 that fixes ϱ vectors whose coordinates at e*₁, …, e*_ϱ
form the identity matrix is 1. -/
lemma eq_one_of_mem_besselU_of_fix {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) A} (h : x'.val.val * B = B)
    (e : B.toRows₂.toRows₂ = 1) : x' = 1 := by
  -- The rows `inr i` of `x'` are those of `1`, by `apply_inr_of_mem_besselU` and, in the columns
  -- `eStar b`, by `h_fix` and `hB`. The isometry equation in the row `eStar a` then gives the row
  -- `inl a` outside these columns, and `h_fix` gives the remaining entries.
  set g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x'.val.val
  have hB_star (a b : Fin 𝔰.ϱ) : B (eStar a) b = if a = b then 1 else 0 := congrFun₂ e a b
  have h_row (i : 𝔰.BesselIndex)
      (hi : ∀ j : 𝔰.BesselIndex, (∀ a : Fin 𝔰.ϱ, j ≠ eStar a) → g i j = if i = j then 1 else 0)
      (j : 𝔰.BesselIndex) : g i j = if i = j then 1 else 0 := by
    by_cases! hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a
    · exact hi j hj
    obtain ⟨b, rfl⟩ := hj
    have h_zero : (g - 1) * B = 0 := by simp [Matrix.sub_mul, h]
    simpa [Matrix.mul_apply, Matrix.one_apply, hi, hB_star, sub_eq_zero] using congrFun₂ h_zero i b
  have h_inr i (j : 𝔰.BesselIndex) :
      g (inr i) j = if inr i = j then 1 else 0 :=
    h_row (inr i) (apply_inr_of_mem_besselU hx' i) j
  have h_inl (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) : g (inl a) j = if inl a = j then 1 else 0 := by
    refine h_row (inl a) (fun l hl ↦ ?_) j
    have h_isometry : (gᴴ * T.splitGram * g) (eStar a) l = T.splitGram (eStar a) l :=
      congrFun₂ x'.property (eStar a) l
    obtain b | c | b := l
    case inr.inr => exact absurd rfl (hl b)
    all_goals
      simpa [splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star, h_inr] using h_isometry
  refine Subtype.ext (Units.ext ?_)
  ext (a | i) j
  exacts [h_inl a j, h_inr i j]

lemma submatrix_mul_besselFrame (M : Matrix m _ A) (e : n → m) :
  (M * x'.val.val).submatrix e 𝔰.besselFrame = M.submatrix e 𝔰.besselFrame * frameMatrix x' :=
  ext (by simp [sum_univ_castSucc, apply_inr_of_mem_besselU hx'])

lemma frameMatrix_mul : frameMatrix (x * x') = frameMatrix x * frameMatrix x' :=
  submatrix_mul_besselFrame hx' ..

lemma frameGram_inv_mul_mul (hx : x ∈ besselU) : T.frameGram (x'⁻¹ * γ * x).val =
  (frameMatrix x')ᴴ * T.frameGram γ * frameMatrix x
  := by simpa [submatrix_mul_besselFrame hx, ← mul_assoc, ← U.form_mul_inv_eq]
  using congr($(submatrix_mul_besselFrame hx' (T.splitGram * γ.val.val)ᴴ _)ᴴ * _)

end GRH
