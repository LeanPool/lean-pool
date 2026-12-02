/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Isometry.FramePerturbation

/-!
# Contractions in the `L²` operator norm

Elementary facts about complex matrices of operator norm at most one, for rectangular matrices
indexed by arbitrary finite types: relabelling rows and columns and tensoring with an identity
do not increase the operator norm, a matrix whose Gram matrix is a contraction is a
contraction, and products of contractions are contractions.

## Main declarations

* `Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_le_one`: `‖Aᴴ A‖ ≤ 1` gives `‖A‖ ≤ 1`.
* `Matrix.IsIsometry.l2_opNorm_le_one`: an isometry is a contraction.
* `Matrix.l2_opNorm_list_prod_le_one`: finite products of contractions, using
  `Matrix.l2_opNorm_mul_le_one` for two factors.
* `Matrix.l2_opNorm_conjTranspose_mul_mul_le_one`: `‖Aᴴ F A‖ ≤ 1` for contractions `A` and `F`.
* `Matrix.l2_opNorm_le_of_blocks`: the operator norm of a block-diagonal matrix is at most the
  largest Hilbert--Schmidt norm of its diagonal blocks.
* `Matrix.kronecker_one_mul_apply`: the entries of `(N ⊗ 1) C` on one identity slice.

Moved from TNLean, `TNLean/Algebra/MatrixL2Contraction.lean` at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq n]
  [DecidableEq n']

/-- A matrix whose Gram matrix has operator norm at most one is a contraction. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul_self_le_one {A : Matrix m n ℂ}
    (h : ‖Aᴴ * A‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg A]

/-- An isometry `Aᴴ A = 1` is a contraction. -/
theorem IsIsometry.l2_opNorm_le_one {A : Matrix m n ℂ} (hA : A.IsIsometry) : ‖A‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self_le_one (by
    rw [show Aᴴ * A = 1 from hA]; exact (IsStarProjection.one _).norm_le)

/-- Compressing a contraction `F` by a contraction `A` gives a contraction `Aᴴ F A`. -/
theorem l2_opNorm_conjTranspose_mul_mul_le_one [DecidableEq m] {A : Matrix m n ℂ}
    {F : Matrix m m ℂ} (hA : ‖A‖ ≤ 1) (hF : ‖F‖ ≤ 1) : ‖Aᴴ * F * A‖ ≤ 1 :=
  l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _ (by rwa [l2_opNorm_conjTranspose]) hF) hA

/-- The product of a list of contractions is a contraction. -/
theorem l2_opNorm_list_prod_le_one :
    (l : List (Matrix n n ℂ)) → (∀ A ∈ l, ‖A‖ ≤ 1) → ‖l.prod‖ ≤ 1
  | [], _ => (IsStarProjection.one (Matrix n n ℂ)).norm_le
  | A :: l, h => by
    rw [List.prod_cons]
    exact l2_opNorm_mul_le_one _ _ (h A List.mem_cons_self)
      (l2_opNorm_list_prod_le_one l fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- **Block-diagonal operator norm.** If `Y a b` vanishes unless the labels `u a` and `u' b`
agree, then the operator norm of `Y` is at most the largest Hilbert--Schmidt norm of its diagonal
blocks. -/
theorem l2_opNorm_le_of_blocks {α β U : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Finite U] [DecidableEq U] (Y : Matrix α β ℂ) (u : α → U) (u' : β → U)
    (hY : ∀ a b, u a ≠ u' b → Y a b = 0) {c : ℝ} (hc : 0 ≤ c)
    (hblock : ∀ z, ∑ a ∈ Finset.univ.filter (u · = z),
      ∑ b ∈ Finset.univ.filter (u' · = z), ‖Y a b‖ ^ 2 ≤ c ^ 2) :
    ‖Y‖ ≤ c := by
  have := Fintype.ofFinite U
  refine l2_opNorm_le_of_forall hc fun v => ?_
  set F : U → ℝ := fun z => ∑ b ∈ Finset.univ.filter (u' · = z), ‖v b‖ ^ 2
  have hrow : ∀ a, ‖(Y *ᵥ v) a‖ ^ 2 ≤
      (∑ b ∈ Finset.univ.filter (u' · = u a), ‖Y a b‖ ^ 2) * F (u a) := by
    intro a
    have hsum : (Y *ᵥ v) a = ∑ b ∈ Finset.univ.filter (u' · = u a), Y a b * v b := by
      rw [mulVec, dotProduct, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · rfl
      · rw [hY a b (Ne.symm h), zero_mul]
    rw [hsum]
    calc ‖∑ b ∈ Finset.univ.filter (u' · = u a), Y a b * v b‖ ^ 2
        ≤ (∑ b ∈ Finset.univ.filter (u' · = u a), ‖Y a b‖ * ‖v b‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hv : ‖(EuclideanSpace.equiv β ℂ).symm v‖ ^ 2 = ∑ z, F z := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_fiberwise]
    rfl
  have hYv : ‖(EuclideanSpace.equiv α ℂ).symm (Y *ᵥ v)‖ ^ 2 ≤
      (c * ‖(EuclideanSpace.equiv β ℂ).symm v‖) ^ 2 := by
    rw [mul_pow, hv, Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    calc ∑ a, ‖(EuclideanSpace.equiv α ℂ).symm (Y *ᵥ v) a‖ ^ 2
        ≤ ∑ a, (∑ b ∈ Finset.univ.filter (u' · = u a), ‖Y a b‖ ^ 2) * F (u a) :=
          Finset.sum_le_sum fun a _ => hrow a
      _ = ∑ z, ∑ a ∈ Finset.univ.filter (u · = z),
            (∑ b ∈ Finset.univ.filter (u' · = z), ‖Y a b‖ ^ 2) * F z := by
          rw [← Finset.sum_fiberwise Finset.univ u]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
      _ ≤ ∑ z, c ^ 2 * F z := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hblock z)
            (Finset.sum_nonneg fun b _ => sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hYv

/-- The operator `∑ α, O α |ψ(α)⟩⟨ψ(α)|`, diagonal in the family `ψ`. With `ψ` a Schmidt
family of one side of a cut, this is the one-sided diagonal operator of Hastings,
arXiv:0705.2024v4, `law16.tex`, lines 635–640. -/
noncomputable def schmidtDiagonal {κ : Type*} [Fintype κ] (O : κ → ℂ)
    (ψ : κ → EuclideanSpace ℂ m) : Matrix m m ℂ :=
  ∑ α, O α • vecMulVec (WithLp.ofLp (ψ α)) (star (WithLp.ofLp (ψ α)))

/-- An operator diagonal in an orthonormal family with coefficients of modulus at most one is a
contraction, by Bessel's inequality. Hastings, arXiv:0705.2024v4, `law16.tex`, line 641. -/
theorem l2_opNorm_schmidtDiagonal_le_one {κ : Type*} [Fintype κ] [DecidableEq m]
    {O : κ → ℂ} (hO : ∀ α, ‖O α‖ ≤ 1)
    {ψ : κ → EuclideanSpace ℂ m} (hψ : Orthonormal ℂ ψ) : ‖schmidtDiagonal O ψ‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖toEuclideanLin (schmidtDiagonal O ψ) v‖ ≤ 1 * ‖v‖
  have hvec (u : EuclideanSpace ℂ m) :
      toEuclideanLin (vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u))) v = ⟪u, v⟫_ℂ • u := by
    ext i
    simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec, vecMulVec_apply,
      dotProduct, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have happ : toEuclideanLin (schmidtDiagonal O ψ) v = ∑ α, (O α * ⟪ψ α, v⟫_ℂ) • ψ α := by
    simp only [schmidtDiagonal, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hvec, smul_smul]
  rw [happ, one_mul]
  have hsq : ‖∑ α, (O α * ⟪ψ α, v⟫_ℂ) • ψ α‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, hψ.inner_sum]
    calc (∑ α, (starRingEnd ℂ) (O α * ⟪ψ α, v⟫_ℂ) * (O α * ⟪ψ α, v⟫_ℂ)).re
        = ∑ α, ‖O α‖ ^ 2 * ‖⟪ψ α, v⟫_ℂ‖ ^ 2 := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_mul,
            mul_pow]
          norm_cast
      _ ≤ ∑ α, ‖⟪ψ α, v⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have : ‖O α‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hO α)
          nlinarith [sq_nonneg ‖⟪ψ α, v⟫_ℂ‖]
      _ ≤ ‖v‖ ^ 2 := Orthonormal.sum_inner_products_le v hψ
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Compression by a column isometry does not increase the Euclidean operator norm. -/
theorem l2_opNorm_isometricCompression_le [DecidableEq m]
    (Z : Matrix m n ℂ) (hZ : Zᴴ * Z = 1) (H : Matrix m m ℂ) :
    ‖Zᴴ * H * Z‖ ≤ ‖H‖ := by
  have hZn : ‖Z‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hZ
  have hZstar : ‖Zᴴ‖ ≤ 1 := by simpa only [l2_opNorm_conjTranspose] using hZn
  calc
    ‖Zᴴ * H * Z‖ ≤ ‖Zᴴ‖ * ‖H‖ * ‖Z‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖H‖ * 1 := by gcongr
    _ = ‖H‖ := by ring

omit [Fintype n] in
/-- Every entry of an isometric compression is bounded by the operator norm of the
uncompressed observable. -/
theorem norm_isometricCompression_apply_le [DecidableEq m]
    (Z : Matrix m n ℂ) (hZ : Zᴴ * Z = 1) (H : Matrix m m ℂ) (i j : n) :
    ‖(Zᴴ * H * Z) i j‖ ≤ ‖H‖ := by
  let ui : EuclideanSpace ℂ m := WithLp.toLp 2 (fun a => Z a i)
  let uj : EuclideanSpace ℂ m := WithLp.toLp 2 (fun a => Z a j)
  have hcol : ∀ k : n, ‖WithLp.toLp 2 (fun a => Z a k)‖ = 1 := fun k => by
    have hdiag := congrFun (congrFun hZ k) k
    have hsq : ‖WithLp.toLp 2 (fun a => Z a k)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hre := congrArg Complex.re hdiag
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        Complex.ofReal_re, Complex.one_re] using hre
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun a => Z a k))]
  have hentry : (Zᴴ * H * Z) i j = ⟪ui, WithLp.toLp 2 (H *ᵥ uj.ofLp)⟫_ℂ := by
    simp only [ui, uj, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul, Pi.star_apply, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hentry]
  calc
    ‖⟪ui, WithLp.toLp 2 (H *ᵥ uj.ofLp)⟫_ℂ‖ ≤ ‖ui‖ * ‖WithLp.toLp 2 (H *ᵥ uj.ofLp)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖ui‖ * (‖H‖ * ‖uj‖) := by
      gcongr
      exact l2_opNorm_mulVec H uj
    _ = ‖H‖ := by rw [hcol i, hcol j]; ring

end Matrix

/-- The entries of `(N ⊗ 1) C` on the identity slice `u` are those of `N` times the slice of
`C` at `u`. -/
theorem Matrix.kronecker_one_mul_apply {α m n l κ : Type*} [NonAssocSemiring α] [Fintype n]
    [Fintype κ] [DecidableEq κ] (N : Matrix m n α) (C : Matrix (n × κ) l α) (r : m) (u : κ)
    (τ : l) :
    ((N ⊗ₖ (1 : Matrix κ κ α)) * C) (r, u) τ = (N * Matrix.of fun s τ => C (s, u) τ) r τ := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
