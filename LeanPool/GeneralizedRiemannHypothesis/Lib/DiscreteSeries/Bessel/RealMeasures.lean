/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Topology.Algebra.ProperConstSMul
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bessel.UnipotentCoords
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.RegularRepL2

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Bessel subgroup of a real unitary group, with coordinates, Haar measure and Bessel
functions. No Bessel model is constructed in these files. They give only coordinates and
Lebesgue–Haar measure on the unipotent radical, a measure on the Bessel subgroup that unfolds the
quotient, and Bessel functions for a compact small group with the invariance of their norms. Source:
for the setting, H. Xue, Bessel models for real unitary groups: the tempered case, Duke Math. J. 172
(2023) 995-1031; R. Beuzart-Plessis, Astérisque 418 (2020).

This file: Haar measure on unipotent subgroups is Lebesgue in free entries, bi-invariant,
conjugation-invariant. Haar measures on the real unitary group are σ-finite. -/

@[expose] public section

namespace GRH

open scoped Pointwise

open Subgroup ENNReal FI Finset Fintype Function Matrix MeasureTheory MeasureTheory.Measure
  Norms.L2Operator

attribute [local simp] Fin.exists_fin_succ' Fin.forall_fin_succ' continuous_U_iff_matrix funext_iff
  mul_assoc

variable {𝔰 : Shape} {S : Subgroup 𝔰.G₁} {P : _ → _ → Prop} {T : ℝ} (hS : ∀ {u}, u ∈ S ↔ ∀ i j,
  P i j → u.val.val i j = (1 : Matrix ..) i j) {p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop}

lemma mem_besselU0_iff_apply {u : 𝔰.G₁} : u ∈ besselU0 ↔ ∀ i j, level j ≤ level i ∨ j ∈ Set.range
  𝔰.besselFrame → u.val.val i j = (1 : Matrix ..) i j := by simp_rw [or_imp, forall_and]; rfl

@[fun_prop] lemma continuous_embedH :
  Continuous (@embedH 𝔰) := by
  simp only [continuous_U_iff_matrix, coe_embedH, actOnCols]
  fun_prop

/-- The measure ν on the subgroup S of G₁ is a σ-finite Haar measure, right and inversion
invariant, with a cutoff: a measurable weight on G₁ of integral 1 on each S-orbit. -/
class IsUnimodularHaar (ν : Measure S) : Prop extends ν.IsHaarMeasure, ν.IsMulRightInvariant,
  ν.IsInvInvariant, SigmaFinite ν, HasCutoff ν 𝔰.G₁

/-- For T ≥ 1 some d in G₁ has ‖d‖ ≤ T^ϱ, conjugation u ↦ d⁻¹ud multiplies the entry (i, j) by
T^{lev i − lev j}, and ‖d⁻¹ud‖ ≤ 1 + N²‖u‖/T for u in 𝐔, N the rank of G₁. -/
lemma exists_dilation (hT : 1 ≤ T) : ∃ d : 𝔰.G₁, ‖d.val.val‖ ≤ T ^ 𝔰.ϱ ∧
  (∀ u i j, (d⁻¹ * u * d).val.val i j = T ^ (level i - level j : ℤ) * u.val.val i j)
  ∧ ∀ u ∈ besselU, ‖(d⁻¹ * u * d).val.val‖ ≤ 1 + 𝔰.r ^ 2 * (‖u.val.val‖ / T) := by
  have ⟨t, _⟩ : Complex.ofReal T ≠ 0 ∧ |T| = T := by simp; grind
  refine (exists_U_coe_eq (x := diagonal fun i ↦ T ^ (𝔰.ϱ - level i : ℤ)) (by
    simp [← ext_iff, level, ← zpow_add₀ t]; grind [zpow_zero])).imp fun d e ↦ ⟨by simp [
      pi_norm_le_iff_of_nonempty, ← zpow_natCast, zpow_le_zpow_right₀, *], ?c, fun u hu ↦ .trans
    (norm_le_insert' _ 1) (add_le_add (by simp) (sq (_ : ℝ) ▸ l2_opNorm_le_of_apply fun i j ↦ ?_))⟩
  · simp [inv_diagonal, Ring.inverse, Pi.isUnit_iff, zpow_sub₀, field, *]
  simp only [↓Matrix.sub_apply, ↓?c, Matrix.one_apply]
  obtain hij | hij := le_or_gt (level j) (level i)
  · rw [mem_besselU.1 hu i j hij]
    by_cases same : i = j <;> simp [same, field]
  · have different : i ≠ j := ne_of_apply_ne level hij.ne
    simp only [ite_eq_right different, sub_zero, Complex.norm_mul, norm_zpow, Complex.norm_real,
      Real.norm_eq_abs, ‹|T| = T›]
    grw [norm_apply_le_l2_opNorm, (by lia : _ - _ ≤ -1)]
    simp [field]

include hS

/-- Let S be the subgroup of G₁ of elements that agree with the identity matrix at a given set
of positions, normalised by the Bessel subgroup `besselS`. Then conjugation by any s in the
Bessel subgroup preserves every Haar measure μ on S. -/
lemma measurePreserving_conj_bessel {μ s} [IsHaarMeasure μ] (n : besselS ≤ normalizer S) (h :
  s ∈ besselS) : MeasurePreserving (fun u : S ↦ ⟨s * u.val * s⁻¹, (n h u).1 u.property⟩) μ μ := by
  have := isClosed_of_entries_eq_one hS
  let c s : S ≃ₜ* S := by use S.normalizerMonoidHom s <;> exact .subtype_mk (by fun_prop) _
  let χ := MonoidHom.mk' (fun s ↦ Units.mk0 _ (mulEquivHaarChar_pos (c s)).ne')
    fun _ _ ↦ .trans (by ext; simp [← mulEquivHaarChar_trans, c]; rfl) (mul_comm ..)
  use by fun_prop, (one_smul ℝ≥0∞ _).symm.trans ((ENNReal.mul_eq_right (a := χ (inclusion n
    ⟨s, h⟩)) (b := ⨆ t, χ (inclusion n t) * μ {y | ‖y.val.val.val‖ ≤ 2})
    (by simpa using measure_sublevel_ne_zero _) (ne_top_of_le_ne_top
    ((isCompact_U_norm_le _).preimage_val.measure_ne_top (μ := μ)) (iSup_le fun ⟨t, m⟩ ↦ by
    obtain ⟨u, h, w, rfl⟩ := exists_besselU_mul_toBesselH m
    obtain ⟨d, _, a, b⟩ := exists_dilation (U.one_le_norm u)
    have normalizes : d ∈ normalizer (S : Set 𝔰.G₁) := by
      refine mem_normalizer_iff''.2 fun v ↦ ?_
      rw [hS, hS]
      constructor
      · intro pred i j hij
        rw [a, pred i j hij]
        by_cases same : i = j <;> simp [same, Matrix.one_apply]
      · intro pred i j hij
        have coeff := pred i j hij
        rw [a] at coeff
        by_cases same : i = j
        · subst j
          simpa only [sub_self, zpow_zero, one_mul] using coeff
        · simp only [Matrix.one_apply, ite_eq_right same] at coeff ⊢
          have normPos : 0 < ‖u.val.val‖ := lt_of_lt_of_le zero_lt_one (U.one_le_norm u)
          have normNe : (↑‖u.val.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 normPos.ne'
          exact (mul_eq_zero.mp coeff).resolve_left (zpow_ne_zero _ normNe)
    refine (mulEquivHaarChar_smul_preimage ..).le.trans' (mul_le_mul'
      (mod_cast (fun v w d ↦ show χ (v * w) ≤ χ (w * (d⁻¹ * v * d)) by
        simp [mul_comm (χ v)]) ⟨_, n (mem_unitriGroup_of_mem_besselU h)⟩
        ⟨_, n (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem w))⟩ ⟨d, normalizes⟩)
      (μ.mono fun y k ↦ ?_))
    specialize b _ h; grw [div_self_le_one, ← norm_embedH_mul] at b
    exact norm_mul_le_of_le (norm_mul_le_of_le b k) ((U.norm_inv _).trans_le b)))).1 (.trans (by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t ↦ ?_
    change _ = ENNReal.ofNNReal (χ ((inclusion n) ((⟨s, h⟩ : besselS) * t))).val * _
    simp [map_mul, mul_assoc]) (Equiv.mulLeft ⟨s, h⟩).iSup_comp) ▸
      mulEquivHaarChar_smul_map ..)

/-- Right multiplication by `g` acts on the free entries through a measure-preserving map. -/
lemma exists_measurePreserving_freeEntries (hp : ∀ a i, p (a, i) ↔ ¬P (.inl a) i ∧
    level i < 2 * 𝔰.ϱ - a) {g : 𝔰.G₁} (hg : g ∈ besselU) :
    ∃ T : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) → (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving T ∧ ∀ u ∈ S, freeEntries p (u * g) = T (freeEntries p u) := by
  classical
  -- `gCol a j ⬝ᵥ v` reads `v` as row `a` of a matrix and pairs it with column `j` of `g - 1`. The
  -- linear part `linPart` of `T` adds these to the coordinates. On the complex coordinates it is
  -- the matrix `linMatrix`, unitriangular for the levels; on the real ones it is a shear.
  let gCol (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (x : Subtype p) : ℂ :=
    if x.val.1 = a then (g.val.val - 1) x.val.2 j else 0
  let linMatrix : Matrix (Subtype p) (Subtype p) ℂ := 1 + of fun x ↦ gCol x.val.1 x.val.2
  have h_det : linMatrix.det = 1 :=
    det_eq_one_of_unitriangular (lev := fun x ↦ -(level x.val.2 : ℤ)) fun x y hxy ↦ by
      simp [linMatrix, gCol, mem_besselU.1 hg y.val.2 x.val.2 (by lia)]
  let linPart (q : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ)) : (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (linMatrix *ᵥ q.1, q.2 + fun a ↦ (gCol a (eStar a) ⬝ᵥ q.1).im)
  have h_linPart : MeasurePreserving linPart :=
    .skew_product (f := linMatrix.mulVec)
      ⟨by fun_prop, by simp [map_mulVec_haar, h_det]⟩
      (g := fun v w ↦ w + fun a ↦ (gCol a (eStar a) ⬝ᵥ v).im) (by fun_prop)
      (.of_forall fun v ↦ map_add_right_eq_self _ _)
  -- This instance is not found by search.
  have : (volume (α := (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  refine ⟨fun q ↦ linPart (q - freeEntries p 1) + freeEntries p g,
    (h_linPart.comp (measurePreserving_sub_right _ _)).add_right _ _, fun u hu ↦ ?_⟩
  have h_row (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) (hj : level j ≤ 2 * 𝔰.ϱ - a) :
      gCol a j ⬝ᵥ (freeEntries p (u.val.val - 1)).1 =
        ((u.val.val - 1) * (g.val.val - 1)) (.inl a) j := by
    -- A nonzero summand `i` of the matrix product lies at a position `(a, i)` in `p`.
    have h_free (i : 𝔰.BesselIndex) (hui : (u.val.val - 1) (.inl a) i ≠ 0)
        (hgi : (g.val.val - 1) i j ≠ 0) : p (a, i) := by
      have h_level : level i < level j :=
        lt_of_not_ge fun h_ge ↦ hgi (sub_eq_zero.2 (mem_besselU.1 hg i j h_ge))
      exact (hp a i).2 ⟨fun hP ↦ hui (sub_eq_zero.2 (hS.1 hu _ i hP)), h_level.trans_le hj⟩
    have h_fst {x : Subtype p} (hx : gCol a j x * (freeEntries p (u.val.val - 1)).1 x ≠ 0) :
        x.val.1 = a := of_not_not fun hne ↦ hx (by simp [gCol, hne])
    refine sum_bij_ne_zero (fun x _ _ ↦ x.val.2) (by simp) (fun x _ hx y _ hy hxy ↦ ?_)
      (fun i _ hi ↦ ?_) fun x _ hx ↦ by simp [gCol, h_fst hx, mul_comm, Matrix.one_apply]
    · exact Subtype.ext (Prod.ext ((h_fst hx).trans (h_fst hy).symm) hxy)
    · obtain ⟨hui, hgi⟩ := mul_ne_zero_iff.1 hi
      exact ⟨⟨(a, i), h_free i hui hgi⟩, mem_univ _, by simpa [gCol, mul_comm] using hi, rfl⟩
  have key : linPart (freeEntries p (u.val.val - 1)) =
      freeEntries p (u.val.val - 1) + freeEntries p ((u.val.val - 1) * (g.val.val - 1)) := by
    ext x
    · -- a complex coordinate, at a position in `p`
      have hx_level : level x.val.2 ≤ 2 * 𝔰.ϱ - x.val.1 := ((hp ..).1 x.property).2.le
      simp [linPart, linMatrix, add_mulVec, ← h_row _ _ hx_level, -map_sub]
      -- An entry of `M *ᵥ v` is by definition the dot product of a row of `M` with `v`.
      rfl
    · -- a real coordinate, at a position `(a, e*_a)`
      simp [linPart, ← h_row x (eStar x) le_rfl, -map_sub]
  change freeEntries p (u.val.val * g.val.val) = linPart (freeEntries p u - freeEntries p 1) +
    freeEntries p g
  simp only [← map_sub, key, ← map_add]
  congr 1
  noncomm_ring

/-- Let S ≤ 𝐔 be defined by prescribing entries of the identity matrix and be normalised by the
Bessel subgroup. If the remaining free entries are injective on S and carry ν to Lebesgue
measure, ν is a σ-finite Haar measure, bi-invariant and inversion invariant. -/
lemma IsUnimodularHaar.of_freeEntries (hp : ∀ a i, p (a, i) ↔ ¬P (.inl a) i ∧ level i < 2 * 𝔰.ϱ - a)
    (n : besselS ≤ normalizer S.carrier) (l : S ≤ besselU) {ν : Measure S} (hi : Injective fun u :
  S ↦ freeEntries p u) (v : MeasurePreserving (freeEntries p ·.val) ν) : IsUnimodularHaar ν := by
  have := isClosed_of_entries_eq_one hS; have := this.polishSpace
  have : (haar : Measure S).IsMulRightInvariant := ⟨fun ⟨g, m⟩ ↦ by simpa using!
    ((measurePreserving_conj_bessel hS n (mem_unitriGroup_of_mem_besselU (l (inv_mem m)))).mul_left
    _ ⟨g, m⟩).map_eq⟩
  obtain ⟨d, rfl⟩ := have := v.sigmaFinite; exists_eq_smul_haar haar (ν := ν) ⟨fun g ↦
      (exists_measurePreserving_freeEntries
    hS hp (l g.property)).elim fun _ t ↦ (v.measurable.measurableEmbedding hi).map_injective (by
    simpa [map_map v.measurable, measurable_mul_const, v.map_eq, comp_def,
        t] using (t.1.comp v).map_eq)⟩
  have g := isUnit_iff.1 (.of_mul_eq_one _ (by
    simpa using (v.lintegral_comp (by fun_prop)).trans lintegral_gaussian_eq_one))
  exact have := IsHaarMeasure.smul (G := S) haar g.1 g.2; { hasCutoff_of_proper with }

omit hS

@[fun_prop] lemma continuous_unipotentOf :
    Continuous (@unipotentOf 𝔰) := by
  simp only [continuous_U_iff_matrix, unipotentOf, one_classical, U.val_of_coe]
  fun_prop

@[fun_prop] lemma continuous_liftUnitri :
    Continuous (@liftUnitri 𝔰) := by
  simp only [continuous_U_iff_matrix, liftUnitri, conjTranspose_submatrix, U.val_of_coe]
  fun_prop

attribute [local simp] level Injective Prod.ext_iff inclMatrix

private lemma sum_isFreeEntry₀_add_sum_diag
    (w : Fin 𝔰.ϱ × 𝔰.BesselIndex → ℝ) (y : Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ)
    (h_pair : ∀ a b : Fin 𝔰.ϱ, a < b → w (a, eStar b) = y b a + y a b) :
    ∑ x : Subtype IsFreeEntry₀, w x.val + ∑ a : Fin 𝔰.ϱ, y a a =
      ∑ a : Fin 𝔰.ϱ, ∑ i : 𝔰.κ, w (a, 𝔰.indexX₀ i) + ∑ a : Fin 𝔰.ϱ, ∑ b : Fin 𝔰.ϱ, y b a := by
  have h_split : ∑ x : Subtype IsFreeEntry₀, w x.val =
      ∑ a, ∑ i, w (a, 𝔰.indexX₀ i) + ∑ a, ∑ b ∈ Ioi a, (y b a + y a b) := by
    simp +contextual [← subtype_univ, sum_filter, sum_prod_type, ← filter_lt_eq_Ioi, h_pair,
      ite_add_zero, sum_add_distrib]
  -- The pairs `a < b` give the entries of `y` off the diagonal.
  rw [h_split, sum_sum_Ioi_add_eq_sum_sum_off_diag, add_assoc]
  simp [compl_eq_univ_sdiff]

open scoped Classical in
/-- For q = (a, b) in `𝔰.UnipotentParams`, with a a complex ϱ×κ matrix and b a real ϱ×ϱ matrix, take
the matrix X(aWᴴ + (sk b)Dᴴ) from the linear part of `unipotentOf`. Here X, W, D have
columns e_i, x_i, e*_i, and sk is `skewOfReal`, the skew-hermitian matrix with real coordinates
b. Its coordinates `freeEntries` at the free entries of 𝐔⁰ (`IsFreeEntry₀`: row e_a
with column x_i or e*_b for a < b, plus the imaginary parts at (e_a, e*_a)) are given by a volume
preserving ℝ-linear isomorphism `E` from `𝔰.UnipotentParams` onto
`(Subtype IsFreeEntry₀ → ℂ) × (Fin 𝔰.ϱ → ℝ)`. -/
private lemma exists_measurePreserving_linearEquiv_freeEntries :
    ∃ E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ),
      MeasurePreserving E ∧
      ∀ q : 𝔰.UnipotentParams, E q = freeEntries IsFreeEntry₀
        (𝔰.isotropicCols * (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ)) := by
  -- The map keeps the sum of squares of the coordinates, and the dimensions agree.
  let rows : 𝔰.UnipotentParams →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) 𝔰.BesselIndex ℂ :=
    (mulRightLinearMap _ ℝ 𝔰.definiteColsᴴ).coprod (mulRightLinearMap _ ℝ 𝔰.dualColsᴴ ∘ₗ skewOfReal)
  let E₀ : 𝔰.UnipotentParams →ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ) :=
    (freeEntries IsFreeEntry₀).toLinearMap ∘ₗ mulLeftLinearMap _ ℝ 𝔰.isotropicCols ∘ₗ rows
  have h_definite (q : 𝔰.UnipotentParams) (a : Fin 𝔰.ϱ) (i : 𝔰.κ) :
      rows q a (𝔰.indexX₀ i) = q.1 a i := by
    change (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ) a (𝔰.indexX₀ i) = q.1 a i
    simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]
  have h_dual (q : 𝔰.UnipotentParams) (a b : Fin 𝔰.ϱ) :
      rows q a (eStar b) = skewOfReal q.2 a b := by
    change (q.1 * 𝔰.definiteColsᴴ + skewOfReal q.2 * 𝔰.dualColsᴴ) a (eStar b) =
      skewOfReal q.2 a b
    simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]
  have hE₀ (q : 𝔰.UnipotentParams) : E₀ q = (fun x ↦ rows q x.val.1 x.val.2, fun a ↦ q.2 a a) := by
    have isotropic (a : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex) :
        (𝔰.isotropicCols * rows q) (.inl a) i = rows q a i := by
      simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]
    refine Prod.ext (funext fun x ↦ ?_) (funext fun a ↦ ?_)
    · change (𝔰.isotropicCols * rows q) (.inl x.val.1) x.val.2 = rows q x.val.1 x.val.2
      exact isotropic _ _
    · change ((𝔰.isotropicCols * rows q) (.inl a) (eStar a)).im = q.2 a a
      rw [isotropic, h_dual]
      simp [skewOfReal]
  have h_isometry (q : 𝔰.UnipotentParams) : ∑ x, ‖(E₀ q).1 x‖ ^ 2 + ∑ a, (E₀ q).2 a ^ 2 =
      ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 := by
    -- `skewOfReal` turns the real entries `(a, b)`, `(b, a)` into one complex entry with the same
    -- sum of squares.
    have h_pair (a b : Fin 𝔰.ϱ) (hab : a < b) :
        ‖rows q a (eStar b)‖ ^ 2 = q.2 a b ^ 2 + q.2 b a ^ 2 := by
      suffices ((q.2 a b - q.2 b a) ^ 2 + (q.2 a b + q.2 b a) ^ 2) / 2 =
          q.2 a b ^ 2 + q.2 b a ^ 2 by
        simpa [h_dual, skewOfReal, hab.ne, div_pow, RCLike.norm_sq_eq_def, ← sq]
      ring
    simpa only [hE₀, h_definite] using sum_isFreeEntry₀_add_sum_diag
      (fun x ↦ ‖rows q x.1 x.2‖ ^ 2) (fun a b ↦ q.2 b a ^ 2) h_pair
  have h_inj : Injective E₀ := (injective_iff_map_eq_zero E₀).2 fun q hq ↦ by
    have h_zero : ∑ a, ∑ i, ‖q.1 a i‖ ^ 2 + ∑ a, ∑ b, q.2 a b ^ 2 = 0 := by simp [← h_isometry, hq]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h_zero
    simpa [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg, ← Matrix.ext_iff,
      Prod.ext_iff] using h_zero
  -- Each complex coordinate counts twice in the dimension.
  have h_dim : Module.finrank ℝ 𝔰.UnipotentParams =
      Module.finrank ℝ ((Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) := by
    rify
    simpa [Module.finrank_matrix, mul_assoc, Module.finrank_pi_fintype] using
      (sum_isFreeEntry₀_add_sum_diag (𝔰 := 𝔰) (fun _ ↦ 2) (fun _ _ ↦ 1)
        fun _ _ _ ↦ one_add_one_eq_two.symm).symm
  have : (volume (α := (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure ..
  have : (volume (α := 𝔰.UnipotentParams)).IsAddHaarMeasure := prod.instIsAddHaarMeasure ..
  exact ⟨E₀.linearEquivOfInjective h_inj h_dim, HasGaussianIntegral.measurePreserving _ h_isometry,
    fun q ↦ rfl⟩

open scoped Classical in
/-- The parametrisation `unipotentOf` sends q = (a, b), with a a complex ϱ×κ matrix
and b a real ϱ×ϱ matrix, to an element of the frame-fixing unipotent group 𝐔⁰. Read it in the free
entries of 𝐔⁰ (`freeEntries` at `IsFreeEntry₀`): the complex entries in
row e_a and column x_i (i ∈ κ) or e*_b with a < b, together with the imaginary parts at (e_a, e*_a).
In these coordinates it is a shear (a, b) ↦ (a, b + c(a)) with c continuous, followed by a volume
preserving linear isomorphism E. -/
private lemma exists_freeEntries_unipotentOf_eq_shear :
    ∃ (E : 𝔰.UnipotentParams ≃ₗ[ℝ] (Subtype (IsFreeEntry₀ (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ))
      (c : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ),
      MeasurePreserving E ∧ Continuous c ∧
      ∀ q : 𝔰.UnipotentParams,
        freeEntries IsFreeEntry₀ (unipotentOf q).val.val =
          E (q.1, q.2 + c q.1) := by
  -- `E (a, b)` consists of the free entries of the linear part `X(aWᴴ + (sk b)Dᴴ)`.
  obtain ⟨E, hE, hE_apply⟩ := exists_measurePreserving_linearEquiv_freeEntries (𝔰 := 𝔰)
  -- The quadratic term of `unipotentOf (a, b)` only shifts `b`, by the amount `(shift a).2`.
  let shift (a : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : 𝔰.UnipotentParams :=
    E.symm.toLinearMap (freeEntries IsFreeEntry₀ (unipotentOf (a, 0)).val.val)
  refine ⟨E, fun a ↦ (shift a).2, hE,
    (E.symm.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)).snd, fun q ↦ ?_⟩
  have h_shift : E (shift q.1) = freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val :=
    E.apply_symm_apply _
  -- The entries in the columns x_i show that `shift` keeps the first parameter.
  have h_fst : (shift q.1).1 = q.1 := by
    ext a i
    have h_entry : (E (shift q.1)).1 ⟨(a, 𝔰.indexX₀ i), by simp⟩ =
        (unipotentOf (q.1, 0)).val.val (.inl a) (𝔰.indexX₀ i) :=
      congrFun (congrArg Prod.fst h_shift) _
    have firstEntry (v : 𝔰.UnipotentParams) :
        (E v).1 ⟨(a, 𝔰.indexX₀ i), by simp⟩ = v.1 a i := by
      rw [hE_apply]
      change (𝔰.isotropicCols * (v.1 * 𝔰.definiteColsᴴ +
        skewOfReal v.2 * 𝔰.dualColsᴴ)) (.inl a) (𝔰.indexX₀ i) = _
      simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]
    rw [firstEntry] at h_entry
    simpa [unipotentOf, Matrix.mul_apply, inclMatrix, Matrix.one_apply] using h_entry
  -- The free entries of `unipotentOf q` are affine in `q.2`, with linear part `b ↦ E (0, b)`.
  have h_affine : freeEntries IsFreeEntry₀ (unipotentOf q).val.val =
      freeEntries IsFreeEntry₀ (unipotentOf (q.1, 0)).val.val + E (0, q.2) := by
    have h_matrix : (unipotentOf q).val.val = (unipotentOf (q.1, 0)).val.val +
        𝔰.isotropicCols * (skewOfReal q.2 * 𝔰.dualColsᴴ) := by
      simp [unipotentOf, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, sub_eq_neg_add,
        add_assoc]
    rw [h_matrix, map_add, hE_apply, Matrix.zero_mul, zero_add]
  rw [h_affine, ← h_shift, ← map_add]
  exact congrArg E (Prod.ext (by simp [h_fst]) (add_comm _ _))

/-- The free-entry coordinates (`freeEntries` at `IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at
(e_a, e*_a)) are injective on the unipotent group 𝐔⁰ (`besselU0`) of G₁. -/
private lemma injective_freeEntries_besselU0 :
    Injective fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ u.val.val.val := by
  classical
  obtain ⟨E, c, -, -, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  -- Every element of 𝐔⁰ is some `unipotentOf q`, and `E` and the shear are injective.
  obtain ⟨p, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hu
  obtain ⟨q, rfl⟩ := mem_besselU0_iff_unipotentOf.1 hv
  have h_image : E (p.1, p.2 + c p.1) = E (q.1, q.2 + c q.1) := by simpa only [h_coord] using huv
  obtain ⟨h_fst, h_snd⟩ := Prod.mk.inj (E.injective h_image)
  obtain rfl : p = q := Prod.ext h_fst (by simpa [h_fst] using h_snd)
  rfl

open scoped Classical in
/-- The free-entry coordinates (`freeEntries` at `IsFreeEntry₀`: the
entries in row e_a and column x_i or e*_b with b > a, together with the imaginary parts at (e_a,
e*_a)) carry `besselHaar₀`, the image of Lebesgue measure under
`unipotentOf`, to Lebesgue measure. -/
private lemma measurePreserving_freeEntries_besselHaar₀ :
    MeasurePreserving (fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      freeEntries IsFreeEntry₀ u.val.val.val) 𝔰.besselHaar₀ := by
  obtain ⟨E, c, hE, hc_cont, h_coord⟩ := exists_freeEntries_unipotentOf_eq_shear (𝔰 := 𝔰)
  -- The shear translates each fibre of the first projection, so it preserves volume.
  have h_shear : MeasurePreserving fun q : 𝔰.UnipotentParams ↦ (q.1, q.2 + c q.1) :=
    .skew_product (.id _) (g := fun a b ↦ b + c a) (Continuous.measurable (by fun_prop))
      (.of_forall fun a ↦ map_add_right_eq_self _ _)
  have h_param : MeasurePreserving fun q : 𝔰.UnipotentParams ↦
      freeEntries IsFreeEntry₀ (unipotentOf q).val.val :=
    (hE.comp h_shear).congr (by fun_prop) (.of_forall fun q ↦ (h_coord q).symm)
  exact .map_of_comp h_param (by fun_prop) (by fun_prop)

/-- The free entries determine an element of the frame-fixing unipotent group and carry its Haar
measure to Lebesgue measure. -/
lemma besselHaar₀_spec : (Injective fun u : (𝔰.middleGram 1).besselU0 ↦
    freeEntries IsFreeEntry₀ u.val.val.val) ∧
        MeasurePreserving (freeEntries IsFreeEntry₀ ·.val.val.val)
    𝔰.besselHaar₀ :=
  ⟨injective_freeEntries_besselU0, measurePreserving_freeEntries_besselHaar₀⟩

instance isUnimodularHaar_besselHaar₀ : IsUnimodularHaar 𝔰.besselHaar₀ :=
  .of_freeEntries mem_besselU0_iff_apply (by simp; lia) besselS_le_normalizer_besselU0 inf_le_left
  besselHaar₀_spec.1 besselHaar₀_spec.2

/-- The free-entry coordinates for `IsFreeEntry` are injective on the unipotent group U
(`besselU`) of G₁. -/
lemma injective_freeEntries_besselU : Injective fun u : (𝔰.middleGram 1).besselU ↦
  freeEntries IsFreeEntry u.val.val.val := fun u v h ↦ by
  have ⟨T, _, t⟩ := exists_measurePreserving_freeEntries (p :=
    IsFreeEntry) mem_besselU (by simp; lia) v⁻¹.property; apply_fun T at h
  simp_all [← t]; simpa [mul_inv_eq_one] using
    @besselHaar₀_spec.1 ⟨_, mem_besselU0_iff_apply.2 fun i j c ↦ by_cases
    (mem_besselU.1 (u * v⁻¹).property i j) (by revert i j; simp_all; lia)⟩ 1 (by aesop)

/-- For T ≥ 8r, r the rank, there are a compact B ⊂ {‖y‖ ≤ T^{20(ϱ+1)}} in G₁ and a measurable
Ω ⊂ 𝐔⁰ with 0 < ν(Ω) < ∞, Ω·{‖y‖ ≤ T} ⊂ B, and ν{u : uy ∈ B} ≤ T·ν(Ω) for all y;
ν = `Shape.besselHaar₀`. -/
lemma exists_tube (hM : 8 * 𝔰.r ≤ T) : ∃ B Ω, IsCompact B ∧ MeasurableSet Ω ∧ 𝔰.besselHaar₀ Ω ≠ 0 ∧
  𝔰.besselHaar₀ Ω ≠ ∞ ∧ (∀ y ∈ B, ‖y.val.val‖ ≤ (T ^ 𝔰.n) ^ 20) ∧
  (∀ u ∈ Ω, ∀ y, ‖y.val.val‖ ≤ T → u.val * y ∈ B) ∧ ∀ y, ∫⁻ u,
      B.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤
  .ofReal T * 𝔰.besselHaar₀ Ω := have m : 8 ≤ T := by simp at hM; bound
  (@exists_dilation 𝔰 (T ^ 6) (by bound)).elim fun d ⟨hd, _, e⟩ ↦ by
    let N := 5 * (2 * 𝔰.r ^ 2)
    have r : N + 2 ≤ T ^ 2 := by push_cast [N]; nlinarith
    let j := (MulAut.conj d⁻¹).toMonoidHom.domRestrict besselU0
    let A (i : ℕ) : Set (𝔰.middleGram (1 : ℂ)).besselU0 := {u | ‖(j u).val.val‖ ≤ i + 2}
    obtain ⟨i, n, h⟩ := by simpa using (mul_right_mono (a := .ofReal T).seq_pos_lt_seq_of_le_of_lt
      (n := N) (x := (.ofReal T ^ · * 𝔰.besselHaar₀ (A 0))) (y :=
      (𝔰.besselHaar₀ <| A ·)) (by bound) (by simp) (by simp [pow_succ']) · |>.not_ge
      (.trans (by simpa [← pow_mul, -card_sum, m.trans'] using
      measure_ball_le_covering _ j 1 le_rfl (by bound) (by grw [r]; nlinarith : _ ≤ T ^ 5)) (by
      gcongr; exact fun u h ↦ (norm_le_insert' _ 1).trans (by simp at h ⊢; grind))))
    grw [← n] at r; have k : IsCompact (A i) := ((isCompact_U_norm_le _).preimage_smul
      (ConjAct.toConjAct d⁻¹)).preimage_val (isClosed_of_entries_eq_one mem_besselU0_iff_apply)
    let B : Set 𝔰.G₁ := A i • {y : 𝔰.G₁ | ‖y.val.val‖ ≤ T}
    refine ⟨B, A i, k.smul_set (isCompact_U_norm_le T), k.measurableSet,
      measure_sublevel_ne_zero _ (by
        simp only [map_one, OneMemClass.coe_one, Units.val_one, one_classical, norm_one]
        bound) (by dsimp [j]; fun_prop), k.measure_ne_top,
      fun y ⟨u, h, z, c, f⟩ ↦ f ▸ (norm_mul_le ..).trans (by
      grw [(by simp [j] : u.val.val.val = d * j u * d⁻¹), norm_mul₃_le, U.norm_inv, hd, hd, h.out,
          r,
        c.out]
      ring_nf; bound), fun u a ↦ (⟨u, a, ·, ·, rfl⟩), fun y ↦ ?_⟩
    let slice : Set (𝔰.middleGram (1 : ℂ)).besselU0 := {u | u.val * y ∈ B}
    have translates : ∀ u ∈ slice, ∃ g, ∀ v ∈ slice, v / g ∈ A (i + 1) := by
      rintro u ⟨s, _, z, c, f⟩
      refine ⟨s⁻¹ * u, ?_⟩
      rintro v ⟨q, hq, w, hw, l⟩
      change ‖(j (v / (s⁻¹ * u))).val.val‖ ≤ _
      have rearrange : j (v / (s⁻¹ * u)) = j q * j (q⁻¹ * v * u⁻¹ * s) := by
        rw [← map_mul]
        congr 1
        simp [div_eq_mul_inv, mul_assoc]
      rw [rearrange]
      refine (norm_mul_le_of_le hq (e _ (q⁻¹ * v * u⁻¹ * s).property.1)).trans ?_
      grw [(le_div_iff₀' _).2 hM, (_ : Units.val _ = w.val.val * z⁻¹), norm_mul_le, U.norm_inv,
        c.out, hw.out] <;> simp [field, eq_inv_mul_of_mul_eq f, eq_inv_mul_of_mul_eq l]
      nlinarith
    exact (lintegral_indicator_one_le _).trans ((measure_le_of_div_mem translates).trans h)

/-- The free entries (`freeEntries` at `IsFreeEntry`) carry the measure `Shape.besselHaar` on 𝐔 to
Lebesgue measure.

Known result: Bessel subgroup of a real unitary group: coordinates, Haar measure, Bessel
functions. -/
lemma measurePreserving_freeEntries_besselHaar : MeasurePreserving (freeEntries IsFreeEntry
    ·.val.val.val)
  𝔰.besselHaar := by refine (.map_of_comp (((((volume_measurePreserving_piCongrLeft _
  (.ofBijective (Subtype.coind ((fun y ↦ (y.val.1.castPred (by grind), 𝔰.besselFrame y.val.2)) ⊕ᵥ
  (↑)) ?_) ?_)).symm.trans (volume_measurePreserving_sumPiEquivProdPi _)).prod (.id _)).trans (e :=
  .prodCongr _ (.refl _)) volume_preserving_prodAssoc).comp_left_iff.1 (.congr (.skew_product
  (.id _) ?_ (.of_forall fun x ↦ (exists_measurePreserving_freeEntries mem_besselU0_iff_apply
  (by simp; lia) (liftUnitri_mem_besselU x)).elim fun _ t ↦
  congr(map $(funext (t.2 _ ·.property)) _).trans
  (t.1.comp besselHaar₀_spec.2).map_eq)) ?_ (.of_forall fun x ↦ Prod.ext (funext fun y ↦
  .trans ?_ (congr($(frameMatrix_mul (liftUnitri_mem_besselU x.1)) y.val.1 y.val.2).symm.trans (by
  erw [frameMatrix, submatrix_apply, besselFrame_castSucc ⟨_, _⟩]; rfl))) rfl))) ?_ ?_) <;> first
  | fun_prop | simp [Bijective, Surjective, Subtype.coind, mem_besselU0_iff.1, unitriMatrix]; lia

instance : IsUnimodularHaar 𝔰.besselHaar :=
  .of_freeEntries mem_besselU (by simp; lia) besselS_le_normalizer_besselU le_rfl
  injective_freeEntries_besselU measurePreserving_freeEntries_besselHaar

instance sigmaFinite_G₁ {𝔰 : Shape} {μ : MeasureTheory.Measure 𝔰.G₁} [μ.IsHaarMeasure] :
    MeasureTheory.SigmaFinite μ := inferInstance

end GRH
