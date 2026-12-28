/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.FlagBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.Waste

/-!
# Nearest-Plane Rounding, KZ Pooling, Lemma X, and Heavy-Class Closure

This file formalizes the four remaining analytical and geometry-of-numbers components behind the
counterexample product bound (`hprod` in `LonelyRunner.Glue`):

1. **Babai's Nearest-Plane Rounding (`babai_nearest_plane`, `nearest_plane_weighted`):**
   * Abstract inner-product space rounding (`babai_nearest_plane`): for any
     vectors `b : Fin j → E` and pairwise orthogonal Gram–Schmidt vectors `bStar : Fin j → E`,
     every `x ∈ span(b)` admits integer coefficients `c : Fin j → ℤ` with
     `‖x - ∑ i, c_i • b_i‖² ≤ (1 / 4) * ∑ i, ‖bStar_i‖²`.
   * Weighted instantiation (`nearest_plane_weighted`): transports `babai_nearest_plane` via
     `weightEquiv q hq` onto `V = span(v, z_0, ..., z_{j-1})`, completely discharging the rounding
     hypothesis `hround` of `FlagBound.theorem_G_T1` (`theorem_G_T1_of_gs`,
     `theorem_G_T1_tSum_gt_of_gs`).

2. **KZ Prefix-Sum Pooling (`kz_prod_ge_of_pooled`, `section_bound_R2`):**
   * General ratio version (`prod_ge_of_prefix_sum_ratio`) and KZ specialization at `ρ = 3/4`
     (`kz_prod_ge_of_pooled`): if `4 * t_{i+1} ≥ 3 * t_i`, `3 * d_{i+1} ≥ 4 * d_i`, and
     `∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i` for all `k`, then `∏_i d_i ≤ ∏_i t_i`.
   * Section bound (`section_bound_R2`): combines `∏ d_i ≤ ∏ t_i` with `γ = (∏ d_i) / (∏ c_i)`
     and `K_n = (∏ c_i) * τ_r` to deduce
     `(∏ v_k)^(2/n) ≤ (2R)² * detAQA * τ_r / (4 * n² * γ * K_n)`.

3. **Lemma X(X1) & (X3) (`lemma_X1_mass`, `lemma_X3_log_prod`):**
   * Mass bound (`lemma_X1_mass`): from `∑ t_i ≤ F` and `η² * 2^(-j) * ρ_C / d² ≤ ∏ t_i`, AM–GM
     yields `ρ_C ≤ d² * 2^j * (F / j)^j / η²`.
   * Log-product bound (`lemma_X3_log_prod` and `lemma_X3_log_prod_of_X1`): combines `(X1)`,
     `FlagBound.lemma_X2_shape`, and `(∏ v)^(2/n) ≤ pref * (∏ u)^(2/n) / (4 * n² * K_n)` to bound
     `log (∏ v_k)`.

4. **Two-Threshold Waste Closure (`classLogBound`, `U_sub_PD_mono`, `heavy_class_closed_PD`):**
   * Defines `classLogBound` and proves purely algebraically (without derivatives) that
     `d ↦ classLogBound n k pref K_n th2 d - (logNL + (k - 1) * log d)` is strictly increasing on
     `(0, 1 / √th2)` (`U_sub_PD_mono`, `U_sub_PD_strictMono`).
   * Deduces `heavy_class_closed_PD`: any heavy parallel class of size `k` (`2 ≤ k < n`) and common
     divisor `d ≥ 1` meeting the two-threshold test at `G_p` contradicts a counterexample below the
     prime-free prior `B₀`.
## Reference

Allikvere, *Fourteen and fifteen lonely runners*, https://arxiv.org/abs/2609.02604v2.
Proposition 3.4 uses nearest-plane rounding for prefix lengths. Lemma 3.6 gives the
corresponding product bound with a strict ratio hypothesis.
-/

@[expose] public section

namespace LonelyRunner

open scoped RealInnerProductSpace BigOperators

/-! ## §1  Babai's Nearest-Plane Rounding -/

section NearestPlane

/-- Distance from any real `α` to `round α` is at most `1 / 2`. -/
private theorem abs_sub_round_le_half (α : ℝ) : |α - (round α : ℝ)| ≤ 1 / 2 := by
  have h1 : |α - (round α : ℝ)| ≤ |α - (⌊α⌋ : ℝ)| := round_le α ⌊α⌋
  have h2 : |α - (round α : ℝ)| ≤ |α - ((⌊α⌋ + 1 : ℤ) : ℝ)| := round_le α (⌊α⌋ + 1)
  have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
  have hlt : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
  rw [abs_of_nonneg (sub_nonneg.mpr hfl)] at h1
  have hneg : α - ((⌊α⌋ + 1 : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
  rw [abs_of_nonpos hneg] at h2
  push_cast at h2
  linarith

/-- Under the Gram–Schmidt triangular relation `b k - bStar k ∈ span {b i | i < k}`, the prefix
spans of `b` and `bStar` coincide at every index `k`. -/
theorem span_prefix_eq_span_bStar {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (b bStar : Fin j → E)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}))
    (k : Fin j) :
    Submodule.span ℝ (b '' {i : Fin j | i ≤ k}) =
      Submodule.span ℝ (bStar '' {i : Fin j | i ≤ k}) := by
  have h_le_bStar : ∀ n : ℕ, ∀ i : Fin j, i.val = n →
      b i ∈ Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hbStar_mem : bStar i ∈ Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) :=
        Submodule.subset_span ⟨i, Set.mem_ofPred.mpr le_rfl, rfl⟩
      have hsub : Submodule.span ℝ (b '' {m : Fin j | m < i}) ≤
          Submodule.span ℝ (bStar '' {m : Fin j | m ≤ i}) := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        have hm_lt : m.val < n := hi ▸ hm
        have hm_mem := ih m.val hm_lt m rfl
        have hset : {r : Fin j | r ≤ m} ⊆ {r : Fin j | r ≤ i} :=
          fun r (hr : r ≤ m) => le_trans hr (le_of_lt hm)
        exact Submodule.span_mono (Set.image_mono hset) hm_mem
      have hdiff := hsub (hgs i)
      have heq : b i = (b i - bStar i) + bStar i := (sub_add_cancel (b i) (bStar i)).symm
      rw [heq]
      exact Submodule.add_mem _ hdiff hbStar_mem
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hset : {m : Fin j | m ≤ i} ⊆ {m : Fin j | m ≤ k} :=
      fun m (hm : m ≤ i) => le_trans hm hi
    exact Submodule.span_mono (Set.image_mono hset) (h_le_bStar i.val i rfl)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hbi : b i ∈ Submodule.span ℝ (b '' {m : Fin j | m ≤ k}) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    have hset : {m : Fin j | m < i} ⊆ {m : Fin j | m ≤ k} :=
      fun m (hm : m < i) => le_trans (le_of_lt hm) hi
    have hdiff : b i - bStar i ∈ Submodule.span ℝ (b '' {m : Fin j | m ≤ k}) :=
      Submodule.span_mono (Set.image_mono hset) (hgs i)
    have heq : bStar i = b i - (b i - bStar i) := (sub_sub_cancel (b i) (bStar i)).symm
    rw [heq]
    exact Submodule.sub_mem _ hbi hdiff

/-- Full-range span equality `span(range b) = span(range bStar)` from the Gram–Schmidt triangular
condition. -/
theorem span_range_eq_span_bStar {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (b bStar : Fin j → E)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k})) :
    Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range bStar) := by
  cases j with
  | zero =>
    simp [Set.range_eq_empty]
  | succ j =>
    have hb : Set.range b = b '' {i : Fin (j + 1) | i ≤ Fin.last j} := by
      ext y
      simp [Fin.le_last]
    have hbStar : Set.range bStar = bStar '' {i : Fin (j + 1) | i ≤ Fin.last j} := by
      ext y
      simp [Fin.le_last]
    rw [hb, hbStar]
    exact span_prefix_eq_span_bStar b bStar hgs (Fin.last j)

/-- **Babai's Nearest-Plane Rounding (`babai_nearest_plane`):**
In any real inner product space `E`, if `b : Fin j → E` and `bStar : Fin j → E` satisfy pairwise
orthogonality `∀ i < k, ⟪bStar i, bStar k⟫ = 0` and the Gram–Schmidt triangular relation
`b k - bStar k ∈ span {b i | i < k}`, then for every `x ∈ span(range b)` there exists an integer
vector `c : Fin j → ℤ` such that
`‖x - ∑ i, (c i : ℝ) • b i‖² ≤ (1 / 4) * ∑ i, ‖bStar i‖²`. -/
theorem babai_nearest_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (b bStar : Fin j → E)
    (horth : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j, b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin j | i < k}))
    {x : E} (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ c : Fin j → ℤ,
      ‖x - ∑ i : Fin j, (c i : ℝ) • b i‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ i : Fin j, ‖bStar i‖ ^ 2 := by
  induction j generalizing x with
  | zero =>
    have hrange : Set.range b = ∅ := Set.range_eq_empty b
    rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hx
    refine ⟨Fin.elim0, ?_⟩
    simp [hx]
  | succ j ih =>
    let b' : Fin j → E := b ∘ Fin.castSucc
    let bStar' : Fin j → E := bStar ∘ Fin.castSucc
    have horth' : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStar' i) (bStar' k) = 0 :=
      fun i k hik => horth (Fin.castSucc_lt_castSucc_iff.mpr hik)
    have hgs' : ∀ k : Fin j, b' k - bStar' k ∈ Submodule.span ℝ (b' '' {i : Fin j | i < k}) := by
      intro k
      have himg : b '' {i : Fin (j + 1) | i < Fin.castSucc k} = b' '' {i : Fin j | i < k} := by
        ext y
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hi' : i.val < k.val := hi
          exact ⟨⟨i.val, hi'.trans k.isLt⟩, hi', rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.mpr hi, rfl⟩
      rw [← himg]
      exact hgs (Fin.castSucc k)
    have hrange_split : Set.range b = insert (b (Fin.last j)) (Set.range b') := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact Or.inr ⟨i', rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i', rfl⟩)
        · exact ⟨Fin.last j, rfl⟩
        · exact ⟨Fin.castSucc i', rfl⟩
    rw [hrange_split, Submodule.mem_span_insert] at hx
    rcases hx with ⟨α, x₀, hx₀, rfl⟩
    let m : ℤ := round α
    have hm_abs : |α - (m : ℝ)| ≤ 1 / 2 := abs_sub_round_le_half α
    have hm_sq : (α - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
      have hsq : |α - (m : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      rw [sq_abs] at hsq
      linarith
    have himg_last : b '' {i : Fin (j + 1) | i < Fin.last j} = Set.range b' := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, rfl⟩
    have hdiff_last : b (Fin.last j) - bStar (Fin.last j) ∈ Submodule.span ℝ (Set.range b') := by
      rw [← himg_last]
      exact hgs (Fin.last j)
    let x' : E := (α - (m : ℝ)) • (b (Fin.last j) - bStar (Fin.last j)) + x₀
    have hx' : x' ∈ Submodule.span ℝ (Set.range b') :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hdiff_last) hx₀
    rcases ih b' bStar' horth' hgs' hx' with ⟨c', hc'⟩
    let c : Fin (j + 1) → ℤ := Fin.snoc c' m
    refine ⟨c, ?_⟩
    set rem : E := x' - ∑ i : Fin j, (c' i : ℝ) • b' i
    have hrem_span : rem ∈ Submodule.span ℝ (Set.range bStar') := by
      rw [← span_range_eq_span_bStar b' bStar' hgs']
      exact Submodule.sub_mem _ hx'
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have horth_rem : inner ℝ (bStar (Fin.last j)) rem = 0 := by
      let K : Submodule ℝ E := {
        carrier := {y | inner ℝ (bStar (Fin.last j)) y = 0}
        add_mem' := fun {y₁ y₂} hy₁ hy₂ => by
          change inner ℝ (bStar (Fin.last j)) (y₁ + y₂) = 0
          rw [inner_add_right, hy₁, hy₂, add_zero]
        zero_mem' := inner_zero_right _
        smul_mem' := fun r {y} hy => by
          change inner ℝ (bStar (Fin.last j)) (r • y) = 0
          rw [real_inner_smul_right, hy, mul_zero]
      }
      have hle : Submodule.span ℝ (Set.range bStar') ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change inner ℝ (bStar (Fin.last j)) (bStar' i) = 0
        rw [real_inner_comm]
        exact horth (Fin.castSucc_lt_last i)
      exact hle hrem_span
    have hsum_c :
        ∑ i : Fin (j + 1), (c i : ℝ) • b i =
          (∑ i : Fin j, (c' i : ℝ) • b' i) + (m : ℝ) • b (Fin.last j) := by
      rw [Fin.sum_univ_castSucc]
      simp [c, b']
    have hres_eq :
        (α • b (Fin.last j) + x₀) - ∑ i : Fin (j + 1), (c i : ℝ) • b i =
          (α - (m : ℝ)) • bStar (Fin.last j) + rem := by
      rw [hsum_c]
      simp only [rem, x']
      module
    have hpyth :
        ‖(α - (m : ℝ)) • bStar (Fin.last j) + rem‖ ^ 2 =
          (α - (m : ℝ)) ^ 2 * ‖bStar (Fin.last j)‖ ^ 2 + ‖rem‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, horth_rem, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_bStar :
        ∑ i : Fin (j + 1), ‖bStar i‖ ^ 2 =
          (∑ i : Fin j, ‖bStar' i‖ ^ 2) + ‖bStar (Fin.last j)‖ ^ 2 :=
      Fin.sum_univ_castSucc fun i => ‖bStar i‖ ^ 2
    rw [hres_eq, hpyth, hsum_bStar]
    have hlast_le :
        (α - (m : ℝ)) ^ 2 * ‖bStar (Fin.last j)‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖bStar (Fin.last j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    linarith

/-! ### Weighted instantiation via `weightEquiv` -/

theorem wInner_add_left {n : ℕ} (q x y z : Fin n → ℝ) :
    wInner q (x + y) z = wInner q x z + wInner q y z := by
  rw [wInner_comm q (x + y) z, wInner_add_right, wInner_comm q z x, wInner_comm q z y]

/-- `wProjOff q v` packaged as an `ℝ`-linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
noncomputable def wProjOffLinear {n : ℕ} (q v : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := wProjOff q v
  map_add' x y := by
    unfold wProjOff
    rw [wInner_add_left, add_div, add_smul]
    abel
  map_smul' r x := by
    unfold wProjOff
    rw [wInner_smul_left, mul_div_assoc, mul_smul]
    simp [smul_sub]

@[simp]
theorem wProjOffLinear_apply {n : ℕ} (q v y : Fin n → ℝ) :
    wProjOffLinear q v y = wProjOff q v y := rfl

theorem wProjOff_self {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v : Fin n → ℝ) :
    wProjOff q v v = 0 := by
  unfold wProjOff
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · have hnv : wNormSq q v ≠ 0 := fun h => hv0 ((wNormSq_eq_zero_iff hq).mp h)
    change v - (wNormSq q v / wNormSq q v) • v = 0
    rw [div_self hnv, one_smul, sub_self]

/-- **Weighted Nearest-Plane Rounding (`nearest_plane_weighted`):**
Let `q : Fin n → ℝ` be positive weights, `v : Fin n → ℝ`, `z : Fin j → (Fin n → ℤ)` integer
vectors with real casts `z_real i`, and `V : Submodule ℝ (Fin n → ℝ)` containing `v` and all
`z_real i` with `V ≤ span(insert v (range z_real))`
(for instance `V = span(insert v (range z_real))`).
If `bStar : Fin j → (Fin n → ℝ)` are `wInner q`-orthogonal Gram–Schmidt vectors for
`b i = wProjOff q v (z_real i)`, then for every `θ ∈ V` there exists `z_sum : Fin n → ℤ` (namely
`∑ i, c i • z i`) such that `θ - z_sum ∈ V` and
`wNormSq q (wProjOff q v (θ - z_sum)) ≤ (1 / 4) * ∑ i, wNormSq q (bStar i)`. -/
theorem nearest_plane_weighted {n j : ℕ} (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V)
    (hV_le : V ≤ Submodule.span ℝ (insert v (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q v (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun m => (z i m : ℝ))) '' {i : Fin j | i < k}))
    {θ : Fin n → ℝ} (hθ : θ ∈ V) :
    ∃ z_sum : Fin n → ℤ,
      (θ - fun k => (z_sum k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q v (θ - fun k => (z_sum k : ℝ))) ≤
        (1 / 4 : ℝ) * ∑ i : Fin j, wNormSq q (bStar i) := by
  let zR : Fin j → (Fin n → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin j → (Fin n → ℝ) := fun i => wProjOff q v (zR i)
  let Φ := weightEquiv q hq
  let bE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (b i)
  let bStarE : Fin j → EuclideanSpace ℝ (Fin n) := fun i => Φ (bStar i)
  have horthE : ∀ ⦃i k : Fin j⦄, i < k → inner ℝ (bStarE i) (bStarE k) = 0 := by
    intro i k hik
    rw [← wInner_eq_inner q hq]
    exact horth hik
  have hgsE : ∀ k : Fin j,
      bE k - bStarE k ∈ Submodule.span ℝ (bE '' {i : Fin j | i < k}) := by
    intro k
    have hmem := Submodule.mem_map_of_mem (f := Φ.toLinearMap) (hgs k)
    rw [Submodule.map_span] at hmem
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        (b '' {i : Fin j | i < k}) = bE '' {i : Fin j | i < k} := by
      rw [← Set.image_comp]
      rfl
    rw [himg] at hmem
    simpa [bE, bStarE, map_sub] using hmem
  have hθ_proj_span : wProjOff q v θ ∈ Submodule.span ℝ (Set.range b) := by
    have hθ_span := hV_le hθ
    have hmap := Submodule.mem_map_of_mem (f := wProjOffLinear q v) hθ_span
    rw [Submodule.map_span] at hmap
    have hle : Submodule.span ℝ ((wProjOffLinear q v : (Fin n → ℝ) → (Fin n → ℝ)) ''
        insert v (Set.range zR)) ≤ Submodule.span ℝ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw | ⟨i, rfl⟩, rfl⟩
      · subst hw
        simp [wProjOff_self hq]
      · exact Submodule.subset_span ⟨i, rfl⟩
    exact hle hmap
  have hxE : Φ (wProjOff q v θ) ∈ Submodule.span ℝ (Set.range bE) := by
    have hmap := Submodule.mem_map_of_mem (f := Φ.toLinearMap) hθ_proj_span
    rw [Submodule.map_span] at hmap
    have himg : (Φ.toLinearMap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Set.range b =
        Set.range bE := by
      rw [← Set.range_comp]
      rfl
    rwa [himg] at hmap
  rcases babai_nearest_plane bE bStarE horthE hgsE hxE with ⟨c, hc⟩
  let z_sum : Fin n → ℤ := ∑ i : Fin j, c i • z i
  have hz_sum_cast : (fun k => (z_sum k : ℝ)) = ∑ i : Fin j, (c i : ℝ) • zR i := by
    ext k
    simp [z_sum, zR, Finset.sum_apply]
  have hz_sum_V : (fun k => (z_sum k : ℝ)) ∈ V := by
    rw [hz_sum_cast]
    exact Submodule.sum_mem V fun i _ => Submodule.smul_mem V (c i : ℝ) (hzV i)
  refine ⟨z_sum, Submodule.sub_mem V hθ hz_sum_V, ?_⟩
  have hproj_eq :
      wProjOff q v (θ - fun k => (z_sum k : ℝ)) =
        wProjOff q v θ - ∑ i : Fin j, (c i : ℝ) • b i := by
    rw [hz_sum_cast, ← wProjOffLinear_apply, map_sub, map_sum]
    simp [b]
  have hΦ_eq :
      Φ (wProjOff q v (θ - fun k => (z_sum k : ℝ))) =
        Φ (wProjOff q v θ) - ∑ i : Fin j, (c i : ℝ) • bE i := by
    rw [hproj_eq, map_sub, map_sum]
    simp [bE]
  rw [wNormSq_eq_norm_sq q hq, hΦ_eq]
  refine hc.trans ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (wNormSq_eq_norm_sq q hq (bStar i)).symm

/-- **Theorem G (T1) Contradiction with Nearest-Plane Rounding Discharged (`theorem_G_T1_of_gs`):**
Combines `nearest_plane_weighted` directly with `FlagBound.theorem_G_T1` on
`V = span(insert v_real (range z_real))` whenever `(1 / 4) * ∑ i, wNormSq q (bStar i) ≤ R_δ²`
(`0 ≤ R_δ`). -/
theorem theorem_G_T1_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {R_δ : ℝ} (hRδ0 : 0 ≤ R_δ)
    (htSum_le : (1 / 4 : ℝ) * ∑ i : Fin j, wNormSq q (bStar i) ≤ R_δ ^ 2)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    False := by
  have hvV : (fun k => (v k : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V := by
    intro i
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  refine theorem_G_T1 hv q hq hq2 V hvV S hRδ0 le_rfl hmargin hS ?_
  intro θ hθ
  rcases nearest_plane_weighted q hq (fun k => (v k : ℝ)) z V hzV hV.le bStar horth hgs hθ with
    ⟨z_sum, hz_mem, hnorm⟩
  exact ⟨z_sum, hz_mem, hnorm.trans htSum_le⟩

/-- **Theorem G (T1) with Nearest-Plane Rounding Discharged (`theorem_G_T1_tSum_gt_of_gs`):**
Combines `nearest_plane_weighted` directly with `FlagBound.theorem_G_T1_tSum_gt` on
`V = span(insert v_real (range z_real))`, yielding
`4 * (δ - 1 / (n + 1))² < ∑ i, wNormSq q (bStar i)`
with no external rounding hypothesis. -/
theorem theorem_G_T1_tSum_gt_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {δ : ℝ} (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 < ∑ i : Fin j, wNormSq q (bStar i) := by
  have hvV : (fun k => (v k : ℝ)) ∈ V := by
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hzV : ∀ i : Fin j, (fun k => (z i k : ℝ)) ∈ V := by
    intro i
    rw [hV]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have htSum0 : 0 ≤ ∑ i : Fin j, wNormSq q (bStar i) :=
    Finset.sum_nonneg fun i _ => wNormSq_nonneg hq (bStar i)
  refine theorem_G_T1_tSum_gt hv q hq hq2 V hvV S htSum0 hgδ hmargin hS ?_
  intro θ hθ
  rcases nearest_plane_weighted q hq (fun k => (v k : ℝ)) z V hzV hV.le bStar horth hgs hθ with
    ⟨z_sum, hz_mem, hnorm⟩
  refine ⟨z_sum, hz_mem, ?_⟩
  linarith

end NearestPlane

/-! ## §2  KZ Prefix-Sum Pooling and Section Bound (Lemma R2) -/

section KZPooling

/-- Single-block product inequality via Chebyshev's sum inequality and AM–GM:
if `0 < ρ < 1`, `x, y : Fin m → ℝ` are positive, `y_{k+1} = ρ * y_k`, `x_{k+1} ≤ ρ * x_k`, and
`∑ x_k ≤ ∑ y_k`, then `∏ x_k ≤ ∏ y_k`. -/
private theorem prod_le_of_geom_ratio {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (x y : Fin m → ℝ) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (hy_geom : ∀ (k : Fin m) (h : k.val + 1 < m), y ⟨k.val + 1, h⟩ = ρ * y k)
    (hx_dec : ∀ (k : Fin m) (h : k.val + 1 < m), x ⟨k.val + 1, h⟩ ≤ ρ * x k)
    (hsum : ∑ k : Fin m, x k ≤ ∑ k : Fin m, y k) :
    ∏ k : Fin m, x k ≤ ∏ k : Fin m, y k := by
  cases m with
  | zero => simp
  | succ m =>
    let M := m + 1
    let r : Fin M → ℝ := fun k => x k / y k
    have hr_pos : ∀ k : Fin M, 0 < r k := fun k => div_pos (hx k) (hy k)
    have hy_step : ∀ n : ℕ, ∀ (h : n + 1 < M), y ⟨n + 1, h⟩ ≤ y ⟨n, Nat.lt_of_succ_lt h⟩ := by
      intro n h
      have heq := hy_geom ⟨n, Nat.lt_of_succ_lt h⟩ h
      have hpos := hy ⟨n, Nat.lt_of_succ_lt h⟩
      nlinarith
    have hr_step : ∀ n : ℕ, ∀ (h : n + 1 < M), r ⟨n + 1, h⟩ ≤ r ⟨n, Nat.lt_of_succ_lt h⟩ := by
      intro n h
      let k₀ : Fin M := ⟨n, Nat.lt_of_succ_lt h⟩
      change x ⟨n + 1, h⟩ / y ⟨n + 1, h⟩ ≤ x k₀ / y k₀
      rw [hy_geom k₀ h]
      calc
        x ⟨n + 1, h⟩ / (ρ * y k₀)
            ≤ (ρ * x k₀) / (ρ * y k₀) :=
              div_le_div_of_nonneg_right (hx_dec k₀ h) (mul_pos hρ0 (hy k₀)).le
        _ = x k₀ / y k₀ := mul_div_mul_left (x k₀) (y k₀) hρ0.ne'
    have hanti_of_step : ∀ f : Fin M → ℝ,
        (∀ n : ℕ, ∀ h : n + 1 < M, f ⟨n + 1, h⟩ ≤ f ⟨n, Nat.lt_of_succ_lt h⟩) →
        ∀ i j : Fin M, i ≤ j → f j ≤ f i := by
      intro f hstep i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
      have haux : ∀ d : ℕ, ∀ h : i.val + d < M, f ⟨i.val + d, h⟩ ≤ f i := by
        intro d
        induction d with
        | zero => intro h; simp
        | succ d ih =>
          intro h
          have h1 := hstep (i.val + d) h
          have h2 := ih (Nat.lt_of_succ_lt h)
          exact h1.trans h2
      have hj_eq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
      rw [hj_eq]
      exact haux d (hd ▸ j.isLt)
    have hy_anti := hanti_of_step y hy_step
    have hr_anti := hanti_of_step r hr_step
    have hcheb_nonneg :
        0 ≤ ∑ i : Fin M, ∑ j : Fin M, (r i - r j) * (y i - y j) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      rcases le_total i j with hij | hji
      · exact mul_nonneg (sub_nonneg.mpr (hr_anti i j hij)) (sub_nonneg.mpr (hy_anti i j hij))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hr_anti j i hji)) (sub_nonpos.mpr (hy_anti j i hji))
    have hry_eq : ∀ k : Fin M, r k * y k = x k := fun k => div_mul_cancel₀ (x k) (hy k).ne'
    have hcheb_expand :
        ∑ i : Fin M, ∑ j : Fin M, (r i - r j) * (y i - y j) =
          2 * ((M : ℝ) * (∑ k : Fin M, x k) - (∑ k : Fin M, r k) * (∑ k : Fin M, y k)) := by
      have hinner : ∀ i : Fin M,
          ∑ j : Fin M, (r i - r j) * (y i - y j) =
            (M : ℝ) * (r i * y i) - r i * (∑ j : Fin M, y j) -
              y i * (∑ j : Fin M, r j) + ∑ j : Fin M, x j := by
        intro i
        have hpt : ∀ j : Fin M,
            (r i - r j) * (y i - y j) =
              r i * y i - r i * y j - y i * r j + x j := by
          intro j
          rw [← hry_eq j]
          ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hinner, hry_eq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hy_sum_pos : 0 < ∑ k : Fin M, y k :=
      Finset.sum_pos (fun k _ => hy k) ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
    have hr_sum_le : ∑ k : Fin M, r k ≤ (M : ℝ) := by
      have h1 : (∑ k : Fin M, r k) * (∑ k : Fin M, y k) ≤ (M : ℝ) * (∑ k : Fin M, x k) := by
        linarith
      have h2 : (M : ℝ) * (∑ k : Fin M, x k) ≤ (M : ℝ) * (∑ k : Fin M, y k) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)
      exact le_of_mul_le_mul_right (h1.trans h2) hy_sum_pos
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hr_avg_le : (∑ k : Fin M, r k) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hr_sum_le
    have hr_avg_nonneg : 0 ≤ (∑ k : Fin M, r k) / (M : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ => (hr_pos k).le) hM_pos.le
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
    have hamgm := prod_le_avg_pow Finset.univ hne r (fun k _ => (hr_pos k).le)
    rw [Finset.card_univ, Fintype.card_fin] at hamgm
    have hr_prod_le : ∏ k : Fin M, r k ≤ 1 :=
      hamgm.trans ((pow_le_pow_left₀ hr_avg_nonneg hr_avg_le M).trans (by norm_num))
    calc
      ∏ k : Fin M, x k = ∏ k : Fin M, (r k * y k) :=
        Finset.prod_congr rfl fun k _ => (hry_eq k).symm
      _ = (∏ k : Fin M, r k) * (∏ k : Fin M, y k) := Finset.prod_mul_distrib
      _ ≤ 1 * (∏ k : Fin M, y k) :=
        mul_le_mul_of_nonneg_right hr_prod_le (Finset.prod_nonneg fun k _ => (hy k).le)
      _ = ∏ k : Fin M, y k := one_mul _

private theorem continuous_finset_sum_apply {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∑ i ∈ s, t i) := by
  have h : Continuous (∑ i ∈ s, fun t : Fin M → ℝ => t i) := by
    refine Finset.sum_induction (fun i (t : Fin M → ℝ) => t i) Continuous ?_ continuous_const ?_
    · intro f g hf hg
      exact hf.add hg
    · intro i _
      exact continuous_apply i
  have heq : (fun t : Fin M → ℝ => ∑ i ∈ s, t i) = ∑ i ∈ s, fun t => t i := by
    ext t; simp [Finset.sum_apply]
  rwa [heq]

private theorem continuous_finset_prod_apply {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∏ i ∈ s, t i) := by
  have h : Continuous (∏ i ∈ s, fun t : Fin M → ℝ => t i) := by
    refine Finset.prod_induction (fun i (t : Fin M → ℝ) => t i) Continuous ?_ continuous_const ?_
    · intro f g hf hg
      exact hf.mul hg
    · intro i _
      exact continuous_apply i
  have heq : (fun t : Fin M → ℝ => ∏ i ∈ s, t i) = ∏ i ∈ s, fun t => t i := by
    ext t; simp [Finset.prod_apply]
  rwa [heq]

/-- Compactness step for the prefix-product inequality: if some feasible `t` has `∏ t_i < ∏ d_i`,
there exists a
positive feasible `tStar` with `∏ tStar_i < ∏ d_i` that globally minimizes `∏ t'_i` among all
feasible `t'`. -/
private theorem exists_min_feasible {m₀ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t d : Fin (m₀ + 1) → ℝ) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t i ≤ t ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    (hlt_prod : ∏ i : Fin (m₀ + 1), t i < ∏ i : Fin (m₀ + 1), d i) :
    ∃ tStar : Fin (m₀ + 1) → ℝ,
      (∀ i, 0 < tStar i) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩) ∧
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i) ∧
      (∏ i : Fin (m₀ + 1), tStar i < ∏ i : Fin (m₀ + 1), d i) ∧
      (∀ t' : Fin (m₀ + 1) → ℝ,
        (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
        (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
        ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i) := by
  let P : ℝ := ∏ i : Fin (m₀ + 1), d i
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  let L : ℝ := ρ ^ m₀ * d i0
  have hL_pos : 0 < L := mul_pos (pow_pos hρ0 m₀) (hd_pos i0)
  let U : ℝ := P / L ^ m₀
  have hfeas_lower : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∀ i : Fin (m₀ + 1), L ≤ t' i := by
    intro t' hkz' hpr' i
    have h0 : d i0 ≤ t' i0 := by
      have hp0 := hpr' i0
      have hIic0 : Finset.Iic i0 = {i0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton]
        exact ⟨fun hj => Fin.ext (Nat.eq_zero_of_le_zero hj), fun hj => hj ▸ le_rfl⟩
      simpa [hIic0] using hp0
    have hpow_i : ∀ n : ℕ, ∀ hn : n < m₀ + 1, ρ ^ n * d i0 ≤ t' ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; simpa [i0] using h0
      | succ n ihn =>
        intro hn
        have hprev := ihn (Nat.lt_of_succ_lt hn)
        have hstep := hkz' ⟨n, Nat.lt_of_succ_lt hn⟩ hn
        calc
          ρ ^ (n + 1) * d i0 = ρ * (ρ ^ n * d i0) := by ring
          _ ≤ ρ * t' ⟨n, Nat.lt_of_succ_lt hn⟩ := mul_le_mul_of_nonneg_left hprev hρ0.le
          _ ≤ t' ⟨n + 1, hn⟩ := hstep
    have hpow_mono : ρ ^ m₀ ≤ ρ ^ i.val :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hpow_mono (hd_pos i0).le).trans (hpow_i i.val i.isLt)
  have hfeas_upper : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ i : Fin (m₀ + 1), L ≤ t' i) → (∏ i : Fin (m₀ + 1), t' i ≤ P) →
      ∀ k : Fin (m₀ + 1), t' k ≤ U := by
    intro t' ht'L ht'P k
    have hLm_pos : 0 < L ^ m₀ := pow_pos hL_pos m₀
    rw [le_div_iff₀ hLm_pos]
    have herase : L ^ m₀ * t' k ≤ ∏ i : Fin (m₀ + 1), t' i := by
      rw [← Finset.mul_prod_erase Finset.univ t' (Finset.mem_univ k), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hL_pos.le.trans (ht'L k))
      calc
        L ^ m₀ = ∏ _i ∈ Finset.univ.erase k, L := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
          simp
        _ ≤ ∏ i ∈ Finset.univ.erase k, t' i := by
          gcongr with i _
          exact ht'L i
    linarith
  let box : Set (Fin (m₀ + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc L U
  let C1 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), {t' | ρ * t' i ≤ t' ⟨i.val + 1, h⟩}
  let C2 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ k : Fin (m₀ + 1), {t' | (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i}
  let C3 : Set (Fin (m₀ + 1) → ℝ) := {t' | ∏ i : Fin (m₀ + 1), t' i ≤ P}
  let S : Set (Fin (m₀ + 1) → ℝ) := box ∩ (C1 ∩ (C2 ∩ C3))
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hC1_closed : IsClosed C1 :=
    isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le (continuous_const.mul (continuous_apply i))
        (continuous_apply (⟨i.val + 1, h⟩ : Fin (m₀ + 1)))
  have hC2_closed : IsClosed C2 :=
    isClosed_iInter fun k =>
      isClosed_le continuous_const (continuous_finset_sum_apply (Finset.Iic k))
  have hC3_closed : IsClosed C3 :=
    isClosed_le (continuous_finset_prod_apply Finset.univ) continuous_const
  have hS_comp : IsCompact S :=
    hbox_comp.inter_right (hC1_closed.inter (hC2_closed.inter hC3_closed))
  have ht_in_S : t ∈ S := by
    have htL := hfeas_lower t ht_kz hpref
    have htU := hfeas_upper t htL hlt_prod.le
    refine ⟨fun i _ => ⟨htL i, htU i⟩, ?_, ?_, hlt_prod.le⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ht_kz
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]
      exact hpref
  have hcont_prod : ContinuousOn (fun t' : Fin (m₀ + 1) → ℝ => ∏ i : Fin (m₀ + 1), t' i) S :=
    (continuous_finset_prod_apply Finset.univ).continuousOn
  rcases hS_comp.exists_isMinOn ⟨t, ht_in_S⟩ hcont_prod with ⟨tStar, htStarS, hmin⟩
  rcases htStarS with ⟨htStar_box, htStar_C1, htStar_C2, _⟩
  have htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩ := by
    simpa [C1] using htStar_C1
  have htStar_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i := by
    simpa [C2] using htStar_C2
  have htStar_pos : ∀ i : Fin (m₀ + 1), 0 < tStar i :=
    fun i => hL_pos.trans_le (htStar_box i (Set.mem_univ i)).1
  have htStar_lt_P : ∏ i : Fin (m₀ + 1), tStar i < P :=
    (isMinOn_iff.mp hmin t ht_in_S).trans_lt hlt_prod
  refine ⟨tStar, htStar_pos, htStar_kz, htStar_pref, htStar_lt_P, ?_⟩
  intro t' hkz' hpr'
  by_contra hlt'
  push Not at hlt'
  have ht'P : ∏ i : Fin (m₀ + 1), t' i ≤ P := (hlt'.trans htStar_lt_P).le
  have ht'L := hfeas_lower t' hkz' hpr'
  have ht'U := hfeas_upper t' ht'L ht'P
  have ht'S : t' ∈ S := by
    refine ⟨fun i _ => ⟨ht'L i, ht'U i⟩, ?_, ?_, ht'P⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact hkz'
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpr'
  linarith [isMinOn_iff.mp hmin t' ht'S]

/-- Substep B1 of the prefix-product inequality: if `tStar` minimizes `∏ t'_i` among feasible
sequences and every
strict prefix `k` (`k.val + 1 < m₀ + 1`) has strict slack, then the full sum is active:
`∑_i tStar_i = ∑_i d_i`. -/
private theorem full_sum_eq_of_strict_prefixes {m₀ : ℕ} {ρ : ℝ} (_hρ0 : 0 < ρ)
    (tStar d : Fin (m₀ + 1) → ℝ)
    (htStar_pos : ∀ i, 0 < tStar i) (hd_pos : ∀ i, 0 < d i)
    (htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩)
    (htStar_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tStar i)
    (htStar_opt : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i)
    (hslack : ∀ k : Fin (m₀ + 1), k.val + 1 < m₀ + 1 →
      ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i) :
    ∑ i : Fin (m₀ + 1), tStar i = ∑ i : Fin (m₀ + 1), d i := by
  have hIic_last : ∀ f : Fin (m₀ + 1) → ℝ,
      ∑ i ∈ Finset.Iic ⟨m₀, Nat.lt_succ_self m₀⟩, f i = ∑ i : Fin (m₀ + 1), f i := by
    intro f
    have hset : Finset.Iic (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_of_lt_succ i.isLt
    rw [hset]
  apply le_antisymm _ (by simpa [hIic_last] using htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩)
  by_contra hgt
  push Not at hgt
  have hall_lt : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) < ∑ i ∈ Finset.Iic k, tStar i := by
    intro k
    by_cases hk : k.val + 1 < m₀ + 1
    · exact hslack k hk
    · have hk_lt := k.isLt
      have hk_last : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp; omega)
      rw [hk_last, hIic_last, hIic_last]
      exact hgt
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  have hne_univ : (Finset.univ : Finset (Fin (m₀ + 1))).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let α : ℝ := Finset.univ.sup' hne_univ
    fun k => (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i)
  have hsum_tStar_pos : ∀ k : Fin (m₀ + 1), 0 < ∑ i ∈ Finset.Iic k, tStar i :=
    fun k => Finset.sum_pos (fun i _ => htStar_pos i) ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  have hα_pos : 0 < α := by
    have h0_pos : 0 < (∑ i ∈ Finset.Iic i0, d i) / (∑ i ∈ Finset.Iic i0, tStar i) :=
      div_pos (Finset.sum_pos (fun i _ => hd_pos i) ⟨i0, Finset.mem_Iic.mpr le_rfl⟩)
        (hsum_tStar_pos i0)
    exact h0_pos.trans_le (Finset.le_sup'
      (fun k => (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i))
      (Finset.mem_univ i0))
  have hα_lt_one : α < 1 := by
    rw [Finset.sup'_lt_iff]
    intro k _
    exact (div_lt_one (hsum_tStar_pos k)).mpr (hall_lt k)
  let t' : Fin (m₀ + 1) → ℝ := fun i => α * tStar i
  have ht'_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * t' i ≤ t' ⟨i.val + 1, h⟩ := by
    intro i h
    change ρ * (α * tStar i) ≤ α * tStar ⟨i.val + 1, h⟩
    calc
      ρ * (α * tStar i) = α * (ρ * tStar i) := by ring
      _ ≤ α * tStar ⟨i.val + 1, h⟩ := mul_le_mul_of_nonneg_left (htStar_kz i h) hα_pos.le
  have ht'_pref : ∀ k : Fin (m₀ + 1),
      (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i := by
    intro k
    have hle_α : (∑ i ∈ Finset.Iic k, d i) / (∑ i ∈ Finset.Iic k, tStar i) ≤ α :=
      Finset.le_sup'
        (fun r => (∑ i ∈ Finset.Iic r, d i) / (∑ i ∈ Finset.Iic r, tStar i))
        (Finset.mem_univ k)
    have hmul := (div_le_iff₀ (hsum_tStar_pos k)).mp hle_α
    simpa [t', Finset.mul_sum] using hmul
  have hopt := htStar_opt t' ht'_kz ht'_pref
  have hprod_t' : ∏ i : Fin (m₀ + 1), t' i = α ^ (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
    simp only [t']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_lt : α ^ (m₀ + 1) < 1 := pow_lt_one₀ hα_pos.le hα_lt_one (Nat.succ_ne_zero m₀)
  have hprod_pos : 0 < ∏ i : Fin (m₀ + 1), tStar i := Finset.prod_pos fun i _ => htStar_pos i
  have hlt_opt : ∏ i : Fin (m₀ + 1), t' i < ∏ i : Fin (m₀ + 1), tStar i := by
    rw [hprod_t']
    nlinarith [hpow_lt, hprod_pos]
  linarith

/-- A small transfer between the two segments preserves the consecutive and prefix inequalities. -/
private theorem prefix_perturbation_feasible {m₀ : ℕ} {ρ : ℝ}
    (tStar d : Fin (m₀ + 1) → ℝ) (s : Fin (m₀ + 1))
    (hs : s.val + 1 < m₀ + 1) (ε minSlack u : ℝ)
    (htStar_pos : ∀ i, 0 < tStar i)
    (htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩)
    (hfull_eq : ∑ i : Fin (m₀ + 1), tStar i = ∑ i : Fin (m₀ + 1), d i)
    (hslack : ∀ k : Fin (m₀ + 1), k.val + 1 < m₀ + 1 →
      minSlack ≤ (∑ i ∈ Finset.Iic k, tStar i) - ∑ i ∈ Finset.Iic k, d i)
    (hu : |u| ≤ ε) (hε_slack : ε ≤ minSlack / 4) :
    let S₁ := ∑ i ∈ Finset.Iic s, tStar i
    let S₂ := ∑ i ∈ (Finset.Iic s)ᶜ, tStar i
    let gap_s := tStar ⟨s.val + 1, hs⟩ - ρ * tStar s
    let coeff_s := ρ * tStar s / S₁ + tStar ⟨s.val + 1, hs⟩ / S₂
    let tu := fun i => if i ≤ s then (1 + u / S₁) * tStar i else (1 - u / S₂) * tStar i
    0 < S₁ → 0 < S₂ → 0 < coeff_s → 0 < gap_s →
    ε ≤ S₁ / 2 → ε ≤ S₂ / 2 → ε ≤ gap_s / (2 * coeff_s) →
    (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * tu i ≤ tu ⟨i.val + 1, h⟩) ∧
    (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tu i) := by
  intro S₁ S₂ gap_s coeff_s tu hS₁_pos hS₂_pos hcoeff_pos hgap_pos hε_S₁ hε_S₂ hε_gap
  have hIic_last : ∀ f : Fin (m₀ + 1) → ℝ,
      ∑ i ∈ Finset.Iic ⟨m₀, Nat.lt_succ_self m₀⟩, f i = ∑ i : Fin (m₀ + 1), f i := by
    intro f
    have hset : Finset.Iic (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_of_lt_succ i.isLt
    rw [hset]
  have hu1 : |u| ≤ S₁ / 2 := hu.trans hε_S₁
  have hu2 : |u| ≤ S₂ / 2 := hu.trans hε_S₂
  have hfac1 : 0 < 1 + u / S₁ := by
    have h := (abs_le.mp hu1).1
    have hdiv : -(1 / 2 : ℝ) ≤ u / S₁ := by
      rw [le_div_iff₀ hS₁_pos]; linarith
    linarith
  have hfac2 : 0 < 1 - u / S₂ := by
    have h := (abs_le.mp hu2).2
    have hdiv : u / S₂ ≤ 1 / 2 := by
      rw [div_le_iff₀ hS₂_pos]; linarith
    linarith
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases his : i.val < s.val
    · have hi_le : i ≤ s := le_of_lt his
      have hisucc_le : (⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ s := his
      simp only [tu, hi_le, hisucc_le, ↓reduceIte]
      calc
        ρ * ((1 + u / S₁) * tStar i) = (1 + u / S₁) * (ρ * tStar i) := by ring
        _ ≤ (1 + u / S₁) * tStar ⟨i.val + 1, hi⟩ :=
          mul_le_mul_of_nonneg_left (htStar_kz i hi) hfac1.le
    · by_cases hieq : i = s
      · subst hieq
        have hisucc_not : ¬ ((⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ i) := by
          change ¬ (i.val + 1 ≤ i.val); omega
        simp only [tu, le_rfl, hisucc_not, ↓reduceIte]
        have hu_coeff : u * coeff_s ≤ gap_s := by
          have h1 : |u| * coeff_s ≤ (gap_s / (2 * coeff_s)) * coeff_s :=
            mul_le_mul_of_nonneg_right (hu.trans hε_gap) hcoeff_pos.le
          have h2 : (gap_s / (2 * coeff_s)) * coeff_s = gap_s / 2 := by
            field_simp [hcoeff_pos.ne']
          have h3 : u * coeff_s ≤ |u| * coeff_s :=
            mul_le_mul_of_nonneg_right (le_abs_self u) hcoeff_pos.le
          linarith
        have hexp :
            (1 - u / S₂) * tStar ⟨i.val + 1, hi⟩ - ρ * ((1 + u / S₁) * tStar i) =
              gap_s - u * coeff_s := by
          simp only [gap_s, coeff_s]
          ring
        linarith
      · have hi_gt : s.val < i.val := by
          have hne : i.val ≠ s.val := fun h => hieq (Fin.ext h)
          omega
        have hi_not : ¬ (i ≤ s) := by change ¬ (i.val ≤ s.val); omega
        have hisucc_not : ¬ ((⟨i.val + 1, hi⟩ : Fin (m₀ + 1)) ≤ s) := by
          change ¬ (i.val + 1 ≤ s.val); omega
        simp only [tu, hi_not, hisucc_not, ↓reduceIte]
        calc
          ρ * ((1 - u / S₂) * tStar i) = (1 - u / S₂) * (ρ * tStar i) := by ring
          _ ≤ (1 - u / S₂) * tStar ⟨i.val + 1, hi⟩ :=
            mul_le_mul_of_nonneg_left (htStar_kz i hi) hfac2.le
  · intro k
    by_cases hk : k.val + 1 < m₀ + 1
    · have hdiff_le :
          ∑ i ∈ Finset.Iic k, |tu i - tStar i| ≤ 2 * |u| := by
        have hsub_univ :
            ∑ i ∈ Finset.Iic k, |tu i - tStar i| ≤
              ∑ i : Fin (m₀ + 1), |tu i - tStar i| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        have htot : ∑ i : Fin (m₀ + 1), |tu i - tStar i| = 2 * |u| := by
          rw [← Finset.sum_compl_add_sum (Finset.Iic s)]
          have honL :
              ∑ i ∈ Finset.Iic s, |tu i - tStar i| = |u| := by
            have hpt : ∀ i ∈ Finset.Iic s, |tu i - tStar i| = (|u| / S₁) * tStar i := by
              intro i hi
              have his : i ≤ s := Finset.mem_Iic.mp hi
              have h1 : tu i - tStar i = (u / S₁) * tStar i := by
                simp only [tu, his, ↓reduceIte]; ring
              rw [h1, abs_mul, abs_div, abs_of_pos hS₁_pos, abs_of_pos (htStar_pos i)]
            rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
            exact div_mul_cancel₀ |u| hS₁_pos.ne'
          have honR :
              ∑ i ∈ (Finset.Iic s)ᶜ, |tu i - tStar i| = |u| := by
            have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, |tu i - tStar i| = (|u| / S₂) * tStar i := by
              intro i hi
              have his : ¬ (i ≤ s) := by simpa using hi
              have h1 : tu i - tStar i = -(u / S₂) * tStar i := by
                simp only [tu, his, ↓reduceIte]; ring
              rw [h1, abs_mul, abs_neg, abs_div, abs_of_pos hS₂_pos, abs_of_pos (htStar_pos i)]
            rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
            exact div_mul_cancel₀ |u| hS₂_pos.ne'
          rw [honR, honL]
          ring
        linarith
      have hsum_diff :
          (∑ i ∈ Finset.Iic k, tStar i) - (∑ i ∈ Finset.Iic k, tu i) ≤
            ∑ i ∈ Finset.Iic k, |tu i - tStar i| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_sub_comm]
        exact le_abs_self _
      have hk_slack := hslack k hk
      have hu_nonneg := abs_nonneg u
      linarith
    · have hk_lt := k.isLt
      have hk_last : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp; omega)
      rw [hk_last, hIic_last, hIic_last, ← hfull_eq]
      apply le_of_eq
      rw [← Finset.sum_compl_add_sum (Finset.Iic s), ← Finset.sum_compl_add_sum (Finset.Iic s)]
      have honL : ∑ i ∈ Finset.Iic s, tu i = (1 + u / S₁) * S₁ := by
        have hpt : ∀ i ∈ Finset.Iic s, tu i = (1 + u / S₁) * tStar i := by
          intro i hi
          simp [tu, Finset.mem_Iic.mp hi]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have honR : ∑ i ∈ (Finset.Iic s)ᶜ, tu i = (1 - u / S₂) * S₂ := by
        have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, tu i = (1 - u / S₂) * tStar i := by
          intro i hi
          have his : ¬ (i ≤ s) := by simpa using hi
          simp [tu, his]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      change S₂ + S₁ = (∑ i ∈ (Finset.Iic s)ᶜ, tu i) + (∑ i ∈ Finset.Iic s, tu i)
      rw [honR, honL]
      field_simp [hS₁_pos.ne', hS₂_pos.ne']
      ring

/-- Substep B2 of the prefix-product inequality: if `tStar` minimizes `∏ t'_i` among feasible
sequences, every
strict prefix has strict slack, and `∑_i tStar_i = ∑_i d_i`, then every consecutive KZ inequality is
an equality: `tStar_{i+1} = ρ * tStar_i`. -/
private theorem geom_of_strict_prefixes {m₀ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (tStar d : Fin (m₀ + 1) → ℝ)
    (htStar_pos : ∀ i, 0 < tStar i)
    (htStar_kz : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      ρ * tStar i ≤ tStar ⟨i.val + 1, h⟩)
    (htStar_opt : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * t' i ≤ t' ⟨i.val + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i)
    (hslack : ∀ k : Fin (m₀ + 1), k.val + 1 < m₀ + 1 →
      ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i)
    (hfull_eq : ∑ i : Fin (m₀ + 1), tStar i = ∑ i : Fin (m₀ + 1), d i)
    (s : Fin (m₀ + 1)) (hs : s.val + 1 < m₀ + 1) :
    tStar ⟨s.val + 1, hs⟩ = ρ * tStar s := by
  apply le_antisymm _ (htStar_kz s hs)
  by_contra hgt_s
  push Not at hgt_s
  have hsR_ne : (Finset.Iic s)ᶜ.Nonempty := by
    refine ⟨⟨s.val + 1, hs⟩, ?_⟩
    simp only [Finset.mem_compl, Finset.mem_Iic]
    change ¬ (s.val + 1 ≤ s.val)
    omega
  set S₁ : ℝ := ∑ i ∈ Finset.Iic s, tStar i
  set S₂ : ℝ := ∑ i ∈ (Finset.Iic s)ᶜ, tStar i
  have hS₁_pos : 0 < S₁ :=
    Finset.sum_pos (fun i _ => htStar_pos i) ⟨s, Finset.mem_Iic.mpr le_rfl⟩
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ => htStar_pos i) hsR_ne
  set gap_s : ℝ := tStar ⟨s.val + 1, hs⟩ - ρ * tStar s
  have hgap_pos : 0 < gap_s := sub_pos.mpr hgt_s
  set coeff_s : ℝ := ρ * tStar s / S₁ + tStar ⟨s.val + 1, hs⟩ / S₂
  have hcoeff_pos : 0 < coeff_s :=
    add_pos (div_pos (mul_pos hρ0 (htStar_pos s)) hS₁_pos)
      (div_pos (htStar_pos ⟨s.val + 1, hs⟩) hS₂_pos)
  let strictSet : Finset (Fin (m₀ + 1)) := Finset.univ.filter fun k => k.val + 1 < m₀ + 1
  have hstrict_ne : strictSet.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  set minSlack : ℝ := strictSet.inf' hstrict_ne
    fun k => (∑ i ∈ Finset.Iic k, tStar i) - (∑ i ∈ Finset.Iic k, d i)
  have hminSlack_pos : 0 < minSlack := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    exact sub_pos.mpr (hslack k (Finset.mem_filter.mp hk).2)
  set ε : ℝ := min (min (S₁ / 2) (S₂ / 2)) (min (gap_s / (2 * coeff_s)) (minSlack / 4))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ (by linarith))
    exact div_pos hgap_pos (by linarith)
  have hε_S₁ : ε ≤ S₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_S₂ : ε ≤ S₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_gap : ε ≤ gap_s / (2 * coeff_s) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_slack : ε ≤ minSlack / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let tu : ℝ → Fin (m₀ + 1) → ℝ := fun u i =>
    if i ≤ s then (1 + u / S₁) * tStar i else (1 - u / S₂) * tStar i
  have htu_feas : ∀ u : ℝ, |u| ≤ ε →
      (∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1), ρ * tu u i ≤ tu u ⟨i.val + 1, h⟩) ∧
      (∀ k : Fin (m₀ + 1), (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, tu u i) := by
    intro u hu
    exact prefix_perturbation_feasible tStar d s hs ε minSlack u htStar_pos htStar_kz hfull_eq
      (fun k hk => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
      hu hε_slack hS₁_pos hS₂_pos hcoeff_pos hgap_pos hε_S₁ hε_S₂ hε_gap
  have hfeas_pos := htu_feas ε (by rw [abs_of_pos hε_pos])
  have hfeas_neg := htu_feas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hopt_pos := htStar_opt (tu ε) hfeas_pos.1 hfeas_pos.2
  have hopt_neg := htStar_opt (tu (-ε)) hfeas_neg.1 hfeas_neg.2
  have hpt_prod_le : ∀ i : Fin (m₀ + 1), tu ε i * tu (-ε) i ≤ (tStar i) ^ 2 := by
    intro i
    by_cases his : i ≤ s
    · simp only [tu, his, ↓reduceIte]
      have heq : (1 + ε / S₁) * tStar i * ((1 + (-ε) / S₁) * tStar i) =
          (tStar i) ^ 2 - (ε / S₁) ^ 2 * (tStar i) ^ 2 := by ring
      have hsq_nonneg : 0 ≤ (ε / S₁) ^ 2 * (tStar i) ^ 2 := by positivity
      linarith
    · simp only [tu, his, ↓reduceIte]
      have heq : (1 - ε / S₂) * tStar i * ((1 - (-ε) / S₂) * tStar i) =
          (tStar i) ^ 2 - (ε / S₂) ^ 2 * (tStar i) ^ 2 := by ring
      have hsq_nonneg : 0 ≤ (ε / S₂) ^ 2 * (tStar i) ^ 2 := by positivity
      linarith
  have hpt_prod_pos : ∀ i : Fin (m₀ + 1), 0 < tu ε i * tu (-ε) i := by
    intro i
    by_cases his : i ≤ s
    · simp only [tu, his, ↓reduceIte]
      have h1 : 0 < 1 + ε / S₁ := by positivity
      have h2 : 0 < 1 + (-ε) / S₁ := by
        have hdiv : ε / S₁ ≤ 1 / 2 := by
          rw [div_le_iff₀ hS₁_pos]; linarith
        rw [neg_div]
        linarith
      exact mul_pos (mul_pos h1 (htStar_pos i)) (mul_pos h2 (htStar_pos i))
    · simp only [tu, his, ↓reduceIte]
      have h1 : 0 < 1 - ε / S₂ := by
        have hdiv : ε / S₂ ≤ 1 / 2 := by
          rw [div_le_iff₀ hS₂_pos]; linarith
        linarith
      have h2 : 0 < 1 - (-ε) / S₂ := by
        have hdiv : 0 < ε / S₂ := div_pos hε_pos hS₂_pos
        rw [neg_div]
        linarith
      exact mul_pos (mul_pos h1 (htStar_pos i)) (mul_pos h2 (htStar_pos i))
  have hs_strict : tu ε s * tu (-ε) s < (tStar s) ^ 2 := by
    simp only [tu, le_rfl, ↓reduceIte]
    have heq : (1 + ε / S₁) * tStar s * ((1 + (-ε) / S₁) * tStar s) =
        (tStar s) ^ 2 - (ε / S₁) ^ 2 * (tStar s) ^ 2 := by ring
    have hsq_pos : 0 < (ε / S₁) ^ 2 * (tStar s) ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos hε_pos hS₁_pos)) (sq_pos_of_pos (htStar_pos s))
    linarith
  have hprod_mul_lt :
      (∏ i : Fin (m₀ + 1), tu ε i) * (∏ i : Fin (m₀ + 1), tu (-ε) i) <
        (∏ i : Fin (m₀ + 1), tStar i) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => tu ε i * tu (-ε) i)
          (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun i => (tStar i) ^ 2)
          (Finset.mem_univ s)]
    have herase_le :
        ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i) ≤
          ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 := by
      gcongr with i _
      · intro i _; exact (hpt_prod_pos i).le
      · exact hpt_prod_le i
    have herase_pos : 0 < ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
      Finset.prod_pos fun i _ => sq_pos_of_pos (htStar_pos i)
    calc
      (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tu ε i * tu (-ε) i)
          ≤ (tu ε s * tu (-ε) s) * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
            mul_le_mul_of_nonneg_left herase_le (hpt_prod_pos s).le
      _ < (tStar s) ^ 2 * ∏ i ∈ Finset.univ.erase s, (tStar i) ^ 2 :=
        mul_lt_mul_of_pos_right hs_strict herase_pos
  have hprod_ge_sq :
      (∏ i : Fin (m₀ + 1), tStar i) ^ 2 ≤
        (∏ i : Fin (m₀ + 1), tu ε i) * (∏ i : Fin (m₀ + 1), tu (-ε) i) := by
    rw [sq]
    exact mul_le_mul hopt_pos hopt_neg
      (Finset.prod_nonneg fun i _ => (htStar_pos i).le)
      ((Finset.prod_nonneg fun i _ => (htStar_pos i).le).trans hopt_pos)
  linarith

/-- **the prefix-product inequality (General ratio `0 < ρ < 1`):**
If `t, d : Fin m → ℝ` are positive with `ρ * t_i ≤ t_{i+1}`, `d_i ≤ ρ * d_{i+1}`, and
`∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i` for every `k : Fin m`, then `∏_i d_i ≤ ∏_i t_i`. -/
theorem prod_ge_of_prefix_sum_ratio {m : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t d : Fin m → ℝ) (_ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), ρ * t i ≤ t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), d i ≤ ρ * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i := by
  revert t d
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t d _ht_pos hd_pos ht_kz hd_inc hpref
    cases m with
    | zero => simp
    | succ m₀ =>
      by_contra hlt_prod
      push Not at hlt_prod
      rcases exists_min_feasible hρ0 hρ1 t d hd_pos ht_kz hpref hlt_prod with
        ⟨tStar, htStar_pos, htStar_kz, htStar_pref, htStar_lt_P, htStar_opt⟩
      by_cases hact : ∃ (k : Fin (m₀ + 1)), k.val + 1 < m₀ + 1 ∧
          ∑ i ∈ Finset.Iic k, tStar i = ∑ i ∈ Finset.Iic k, d i
      · -- Branch A: split at active prefix k into two smaller instances of sizes m₁, m₂ < m₀ + 1.
        rcases hact with ⟨k, hk_lt, hk_eq⟩
        let m₁ : ℕ := k.val + 1
        let m₂ : ℕ := (m₀ + 1) - m₁
        have hm₁_lt : m₁ < m₀ + 1 := hk_lt
        have hm₂_lt : m₂ < m₀ + 1 := by omega
        let t₁ : Fin m₁ → ℝ := fun i => tStar ⟨i.val, i.isLt.trans hm₁_lt⟩
        let d₁ : Fin m₁ → ℝ := fun i => d ⟨i.val, i.isLt.trans hm₁_lt⟩
        let t₂ : Fin m₂ → ℝ := fun j => tStar ⟨m₁ + j.val, by omega⟩
        let d₂ : Fin m₂ → ℝ := fun j => d ⟨m₁ + j.val, by omega⟩
        have hIic_left : ∀ (f : Fin (m₀ + 1) → ℝ) (i : Fin m₁),
            ∑ r ∈ Finset.Iic i, f ⟨r.val, r.isLt.trans hm₁_lt⟩ =
              ∑ r ∈ Finset.Iic ⟨i.val, i.isLt.trans hm₁_lt⟩, f r := by
          intro f i
          refine Finset.sum_bij (fun r _ => ⟨r.val, r.isLt.trans hm₁_lt⟩) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_Iic] at hr ⊢
            exact hr
          · intro r₁ _ r₂ _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro r hr
            simp only [Finset.mem_Iic] at hr
            exact ⟨⟨r.val, Nat.lt_of_le_of_lt hr i.isLt⟩, Finset.mem_Iic.mpr hr, rfl⟩
          · intros; rfl
        have hpref₁ : ∀ i : Fin m₁, (∑ r ∈ Finset.Iic i, d₁ r) ≤ ∑ r ∈ Finset.Iic i, t₁ r := by
          intro i
          rw [hIic_left d i, hIic_left tStar i]
          exact htStar_pref ⟨i.val, i.isLt.trans hm₁_lt⟩
        have hIic_right : ∀ (f : Fin (m₀ + 1) → ℝ) (j : Fin m₂),
            (∑ r ∈ Finset.Iic k, f r) + ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.val, by omega⟩ =
              ∑ r ∈ Finset.Iic ⟨m₁ + j.val, by omega⟩, f r := by
          intro f j
          let top : Fin (m₀ + 1) := ⟨m₁ + j.val, by omega⟩
          let sL := (Finset.Iic top).filter fun x => x ≤ k
          let sR := (Finset.Iic top).filter fun x => ¬ (x ≤ k)
          have hpart : ∑ r ∈ Finset.Iic top, f r = (∑ r ∈ sL, f r) + ∑ r ∈ sR, f r :=
            (Finset.sum_filter_add_sum_filter_not (Finset.Iic top) (fun x => x ≤ k) f).symm
          have hsL_eq : sL = Finset.Iic k := by
            ext x
            simp only [sL, top, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
            intro hxk
            change x.val ≤ m₁ + j.val
            change x.val ≤ k.val at hxk
            omega
          have hsR_sum : ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.val, by omega⟩ = ∑ r ∈ sR, f r := by
            refine Finset.sum_bij (fun r _ => ⟨m₁ + r.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_Iic] at hr
              simp only [sR, top, Finset.mem_filter, Finset.mem_Iic]
              refine ⟨?_, ?_⟩
              · change m₁ + r.val ≤ m₁ + j.val
                change r.val ≤ j.val at hr
                omega
              · change ¬ (m₁ + r.val ≤ k.val)
                omega
            · intro r₁ _ r₂ _ h
              have hv : m₁ + r₁.val = m₁ + r₂.val := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro x hx
              simp only [sR, top, Finset.mem_filter, Finset.mem_Iic] at hx
              have hx1 : x.val ≤ m₁ + j.val := hx.1
              have hx2 : ¬ (x.val ≤ k.val) := hx.2
              refine ⟨⟨x.val - m₁, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
              simp only [Finset.mem_Iic]
              change x.val - m₁ ≤ j.val
              omega
            · intros; rfl
          rw [hpart, hsL_eq, hsR_sum]
        have hpref₂ : ∀ j : Fin m₂, (∑ r ∈ Finset.Iic j, d₂ r) ≤ ∑ r ∈ Finset.Iic j, t₂ r := by
          intro j
          have h1 := hIic_right tStar j
          have h2 := hIic_right d j
          have h3 := htStar_pref ⟨m₁ + j.val, by omega⟩
          linarith
        have hprod₁ : ∏ i : Fin m₁, d₁ i ≤ ∏ i : Fin m₁, t₁ i :=
          ih m₁ hm₁_lt t₁ d₁
            (fun i => htStar_pos _) (fun i => hd_pos _)
            (fun i hi => htStar_kz ⟨i.val, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            (fun i hi => hd_inc ⟨i.val, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            hpref₁
        have hprod₂ : ∏ j : Fin m₂, d₂ j ≤ ∏ j : Fin m₂, t₂ j :=
          ih m₂ hm₂_lt t₂ d₂
            (fun j => htStar_pos _) (fun j => hd_pos _)
            (fun j hj => by
              have hstep := htStar_kz ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j hj => by
              have hstep := hd_inc ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)
              simpa [d₂, Nat.add_assoc] using hstep)
            hpref₂
        have hprod_split : ∀ f : Fin (m₀ + 1) → ℝ,
            ∏ r : Fin (m₀ + 1), f r =
              (∏ i : Fin m₁, f ⟨i.val, i.isLt.trans hm₁_lt⟩) *
                (∏ j : Fin m₂, f ⟨m₁ + j.val, by omega⟩) := by
          intro f
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin (m₀ + 1) =>
            x ≤ k) f]
          congr 1
          · symm
            refine Finset.prod_bij (fun i _ => ⟨i.val, i.isLt.trans hm₁_lt⟩) ?_ ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change i.val ≤ k.val
              omega
            · intro i₁ _ i₂ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              change x.val ≤ k.val at hx
              exact ⟨⟨x.val, by omega⟩, Finset.mem_univ _, rfl⟩
            · intros; rfl
          · symm
            refine Finset.prod_bij (fun j _ => ⟨m₁ + j.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change ¬ (m₁ + j.val ≤ k.val)
              omega
            · intro j₁ _ j₂ _ h
              have hv : m₁ + j₁.val = m₁ + j₂.val := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hx_lt := x.isLt
              change ¬ (x.val ≤ k.val) at hx
              exact ⟨⟨x.val - m₁, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
            · intros; rfl
        have hP_le : ∏ r : Fin (m₀ + 1), d r ≤ ∏ r : Fin (m₀ + 1), tStar r := by
          rw [hprod_split d, hprod_split tStar]
          exact mul_le_mul hprod₁ hprod₂
            (Finset.prod_nonneg fun j _ => (hd_pos _).le)
            (Finset.prod_nonneg fun i _ => (htStar_pos _).le)
        linarith
      · -- Branch B: every strict prefix has strict slack; reduce to a single geometric block.
        have hslack : ∀ (k : Fin (m₀ + 1)), k.val + 1 < m₀ + 1 →
            ∑ i ∈ Finset.Iic k, d i < ∑ i ∈ Finset.Iic k, tStar i :=
          fun k hk => lt_of_le_of_ne (htStar_pref k) fun heq => hact ⟨k, hk, heq.symm⟩
        have hfull_eq := full_sum_eq_of_strict_prefixes hρ0 tStar d htStar_pos hd_pos
          htStar_kz htStar_pref htStar_opt hslack
        have htStar_geom : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
            tStar ⟨i.val + 1, h⟩ = ρ * tStar i :=
          fun s hs => geom_of_strict_prefixes hρ0 tStar d htStar_pos htStar_kz htStar_opt
            hslack hfull_eq s hs
        let revEquiv : Fin (m₀ + 1) ≃ Fin (m₀ + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
        let x : Fin (m₀ + 1) → ℝ := fun k => d (Fin.rev k)
        have hx_dec : ∀ (k : Fin (m₀ + 1)) (h : k.val + 1 < m₀ + 1),
            x ⟨k.val + 1, h⟩ ≤ ρ * x k := by
          intro k h
          change d (Fin.rev ⟨k.val + 1, h⟩) ≤ ρ * d (Fin.rev k)
          let jVal : ℕ := m₀ - (k.val + 1)
          have hj_lt : jVal + 1 < m₀ + 1 := by dsimp [jVal]; omega
          have hrev1 : Fin.rev (⟨k.val + 1, h⟩ : Fin (m₀ + 1)) =
              ⟨jVal, Nat.lt_of_succ_lt hj_lt⟩ := by
            ext; simp [Fin.rev, jVal]
          have hrev2 : Fin.rev k = ⟨jVal + 1, hj_lt⟩ := by
            ext; simp [Fin.rev, jVal]; omega
          rw [hrev1, hrev2]
          exact hd_inc ⟨jVal, Nat.lt_of_succ_lt hj_lt⟩ hj_lt
        have hx_sum : ∑ k : Fin (m₀ + 1), x k ≤ ∑ k : Fin (m₀ + 1), tStar k := by
          have hrev_sum : ∑ k : Fin (m₀ + 1), x k = ∑ i : Fin (m₀ + 1), d i :=
            Equiv.sum_comp revEquiv d
          rw [hrev_sum, hfull_eq]
        have hx_prod_le : ∏ k : Fin (m₀ + 1), x k ≤ ∏ k : Fin (m₀ + 1), tStar k :=
          prod_le_of_geom_ratio hρ0 hρ1 x tStar (fun k => hd_pos _) htStar_pos
            htStar_geom hx_dec hx_sum
        have hrev_prod : ∏ k : Fin (m₀ + 1), x k = ∏ i : Fin (m₀ + 1), d i :=
          Equiv.prod_comp revEquiv d
        rw [hrev_prod] at hx_prod_le
        linarith

/-- **KZ Prefix-Sum Pooling (`kz_prod_ge_of_pooled`, `ρ = 3 / 4`):**
For positive `t, d : Fin m → ℝ` satisfying the KZ condition `4 * t_{i+1} ≥ 3 * t_i`, the pooled
increment condition `3 * d_{i+1} ≥ 4 * d_i`, and prefix dominance
`∑_{i ≤ k} d_i ≤ ∑_{i ≤ k} t_i` for every `k : Fin m`, we have `∏_i d_i ≤ ∏_i t_i`. -/
theorem kz_prod_ge_of_pooled {m : ℕ} (t d : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i := by
  refine prod_ge_of_prefix_sum_ratio (ρ := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    t d ht_pos hd_pos ?_ ?_ hpref
  · intro i h
    linarith [ht_kz i h]
  · intro i h
    linarith [hd_inc i h]

/-- **Section Bound — Lemma R2 (`section_bound_R2`):**
Combining `kz_prod_ge_of_pooled` (`∏ d_i ≤ ∏ t_i`) with `γ = (∏ d_i) / (∏ c_i)` and
`K_n = (∏ c_i) * τ_r` yields `γ * K_n / τ_r ≤ ∏ t_i`, and therefore turns the covolume-to-speed
identity `(∏ v)^(2/n) ≤ (2R)² * detAQA / (4 * n² * ∏ t_i)` into
`(∏ v)^(2/n) ≤ (2R)² * detAQA * τ_r / (4 * n² * γ * K_n)`. -/
theorem section_bound_R2 {n m : ℕ} (hn : 0 < n) (v : Fin n → ℕ)
    (t d c : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i) (hc_pos : ∀ i, 0 < c i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i)
    {γ K_n τ_r twoR_sq detAQA : ℝ}
    (hτ_pos : 0 < τ_r) (htwoR : 0 ≤ twoR_sq) (hdet : 0 ≤ detAQA)
    (hγ : γ = (∏ i : Fin m, d i) / (∏ i : Fin m, c i))
    (hKn : K_n = (∏ i : Fin m, c i) * τ_r)
    (hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)) :
    (γ * K_n / τ_r ≤ ∏ i : Fin m, t i) ∧
      ((∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA * τ_r / (4 * (n : ℝ) ^ 2 * γ * K_n)) := by
  have hc_prod_pos : 0 < ∏ i : Fin m, c i := Finset.prod_pos fun i _ => hc_pos i
  have hd_prod_pos : 0 < ∏ i : Fin m, d i := Finset.prod_pos fun i _ => hd_pos i
  have hprod_le : ∏ i : Fin m, d i ≤ ∏ i : Fin m, t i :=
    kz_prod_ge_of_pooled t d ht_pos hd_pos ht_kz hd_inc hpref
  have hγKn_eq : γ * K_n / τ_r = ∏ i : Fin m, d i := by
    rw [hγ, hKn]
    field_simp [hc_prod_pos.ne', hτ_pos.ne']
  have hfirst : γ * K_n / τ_r ≤ ∏ i : Fin m, t i := by
    rw [hγKn_eq]
    exact hprod_le
  refine ⟨hfirst, ?_⟩
  have hγ_pos : 0 < γ := by
    rw [hγ]
    exact div_pos hd_prod_pos hc_prod_pos
  have hKn_pos : 0 < K_n := by
    rw [hKn]
    exact mul_pos hc_prod_pos hτ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom1_pos : 0 < 4 * (n : ℝ) ^ 2 * (γ * K_n / τ_r) := by positivity
  refine hcovol.trans ?_
  calc
    twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        ≤ twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * (γ * K_n / τ_r)) := by
          refine div_le_div_of_nonneg_left (mul_nonneg htwoR hdet) hdenom1_pos ?_
          exact mul_le_mul_of_nonneg_left hfirst (by positivity)
    _ = twoR_sq * detAQA * τ_r / (4 * (n : ℝ) ^ 2 * γ * K_n) := by
          field_simp [hn_pos.ne', hγ_pos.ne', hKn_pos.ne', hτ_pos.ne']

end KZPooling

/-! ## §3  Lemma X(X1) & (X3): Heavy Parallel-Class Mass and Log-Product Bounds -/

section LemmaX

/-- **Lemma X(X1) — Parallel-class mass bound (`lemma_X1_mass`):**
For `j ≥ 1`, `t : Fin j → ℝ` nonnegative with `∑ i, t i ≤ F` (`0 < F`, `0 < η_sq`, `0 < d`), if
`η_sq * 2^(-j) * ρ_C / d² ≤ ∏ i, t i`, then `ρ_C ≤ d² * 2^j * (F / j)^j / η_sq`. -/
theorem lemma_X1_mass {j : ℕ} (hj : 1 ≤ j) (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i)
    {F η_sq d ρ_C : ℝ} (_hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d)
    (hsum : ∑ i : Fin j, t i ≤ F)
    (hprod : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * ρ_C / d ^ 2 ≤ ∏ i : Fin j, t i) :
    ρ_C ≤ d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hne : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  have hamgm := prod_le_avg_pow Finset.univ hne t (fun i _ => ht i)
  rw [Finset.card_univ, Fintype.card_fin] at hamgm
  have havg_nonneg : 0 ≤ (∑ i : Fin j, t i) / (j : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => ht i) hj_pos.le
  have havg_le : (∑ i : Fin j, t i) / (j : ℝ) ≤ F / (j : ℝ) :=
    div_le_div_of_nonneg_right hsum hj_pos.le
  have hprod_le : ∏ i : Fin j, t i ≤ (F / (j : ℝ)) ^ j :=
    hamgm.trans (pow_le_pow_left₀ havg_nonneg havg_le j)
  have hcomb : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * ρ_C / d ^ 2 ≤ (F / (j : ℝ)) ^ j :=
    hprod.trans hprod_le
  have hzpow : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow] at hcomb
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  have h2j_pos : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hfac_pos : 0 < d ^ 2 * (2 : ℝ) ^ j / η_sq := div_pos (mul_pos hd2_pos h2j_pos) hη
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
  have hlhs :
      (d ^ 2 * (2 : ℝ) ^ j / η_sq) * (η_sq * ((2 : ℝ) ^ j)⁻¹ * ρ_C / d ^ 2) = ρ_C := by
    field_simp [hη.ne', hd2_pos.ne', h2j_pos.ne']
  have hrhs :
      (d ^ 2 * (2 : ℝ) ^ j / η_sq) * (F / (j : ℝ)) ^ j =
        d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := by
    ring
  linarith

/-- Monotonicity of `ρ ↦ ρ / (1 - ρ)` on `[0, 1)`. -/
theorem div_one_sub_mono {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1a : 0 < 1 - a := by linarith
  rw [div_le_div_iff₀ h1a h1b]
  nlinarith

/-- Strict monotonicity of `ρ ↦ ρ / (1 - ρ)` on `[0, 1)`. -/
theorem div_one_sub_strictMono {a b : ℝ} (_ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    a / (1 - a) < b / (1 - b) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1a : 0 < 1 - a := by linarith
  rw [div_lt_div_iff₀ h1a h1b]
  nlinarith

/-- **Lemma X(X3) — Log-product bound from weight-share upper bound (`lemma_X3_log_prod`):**
Combining `FlagBound.lemma_X2_shape` with `classWeightShare u C ≤ ρ_hi < 1` and the cell inequality
`(∏ v_i)^(2/n) ≤ pref * (∏ u_i)^(2/n) / (4 * n² * K_n)` gives
`log (∏ v_i) ≤ (n / 2) * log (pref * ((e * ρ_hi / (k * (1 - ρ_hi))) ^ (k / n))
    / (4 * n² * K_n))`. -/
theorem lemma_X3_log_prod {n k e : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hCc : Cᶜ.Nonempty)
    (he : e = n - k)
    {ρ_hi pref K_n : ℝ}
    (hρ_le : classWeightShare u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1)
    (hpref_pos : 0 < pref) (hKn_pos : 0 < K_n)
    (hv_u :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) / (4 * (n : ℝ) ^ 2 * K_n)) :
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤
      ((n : ℝ) / 2) *
        Real.log
          (pref * (((e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi))) ^ ((k : ℝ) / (n : ℝ))) /
            (4 * (n : ℝ) ^ 2 * K_n)) := by
  set ρ_C : ℝ := classWeightShare u C
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨i0, hi0⟩
  have hρC_bounds : 0 < ρ_C ∧ ρ_C < 1 := classWeightShare_bounds u hu C ⟨i0, hi0⟩ hCc
  have hρ_hi_pos : 0 < ρ_hi := hρC_bounds.1.trans_le hρ_le
  have htot :
      ∑ i : Fin n, (u i) ^ 2 / speedWeight (u i) =
        (∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) +
          ∑ i ∈ Cᶜ, (u i) ^ 2 / speedWeight (u i) := by
    rw [add_comm, Finset.sum_compl_add_sum C]
  have hρ_eq :
      ρ_C =
        (∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) /
          ((∑ i ∈ C, (u i) ^ 2 / speedWeight (u i)) +
            ∑ i ∈ Cᶜ, (u i) ^ 2 / speedWeight (u i)) := by
    change classWeightShare u C = _
    unfold classWeightShare
    rw [htot]
  have he_card : e = n - C.card := by rw [hk_eq, he]
  have hshape := (lemma_X2_shape u hu C hC_pos he_card rfl rfl hρ_eq hρC_bounds).2
  rw [hk_eq] at hshape
  have he_pos : (0 : ℝ) < (e : ℝ) := by
    have hlt_n : k < n := by
      have hc_pos : 0 < Cᶜ.card := hCc.card_pos
      rw [Finset.card_compl, Fintype.card_fin, hk_eq] at hc_pos
      omega
    rw [he]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt_n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  let base_C : ℝ := (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))
  let base_hi : ℝ := (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi))
  have hbase_C_pos : 0 < base_C :=
    div_pos (mul_pos he_pos hρC_bounds.1) (mul_pos hk_pos (sub_pos.mpr hρC_bounds.2))
  have hbase_hi_pos : 0 < base_hi :=
    div_pos (mul_pos he_pos hρ_hi_pos) (mul_pos hk_pos (sub_pos.mpr hρ_lt))
  have hbase_le : base_C ≤ base_hi := by
    have hek_pos : 0 < (e : ℝ) / (k : ℝ) := div_pos he_pos hk_pos
    have h1 : base_C = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) := by
      simp only [base_C, div_mul_div_comm]
    have h2 : base_hi = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) := by
      simp only [base_hi, div_mul_div_comm]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hratio_mono hek_pos.le
  have hu_sq_le : ∏ i : Fin n, (u i) ^ 2 ≤ base_hi ^ k :=
    hshape.trans (pow_le_pow_left₀ hbase_C_pos.le hbase_le k)
  have hu_prod_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => (hu i).1
  have hu_sq_pos : 0 < ∏ i : Fin n, (u i) ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hu i).1
  have hrpow_le := Real.rpow_le_rpow hu_sq_pos.le hu_sq_le (inv_pos.mpr hn_pos).le
  have hlhs_rpow :
      (∏ i : Fin n, (u i) ^ 2) ^ (n : ℝ)⁻¹ =
        (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [Finset.prod_pow, ← Real.rpow_natCast (∏ i : Fin n, u i) 2,
      ← Real.rpow_mul hu_prod_pos.le]
    push_cast
    rw [div_eq_mul_inv]
  have hrhs_rpow :
      (base_hi ^ k) ^ (n : ℝ)⁻¹ = base_hi ^ ((k : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast base_hi k, ← Real.rpow_mul hbase_hi_pos.le, div_eq_mul_inv]
  rw [hlhs_rpow, hrhs_rpow] at hrpow_le
  have hdenom_pos : 0 < 4 * (n : ℝ) ^ 2 * K_n := by positivity
  have hv_pow_le :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (base_hi ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n) := by
    refine hv_u.trans ?_
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    exact mul_le_mul_of_nonneg_left hrpow_le hpref_pos.le
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_rpow_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hv_prod_pos _
  have hlog := Real.log_le_log hv_rpow_pos hv_pow_le
  rw [Real.log_rpow hv_prod_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg hn_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  have hcancel :
      ((n : ℝ) / 2) * (((2 : ℝ) / (n : ℝ)) * Real.log (∏ i : Fin n, (v i : ℝ))) =
        Real.log (∏ i : Fin n, (v i : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

end LemmaX

/-! ## §4 Two-Threshold Waste Closure

This section proves `classLogBound`, `U_sub_PD_mono`, and `heavy_class_closed_PD`.
-/

section HeavyClassClosure

/-- The Lemma X(X3) log-product upper-bound curve `U(d)` as a function of the parallel-class
divisor `d`, with `th2 = 2^j * (F / j)^j / η²` so `ρ_hi = d² * th2`. -/
noncomputable def classLogBound (n k : ℕ) (pref K_n th2 d : ℝ) : ℝ :=
  ((n : ℝ) / 2) *
    Real.log
      (pref *
        ((((n : ℝ) - (k : ℝ)) * (d ^ 2 * th2) / ((k : ℝ) * (1 - d ^ 2 * th2))) ^
          ((k : ℝ) / (n : ℝ))) /
        (4 * (n : ℝ) ^ 2 * K_n))

/-- Chained Lemma X(X1) + (X2) + (X3) bound landing directly in `classLogBound`. -/
theorem lemma_X3_log_prod_of_X1 {n j k : ℕ} (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (C : Finset (Fin n)) (hk_eq : C.card = k) (hk : 0 < k) (hkn : k < n)
    (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i)
    {F η_sq d pref K_n th2 : ℝ}
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d)
    (hpref_pos : 0 < pref) (hKn_pos : 0 < K_n)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt : d ^ 2 * th2 < 1)
    (hsum : ∑ i : Fin j, t i ≤ F)
    (hprod : η_sq * (2 : ℝ) ^ (-(j : ℤ)) * classWeightShare u C / d ^ 2 ≤ ∏ i : Fin j, t i)
    (hv_u :
      (∏ i : Fin n, (v i : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        pref * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) / (4 * (n : ℝ) ^ 2 * K_n)) :
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤ classLogBound n k pref K_n th2 d := by
  have hn : 0 < n := lt_trans hk hkn
  have hCc : Cᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hk_eq]
    omega
  have hX1 := lemma_X1_mass hj t ht hF hη hd hsum hprod
  have hρ_le : classWeightShare u C ≤ d ^ 2 * th2 := by
    rw [hth2]
    calc
      classWeightShare u C ≤ d ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hX3 := lemma_X3_log_prod hn v hv u hu C hk_eq hk hCc (e := n - k) rfl
    hρ_le hd_lt hpref_pos hKn_pos hv_u
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  rw [hsub_cast] at hX3
  exact hX3

/-- Exact algebraic decomposition of `classLogBound n k pref K_n th2 d - (logNL + (k - 1) * log d)`:
the `(d²)^(k/n)` factor inside `(n/2) * log(...)` contributes `k * log d`, so subtracting
`(k - 1) * log d` leaves `+ log d - (k / 2) * log (1 - d² * th2)` plus a
`d`-independent constant. -/
private theorem U_sub_PD_decomp {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 logNL d : ℝ}
    (hpref : pref ≠ 0) (hKn : K_n ≠ 0) (hth2 : 0 < th2)
    (hd : 0 < d) (hd_lt : d ^ 2 * th2 < 1) :
    classLogBound n k pref K_n th2 d - (logNL + ((k : ℝ) - 1) * Real.log d) =
      (((n : ℝ) / 2) * Real.log (pref / (4 * (n : ℝ) ^ 2 * K_n)) +
        ((k : ℝ) / 2) * Real.log (((n : ℝ) - (k : ℝ)) * th2 / (k : ℝ)) - logNL) +
      Real.log d - ((k : ℝ) / 2) * Real.log (1 - d ^ 2 * th2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have h1_sub_pos : 0 < 1 - d ^ 2 * th2 := sub_pos.mpr hd_lt
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  let c0 : ℝ := ((n : ℝ) - (k : ℝ)) * th2 / (k : ℝ)
  have hc0_pos : 0 < c0 := div_pos (mul_pos hnk_pos hth2) hk_pos
  let base : ℝ := ((n : ℝ) - (k : ℝ)) * (d ^ 2 * th2) / ((k : ℝ) * (1 - d ^ 2 * th2))
  have hbase_eq : base = c0 * d ^ 2 / (1 - d ^ 2 * th2) := by
    simp only [base, c0]
    field_simp [hk_pos.ne', h1_sub_pos.ne']
  have hbase_pos : 0 < base := by
    rw [hbase_eq]
    exact div_pos (mul_pos hc0_pos hd2_pos) h1_sub_pos
  have hrpow_pos : 0 < base ^ ((k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hbase_pos _
  have h4nKn_ne : 4 * (n : ℝ) ^ 2 * K_n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn_pos.ne')) hKn
  have harg_eq :
      pref * (base ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n) =
        (pref / (4 * (n : ℝ) ^ 2 * K_n)) * (base ^ ((k : ℝ) / (n : ℝ))) := by
    ring
  unfold classLogBound
  change ((n : ℝ) / 2) *
      Real.log (pref * (base ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * K_n)) -
      (logNL + ((k : ℝ) - 1) * Real.log d) = _
  rw [harg_eq, Real.log_mul (div_ne_zero hpref h4nKn_ne) hrpow_pos.ne',
    Real.log_rpow hbase_pos, hbase_eq,
    Real.log_div (mul_pos hc0_pos hd2_pos).ne' h1_sub_pos.ne',
    Real.log_mul hc0_pos.ne' hd2_pos.ne', Real.log_pow]
  dsimp only [c0]
  push_cast
  field_simp [hn_pos.ne']
  ring

/-- **Strict Monotonicity of `U(d) - PD(d)` (`U_sub_PD_strictMono`):**
For `2 ≤ k < n`, `0 < pref`, `0 < K_n`, `0 < th2`, and `0 < d₁ < d₂` with `d₂² * th2 < 1`,
`classLogBound n k pref K_n th2 d₁ - (logNL + (k - 1) * log d₁) <
  classLogBound n k pref K_n th2 d₂ - (logNL + (k - 1) * log d₂)`. -/
theorem U_sub_PD_strictMono {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 : ℝ} (logNL : ℝ) {d₁ d₂ : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂_lt : d₂ ^ 2 * th2 < 1) :
    classLogBound n k pref K_n th2 d₁ - (logNL + ((k : ℝ) - 1) * Real.log d₁) <
      classLogBound n k pref K_n th2 d₂ - (logNL + ((k : ℝ) - 1) * Real.log d₂) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hd₁_sq_lt : d₁ ^ 2 < d₂ ^ 2 := pow_lt_pow_left₀ hd₁₂ hd₁.le (by decide)
  have hd₁_lt : d₁ ^ 2 * th2 < 1 :=
    (mul_lt_mul_of_pos_right hd₁_sq_lt hth2).trans hd₂_lt
  rw [U_sub_PD_decomp hk2 hkn hpref.ne' hKn.ne' hth2 hd₁ hd₁_lt,
      U_sub_PD_decomp hk2 hkn hpref.ne' hKn.ne' hth2 hd₂ hd₂_lt]
  have hlog_d : Real.log d₁ < Real.log d₂ := Real.log_lt_log hd₁ hd₁₂
  have h1_sub_le : 1 - d₂ ^ 2 * th2 ≤ 1 - d₁ ^ 2 * th2 := by
    have := mul_le_mul_of_nonneg_right hd₁_sq_lt.le hth2.le
    linarith
  have hlog_sub : Real.log (1 - d₂ ^ 2 * th2) ≤ Real.log (1 - d₁ ^ 2 * th2) :=
    Real.log_le_log (sub_pos.mpr hd₂_lt) h1_sub_le
  have hk_half_nonneg : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hterm2 :
      ((k : ℝ) / 2) * Real.log (1 - d₂ ^ 2 * th2) ≤
        ((k : ℝ) / 2) * Real.log (1 - d₁ ^ 2 * th2) :=
    mul_le_mul_of_nonneg_left hlog_sub hk_half_nonneg
  linarith

/-- **Monotonicity of `U(d) - PD(d)` (`U_sub_PD_mono`):**
For `2 ≤ k < n`, `0 < pref`, `0 < K_n`, `0 < th2`, and `0 < d₁ ≤ d₂` with `d₂² * th2 < 1`,
`classLogBound n k pref K_n th2 d₁ - (logNL + (k - 1) * log d₁) ≤
  classLogBound n k pref K_n th2 d₂ - (logNL + (k - 1) * log d₂)`. -/
theorem U_sub_PD_mono {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {pref K_n th2 : ℝ} (logNL : ℝ) {d₁ d₂ : ℝ}
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂_lt : d₂ ^ 2 * th2 < 1) :
    classLogBound n k pref K_n th2 d₁ - (logNL + ((k : ℝ) - 1) * Real.log d₁) ≤
      classLogBound n k pref K_n th2 d₂ - (logNL + ((k : ℝ) - 1) * Real.log d₂) := by
  rcases eq_or_lt_of_le hd₁₂ with rfl | hlt
  · exact le_rfl
  · exact (U_sub_PD_strictMono hk2 hkn logNL hpref hKn hth2 hd₁ hlt hd₂_lt).le

/-- **Two-Threshold Waste Closure (`heavy_class_closed_PD`):**
Suppose `v : Fin n → ℕ` has positive coordinates, `log (∏ v_i) < B₀` (the prime-free prior),
every prime `q ∈ P` divides `∏ v_i` (with `logNL = log (∏_{q ∈ P} q)`), and `d ≥ 1` divides all
coordinates of `v` in a subset `C` of size `k` (`2 ≤ k < n`).
If the threshold `G_p > 0` satisfies:
1. `B₀ ≤ logNL + (k - 1) * log G_p`,
2. `G_p² * th2 < 1`,
3. `classLogBound n k pref K_n th2 G_p ≤ B₀`,
and whenever `(d : ℝ)² * th2 < 1` Lemma X(X3) gives
`log (∏ v_i) ≤ classLogBound n k pref K_n th2 d`,
then `False` for every `d ≥ 1`. -/
theorem heavy_class_closed_PD {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (d : ℕ) (hd : 1 ≤ d) (hdiv : ∀ i ∈ C, d ∣ v i)
    {B₀ logNL G_p pref K_n th2 : ℝ}
    (hlogNL : logNL = Real.log ((∏ q ∈ P, q : ℕ) : ℝ))
    (hpref : 0 < pref) (hKn : 0 < K_n) (hth2 : 0 < th2) (hGp_pos : 0 < G_p)
    (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B₀)
    (hGp_PD : B₀ ≤ logNL + ((k : ℝ) - 1) * Real.log G_p)
    (hGp_th2 : G_p ^ 2 * th2 < 1)
    (hGp_U : classLogBound n k pref K_n th2 G_p ≤ B₀)
    (hU_le : (d : ℝ) ^ 2 * th2 < 1 →
      Real.log (∏ i : Fin n, (v i : ℝ)) ≤ classLogBound n k pref K_n th2 (d : ℝ)) :
    False := by
  have hm1 : 1 ≤ C.card := by omega
  have hwaste := waste_log v hv P hP d hd C hdiv hm1
  rw [hk_eq, ← hlogNL, Nat.cast_prod] at hwaste
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hcmp : G_p ≤ (d : ℝ)
  · have hlog_le : Real.log G_p ≤ Real.log (d : ℝ) := Real.log_le_log hGp_pos hcmp
    have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    have hmul_le : ((k : ℝ) - 1) * Real.log G_p ≤ ((k : ℝ) - 1) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hk1_nonneg
    linarith
  · push Not at hcmp
    have hd_sq_lt : (d : ℝ) ^ 2 < G_p ^ 2 := pow_lt_pow_left₀ hcmp hd_pos.le (by decide)
    have hd_th2 : (d : ℝ) ^ 2 * th2 < 1 :=
      (mul_lt_mul_of_pos_right hd_sq_lt hth2).trans hGp_th2
    have hv_le_U := hU_le hd_th2
    have hstrict := U_sub_PD_strictMono hk2 hkn logNL hpref hKn hth2 hd_pos hcmp hGp_th2
    linarith

end HeavyClassClosure

end LonelyRunner
