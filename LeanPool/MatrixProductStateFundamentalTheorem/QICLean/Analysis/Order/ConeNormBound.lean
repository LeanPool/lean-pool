/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Cone ratios and norm bounds

Wolf, *Quantum Channels & Operations*, Chapter 8, Eqs. (8.61), (8.63),
(8.68)–(8.69), source lines 730–795. The norm is assumed monotone on the
cone. No finite-dimensional or interior-point assumption is needed.
Closed salient cones also give the order ratios of (8.60)–(8.61) without a
monotone norm. The square-root norm bound includes zero cone ratios; no
finite-distance assumption is hidden in a real-valued logarithm.
-/

@[expose] public section

noncomputable section

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : ProperCone ℝ E)

/-- Monotonicity of the norm on the cone, expressed using positive increments. -/
def NormMonotone : Prop := ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ‖x‖ ≤ ‖x + y‖

/-- The lower cone ratio, with nonnegative scaling parameters (Wolf Eq. 8.61).
For a nonzero denominator in the cone the supremum is finite under salience
or a cone-monotone norm. -/
def lowerRatio (a b : E) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ a - t • b ∈ C}

/-- A nonempty bounded lower-scale set is closed, so it contains its supremum. -/
private lemma lowerRatio_mem_of_bddAbove {C : ProperCone ℝ E} {a b : E}
    (ha : a ∈ C)
    (h : BddAbove {t : ℝ | 0 ≤ t ∧ a - t • b ∈ C}) :
    0 ≤ C.lowerRatio a b ∧ a - C.lowerRatio a b • b ∈ C := by
  have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ a - t • b ∈ C} :=
    isClosed_Ici.inter (C.isClosed.preimage (continuous_const.sub
      (continuous_id.smul continuous_const)))
  exact hclosed.csSup_mem ⟨0, by simpa using ha⟩ h

/-- A cone-monotone norm rules out nonzero opposite rays. -/
lemma NormMonotone.salient {C : ProperCone ℝ E} (hm : C.NormMonotone) :
    (C : ConvexCone ℝ E).Salient := by
  intro x hx hx0 hnx
  have h : ‖x‖ ≤ 0 := by simpa using hm hx hnx
  exact hx0 (norm_eq_zero.mp (le_antisymm h (norm_nonneg x)))

section SalientCone

open Filter
open scoped Topology

variable {C} {a b : E}

/-- Even without a cone-monotone norm, admissible scales are bounded for
a nonzero denominator in a cone that contains no opposite nonzero rays. -/
lemma lowerRatio_bddAbove_of_salient (hs : (C : ConvexCone ℝ E).Salient)
    (hb : b ∈ C) (hb0 : b ≠ 0) : BddAbove {t : ℝ | 0 ≤ t ∧ a - t • b ∈ C} := by
  by_contra h
  have hex (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ a - t • b ∈ C ∧ (n : ℝ) + 1 < t := by
    obtain ⟨t, ht, hnt⟩ := not_bddAbove_iff.mp h ((n : ℝ) + 1)
    exact ⟨t, ht.1, ht.2, hnt⟩
  choose t ht0 htC htn using hex
  have htpos (n : ℕ) : 0 < t n := (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans (htn n)
  have htInf : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [htn n]) tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n ↦ (t n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htInf
  have hlim : Tendsto (fun n ↦ (t n)⁻¹ • a - b) atTop (𝓝 (-b)) := by
    simpa only [zero_smul, zero_sub] using (hInv.smul_const a).sub tendsto_const_nhds
  have hevent : ∀ᶠ n in atTop, (t n)⁻¹ • a - b ∈ C := .of_forall fun n ↦ by
    have hz := C.smul_mem (htC n) (inv_nonneg.mpr (ht0 n))
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ (htpos n).ne', one_smul] using hz
  exact hs b hb hb0 (C.isClosed.mem_of_tendsto hlim hevent)

/-- The largest admissible nonnegative scale is attained in a closed salient
cone, including when that scale is zero. -/
lemma lowerRatio_mem_of_salient (hs : (C : ConvexCone ℝ E).Salient)
    (ha : a ∈ C) (hb : b ∈ C) (hb0 : b ≠ 0) :
    0 ≤ C.lowerRatio a b ∧ a - C.lowerRatio a b • b ∈ C :=
  lowerRatio_mem_of_bddAbove ha (lowerRatio_bddAbove_of_salient hs hb hb0)

/-- Interior numerators admit a strictly positive lower ratio against every
nonzero cone direction; the denominator need not be interior. -/
lemma lowerRatio_pos_of_mem_interior (hs : (C : ConvexCone ℝ E).Salient)
    (ha : a ∈ interior (C : Set E)) (hb : b ∈ C) (hb0 : b ≠ 0) :
    0 < C.lowerRatio a b := by
  have hlim : Tendsto (fun n : ℕ ↦ a - ((n : ℝ) + 1)⁻¹ • b) atTop (𝓝 a) := by
    have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hi.smul_const b)
  have hevent := hlim.eventually (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hevent
  have hnpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  exact hnpos.trans_le (le_csSup (lowerRatio_bddAbove_of_salient hs hb hb0)
    ⟨hnpos.le, hn n le_rfl⟩)

/-- The product comparison for reciprocal lower ratios uses salience rather
than a cone-monotone norm. -/
lemma lowerRatio_mul_le_one_of_salient (hs : (C : ConvexCone ℝ E).Salient)
    (ha : a ∈ C) (hb : b ∈ C) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    C.lowerRatio a b * C.lowerRatio b a ≤ 1 := by
  obtain ⟨_, hab⟩ := lowerRatio_mem_of_salient hs ha hb hb0
  obtain ⟨hba₀, hba⟩ := lowerRatio_mem_of_salient hs hb ha ha0
  by_contra! hp
  have heq : b - C.lowerRatio b a • a +
      C.lowerRatio b a • (a - C.lowerRatio a b • b) =
      -((C.lowerRatio a b * C.lowerRatio b a - 1) • b) := by
    module
  have hz := C.add_mem hba (C.smul_mem hab hba₀)
  rw [heq] at hz
  have hinv := C.smul_mem hz (inv_nonneg.mpr (sub_pos.mpr hp).le)
  apply hs b hb hb0
  change -b ∈ C
  simpa only [smul_neg, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hp).ne', one_smul] using hinv

/-- The inverse of a positive reverse lower ratio is the smallest positive
upper scale, and it satisfies the upper cone inequality. -/
lemma inv_lowerRatio_isLeast_upperScale_of_salient (hs : (C : ConvexCone ℝ E).Salient)
    (ha : a ∈ C) (hb : b ∈ C) (ha0 : a ≠ 0) (h : 0 < C.lowerRatio b a) :
    IsLeast {t : ℝ | 0 < t ∧ t • b - a ∈ C} (C.lowerRatio b a)⁻¹ := by
  have hC := (lowerRatio_mem_of_salient hs hb ha ha0).2
  refine ⟨⟨inv_pos.mpr h, ?_⟩, ?_⟩
  · simpa only [smul_sub, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
      using C.smul_mem hC (inv_nonneg.mpr h.le)
  · intro t ht
    have htp := inv_pos.mpr ht.1
    have htC : b - t⁻¹ • a ∈ C := by
      simpa only [smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
        using C.smul_mem ht.2 htp.le
    have hle : t⁻¹ ≤ C.lowerRatio b a :=
      le_csSup (lowerRatio_bddAbove_of_salient hs ha ha0) ⟨htp.le, htC⟩
    simpa only [inv_inv] using inv_anti₀ htp hle

/-- A positive map preserves every admissible lower scale when the
input and output denominators are nonzero. -/
theorem lowerRatio_le_map_of_salient {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hy₀ : y ≠ 0) (hTy₀ : T y ≠ 0) :
    C.lowerRatio x y ≤ K.lowerRatio (T x) (T y) := by
  obtain ⟨h₀, hmem⟩ := lowerRatio_mem_of_salient hC hx hy hy₀
  apply le_csSup (lowerRatio_bddAbove_of_salient hK (hT _ hy) hTy₀)
  exact ⟨h₀, by simpa only [map_sub, map_smul] using hT _ hmem⟩

/-- Positive linear maps between salient cones cannot increase the finite
logarithmic projective distance when both images are nonzero and both input
lower ratios are positive. -/
theorem neg_log_lowerRatio_map_le_of_salient {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hTx₀ : T x ≠ 0) (hTy₀ : T y ≠ 0)
    (hxy : 0 < C.lowerRatio x y) (hyx : 0 < C.lowerRatio y x) :
    -Real.log (K.lowerRatio (T x) (T y) * K.lowerRatio (T y) (T x)) ≤
      -Real.log (C.lowerRatio x y * C.lowerRatio y x) := by
  have h₁ := lowerRatio_le_map_of_salient hC hK hT hx hy hy₀ hTy₀
  have h₂ := lowerRatio_le_map_of_salient hC hK hT hy hx hx₀ hTx₀
  exact neg_le_neg (Real.log_le_log (mul_pos hxy hyx)
    (mul_le_mul h₁ h₂ hyx.le (hxy.le.trans h₁)))

end SalientCone

variable {C} (hm : C.NormMonotone) {a b : E}
include hm

/-- Admissible scales are bounded above when the cone has a monotone norm. -/
lemma lowerRatio_bddAbove (hb : b ∈ C) (hb0 : b ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ a - t • b ∈ C} :=
  lowerRatio_bddAbove_of_salient hm.salient hb hb0

/-- The lower cone ratio is attained, including when it is zero. -/
lemma lowerRatio_mem (ha : a ∈ C) (hb : b ∈ C) (hb0 : b ≠ 0) :
    0 ≤ C.lowerRatio a b ∧ a - C.lowerRatio a b • b ∈ C :=
  lowerRatio_mem_of_salient hm.salient ha hb hb0

/-- Every admissible nonnegative scale is bounded by the lower ratio. -/
lemma le_lowerRatio (hb : b ∈ C) (hb0 : b ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (hab : a - t • b ∈ C) : t ≤ C.lowerRatio a b :=
  le_csSup (lowerRatio_bddAbove hm hb hb0) ⟨ht, hab⟩

/-- Wolf's asymmetric estimate (8.66), valid for any two admissible scales. -/
lemma norm_sub_le_of_scales {μ ν : ℝ}
    (hν : b - ν • a ∈ C) (hμ : a - μ • b ∈ C) :
    ‖a - b‖ ≤ 2 * (|1 - ν| * ‖a‖) + |1 - μ| * ‖b‖ := by
  have heq : (b - ν • a) + (a - μ • b) = (1 - ν) • a + (1 - μ) • b := by
    simp only [sub_smul, one_smul]
    abel
  have hmono := hm hν hμ
  rw [heq] at hmono
  have hn := norm_add_le ((1 - ν) • a) ((1 - μ) • b)
  have hd : a - b = (1 - ν) • a - (b - ν • a) := by
    simp only [sub_smul, one_smul]
    abel
  have ht := norm_sub_le ((1 - ν) • a) (b - ν • a)
  rw [← hd] at ht
  simp only [norm_smul, Real.norm_eq_abs] at hn ht
  linarith

/-- Wolf Eq. (8.63), without a finite-dimensional restriction. -/
theorem norm_sub_le_lowerRatio (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ‖a - b‖ ≤ |1 - C.lowerRatio b a| * ‖a‖ + |1 - C.lowerRatio a b| * ‖b‖ +
      min (|1 - C.lowerRatio b a| * ‖a‖) (|1 - C.lowerRatio a b| * ‖b‖) := by
  have hν := (lowerRatio_mem hm hb ha ha0).2
  have hμ := (lowerRatio_mem hm ha hb hb0).2
  have h₁ := norm_sub_le_of_scales hm hν hμ
  have h₂ := norm_sub_le_of_scales hm hμ hν
  rw [norm_sub_rev b a] at h₂
  rcases le_total (|1 - C.lowerRatio b a| * ‖a‖)
      (|1 - C.lowerRatio a b| * ‖b‖) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- Wolf Eq. (8.68), the averaged cone-ratio estimate. -/
theorem norm_sub_le_lowerRatio_average (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hν : C.lowerRatio b a ≤ 1) (hμ : C.lowerRatio a b ≤ 1) :
    ‖a - b‖ ≤ 3 / 2 * (‖a‖ + ‖b‖ -
      (C.lowerRatio b a * ‖a‖ + C.lowerRatio a b * ‖b‖)) := by
  have h₁ := norm_sub_le_of_scales hm (lowerRatio_mem hm hb ha ha0).2
    (lowerRatio_mem hm ha hb hb0).2
  have h₂ := norm_sub_le_of_scales hm (lowerRatio_mem hm ha hb hb0).2
    (lowerRatio_mem hm hb ha ha0).2
  rw [norm_sub_rev b a] at h₂
  simp only [abs_of_nonneg (sub_nonneg.mpr hν), abs_of_nonneg (sub_nonneg.mpr hμ)] at h₁ h₂
  linarith

/-- Wolf Eq. (8.69). This form also covers pairs with zero cone ratio. -/
theorem norm_sub_le_lowerRatio_sqrt (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hν : C.lowerRatio b a ≤ 1) (hμ : C.lowerRatio a b ≤ 1) :
    ‖a - b‖ ≤ 3 * ((‖a‖ + ‖b‖) / 2 -
      Real.sqrt (C.lowerRatio b a * ‖a‖ * (C.lowerRatio a b * ‖b‖))) := by
  have h := norm_sub_le_lowerRatio_average hm ha hb ha0 hb0 hν hμ
  have hx := mul_nonneg (lowerRatio_mem hm hb ha ha0).1 (norm_nonneg a)
  have hy := mul_nonneg (lowerRatio_mem hm ha hb hb0).1 (norm_nonneg b)
  have hs := Real.sq_sqrt (mul_nonneg hx hy)
  have hp := Real.sqrt_nonneg (C.lowerRatio b a * ‖a‖ * (C.lowerRatio a b * ‖b‖))
  have hd := sq_nonneg (C.lowerRatio b a * ‖a‖ - C.lowerRatio a b * ‖b‖)
  nlinarith

/-- A logarithmic rewrite of the square-root bound in Wolf Eq. (8.69).
The identification with Hilbert's projective metric in Wolf Eq. (8.67) is
proved in `ProperCone.norm_sub_le_finiteProjectiveDistance` and
`ProperCone.norm_sub_le_projectiveEDist`.
Both ratios are positive here. The square-root theorem above covers zero ratios;
this theorem does not assign a finite distance to those pairs. -/
theorem norm_sub_le_lowerRatio_log (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hν : C.lowerRatio b a ≤ 1) (hμ : C.lowerRatio a b ≤ 1)
    (hνpos : 0 < C.lowerRatio b a) (hμpos : 0 < C.lowerRatio a b) :
    ‖a - b‖ ≤ 3 * ((‖a‖ + ‖b‖) / 2 - Real.sqrt (‖a‖ * ‖b‖) *
      Real.exp (Real.log (C.lowerRatio b a * C.lowerRatio a b) / 2)) := by
  have h := norm_sub_le_lowerRatio_sqrt hm ha hb ha0 hb0 hν hμ
  rw [Real.exp_half, Real.exp_log (mul_pos hνpos hμpos)]
  have heq : C.lowerRatio b a * ‖a‖ * (C.lowerRatio a b * ‖b‖) =
      (‖a‖ * ‖b‖) * (C.lowerRatio b a * C.lowerRatio a b) := by ring
  rwa [heq, Real.sqrt_mul (mul_nonneg (norm_nonneg a) (norm_nonneg b))] at h

/-- A positive linear map increases lower cone ratios, provided its denominator
is nonzero. This is the order-theoretic part of projective nonexpansiveness. -/
theorem lowerRatio_le_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ProperCone ℝ F} (hK : K.NormMonotone) (T : E →ₗ[ℝ] F)
    (hT : ∀ x ∈ C, T x ∈ K) (ha : a ∈ C) (hb : b ∈ C) (hb0 : b ≠ 0)
    (hTb : T b ≠ 0) : C.lowerRatio a b ≤ K.lowerRatio (T a) (T b) := by
  exact lowerRatio_le_map_of_salient hm.salient hK.salient hT ha hb hb0 hTb

/-- Lower cone ratios are bounded by the ratio of norms. -/
lemma lowerRatio_le_norm_div (ha : a ∈ C) (hb : b ∈ C) (hb0 : b ≠ 0) :
    C.lowerRatio a b ≤ ‖a‖ / ‖b‖ := by
  obtain ⟨hr, hmem⟩ := lowerRatio_mem hm ha hb hb0
  have h := hm (C.smul_mem hb hr) hmem
  simp only [add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr hb0)).mpr h

/-- The product of the two lower ratios lies below one. -/
lemma lowerRatio_mul_le_one (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : C.lowerRatio a b * C.lowerRatio b a ≤ 1 :=
  lowerRatio_mul_le_one_of_salient hm.salient ha hb ha0 hb0

/-- Positive linear maps cannot increase the finite logarithmic projective distance.
No strict positivity of the vectors, or finite-dimensionality of either space,
is required: positivity is required only of the two cone ratios. -/
theorem neg_log_lowerRatio_map_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ProperCone ℝ F} (hK : K.NormMonotone) (T : E →ₗ[ℝ] F)
    (hT : ∀ x ∈ C, T x ∈ K) (ha : a ∈ C) (hb : b ∈ C)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hTa : T a ≠ 0) (hTb : T b ≠ 0)
    (hab : 0 < C.lowerRatio a b) (hba : 0 < C.lowerRatio b a) :
    -Real.log (K.lowerRatio (T a) (T b) * K.lowerRatio (T b) (T a)) ≤
      -Real.log (C.lowerRatio a b * C.lowerRatio b a) :=
  neg_log_lowerRatio_map_le_of_salient hm.salient hK.salient hT ha hb ha0 hb0 hTa hTb hab hba

end ProperCone
