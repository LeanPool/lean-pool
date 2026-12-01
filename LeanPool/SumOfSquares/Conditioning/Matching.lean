/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Conditioning.GramLift
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Second-moment matching

Let `B` be a random symmetric matrix with `E B² ≤ K² I` and `g(x) = E [xᵀ B² x - (xᵀ B x)²]`
(`SoS.Conditioning.gFun`, `SoS.Conditioning.gPoly`). For every sphere pseudo-expectation `L` of
degree at least `6` with second moment `M = L z zᵀ` there are finitely many weights `wᵢ ≥ 0` and
unit vectors `uᵢ` with

  `∑ᵢ wᵢ = 1`, `∑ᵢ wᵢ uᵢ uᵢᵀ = M`, `∑ᵢ wᵢ g(uᵢ) ≤ 2 L g`

(`SoS.PseudoExpectation.exists_atoms_sum_gFun_le`). On the way: the convex hull of a compact set
in a finite-dimensional space is compact (`SoS.Conditioning.Matching.isCompact_convexHull`).

**Proof sketch.** Let `𝒞` be the convex hull of the points `(u uᵀ, h)` with `u` a unit vector and
`g(u) ≤ h ≤ K²`, compact by Carathéodory's theorem, and `c = min (2 L g, K²)`. If `(M, c) ∉ 𝒞`, a
functional `(J, λ)` separates them: `L (zᵀ J z) + λ c < uᵀ J u + λ h` on `𝒞`; this is refuted by
`SoS.PseudoExpectation.Matching.exists_le_of_functional`. If `λ > 0` and `2 L g ≤ K²`, let `u`
minimize `uᵀ J u + λ g(u) = a` on the sphere: the Gram lift
(`SoS.PseudoExpectation.apply_quadForm_le_two_mul_gPoly`) for `J' = λ⁻¹ (a I - J)` gives
`a ≤ L (zᵀ J z) + 2 λ L g`, so `(u uᵀ, g(u))` violates the separation. Otherwise let `u` minimize
`uᵀ J u = m`: the Gram lift for `B = 0` and `J' = m I - J` gives `m ≤ L (zᵀ J z)`, so `(u uᵀ, K²)`
violates it. Hence `(M, c)` is a finite convex combination of points `(uᵢ uᵢᵀ, hᵢ)`, and
`∑ wᵢ g(uᵢ) ≤ ∑ wᵢ hᵢ = c ≤ 2 L g`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory

namespace Conditioning.Matching

/-! ### Compactness of convex hulls -/

/-- The standard simplex `{w | wᵢ ≥ 0, ∑ wᵢ = 1}` of `ℝ^N` is compact. -/
theorem isCompact_simplex (N : ℕ) :
    IsCompact {w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := 1)).subset fun w hw ↦ ?_)
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- **The convex hull of a compact set is compact** in a finite-dimensional space: by
Carathéodory's theorem it is the image of `simplex × s^{d+1}` under `(w, z) ↦ ∑ wᵢ zᵢ`. -/
theorem isCompact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set N := Module.finrank ℝ E + 1
  have hD : IsCompact ({w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ
      Set.univ.pi fun _ : Fin N ↦ s) := (isCompact_simplex N).prod (isCompact_univ_pi fun _ ↦ hs)
  have hΦ : Continuous fun p : (Fin N → ℝ) × (Fin N → E) ↦ ∑ i, p.1 i • p.2 i := by fun_prop
  convert hD.image hΦ using 1
  ext x
  constructor
  · intro hx
    obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin N) := by
      have h1 := hai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      rw [Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hz : ∀ j, Function.extend e z (fun _ ↦ x₀) j ∈ s := fun j ↦ by
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        rw [e.injective.extend_apply]
        exact hzs ⟨i, rfl⟩
      · rw [Function.extend_apply' _ _ _ h]
        exact hx₀
    have hwz' : ∀ j, Function.extend e w 0 j • Function.extend e z (fun _ ↦ x₀) j =
        Function.extend e (fun i ↦ w i • z i) 0 j := fun j ↦ by
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        simp only [e.injective.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_smul]
    refine ⟨(Function.extend e w 0, Function.extend e z fun _ ↦ x₀),
      ⟨⟨fun j ↦ ?_, ?_⟩, fun j _ ↦ hz j⟩, ?_⟩
    · change 0 ≤ Function.extend e w 0 j
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        rw [e.injective.extend_apply]
        exact (hw0 i).le
      · rw [Function.extend_apply' _ _ _ h]
        exact le_rfl
    · change ∑ j, Function.extend e w 0 j = 1
      rw [Finset.sum_extend_zero_of_injective _ e.injective fun _ ↦ Finset.mem_univ _, hw1]
    · change ∑ j, Function.extend e w 0 j • Function.extend e z (fun _ ↦ x₀) j = x
      simp only [hwz']
      rw [Finset.sum_extend_zero_of_injective _ e.injective fun _ ↦ Finset.mem_univ _, hwz]
  · rintro ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ subset_convexHull ℝ s (hz i (Set.mem_univ i))

end Conditioning.Matching

namespace PseudoExpectation

open Conditioning Conditioning.GramLift Conditioning.Matching

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ] {B : Ω → Matrix κ κ ℝ}
  {P : Measure Ω} {ℓ : ℕ} (L : PseudoExpectation κ ℓ)

namespace Matching

omit [Fintype κ] in
/-- The zero random matrix. -/
private theorem isSqIntegrableSymm_zero : IsSqIntegrableSymm (fun _ : Ω ↦ (0 : Matrix κ κ ℝ)) P :=
  ⟨fun _ ↦ isSymm_zero, fun a b ↦ by simp⟩

private theorem gPoly_zero : gPoly (fun _ : Ω ↦ (0 : Matrix κ κ ℝ)) P = 0 := by
  simp [gPoly, sqMean, quartMean, quadForm]

/-- **The dual step of the matching**: for a functional `(J, λ)`, some unit `u` and
`g(u) ≤ h ≤ K²` have `λ h + uᵀ J u ≤ λ c + L (zᵀ J z)`, with `c = min (2 L g, K²)`. -/
theorem exists_le_of_functional (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K)
    (hℓ : 6 ≤ ℓ) (hL : L.Satisfies (sphereSystem κ)) [Nonempty κ] (J : Matrix κ κ ℝ)
    (lam : ℝ) : ∃ u : κ → ℝ, ∃ h : ℝ, ∑ a, u a ^ 2 = 1 ∧ gFun B P u ≤ h ∧ h ≤ K ^ 2 ∧
      h * lam + u ⬝ᵥ (J *ᵥ u) ≤ min (2 * L (gPoly B P)) (K ^ 2) * lam + L (quadForm J) := by
  classical
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hne : {u : κ → ℝ | ∑ a, u a ^ 2 = 1}.Nonempty :=
    ⟨Pi.single k 1, by simp [Pi.single_apply]⟩
  have hX := apply_sum_X_sq hL (by omega : 2 ≤ ℓ)
  by_cases hcase : 0 < lam ∧ 2 * L (gPoly B P) ≤ K ^ 2
  · -- a point `(u uᵀ, g(u))` of the graph, from the Gram lift for `J' = λ⁻¹ (a I - J)`
    have hcont : Continuous fun u : κ → ℝ ↦ u ⬝ᵥ (J *ᵥ u) + lam * gFun B P u :=
      (continuous_eval (quadForm J + C lam * gPoly B P)).congr fun u ↦ by
        simp only [eval_add, eval_mul, eval_C, eval_quadForm, eval_gPoly hB]
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere κ).exists_isMinOn hne hcont.continuousOn
    set a := u ⬝ᵥ (J *ᵥ u) + lam * gFun B P u
    have hQ : quadForm (lam⁻¹ • (a • (1 : Matrix κ κ ℝ) - J)) =
        C lam⁻¹ * (C a * ∑ i, X i ^ 2 - quadForm J) := by
      rw [quadForm_smul, quadForm_sub, quadForm_smul, quadForm_one]
    have hJ' : ∀ v : κ → ℝ, ∑ i, v i ^ 2 = 1 →
        v ⬝ᵥ ((lam⁻¹ • (a • (1 : Matrix κ κ ℝ) - J)) *ᵥ v) ≤ gFun B P v := fun v hv ↦ by
      have h := hmin hv
      simp only [Set.mem_ofPred_eq] at h
      rw [← eval_quadForm, hQ]
      simp only [eval_mul, eval_C, eval_sub, map_sum, eval_pow, eval_X, hv, mul_one,
        eval_quadForm]
      rw [inv_mul_le_iff₀ hcase.1]
      linarith
    have hlift := apply_quadForm_le_two_mul_gPoly L hB hJ' hℓ hL
    rw [hQ, map_C_mul, map_sub, map_C_mul, hX, mul_one, inv_mul_le_iff₀ hcase.1] at hlift
    refine ⟨u, gFun B P u, hu, le_rfl, gFun_le hB hK hu, ?_⟩
    rw [min_eq_left hcase.2]
    linarith
  · -- an upper point `(u uᵀ, K²)`, from the Gram lift for `B = 0` and `J' = m I - J`
    have hcont : Continuous fun u : κ → ℝ ↦ u ⬝ᵥ (J *ᵥ u) :=
      (continuous_eval (quadForm J)).congr fun u ↦ eval_quadForm J u
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere κ).exists_isMinOn hne hcont.continuousOn
    set m := u ⬝ᵥ (J *ᵥ u)
    have hQ : quadForm (m • (1 : Matrix κ κ ℝ) - J) = C m * ∑ i, X i ^ 2 - quadForm J := by
      rw [quadForm_sub, quadForm_smul, quadForm_one]
    have hJ' : ∀ v : κ → ℝ, ∑ i, v i ^ 2 = 1 → v ⬝ᵥ ((m • (1 : Matrix κ κ ℝ) - J) *ᵥ v) ≤
        gFun (fun _ : Ω ↦ (0 : Matrix κ κ ℝ)) P v := fun v hv ↦ by
      have h : m ≤ v ⬝ᵥ (J *ᵥ v) := hmin hv
      rw [← eval_quadForm, hQ]
      simp only [eval_mul, eval_C, eval_sub, map_sum, eval_pow, eval_X, hv, mul_one,
        eval_quadForm]
      simp only [gFun, zero_mul, zero_mulVec, dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero, integral_zero]
      linarith
    have hlift := apply_quadForm_le_two_mul_gPoly L isSqIntegrableSymm_zero hJ' hℓ hL
    rw [gPoly_zero, map_zero, mul_zero, hQ, map_sub, map_C_mul, hX, mul_one, sub_nonpos] at hlift
    refine ⟨u, K ^ 2, hu, gFun_le hB hK hu, le_rfl, ?_⟩
    have hK2 : K ^ 2 * lam ≤ min (2 * L (gPoly B P)) (K ^ 2) * lam := by
      rcases le_or_gt lam 0 with hl | hl
      · exact mul_le_mul_of_nonpos_right (min_le_right _ _) hl
      · rw [min_eq_right (not_le.1 fun h ↦ hcase ⟨hl, h⟩).le]
    linarith

end Matching

/-- **Second-moment matching**: for `E B² ≤ K² I` and a sphere pseudo-expectation `L` of degree at
least `6`, finitely many weights `wᵢ ≥ 0` and unit vectors `uᵢ` have `∑ wᵢ = 1`,
`∑ wᵢ uᵢ uᵢᵀ = L z zᵀ`, and `∑ wᵢ g(uᵢ) ≤ 2 L g`. -/
theorem exists_atoms_sum_gFun_le (hB : IsSqIntegrableSymm B P) {K : ℝ} (hK : SqMeanLE B P K)
    (hℓ : 6 ≤ ℓ) (hL : L.Satisfies (sphereSystem κ)) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → κ → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, ∑ a, u i a ^ 2 = 1) ∧ ∑ i, w i • vecMulVec (u i) (u i) = L.secondMoment ∧
      ∑ i, w i * gFun B P (u i) ≤ 2 * L (gPoly B P) := by
  classical
  have : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := trace_secondMoment hL (by omega)
    simp [Matrix.trace] at this
  set c := min (2 * L (gPoly B P)) (K ^ 2)
  set D := {p : (κ → ℝ) × ℝ | ∑ a, p.1 a ^ 2 = 1 ∧ gFun B P p.1 ≤ p.2 ∧ p.2 ≤ K ^ 2}
  set Ψ : (κ → ℝ) × ℝ → Option (κ × κ) → ℝ := fun p o ↦ o.elim p.2 fun ab ↦ p.1 ab.1 * p.1 ab.2
  set y : Option (κ × κ) → ℝ := fun o ↦ o.elim c fun ab ↦ L (X ab.1 * X ab.2)
  have hD : IsCompact D := by
    have hgc : Continuous fun u : κ → ℝ ↦ gFun B P u :=
      (continuous_eval (gPoly B P)).congr fun u ↦ eval_gPoly hB u
    refine ((isCompact_sphere κ).prod (isCompact_Icc (a := 0) (b := K ^ 2))).of_isClosed_subset
      ((isClosed_eq (f := fun p : (κ → ℝ) × ℝ ↦ ∑ a, p.1 a ^ 2) (by fun_prop)
        continuous_const).inter ((isClosed_le (hgc.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))) fun p hp ↦ ⟨hp.1,
          (gFun_nonneg hB hp.1).trans hp.2.1, hp.2.2⟩
  have hΨ : Continuous Ψ := by
    refine continuous_pi fun o ↦ ?_
    cases o with
    | none => exact continuous_snd
    | some ab =>
      exact ((continuous_apply ab.1).comp continuous_fst).mul
        ((continuous_apply ab.2).comp continuous_fst)
  have hy : y ∈ convexHull ℝ (Ψ '' D) := by
    by_contra hy
    obtain ⟨f, u₀, hfy, hfC⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (isCompact_convexHull (hD.image hΨ)).isClosed hy
    set lam := f fun j ↦ if none = j then 1 else 0
    set J : Matrix κ κ ℝ := Matrix.of fun a b ↦ f fun j ↦ if some (a, b) = j then 1 else 0
    have hf : ∀ v, f v = v none * lam + ∑ a, ∑ b, v (some (a, b)) * J a b := fun v ↦ by
      have h := LinearMap.pi_apply_eq_sum_univ f.toLinearMap v
      simp only [ContinuousLinearMap.coe_coe] at h
      rw [h, Fintype.sum_option, Fintype.sum_prod_type]
      simp only [smul_eq_mul, lam, J, Matrix.of_apply]
    obtain ⟨u, h, hu, hgh, hhK, hle⟩ := Matching.exists_le_of_functional L hB hK hℓ hL J lam
    have h1 := hfC _ (subset_convexHull ℝ _ ⟨(u, h), ⟨hu, hgh, hhK⟩, rfl⟩)
    have e1 : ∑ a, ∑ b, Ψ (u, h) (some (a, b)) * J a b = u ⬝ᵥ (J *ᵥ u) := by
      simp only [Ψ, Option.elim, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have e2 : ∑ a, ∑ b, y (some (a, b)) * J a b = L (quadForm J) := by
      rw [← coe_toLinearMap, linear_quadForm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hf, e1] at h1
    rw [hf, e2] at hfy
    change u₀ < h * lam + _ at h1
    change c * lam + _ < u₀ at hfy
    linarith
  obtain ⟨ι, _, w, z, hw0, hw1, hzS, hwz⟩ := mem_convexHull_iff_exists_fintype.1 hy
  choose p hpD hpz using hzS
  have hcoord : ∀ o, ∑ i, w i * Ψ (p i) o = y o := fun o ↦ by
    have := congrFun hwz o
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpz] using this
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j ↦ w (e.symm j), fun j ↦ (p (e.symm j)).1, fun j ↦ hw0 _, ?_,
    fun j ↦ (hpD _).1, ?_, ?_⟩
  · rw [e.symm.sum_comp w]
    exact hw1
  · ext a b
    rw [Matrix.sum_apply, e.symm.sum_comp fun i ↦ (w i • vecMulVec (p i).1 (p i).1) a b]
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact hcoord (some (a, b))
  · rw [e.symm.sum_comp fun i ↦ w i * gFun B P (p i).1]
    calc ∑ i, w i * gFun B P (p i).1 ≤ ∑ i, w i * Ψ (p i) none :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpD i).2.1 (hw0 i)
      _ = c := hcoord none
      _ ≤ 2 * L (gPoly B P) := min_le_left _ _

end PseudoExpectation

end SoS
