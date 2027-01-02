/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Lift
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.LinearCombination

/-! Rotational invariance of the actual sphere measure used in Signed.Forms. -/

@[expose] public section
noncomputable section
open Real MeasureTheory MvPolynomial
open scoped Pointwise
namespace ForgetDB.Harmonics.Angular.Cartesian
open Signed (Space Sphere value area)

theorem value_continuous (p : R) : Continuous (value p) :=
  (MvPolynomial.continuous_eval p).comp
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtypeVal)

theorem value_integrable (p : R) : Integrable (value p) area := by
  let : IsFiniteMeasure area := by unfold area; infer_instance
  exact (value_continuous p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_add (p q : R) :
    Signed.average (p + q) = Signed.average p + Signed.average q := by
  have he : value (p + q) = fun u => value p u + value q u := by funext u; exact map_add _ _ _
  rw [Signed.average, he, integral_add (value_integrable p) (value_integrable q),
    mul_add, Signed.average, Signed.average]

theorem mean_sub (p q : R) :
    Signed.average (p - q) = Signed.average p - Signed.average q := by
  have he : value (p - q) = fun u => value p u - value q u := by funext u; exact map_sub _ _ _
  rw [Signed.average, he, integral_sub (value_integrable p) (value_integrable q),
    mul_sub, Signed.average, Signed.average]

theorem mean_const (a : ℝ) (p : R) :
    Signed.average (C a * p) = a * Signed.average p := by
  have he : value (C a * p) = fun u => a * value p u := by
    funext u
    rw [value, map_mul, eval_C]
    rfl
  rw [Signed.average, he, integral_const_mul, Signed.average, mul_left_comm]

theorem mean_zero : Signed.average 0 = 0 := by simp [Signed.average, value]

theorem mean_one : Signed.average 1 = 1 := by
  let : IsFiniteMeasure area := by unfold area; infer_instance
  let : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  have he : value 1 = fun _ => 1 := by funext u; exact map_one _
  rw [Signed.average, he, integral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (measureReal_univ_pos (μ := area)).ne'

/-- The action of a linear isometry on the unit sphere. -/
def move (L : Space ≃ₗᵢ[ℝ] Space) (u : Sphere) : Sphere :=
  ⟨L u.val, by
    have hu := u.property
    rw [Metric.mem_sphere, dist_zero_right] at hu ⊢
    rw [L.norm_map, hu]⟩

theorem area_preserving (L : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (move L) area area := by
  have hm : Measurable (move L) :=
    (L.continuous.comp continuous_subtypeVal).subtype_mk _ |>.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, area, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  have he : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (move L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext w
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, L u.val, ⟨move L u, hu, rfl⟩, (L.map_smul r u.val).symm⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, he⟩
      have hh : move L (move L.symm u) = u := Subtype.ext (L.apply_symm_apply _)
      refine ⟨r, hr, L.symm u.val, ⟨move L.symm u, ?_, rfl⟩, ?_⟩
      · exact Set.mem_preimage.mpr (hh.symm ▸ hu)
      · apply L.injective
        rw [L.map_smul, L.apply_symm_apply]
        exact he
  rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

theorem integral_rotated (L : Space ≃ₗᵢ[ℝ] Space) (p : R) :
    (∫ u, value p (move L u) ∂area) = ∫ u, value p u ∂area := by
  have h := area_preserving L
  rw [← integral_map h.measurable.aemeasurable (value_continuous p).aestronglyMeasurable,
    h.map_eq]

/-- For distinct axes i and j, rotate the ordered coordinate pair by angle `-t`. -/
def spin (i j : Fin 3) (t : ℝ) (u : Space) : Space :=
  WithLp.toLp 2 (fun k =>
    if k = i then cos t * u i + sin t * u j
    else if k = j then cos t * u j - sin t * u i else u k)

theorem spin_norm {i j : Fin 3} (hne : i ≠ j) (t : ℝ) (u : Space) :
    ‖spin i j t u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let a := (cos t * u i + sin t * u j) ^ 2 - u i ^ 2
  let b := (cos t * u j - sin t * u i) ^ 2 - u j ^ 2
  have he (k : Fin 3) : (spin i j t u k) ^ 2 = (u k) ^ 2 +
      (if k = i then a else 0) + (if k = j then b else 0) := by
    by_cases hi : k = i
    · subst k
      simp [spin, hne, a]
    by_cases hj : k = j
    · subst k
      simp [spin, hne.symm, b]
    · simp [spin, hi, hj]
  have sum : a + b = 0 := by
    calc
      _ = (sin t ^ 2 + cos t ^ 2 - 1) * (u i ^ 2 + u j ^ 2) := by unfold a b; ring
      _ = 0 := by rw [sin_sq_add_cos_sq, sub_self, zero_mul]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_assoc, sum, add_zero]

/-- The coordinate plane rotation `spin i j t` as a linear isometric equivalence. -/
def rotation {i j : Fin 3} (hne : i ≠ j) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective
    { toFun := spin i j t
      map_add' := by
        intro u v
        ext k
        simp only [spin, WithLp.ofLp_toLp, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro r u
        ext k
        simp only [spin, WithLp.ofLp_toLp, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring
      norm_map' := spin_norm hne t }
    (by
      intro u
      refine ⟨spin i j (-t) u, ?_⟩
      change spin i j t (spin i j (-t) u) = _
      ext k
      by_cases hi : k = i
      · subst k
        simp only [spin, WithLp.ofLp_toLp, ite_true, ite_eq_right hne.symm, cos_neg, sin_neg]
        linear_combination u i * sin_sq_add_cos_sq t
      by_cases hj : k = j
      · subst k
        simp only [spin, WithLp.ofLp_toLp, ite_true, ite_eq_right hne.symm, cos_neg, sin_neg]
        linear_combination u j * sin_sq_add_cos_sq t
      · simp [spin, hi, hj])

/-- The k-th coordinate polynomial of the transformation `spin i j t`. -/
def coordinate (i j : Fin 3) (t : ℝ) (k : Fin 3) : R :=
  if k = i then C (cos t) * X i + C (sin t) * X j
  else if k = j then C (cos t) * X j - C (sin t) * X i else X k

/-- Pull back a polynomial by the coordinate transformation `spin i j t`. -/
def act (i j : Fin 3) (t : ℝ) : R →ₐ[ℝ] R := aeval (coordinate i j t)

theorem act_zero (i j : Fin 3) (p : R) : act i j 0 p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [act, aeval_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, hp, act, aeval_X]
    unfold coordinate
    split_ifs <;> subst_vars <;> simp

theorem eval_subst (f : Fin 3 → R) (u : Fin 3 → ℝ) (p : R) :
    eval u (aeval f p) = eval (fun k => eval u (f k)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem act_invariant {i j : Fin 3} (hne : i ≠ j) (t : ℝ) (p : R) :
    Signed.average (act i j t p) = Signed.average p := by
  have he : value (act i j t p) = fun u => value p (move (rotation hne t) u) := by
    funext u
    rw [value, value, act, eval_subst]
    congr 2
    funext k
    change eval _ (coordinate i j t k) = spin i j t u.val k
    simp [coordinate, spin, apply_ite (eval _)]
  rw [Signed.average, he, integral_rotated]
  rfl

end ForgetDB.Harmonics.Angular.Cartesian
