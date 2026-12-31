/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.Algebra.ProperConstSMul
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdelicModulus

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

This file: Adelic theta sum of a tent; Riemann-sum estimate replacing Poisson summation. -/

@[expose] public section

namespace GRH

noncomputable section

open NumberField MeasureTheory Measure Metric mixedEmbedding Set ENNReal Module Algebra AddSubgroup
  ContinuousLinearMap Units Continuous Real


/-- The subgroup of principal ideles: the image of K^× in the idele group. -/
def principalIdeles K [Field K] [NumberField K] :=
  ((map (mixedEmbedding K).toMonoidHom).prod principalIdele).range

variable {K} [Field K] [NumberField K] (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

/-- The module of an idele: the absolute value of the norm to ℝ of its infinite part times the
module of its finite part. -/
def ideleModule :=
  (normHom.toMonoidHom.comp ((norm ℝ).comp (coeHom (mixedSpace K)))).coprod (@finIdeleAbs K _ _)

/-- The function on adeles x = (x_∞, x_f) equal to the tent max(r − dist(x_∞, 1), 0) if x_f lies
in 1 + d⁻¹Ô, and 0 otherwise. -/
@[simp] def adelicTent (x : mixedSpace K × _) :=
  ite (d.val * (x.2 - 1) ∈ Ô K) (max (r - dist x.1 1) 0) 0

deriving instance PolishSpace for mixedSpace K

@[simp] lemma ideleModule_pos : 0 < ideleModule a :=
  mul_pos (a.1.map (norm ℝ)).norm_pos ideleAbs_pos

@[fun_prop] lemma continuous_ideleModule : Continuous (@ideleModule K _ _) :=
  (continuous_det.comp ((mul ℝ (mixedSpace K)).cont.comp continuous_val)).abs.fst'.mul
  (continuous_ideleAbs.comp (units_map _ (prodMk_right _))).snd'

@[fun_prop] lemma continuous_adelicTent : Continuous (adelicTent r d) := (IsClopen.preimage
  ⟨isCompact_Ô.isClosed, isOpen_Ô⟩ (by fun_prop)).continuous_indicator (by fun_prop)

lemma measurePreserving_idele_mul :
  MeasurePreserving (a.map val val * ·) volume (ENNReal.ofReal (ideleModule a)⁻¹ • volume) := by
  simpa [ideleModule, prod_smul_left, prod_smul_right, mul_smul, ofReal_mul',
    genIndex_eq_inv_distribHaarChar, genIndex_eq_inv_finIdeleAbs] using!
    MeasurePreserving.prod ⟨(LinearMap.continuous_of_finiteDimensional _).measurable,
    map_linearMap_addHaar_eq_smul_addHaar _ (a.1.map (norm
    ℝ)).ne_zero⟩ ⟨by fun_prop, map_smul_eq_inv_distribHaarChar_smul (ν := @volume (𝔸f K) _) a.2⟩

@[simp] lemma ideleModule_principal_eq_one : ∀ γ : principalIdeles K,
  ideleModule γ.val = 1 := by simp [principalIdeles, ideleModule, field]; simp [← map_mul,
  norm_eq_matrix_det (latticeBasis K), Matrix.det_apply', norm_eq_matrix_det (integralBasis K),
  leftMulMatrix_eq_repr_mul, latticeBasis_repr_apply]

lemma hasCompactSupport_adelicTent_mul : HasCompactSupport (adelicTent r d <| a.map val val * ·) :=
  .intro (.prod ((isCompact_closedBall 1 r).preimage_smul a.1) (((isCompact_Ô.preimage_smul
  d).image_auto (· + 1)).preimage_smul a.2)) (by simp [Units.smul_def, sub_eq_add_neg]; grind)

private lemma abs_max_sub_max_le_mul_max {r ε D D' : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hD : |D' - D| ≤ ε * r / 3) :
    |max ((r - ε * r) / 3 - D') 0 - max (r / 3 - D) 0| ≤ ε * max (r - D) 0 := by
  obtain ⟨hD_lower, hD_upper⟩ := abs_le.mp hD
  have h_εr : 0 < ε * r := mul_pos hε hr
  rcases le_or_gt (r / 3) D with hD_ge | hD_lt
  · have h_max_low : max ((r - ε * r) / 3 - D') 0 = 0 := max_eq_right (by linarith)
    have h_max_mid : max (r / 3 - D) 0 = 0 := max_eq_right (by linarith)
    rw [h_max_low, h_max_mid, sub_zero, abs_zero]
    positivity
  · have h_max_mid : max (r / 3 - D) 0 = r / 3 - D := max_eq_left (by linarith)
    have h_max_top : max (r - D) 0 = r - D := max_eq_left (by linarith)
    have h_ε_le : ε * (2 * r / 3) ≤ ε * (r - D) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have h_low_le : max ((r - ε * r) / 3 - D') 0 ≤ r / 3 - D := max_le (by linarith) (by linarith)
    rw [h_max_mid, h_max_top, abs_le]
    exact ⟨by linarith [le_max_left ((r - ε * r) / 3 - D') 0], by linarith⟩

private lemma abs_adelicTent_add_sub_le {ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (x w : mixedSpace K × 𝔸f K) (hw_norm : ‖w.fst‖ ≤ ε * r / 3) (hw_mem : d.val * w.snd ∈ Ô K) :
    |adelicTent ((r - ε * r) / 3) d (x + w) - adelicTent (r / 3) d x| ≤ ε * adelicTent r d x := by
  have h_dist : |dist (x.fst + w.fst) 1 - dist x.fst 1| ≤ ε * r / 3 :=
    (abs_dist_sub_le (x.fst + w.fst) x.fst 1).trans ((dist_self_add_left _ _).trans_le hw_norm)
  have h_mem_iff : d.val * (x.snd + w.snd - 1) ∈ Ô K ↔ d.val * (x.snd - 1) ∈ Ô K := by
    rw [add_sub_right_comm, mul_add, add_mem_cancel_right hw_mem]
  simp only [adelicTent, Prod.fst_add, Prod.snd_add, h_mem_iff]
  split_ifs
  · exact abs_max_sub_max_le_mul_max hr hε h_dist
  · simp

open scoped Pointwise in
private lemma thetaCellError {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (hr : 0 < r)
    {F : Set (mixedSpace K × 𝔸f K)}
    (hF : F ⊆ closedBall (0 : mixedSpace K) R ×ˢ (Ô K : Set (𝔸f K)))
    (measurableF : MeasurableSet F) (volumeF : volume F = 1)
    {c : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (boundInfinite : ‖(c.map val val).fst‖ ≤ t * r / 3)
    (integralFinite : d.val * (c.map val val).snd ∈ Ô K)
    (y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    ‖(∫ x in y +ᵥ F, adelicTent ((r - t * r * R) / 3) d (c.map val val * x)) -
        adelicTent (r / 3) d (c.map val val * y)‖ ≤ R * t * adelicTent r d (c.map val val * y) := by
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  have : IsProbabilityMeasure (volume.restrict (y +ᵥ F)) :=
    ⟨by rw [Measure.restrict_apply_univ, AddSubgroup.vadd_def, measure_vadd, volumeF]⟩
  have integrable : Integrable fun x ↦ adelicTent ((r - t * r * R) / 3) d (c.map val val * x) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_adelicTent_mul ..)
  rw [← mem_closedBall_iff_norm]
  refine (convex_closedBall _ _).integral_mem isClosed_closedBall
    (ae_restrict_of_forall_mem (measurableF.const_vadd y) ?_) integrable.restrict
  rintro _ ⟨z, hz, rfl⟩
  have bounds := hF hz
  have infinite : ‖(c.map val val * z).fst‖ ≤ R * t * r / 3 :=
    (norm_mul_le_of_le boundInfinite (mem_closedBall_zero_iff.mp bounds.1)).trans_eq (by ring)
  have finite : d.val * (c.map val val * z).snd ∈ Ô K := by
    simpa [mul_assoc] using mul_mem integralFinite bounds.2
  change |adelicTent ((r - t * r * R) / 3) d
      (c.map val val * ((y : mixedSpace K × 𝔸f K) + z)) -
      adelicTent (r / 3) d (c.map val val * y)| ≤ R * t * adelicTent r d (c.map val val * y)
  rw [mul_add, show (r - t * r * R) / 3 = (r - R * t * r) / 3 by ring]
  exact abs_adelicTent_add_sub_le r d hr (mul_pos hR ht) _ (c.map val val * z) infinite finite

private def adelicBox (ρ : ℝ) : Set (mixedSpace K × 𝔸f K) :=
  ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' (Ô K : Set (𝔸f K)))

open scoped Classical in
private lemma isOpen_adelicBox (ρ : ℝ) : IsOpen (adelicBox d ρ) :=
  isOpen_ball.prod (isOpen_Ô.preimage (continuous_const_mul d.val))

open scoped Classical in
/-- Blichfeldt's private lemma for ideles. Let `F` be a fundamental domain for `K` in
`mixedSpace K × 𝔸f K`, and suppose the preimage, under multiplication by `a`, of the box
`ball 0 ρ ×ˢ d⁻¹ Ô` has more volume than `F`. Then for some principal idele `γ` the idele `a * γ`
has infinite part of norm less than `2 * ρ`, and `d` times its finite part is integral. -/
private lemma exists_principal_mul_mem_box {F : Set (mixedSpace K × 𝔸f K)} {ρ : ℝ}
    (hF :
      IsAddFundamentalDomain ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range F)
    (h_vol : volume F <
      volume ((a.map val val * ·) ⁻¹' ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' Ô K))) :
    ∃ γ : principalIdeles K,
      ‖((a * γ.val).map val val).fst‖ < 2 * ρ ∧ d.val * ((a * γ.val).map val val).snd ∈ Ô K := by
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  have : Countable j.range := (countable_range j).to_subtype
  let S : Set (mixedSpace K × 𝔸f K) := (a.map val val * ·) ⁻¹' adelicBox d ρ
  have hS : MeasurableSet S :=
    (measurePreserving_idele_mul a).measurable (isOpen_adelicBox d ρ).measurableSet
  -- Two points `x` and `y + x` of the preimage `S` differ by a nonzero `y ∈ K`.
  have h_blichfeldt : ∃ x ∈ S, ∃ x' ∈ S, ∃ z : j.range, z ≠ 0 ∧ z +ᵥ x = x' :=
    hF.exists_ne_zero_vadd_eq hS.nullMeasurableSet h_vol
  obtain ⟨x, hx_mem, _, hy_mem, ⟨_, y, rfl⟩, hy_ne, rfl⟩ := h_blichfeldt
  obtain ⟨hx_inf, hx_fin⟩ :
      dist (a.fst.val * x.fst) 0 < ρ ∧ d.val * (a.snd.val * x.snd) ∈ Ô K := hx_mem
  obtain ⟨hy_inf, hy_fin⟩ :
      dist (a.fst.val * (mixedEmbedding K y + x.fst)) 0 < ρ ∧
        d.val * (a.snd.val * (algebraMap K (𝔸f K) y + x.snd)) ∈ Ô K := hy_mem
  have hy_ne_zero : y ≠ 0 := fun hy ↦ hy_ne (Subtype.ext (by simp [hy]))
  -- `γ` is the principal idele of `y`; the difference of the two images is `a * γ`.
  let γ : principalIdeles K := ⟨_, .mk0 y hy_ne_zero, rfl⟩
  refine ⟨γ, ?_, ?_⟩
  · calc ‖a.fst.val * mixedEmbedding K y‖
        = dist (a.fst.val * (mixedEmbedding K y + x.fst)) (a.fst.val * x.fst) := by simp [mul_add]
      _ < ρ + ρ := (dist_triangle_right _ _ 0).trans_lt (add_lt_add hy_inf hx_inf)
      _ = 2 * ρ := (two_mul ρ).symm
  · change d.val * (a.snd.val * algebraMap K (𝔸f K) y) ∈ Ô K
    simpa [mul_add] using (Ô K).sub_mem hy_fin hx_fin

/-- A principal idele, as a point of `mixedSpace K × 𝔸f K`, lies in the image of `K`. -/
private lemma map_val_val_mem_range_of_mem_principalIdeles {b : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (hb : b ∈ principalIdeles K) :
    b.map val val ∈ ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range := by
  obtain ⟨x, rfl⟩ := hb
  exact ⟨x, rfl⟩

/-- A principal idele, as an element of the image of `K` in `mixedSpace K × 𝔸f K`. -/
private def principalIdelesToRange :
    principalIdeles K → ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range :=
  Subtype.map (fun b ↦ b.map val val) fun _ ↦ map_val_val_mem_range_of_mem_principalIdeles

private lemma principalIdelesToRange_injective :
    Function.Injective (principalIdelesToRange (K := K)) :=
  Subtype.map_injective _ (val_injective.prodMap val_injective)

/-- If the image of `K` in `mixedSpace K × 𝔸f K` is discrete, so are the principal ideles: they map
continuously and injectively to it. -/
private lemma discreteTopology_principalIdeles
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    DiscreteTopology (principalIdeles K) :=
  .of_continuous_injective (f := principalIdelesToRange)
    ((continuous_val.prodMap continuous_val).subtype_map _) principalIdelesToRange_injective

/-- Let the image of `K` in `mixedSpace K × 𝔸f K` be discrete. For `ρ ≤ 1`, an idele `b` and a
principal idele `γ`, the sum of `adelicTent ρ d` at the points `b * γ * y`, `y` in the image of
`K`, is its sum at the points `γ' * b`, `γ'` principal. The term of `y = 0` vanishes, and the
nonzero `y` are the principal ideles. -/
private lemma hasSum_adelicTent_mul_range
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range)
    {ρ : ℝ} (hρ : ρ ≤ 1) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) (γ : principalIdeles K) :
    HasSum (fun y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range ↦
        adelicTent ρ d ((b * γ.val).map val val * y))
      (∑' γ' : principalIdeles K, adelicTent ρ d ((γ'.val * b).map val val)) := by
  classical
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  let f : mixedSpace K × 𝔸f K → ℝ := fun x ↦ adelicTent ρ d ((b * γ.val).map val val * x)
  -- `g` identifies the principal ideles with the nonzero elements of `j.range`, and `f 0 = 0`.
  let g : principalIdeles K → j.range := principalIdelesToRange
  have h_support : (Function.support fun y : j.range ↦ f y) ⊆ Set.range g := by
    rintro ⟨_, y, rfl⟩ hy
    have hy_ne_zero : y ≠ 0 := fun hy_zero ↦ hy (by simp [f, hy_zero, hρ])
    exact ⟨⟨_, .mk0 y hy_ne_zero, rfl⟩, rfl⟩
  -- Only finitely many points of the discrete `j.range` lie in the compact support of `f`.
  have supportComplement : (Function.support f)ᶜ ∈ Filter.cocompact _ :=
    Filter.mem_cocompact'.mpr ⟨tsupport f, hasCompactSupport_adelicTent_mul ρ d (b * γ.val),
      fun _ hy ↦ _root_.subset_closure (by simpa only [compl_compl] using hy)⟩
  have h_fin_supp : Function.HasFiniteSupport fun y : j.range ↦ f y := by
    have avoids := tendsto_coe_cofinite_of_isDiscrete j.range ⟨h_disc⟩ supportComplement
    change (Subtype.val ⁻¹' Function.support f : Set j.range).Finite
    simpa only [Filter.mem_cofinite, preimage_compl, compl_compl] using Filter.mem_map.mp avoids
  rw [(summable_of_hasFiniteSupport h_fin_supp).hasSum_iff]
  calc ∑' y : j.range, f y
      = ∑' γ' : principalIdeles K, f (g γ') :=
        (principalIdelesToRange_injective.tsum_eq h_support).symm
    _ = ∑' γ' : principalIdeles K, adelicTent ρ d (((γ * γ').val * b).map val val) := by
      refine tsum_congr fun γ' ↦ ?_
      change adelicTent ρ d ((b * γ.val * γ'.val).map val val) = _
      rw [Subgroup.coe_mul, mul_assoc, mul_comm b]
    _ = ∑' γ' : principalIdeles K, adelicTent ρ d ((γ'.val * b).map val val) :=
      (Equiv.mulLeft γ).tsum_eq fun γ' ↦ adelicTent ρ d ((γ'.val * b).map val val)

open scoped Classical in
/-- Multiplication by an idele `b`: for `t > 0`, the preimage of `adelicBox d (t * ρ)` has
`(ideleModule b)⁻¹ * t ^ [K : ℚ]` times the volume of `adelicBox d ρ`. -/
private lemma volume_preimage_idele_mul_adelicBox {t ρ : ℝ} (ht : 0 < t)
    (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    volume ((b.map val val * ·) ⁻¹' adelicBox d (t * ρ)) =
      ENNReal.ofReal ((ideleModule b)⁻¹ * t ^ finrank ℚ K) * volume (adelicBox d ρ) := by
  rw [(measurePreserving_idele_mul b).measure_preimage (isOpen_adelicBox d _).nullMeasurableSet,
    smul_apply, _root_.smul_eq_mul, ENNReal.ofReal_mul (by simp [le_of_lt]), mul_assoc]
  simp only [adelicBox, Measure.volume_eq_prod (mixedSpace K) (𝔸f K), Measure.prod_prod,
    addHaar_ball_mul_of_pos volume (0 : mixedSpace K) ht ρ, mixedEmbedding.finrank, mul_assoc]

open scoped Pointwise in
/-- For 0 < r < 1 the principal ideles are discrete and, with Θ_r(b) = ∑_γ `adelicTent` r d (γb)
over them, some δ > 0, C satisfy: each l > 0 has an i with |i − Θ_{r/3}(b)| ≤ C l^δ |Θ_r(b)| for all
ideles b of module l. -/
lemma exists_abs_sub_thetaSum_le (h : 0 < r) (hr :
  r < 1) : let Θ r b := ∑' γ : principalIdeles K, adelicTent r d ((↑γ * b).map val val)
  DiscreteTopology (principalIdeles K) ∧ ∃ δ > (0 : ℝ), ∃ C, ∀ l > 0, ∃ i, ∀ b, ideleModule b = l →
    |i - Θ (r / 3) b| ≤ C * l ^ δ * |Θ r b| := by
  classical
  intro Θ
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  obtain ⟨R, hR, domain⟩ := exists_hasFundDomain (mixedEmbedding K) ⟨1, .id _, by simp⟩
  have discrete : DiscreteTopology j.range := domain.isCovolOneLattice.toDiscreteTopology
  obtain ⟨-, F, boundedF, measurableF, volumeF, uniqueF⟩ := domain
  have fundamental : IsAddFundamentalDomain j.range F :=
    .mk' measurableF.nullMeasurableSet fun x ↦
      (j.ofInjective (RingHom.injective _)).existsUnique_congr_right.mp (uniqueF x)
  have boxNonzero : volume (adelicBox d (r / 6)) ≠ 0 :=
    (isOpen_adelicBox d _).measure_ne_zero volume ⟨0, by simpa [adelicBox] using h⟩
  obtain ⟨n, hn, hnVolume⟩ := exists_nat_pos_mul_gt boxNonzero one_ne_top
  refine ⟨discreteTopology_principalIdeles discrete, (finrank ℚ K : ℝ)⁻¹, by simp [finrank_pos],
    R * (n : ℝ) ^ (finrank ℚ K : ℝ)⁻¹, fun l hl ↦ ?_⟩
  let t : ℝ := ((n : ℝ) * l) ^ (finrank ℚ K : ℝ)⁻¹
  have ht : 0 < t := by positivity
  let radius := (r - t * r * R) / 3
  refine ⟨∫ x, adelicTent radius d x ∂(ENNReal.ofReal l⁻¹ • volume), fun b hb ↦ ?_⟩
  have scale : (ideleModule b)⁻¹ * t ^ finrank ℚ K = n := by
    rw [hb, Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne']
    field_simp
  have bigPreimage : volume F < volume ((b.map val val * ·) ⁻¹' adelicBox d (t * (r / 6))) := by
    rwa [volumeF, volume_preimage_idele_mul_adelicBox d ht b, scale, ENNReal.ofReal_natCast]
  obtain ⟨γ, infinite, finite⟩ := exists_principal_mul_mem_box d b fundamental bigPreimage
  have small : ‖((b * γ.val).map val val).fst‖ ≤ t * r / 3 := by linarith
  let f (ρ : ℝ) (x : mixedSpace K × 𝔸f K) := adelicTent ρ d ((b * γ.val).map val val * x)
  have hasSum (ρ : ℝ) (hρ : ρ ≤ 1) : HasSum (fun y : j.range ↦ f ρ y) (Θ ρ b) :=
    hasSum_adelicTent_mul_range d discrete hρ b γ
  have cells : HasSum (fun y : j.range ↦ ∫ x in y +ᵥ F, f radius x) (∫ x, f radius x) := by
    have integrable : Integrable (f radius) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_adelicTent_mul ..)
    rw [← fundamental.sum_restrict] at integrable
    simpa only [fundamental.sum_restrict] using hasSum_integral_measure integrable
  have estimate : |(∫ x, f radius x) - Θ (r / 3) b| ≤ R * t * Θ r b :=
    (cells.sub (hasSum (r / 3) (by linarith))).norm_le_of_bounded
      ((hasSum r hr.le).mul_left (R * t))
      (thetaCellError r d hR ht h boundedF measurableF volumeF small finite)
  have moduleEq : ideleModule (b * γ.val) = l := by
    rw [map_mul, ideleModule_principal_eq_one, mul_one, hb]
  have changeVariables : ∫ x, adelicTent radius d x ∂(ENNReal.ofReal l⁻¹ • volume) =
      ∫ x, f radius x := by
    rw [← moduleEq]
    exact ((measurePreserving_idele_mul (b * γ.val)).hasLaw.integral_comp (by fun_prop)).symm
  have nonnegative : 0 ≤ R * t := by positivity
  rw [changeVariables, mul_assoc R, ← Real.mul_rpow n.cast_nonneg hl.le]
  exact estimate.trans (mul_le_mul_of_nonneg_left (le_abs_self _) nonnegative)

end

end GRH
