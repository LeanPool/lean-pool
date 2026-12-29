/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.Complex
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdelicAbs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.RationalPoints
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.GeneralisedIndex
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.Kronecker
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Algebra.InertResidue

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Haar modulus of ideles and adelic matrices is the adelic absolute value. -/

@[expose] public section

namespace GRH

open LinearMap RingHom Subgroup Units Algebra Matrix MeasureTheory NumberField Valued WithZero
  MeasureTheory.Measure FinitePlace Valuation.IsRankOneDiscrete Valuation.IsUniformizer

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] {w : FinPlace E} (a : GL n (𝔸 E))

lemma v_uniformizer_inv_mul_le_one_iff {y} : v ((uniformizer w).val⁻¹ * y) ≤ 1 ↔
  v y < 1 := by simp [← lt_mul_exp_iff_le]

lemma norm_locField_eq_q_zpow {x : LocField w} : x ≠ 0 → ‖x‖ = w.q ^ (v x).log := by
  simp_all [FinitePlace.norm_def, WithZeroMulInt.toNNReal]

lemma eq_norm_inv_of_uniformizer (χ : (LocField w)ˣ →* ℝ) (h : ∀ {x}, v x.val = exp (-1) → χ x =
    w.q)
  {x} : χ x = ‖x.val‖⁻¹ := by
  have nonzero : (w.q : ℝ) ≠ 0 := by exact_mod_cast w.q_bounds.2.1
  have product : χ x * (w.q : ℝ) ^ (v x.val).log * w.q = w.q := by
    simpa [h (v_uniformizer w)] using @h (x * uniformizer w ^ (v x.val).log * uniformizer w)
      (by simp [WithZero.exp_neg, -inv_exp])
  rw [norm_locField_eq_q_zpow x.ne_zero]
  apply (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero _ nonzero)).1
  exact mul_right_cancel₀ nonzero (by simpa only [one_mul] using product)

lemma isValuationPair_Ohat : IsValuationPair (Ô E) := fun a b ↦ ⟨⟨_, idem_mem_Ô {w | v (a w) ≤
  v (b w)}⟩, by aesop (add simp [exists_eq_mul_iff_v_le, idem_apply, le_of_lt])⟩

instance [IsCMField E] : IsStarStable (Ô E) := ⟨star_mem_Ô⟩

/-- The module |x| of a finite idele x: the adelic absolute value of the idele with finite part
x and component 1 at infinity. -/
noncomputable def finIdeleAbs := (@ideleAbs E).comp finIdeleIncl

/-- The product formula, finite part: for x in E^×, the product of the normalised absolute
values |x|_w over the finite places is |N_{E/ℚ}(x)|⁻¹. -/
@[simp] lemma finIdeleAbs_principalIdele x : finIdeleAbs (principalIdele (x : Eˣ)) =
  |Algebra.norm ℚ x.val|⁻¹ := by simpa [finIdeleAbs, ideleAbs,
  ← (finprod_comp_equiv equivHeightOneSpectrum.symm)] using! prod_eq_inv_abs_norm x.ne_zero

@[simp] lemma finIdeleAbs_locIdele x : finIdeleAbs (locIdele w x) = ‖x.val‖ := by
    simp_all [finIdeleAbs, ideleAbs, finprod_eq_single _ w]

/-- Reduction modulo `w` maps the integral finite adeles onto the residue field at `w`. -/
private lemma reduceAt_surjective (w : FinPlace E) : Function.Surjective (reduceAt w) := fun y ↦ by
  obtain ⟨a, rfl⟩ := algebraMap_ResField_surjective w y
  exact ⟨algebraMap (𝓞 E) (Ô E) a, reduceAt_algebraMap w a⟩

/-- For a uniformiser `x` at `w`, let `a` be the finite idele with component `x` at `w` and `1`
elsewhere. Its generalised index `[Ô : a Ô]` is the order `w.q` of the residue field. -/
private lemma genIndex_locIdele_of_v_eq_exp_neg_one {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    genIndex (locIdele w x).val = w.q := by
  -- The idele generates the kernel of reduction modulo `w`, which maps `Ô` onto the residue field.
  have h_mem : (locIdele w x).val ∈ Ô E := by
    simp +contextual +decide [mem_Ô, ← and_forall_ne w, hx]
  have h_ker : Ideal.span {(⟨(locIdele w x).val, h_mem⟩ : Ô E)} = RingHom.ker (reduceAt w) := by
    ext y
    -- divisibility is tested place by place, and away from `w` the condition is integrality of `y`
    have h_dvd : (∃ z ∈ Ô E, y.val = (locIdele w x).val * z) ↔ v (y.val w) < 1 := by
      simp +contextual [exists_eq_mul_iff_v_le, ← and_forall_ne w, mem_Ô.1, hx, ← lt_mul_exp_iff_le,
        ← WithZero.exp_add]
    simpa [Ideal.mem_span_singleton, Subtype.ext_iff, dvd_def] using h_dvd
  rw [genIndex_eq_card isOpen_Ô isCompact_Ô h_mem (Units.isUnit _), h_ker,
    Nat.card_congr (quotientKerEquivOfSurjective (reduceAt_surjective w)).toEquiv, card_ResField]

/-- For a finite idele a of a number field E, the inverse of the factor by which a scales
additive Haar measure on the finite adeles equals |a|⁻¹, where |a| = `finIdeleAbs` a is the
adelic absolute value. -/
lemma genIndex_eq_inv_finIdeleAbs (a : (𝔸f E)ˣ) : genIndex a.val = (finIdeleAbs a)⁻¹ :=
  mem_of_locIdele_mem (H := (genIndex.toMonoidHom.comp (coeHom
  _)).eqLocus (invMonoidHom.comp _)) (isClosed_of_isOpen _ (isOpen_mono (fun _ _ ↦ .symm (by
  simp_all [Nat.card_unique, genIndex_eq_card isOpen_Ô isCompact_Ô, mem_Ô, finIdeleAbs,
  ideleAbs_eq_prod_of_v_eq_one])) (isOpen_idelesUnitOff ∅))) fun w ↦
  .trans (eq_norm_inv_of_uniformizer ((genIndex.toMonoidHom.comp _).comp _)
    genIndex_locIdele_of_v_eq_exp_neg_one) (by simp)

lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ :=
  eq_norm_inv_of_uniformizer (genIndex.toMonoidHom.comp (coeHom _))
  (by erw [genIndex_eq_card (isOpen_valuationSubring _) (isCompact_LocInt _), ← is_generator,
  card_ResField] <;> simp_all +decide [iff, generator_eq_exp_neg_one_of_mem_range ⟨_, ·⟩])

lemma map_mulVec_haar_finAdele μ [IsAddHaarMeasure μ] (a : GL n (𝔸f E)) :
    μ.map (a.val *ᵥ ·) = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ :=
    (distribHaarChar_GL_eq_det isOpen_Ô isCompact_Ô isValuationPair_Ohat a).trans
  (genIndex_eq_inv_finIdeleAbs a.det) ▸ map_smul_eq_inv_distribHaarChar_smul a

/-- For a in GL_n of the adeles of E, the map x ↦ ax pushes the Haar measure on adelic n-vectors
forward to |det a|⁻¹ times itself, with the adelic absolute value. -/
lemma volume_map_mulVec_adele : volume.map (a.val *ᵥ ·) = ENNReal.ofReal (ideleAbs a.det)⁻¹ •
  volume := by
  -- Split vectors into their infinite and finite parts; `a` scales each factor of the measure.
  let aInf : GL n (InfinitePlace E → ℂ) := a.map (RingHom.fst _ (𝔸f E))
  let aFin : GL n (𝔸f E) := a.map (RingHom.snd (InfinitePlace E → ℂ) _)
  let rInf : ℝ := ∏ w : InfinitePlace E, ‖a.val.det.1 w‖ ^ 2
  let rFin : ℝ := ∏ᶠ w : FinPlace E, ‖a.val.det.2 w‖
  let L : (n → InfinitePlace E → ℂ) ≃ₗ[ℝ] _ := aInf.toLin.toLinearEquiv.restrictScalars ℝ
  have h_norm (z : InfinitePlace E → ℂ) : Algebra.norm ℝ z = ∏ w, ‖z w‖ ^ 2 := by
    -- multiplication by `z` acts on each copy of `ℂ` separately
    change LinearMap.det (LinearMap.pi fun w ↦ LinearMap.mul ℝ ℂ (z w) ∘ₗ LinearMap.proj w) = _
    rw [det_pi]
    exact Finset.prod_congr rfl fun w _ ↦
      (Algebra.norm_complex_apply (z w)).trans (Complex.sq_norm (z w)).symm
  have h_det : LinearMap.det L.toLinearMap = rInf := by
    change LinearMap.det ((toLin' (a.val.map (RingHom.fst _ (𝔸f E)))).restrictScalars ℝ) = rInf
    rw [det_restrictScalars, toLin'_apply', det_mulVecLin, h_norm,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have h_inf : Measure.map L.toLinearMap addHaar = ENNReal.ofReal rInf⁻¹ • addHaar := by
    simpa [h_det, rInf, Finset.prod_pow] using
      map_linearMap_addHaar_eq_smul_addHaar addHaar L.isUnit_det'.ne_zero
  have h_fin : volume.map (aFin.val *ᵥ ·) = ENNReal.ofReal rFin⁻¹ • volume := by
    simpa [rFin, aFin, finIdeleAbs, ideleAbs, GeneralLinearGroup.map_det] using
      map_mulVec_haar_finAdele volume aFin
  have h_prod : MeasurePreserving (Prod.map L.toLinearMap (aFin.val *ᵥ ·)) (addHaar.prod volume)
      ((ENNReal.ofReal rInf⁻¹ • addHaar).prod (ENNReal.ofReal rFin⁻¹ • volume)) :=
    .prod ⟨L.toLinearMap.continuous_of_finiteDimensional.measurable, h_inf⟩ ⟨by fun_prop, h_fin⟩
  -- Transport this scaling along the splitting of vectors.
  let split : (n → 𝔸 E) ≃ₜ+ (n → InfinitePlace E → ℂ) × (n → 𝔸f E) :=
    { toEquiv := Equiv.arrowProdEquivProdArrow _ _ _
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := by
        change Continuous (fun x : n → 𝔸 E ↦ ((fun i ↦ (x i).1), fun i ↦ (x i).2))
        fun_prop
      continuous_invFun := by
        change Continuous (fun x : (n → InfinitePlace E → ℂ) × (n → 𝔸f E) ↦
          fun i ↦ ((x.1 i, x.2 i) : 𝔸 E))
        fun_prop }
  refine map_haar_eq_smul_of_semiconj _ split (fun x ↦ ?_) (h_prod.map_eq.trans ?_)
    h_prod.measurable
  · -- taking components commutes with the sums that define `a *ᵥ x`
    exact Prod.ext (funext fun _ ↦ Prod.fst_sum) (funext fun _ ↦ Prod.snd_sum)
  · -- the module of `det a` is the product of the two factors
    simp [rInf, rFin, ideleAbs, prod_smul_left, prod_smul_right, mul_smul, finprod_nonneg]

@[simp] lemma det_star [IsCMField E] : (star a).det = star a.det := Units.ext (det_conjTranspose _)

/-- For a in GL_n(𝔸) and b in GL_1(𝔸), the map x ↦ axb on n×1 adelic matrices pushes the
standard measure forward to |det(b)^n det a|⁻¹ times itself, with |·| the module of an
idele. -/
lemma volume_map_mul_mul_adele (b : GL Unit (𝔸 E)) : volume.map (α := Matrix n Unit (𝔸 E))
  (a.val * · * b.val) = ENNReal.ofReal (ideleAbs (b.det ^ Fintype.card n * a.det))⁻¹ • volume := by
  -- Vectorising turns `x ↦ a * x * b` into multiplication by the Kronecker product `bᵀ ⊗ a`,
  -- whose determinant is `b.det ^ card n * a.det`.
  let vecEquiv : Matrix n Unit (𝔸 E) ≃ₜ+ (Unit × n → 𝔸 E) :=
    { toFun := vec, invFun y i j := y (j, i), map_add' := vec_add }
  let c : GL (Unit × n) (𝔸 E) := kroneckerGL (transposeGL b) a
  have det_eq : c.det = b.det ^ Fintype.card n * a.det :=
    Units.ext (by simp [c, kroneckerGL, det_kronecker'])
  have h_semiconj (x : Matrix n Unit (𝔸 E)) : vecEquiv (a.val * x * b.val) = c.val *ᵥ vecEquiv x :=
    (kronecker_mulVec_vec a.val x b.valᵀ).symm
  rw [← det_eq]
  exact map_haar_eq_smul_of_semiconj _ vecEquiv h_semiconj (volume_map_mulVec_adele c)
    (by fun_prop)

end GRH
