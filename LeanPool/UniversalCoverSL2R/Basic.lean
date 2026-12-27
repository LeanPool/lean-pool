/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.UniversalCoverSL2R.Decomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The covering group of `SL(2, ℝ)` by lifts of the action on the circle

`CoverSL2R` is the group of the pairs of a matrix of `SL(2, ℝ)` and a homeomorphism of `ℝ` which
lifts its action on the circle of the half-lines. A lift is determined by its value at `0`, which
is an argument of the first column of the matrix; the topology of `CoverSL2R` is that of the pairs
of a matrix and such an argument. It is also the topology of the convergence of the matrix together
with the uniform convergence of the lift (`tendsto_nhds_iff`).

## Main results

* `exists_lift_zero_eq_iff`: the values at `0` of the lifts of a matrix are the arguments of its
  first column;
* `coordinates`, `nonempty_homeomorph_euclideanSpace`: the covering group is homeomorphic to `ℝ³`;
  hence it is contractible, and simply connected;
* `continuous_eval`: it acts continuously on `ℝ`;
* `strictMono_lift`, `lift_add_half`: it acts by increasing maps, which commute with
  `t ↦ t + 1/2`;
* an instance of `IsTopologicalGroup`.
-/

@[expose] public noncomputable section

namespace LeanPool.UniversalCoverSL2R

open Matrix (SpecialLinearGroup)
open Topology
open scoped MatrixGroups unitInterval

/-- The group of the pairs of a matrix of `SL(2, ℝ)` and a lift to `ℝ` of its action on the circle.
With the topology below it is the universal covering group of `SL(2, ℝ)`. -/
def CoverSL2R : Subgroup (SL(2, ℝ) × (ℝ ≃ₜ ℝ)) where
  carrier := {p | IsCircleLift p.1 p.2}
  one_mem' := (isCircleLift_one_iff _).2 fun t => ⟨0, by simp⟩
  mul_mem' := fun ha hb => ha.comp hb
  inv_mem' := fun {p} h => IsCircleLift.symm (A := p.1) (B := (p.1⁻¹ : SL(2, ℝ)))
    ((Matrix.SpecialLinearGroup.coe_mul p.1⁻¹ p.1).symm.trans (by
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one])) h

/-- The projection of the covering group onto `SL(2, ℝ)`. -/
def proj : CoverSL2R →* SL(2, ℝ) := (MonoidHom.fst _ _).comp CoverSL2R.subtype

/-- The homeomorphism of `ℝ` attached to an element of the covering group. -/
def lift (p : CoverSL2R) : ℝ ≃ₜ ℝ := p.val.2

lemma isCircleLift_lift (p : CoverSL2R) : IsCircleLift (proj p) (lift p) := p.property

@[simp] lemma lift_one_apply (t : ℝ) : lift 1 t = t := rfl

@[simp] lemma lift_mul (p q : CoverSL2R) (t : ℝ) : lift (p * q) t = lift p (lift q t) := rfl

lemma lift_inv (p : CoverSL2R) (t : ℝ) : lift p⁻¹ t = (lift p).symm t := rfl

/-- An element is determined by the matrix and the value of the lift at one point. -/
lemma ext_of_lift_eq {p q : CoverSL2R} (h1 : proj p = proj q) {t₀ : ℝ}
    (h2 : lift p t₀ = lift q t₀) : p = q := by
  refine Subtype.ext
    (Prod.ext h1 (isCircleLift_unique (det_coe_ne_zero (proj p)) (isCircleLift_lift p) ?_ h2))
  rw [h1]
  exact isCircleLift_lift q

/-- An element of the covering group is determined by its action on `ℝ`. -/
lemma lift_injective {p q : CoverSL2R} (h : ∀ t, lift p t = lift q t) : p = q := by
  refine (inv_mul_eq_one.1 ?_).symm
  have h1 : lift (q⁻¹ * p) = Homeomorph.refl ℝ := by
    ext t
    rw [lift_mul, h, ← lift_mul, inv_mul_cancel]
    rfl
  have h2 := isCircleLift_lift (q⁻¹ * p)
  rw [h1] at h2
  refine ext_of_lift_eq (t₀ := 0) (Subtype.ext ?_) (by rw [h1]; rfl)
  exact eq_one_of_isCircleLift_id h2 (.inl (proj (q⁻¹ * p)).det_coe)

/-! ## The topology and the homeomorphism with `ℝ³` -/

/-- The topology of the covering group: a lift of `u` is the choice of an argument of the first
column of `u`, and the topology is that of the fibre product of `SL(2, ℝ)` and `ℝ` over the
circle. -/
instance : TopologicalSpace CoverSL2R :=
  TopologicalSpace.induced (fun p => (proj p, lift p 0)) inferInstance

lemma continuous_pair : Continuous fun p : CoverSL2R => (proj p, lift p 0) := continuous_induced_dom

lemma continuous_proj : Continuous proj :=
  (continuous_fst (X := SL(2, ℝ)) (Y := ℝ)).comp continuous_pair

lemma circleCover_lift_zero (p : CoverSL2R) :
    circleCover (lift p 0) = direction (firstColumn (proj p)) (firstColumn_ne_zero _) := by
  refine (circleCover_eq_direction_iff _ _).2 ?_
  have h := isCircleLift_lift p 0
  rwa [unitExp_zero] at h

/-- The values at `0` of the lifts of `u` are the arguments of the first column of `u`. -/
theorem exists_lift_zero_eq_iff (u : SL(2, ℝ)) (t : ℝ) :
    (∃ p : CoverSL2R, proj p = u ∧ lift p 0 = t) ↔
      unitExp t = matrixAction u 1 / ‖matrixAction u 1‖ := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact congrArg (fun w : Circle => (w : ℂ)) (circleCover_lift_zero p)
  · intro h
    have h2 : circleCover t = direction (firstColumn u) (firstColumn_ne_zero u) := Circle.ext h
    have h3 := (circleCover_eq_direction_iff _ _).1 h2
    rw [firstColumn, ← unitExp_zero] at h3
    obtain ⟨f, hf, hl⟩ := exists_homeomorph_isCircleLift (det_coe_ne_zero u) h3
    exact ⟨⟨(u, f), hl⟩, rfl, hf⟩

lemma exists_proj_eq_and_lift_zero_eq (s l x : ℝ) :
    ∃ p : CoverSL2R, proj p = rotationMulUpper (circleCover s) l x ∧ lift p 0 = s := by
  refine (exists_lift_zero_eq_iff _ _).2 ?_
  change _ = firstColumn _ / (‖firstColumn _‖ : ℂ)
  rw [norm_firstColumn_rotationMulUpper, firstColumn_rotationMulUpper,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos l).ne')]
  rfl

/-- The covering group is homeomorphic to `ℝ³`, by the value of the lift at `0` and the last two
coordinates of `SL(2, ℝ) ≃ₜ 𝕊¹ × ℝ × ℝ`. -/
def coordinates : CoverSL2R ≃ₜ ℝ × ℝ × ℝ where
  toFun p := (lift p 0, (homeomorphCircleProd (proj p)).2)
  invFun v := (exists_proj_eq_and_lift_zero_eq v.1 v.2.1 v.2.2).choose
  left_inv p := by
    have h := (exists_proj_eq_and_lift_zero_eq (lift p 0) (homeomorphCircleProd (proj p)).2.1
      (homeomorphCircleProd (proj p)).2.2).choose_spec
    refine ext_of_lift_eq (h.1.trans ?_) h.2
    rw [circleCover_lift_zero]
    exact homeomorphCircleProd.symm_apply_apply (proj p)
  right_inv := by
    rintro ⟨s, l, x⟩
    have h := (exists_proj_eq_and_lift_zero_eq s l x).choose_spec
    refine Prod.ext h.2 ?_
    change (homeomorphCircleProd (proj _)).2 = (l, x)
    rw [h.1]
    exact congrArg Prod.snd (homeomorphCircleProd.apply_symm_apply (circleCover s, l, x))
  continuous_toFun := (continuous_snd.comp continuous_pair).prodMk
    (continuous_snd.comp (homeomorphCircleProd.continuous.comp continuous_proj))
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    have h : (fun p : CoverSL2R => (proj p, lift p 0)) ∘
        (fun v : ℝ × ℝ × ℝ => (exists_proj_eq_and_lift_zero_eq v.1 v.2.1 v.2.2).choose) =
        fun v => (homeomorphCircleProd.symm (circleCover v.1, v.2), v.1) := by
      ext1 v
      have h := (exists_proj_eq_and_lift_zero_eq v.1 v.2.1 v.2.2).choose_spec
      exact Prod.ext h.1 h.2
    rw [h]
    exact (homeomorphCircleProd.symm.continuous.comp
      ((continuous_circleCover.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_fst

/-- In the coordinates, the projection is `(t, v) ↦ (exp(2πit), v)`. -/
lemma homeomorphCircleProd_proj (p : CoverSL2R) :
    homeomorphCircleProd (proj p) = (circleCover (coordinates p).1, (coordinates p).2) :=
  Prod.ext (circleCover_lift_zero p).symm rfl

/-- The covering group is homeomorphic to the Euclidean space of dimension 3. -/
theorem nonempty_homeomorph_euclideanSpace : Nonempty (CoverSL2R ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  have h : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨coordinates.trans h.toHomeomorph⟩

/-- The covering group is contractible, hence simply connected. -/
instance : ContractibleSpace CoverSL2R := coordinates.contractibleSpace

/-- The covering group is simply connected. -/
theorem simplyConnectedSpace_coverSL2R : SimplyConnectedSpace CoverSL2R := inferInstance

/-! ## The action on the line -/

/-- The action of the covering group on `ℝ` is jointly continuous. In particular the topology does
not depend on the base point `0`. -/
theorem continuous_eval : Continuous fun q : CoverSL2R × ℝ => lift q.1 q.2 := by
  let g : I × (CoverSL2R × ℝ) → ℝ := fun q => lift q.2.1 (q.1 * q.2.2)
  let f : I × (CoverSL2R × ℝ) → Circle := fun q =>
    direction (matrixAction (proj q.2.1) (unitExp (q.1 * q.2.2)))
      (matrixAction_ne_zero (det_coe_ne_zero _) (unitExp_ne_zero _))
  have hf : Continuous f := by
    refine continuous_direction ?_ _
    have h1 : ∀ i j, Continuous fun q : I × (CoverSL2R × ℝ) => (proj q.2.1) i j := fun i j =>
      (by fun_prop : Continuous fun M : SL(2, ℝ) => M i j).comp
        (continuous_proj.comp (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun q : I × (CoverSL2R × ℝ) => unitExp (q.1 * q.2.2) :=
      continuous_unitExp.comp (by fun_prop)
    have h3 : (fun q : I × (CoverSL2R × ℝ) => matrixAction (proj q.2.1) (unitExp (q.1 * q.2.2))) =
        fun q => (((proj q.2.1) 0 0 * (unitExp (q.1 * q.2.2)).re +
          (proj q.2.1) 0 1 * (unitExp (q.1 * q.2.2)).im : ℝ) : ℂ) +
          ((proj q.2.1) 1 0 * (unitExp (q.1 * q.2.2)).re +
          (proj q.2.1) 1 1 * (unitExp (q.1 * q.2.2)).im : ℝ) * Complex.I := by
      ext1 q
      apply Complex.ext <;> simp [matrixAction]
    rw [h3]
    have h4 := Complex.continuous_re.comp h2
    have h5 := Complex.continuous_im.comp h2
    exact (Complex.continuous_ofReal.comp (((h1 0 0).mul h4).add ((h1 0 1).mul h5))).add
      ((Complex.continuous_ofReal.comp (((h1 1 0).mul h4).add ((h1 1 1).mul h5))).mul
        continuous_const)
  have hg : Continuous g := by
    refine isCoveringMap_circleCover.isLocalHomeomorph.continuous_lift
      isCoveringMap_circleCover.isSeparatedMap ⟨f, hf⟩ ?_ ?_ ?_
    · ext1 q
      exact (isCircleLift_iff (det_coe_ne_zero _) _).1 (isCircleLift_lift q.2.1) _
    · have h : (fun a : CoverSL2R × ℝ => g (0, a)) = fun a => lift a.1 0 := by
        ext1 a
        change lift a.1 (((0 : I) : ℝ) * a.2) = _
        rw [Set.Icc.coe_zero, zero_mul]
      rw [h]
      exact (continuous_snd.comp continuous_pair).comp continuous_fst
    · exact fun a => (lift a.1).continuous.comp (by fun_prop)
  have h : (fun q : CoverSL2R × ℝ => lift q.1 q.2) = fun q => g (1, q) := by
    ext1 q
    change _ = lift q.1 (((1 : I) : ℝ) * q.2)
    rw [Set.Icc.coe_one, one_mul]
  rw [h]
  exact hg.comp (by fun_prop)

lemma continuous_lift_apply (t : ℝ) : Continuous fun p : CoverSL2R => lift p t :=
  continuous_eval.comp (by fun_prop : Continuous fun p : CoverSL2R => (p, t))

/-- The elements of the covering group commute with the translation `t ↦ t + 1/2`: they do up to
an integer, which is constant because the group is connected. -/
lemma lift_add_half (p : CoverSL2R) (t : ℝ) : lift p (t + 1 / 2) = lift p t + 1 / 2 := by
  have h : ∀ q : CoverSL2R, ∃ n : ℤ, lift q (t + 1 / 2) = lift q t + 1 / 2 + n := by
    intro q
    rw [← unitExp_eq_iff, unitExp_add_half]
    obtain ⟨c, hc, h1⟩ := isCircleLift_lift q t
    obtain ⟨d, hd, h2⟩ := isCircleLift_lift q (t + 1 / 2)
    rw [unitExp_add_half, matrixAction_neg, h1] at h2
    have h3 : -unitExp (lift q t) = ((c⁻¹ * d : ℝ) : ℂ) * unitExp (lift q (t + 1 / 2)) := by
      rw [Complex.ofReal_mul, mul_assoc, ← h2, ← mul_neg, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
    rw [← unitExp_add_half] at h3 ⊢
    exact (unitExp_eq_of_eq_mul (mul_pos (inv_pos.2 hc) hd) h3).symm
  choose n hn using h
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun k : ℤ => (k : ℝ)) ∘ n = fun q => lift q (t + 1 / 2) - lift q t - 1 / 2 := by
      ext q
      rw [Function.comp_apply, hn q]
      ring
    rw [this]
    exact ((continuous_lift_apply _).sub (continuous_lift_apply _)).sub continuous_const
  have h1 : n 1 = 0 := by
    have := hn 1
    rw [lift_one_apply, lift_one_apply] at this
    exact_mod_cast (by linarith : (n 1 : ℝ) = 0)
  rw [hn p, hc.isConst_of_preconnectedSpace p 1, h1, Int.cast_zero, add_zero]

/-- The elements of the covering group act on `ℝ` by increasing maps. -/
lemma strictMono_lift (p : CoverSL2R) : StrictMono (lift p) := by
  refine ((lift p).continuous.strictMono_of_inj (lift p).injective).resolve_right fun h => ?_
  have h1 := lift_add_half p 0
  have h2 : lift p (0 + 1 / 2) < lift p 0 := h (by norm_num)
  linarith

lemma lift_add_intCast (p : CoverSL2R) (t : ℝ) (n : ℤ) : lift p (t + n) = lift p t + n := by
  have h : Function.Periodic (fun s => lift p s - s) 1 := fun s => by
    have h1 := lift_add_half p s
    have h2 := lift_add_half p (s + 1 / 2)
    rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring] at h2
    change lift p (s + 1) - (s + 1) = lift p s - s
    linarith
  have h3 := h.int_mul n t
  simp only [mul_one] at h3
  linarith

/-- Convergence in the covering group is the convergence of the matrix together with the uniform
convergence of the lift. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {p : ι → CoverSL2R} {q : CoverSL2R} :
    Filter.Tendsto p l (𝓝 q) ↔ Filter.Tendsto (fun i => proj (p i)) l (𝓝 (proj q)) ∧
      TendstoUniformly (fun i t => lift (p i) t) (lift q) l := by
  constructor
  · intro h
    refine ⟨(continuous_proj.tendsto q).comp h, ?_⟩
    let c : CoverSL2R → C(ℝ, ℝ) := fun r => ⟨lift r, (lift r).continuous⟩
    have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c continuous_eval
    have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      ((hc.tendsto q).comp h) (Set.Icc 0 1) isCompact_Icc
    rw [Metric.tendstoUniformlyOn_iff] at h1
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h1 ε hε] with i hi t
    have h2 := hi (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have h3 : ∀ r : CoverSL2R, lift r t = lift r (Int.fract t) + ⌊t⌋ := fun r => by
      rw [← lift_add_intCast, Int.fract_add_floor]
    rw [h3 q, h3 (p i), dist_add_right]
    exact h2
  · rintro ⟨h1, h2⟩
    rw [nhds_induced, Filter.tendsto_comap_iff, nhds_prod_eq]
    exact h1.prodMk (h2.tendsto_at 0)

/-- The covering group is a topological group. -/
instance : IsTopologicalGroup CoverSL2R where
  continuous_mul := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · change Continuous fun q : CoverSL2R × CoverSL2R => proj (q.1 * q.2)
      simp only [map_mul]
      exact (continuous_proj.comp continuous_fst).mul (continuous_proj.comp continuous_snd)
    · exact continuous_eval.comp (continuous_fst.prodMk
        ((continuous_lift_apply 0).comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · change Continuous fun q : CoverSL2R => proj q⁻¹
      simp only [map_inv]
      exact continuous_proj.inv
    · change Continuous fun q : CoverSL2R => (lift q).symm 0
      have key : ∀ (q : CoverSL2R) (a : ℝ), (a < (lift q).symm 0 ↔ lift q a < 0) ∧
          ((lift q).symm 0 < a ↔ 0 < lift q a) := by
        intro q a
        rw [← (strictMono_lift q).lt_iff_lt, ← (strictMono_lift q).lt_iff_lt (b := a),
          Homeomorph.apply_symm_apply]
        exact ⟨Iff.rfl, Iff.rfl⟩
      rw [continuous_iff_continuousAt]
      intro q
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage (continuous_lift_apply a) |>.mem_nhds
          ((key q a).1.1 ha)] with r hr
        exact (key r a).1.2 hr
      · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage (continuous_lift_apply a) |>.mem_nhds
          ((key q a).2.1 ha)] with r hr
        exact (key r a).2.2 hr

end LeanPool.UniversalCoverSL2R
