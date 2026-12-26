/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.SmoothSectionSobolevFamily

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for the original fiber Sobolev-zero coordinates

Public module ID: M0980.

The L² norm of a native section family with values in its original Sobolev-zero
space is exactly the finite sum of its joint coordinate L² norms. The same
native presentation, section values and chart cutoffs occur on both sides.
Only the actual joint Schwartz coordinate identities and family membership
are required; no separated expansion or replacement Hilbert norm is used.

This is the norm-comparison step from compact whole-fiber families to the
actual associated product-chart coordinates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff Topology SchwartzMap ENNReal

/-- The order-zero Bessel coordinate is the original Schwartz function in L². -/
theorem schwartzSobolevCoordinate_zero (v : 𝓢(EuclideanSpace ℝ (Fin n),
    EuclideanSpace ℂ (Fin r))) : schwartzSobolevCoordinate 0 v = v.toLp 2 := by
  simp only [schwartzSobolevCoordinate, zero_div, Real.rpow_zero,
    SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]

/-- The coordinate map from a pointwise base chart and a Euclidean fiber chart. -/
def euclideanProductCoordinates (n r : ℕ) :
    ((Fin n → ℝ) × EuclideanSpace ℝ (Fin r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + r)) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin r)))).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm

/-- Product coordinates with the standard volume on both Euclidean factors. -/
theorem measurePreserving_euclidean_product_coordinates (n r : ℕ) :
    MeasurePreserving (euclideanProductCoordinates n r)
      ((volume : Measure (Fin n → ℝ)).prod volume) volume := by
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  have he : MeasurePreserving e :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin r))).comp
      ((LinearIsometryEquiv.measurePreserving
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin r ↦ ℝ))).comp
        (LinearIsometryEquiv.measurePreserving
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm)))
  have he' : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin (n + r))))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin r)))) := he
  exact he'.symm.comp
    ((PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume))

/-- Each nonnegative coordinate is bounded by the norm of the vector they form. -/
theorem le_of_sq_eq_sum_sq {ι : Type*} [Fintype ι] (x : ℝ) (a : ι → ℝ)
    (hx : 0 ≤ x) (ha : ∀ i, 0 ≤ a i) (h : x ^ 2 = ∑ i, a i ^ 2) (i : ι) :
    a i ≤ x := by
  have hi := Finset.single_le_sum (f := fun j ↦ a j ^ 2)
    (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (ha i) hx).mp (hi.trans_eq h.symm)

/-- A finite Euclidean norm is bounded by the sum of its nonnegative coordinates. -/
theorem le_sum_of_sq_eq_sum_sq {ι : Type*} [Fintype ι] (x : ℝ) (a : ι → ℝ)
    (hx : 0 ≤ x) (ha : ∀ i, 0 ≤ a i) (h : x ^ 2 = ∑ i, a i ^ 2) :
    x ≤ ∑ i, a i :=
  (sq_le_sq₀ hx (Finset.sum_nonneg (fun i _ ↦ ha i))).mp
    (h.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ ha i)))

/-- Passing to `Lp` commutes with a measure-preserving linear change of Schwartz coordinates. -/
theorem schwartz_toLp_comp_measurePreserving
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [SecondCountableTopologyEither X V] [SecondCountableTopologyEither Y V]
    {μ : Measure X} {ν : Measure Y} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (q : X ≃L[ℝ] Y) (hq : MeasurePreserving q μ ν) (v : 𝓢(Y, V)) (p : ℝ≥0∞) :
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v).toLp p μ =
      Lp.compMeasurePreserving q hq (v.toLp p ν) := by
  by_cases hp : p = 0
  · subst p
    simp
  apply Lp.ext
  filter_upwards [(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v).coeFn_toLp hp μ,
    Lp.coeFn_compMeasurePreserving (v.toLp p ν) hq,
    hq.quasiMeasurePreserving.ae (v.coeFn_toLp hp ν)] with x hx hcomp hv
  exact hx.trans (hv.symm.trans hcomp.symm)

/-- Applying a bounded linear map to a Schwartz function gives the same pointwise map on `Lp`. -/
theorem schwartz_toLp_postcompCLM
    {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [SecondCountableTopologyEither X V] [SecondCountableTopologyEither X W]
    {μ : Measure X} [μ.HasTemperateGrowth] (R : V →L[ℂ] W) (v : 𝓢(X, V))
    (p : ℝ≥0∞) :
    (SchwartzMap.postcompCLM R v).toLp p μ = R.compLp (v.toLp p μ) := by
  by_cases hp : p = 0
  · subst p
    simp only [SchwartzMap.toLp_zero, ContinuousLinearMap.compLp, LipschitzWith.compLp_zero]
  apply Lp.ext
  filter_upwards [(SchwartzMap.postcompCLM R v).coeFn_toLp hp μ,
    R.coeFn_compLp (v.toLp p μ), v.coeFn_toLp hp μ] with x hx hcomp hv
  exact hx.trans ((congrArg R hv.symm).trans hcomp.symm)

/-- A finite reconstruction of a Schwartz function bounds its `Lp` norm. -/
theorem schwartz_norm_toLp_le_sum_of_postcomp
    {X V W ι : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [SecondCountableTopologyEither X V]
    [SecondCountableTopologyEither X W] {μ : Measure X} [μ.HasTemperateGrowth]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (column : ι → (W →L[ℂ] V))
    (g : 𝓢(X, V)) (row : ι → 𝓢(X, W))
    (h : g = ∑ i, SchwartzMap.postcompCLM (column i) (row i)) :
    ‖g.toLp p μ‖ ≤ ∑ i, ‖column i‖ * ‖(row i).toLp p μ‖ := by
  let toLp := SchwartzMap.toLpCLM (E := X) ℂ V p μ
  let component (i : ι) := (column i).compLp ((row i).toLp p μ)
  have hsum : g.toLp p μ = ∑ i, component i :=
    (congrArg toLp h).trans ((map_sum toLp
      (fun i ↦ SchwartzMap.postcompCLM (column i) (row i)) Finset.univ).trans
      (Finset.sum_congr rfl (fun i _ ↦ schwartz_toLp_postcompCLM (column i) (row i) p)))
  exact (congrArg norm hsum).trans_le ((norm_sum_le Finset.univ component).trans
    (Finset.sum_le_sum (fun i _ ↦ (column i).norm_compLp_le ((row i).toLp p μ))))

/-- A measure-preserving linear change of coordinates preserves the `Lp` norm. -/
theorem schwartz_norm_toLp_comp_measurePreserving
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [SecondCountableTopologyEither X V] [SecondCountableTopologyEither Y V]
    {μ : Measure X} {ν : Measure Y} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (q : X ≃L[ℝ] Y) (hq : MeasurePreserving q μ ν) (v : 𝓢(Y, V)) (p : ℝ≥0∞) :
    ‖(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v).toLp p μ‖ = ‖v.toLp p ν‖ :=
  (congrArg norm (schwartz_toLp_comp_measurePreserving q hq v p)).trans
    (Lp.norm_compMeasurePreserving (v.toLp p ν) hq)

/-- Taking the representative of a pointwise linear image commutes with its bounded Lp map. -/
theorem toLp_eq_compLp_of_pointwise {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {μ : Measure X} {p : ℝ≥0∞} (L : V →L[ℂ] W)
    {u : X → V} {v : X → W} (hu : MemLp u p μ) (hv : MemLp v p μ)
    (h : ∀ x, L (u x) = v x) : hv.toLp v = L.compLp (hu.toLp u) := by
  apply Lp.ext
  filter_upwards [hv.coeFn_toLp, L.coeFn_compLp (hu.toLp u), hu.coeFn_toLp] with x hx hl hu'
  exact hx.trans ((h x).symm.trans ((congrArg L hu'.symm).trans hl.symm))

/-- A measure-preserving change of variables followed by a bounded linear map on values. -/
theorem schwartz_norm_toLp_postcomp_measurePreserving
    {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [SecondCountableTopologyEither X V]
    [SecondCountableTopologyEither Y V] [SecondCountableTopologyEither X W]
    {μ : Measure X} {ν : Measure Y} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    (q : X ≃L[ℝ] Y) (hq : MeasurePreserving q μ ν) (R : V →L[ℂ] W) (v : 𝓢(Y, V))
    (p : ℝ≥0∞) :
    ‖(SchwartzMap.postcompCLM R
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v)).toLp p μ‖ ≤ ‖R‖ * ‖v.toLp p ν‖ := by
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v
  have hbase := schwartz_norm_toLp_comp_measurePreserving q hq v p
  have hpost := schwartz_toLp_postcompCLM (μ := μ) R u p
  have hnorm := R.norm_compLp_le (u.toLp p μ)
  exact (congrArg norm hpost).trans_le (hnorm.trans_eq (congrArg (‖R‖ * ·) hbase))

/-- Project one row from the original finite tensor coordinates. -/
def tensorRowProjection {a b : ℕ} (i : Fin a) :
    EuclideanSpace ℂ (Fin (a * b)) →L[ℂ] EuclideanSpace ℂ (Fin b) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 (fun j ↦ v (finProdFinEquiv (i, j)))
    map_add' v w := by ext j; rfl
    map_smul' z v := by ext j; rfl }

/-- Equality of entries identifies the projected row with its specified coordinates. -/
theorem tensorRowProjection_eq_of_entries {a b : ℕ} (i : Fin a)
    (v : EuclideanSpace ℂ (Fin (a * b))) (w : EuclideanSpace ℂ (Fin b))
    (h : ∀ j, v (finProdFinEquiv (i, j)) = w j) :
    tensorRowProjection i v = w :=
  PiLp.ext h

/-- The Schwartz row in the original Euclidean product coordinates. -/
def euclideanProductSchwartzRow {n r a b : ℕ} (i : Fin a)
    (w : 𝓢(EuclideanSpace ℝ (Fin (n + r)), EuclideanSpace ℂ (Fin (a * b)))) :
    𝓢((Fin n → ℝ) × EuclideanSpace ℝ (Fin r), EuclideanSpace ℂ (Fin b)) :=
  SchwartzMap.postcompCLM (tensorRowProjection i)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclideanProductCoordinates n r) w)

/-- Include one row into the original finite tensor coordinates, using zero off that row. -/
def tensorRowInclusion {a b : ℕ} (i : Fin a) :
    EuclideanSpace ℂ (Fin b) →L[ℂ] EuclideanSpace ℂ (Fin (a * b)) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 (fun l ↦
      if (finProdFinEquiv.symm l).1 = i then v (finProdFinEquiv.symm l).2 else 0)
    map_add' v w := by
      ext l
      simp only [WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> simp
    map_smul' z v := by
      ext l
      simp only [WithLp.ofLp_smul, Pi.smul_apply]
      split_ifs <;> simp }

private theorem schwartz_eq_sum_tensorRows {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℕ}
    (row : Fin a → EuclideanSpace ℂ (Fin (a * b)) →L[ℂ] EuclideanSpace ℂ (Fin b))
    (col : Fin a → EuclideanSpace ℂ (Fin b) →L[ℂ] EuclideanSpace ℂ (Fin (a * b)))
    (hrow : ∀ i v j, row i v j = v (finProdFinEquiv (i, j)))
    (hcol : ∀ i v l,
      col i v l = if (finProdFinEquiv.symm l).1 = i then v (finProdFinEquiv.symm l).2 else 0)
    (g : 𝓢(X, EuclideanSpace ℂ (Fin (a * b)))) :
    g = ∑ i : Fin a, SchwartzMap.postcompCLM (col i) (SchwartzMap.postcompCLM (row i) g) := by
  apply SchwartzMap.ext
  intro x
  apply PiLp.ext
  intro l
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change g x l = ∑ i : Fin a, col i (row i (g x)) l
  simp only [hcol, hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    finProdFinEquiv.apply_symm_apply]

/-- The original squared-integrable tensor coordinates are bounded by their individual rows. -/
theorem schwartz_norm_toLp_tensorRows {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [μ.HasTemperateGrowth] [ν.HasTemperateGrowth]
    {a b : ℕ} (q : X ≃L[ℝ] Y) (hq : MeasurePreserving q μ ν)
    (v : 𝓢(Y, EuclideanSpace ℂ (Fin (a * b)))) :
    ‖v.toLp 2 ν‖ ≤ ∑ i : Fin a,
      ‖tensorRowInclusion (b := b) i‖ * ‖(SchwartzMap.postcompCLM (tensorRowProjection i)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v)).toLp 2 μ‖ := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q v
  let row (i : Fin a) := SchwartzMap.postcompCLM (tensorRowProjection i) g
  have hreassemble : g = ∑ i : Fin a, SchwartzMap.postcompCLM (tensorRowInclusion i) (row i) :=
    schwartz_eq_sum_tensorRows tensorRowProjection tensorRowInclusion (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) g
  exact (schwartz_norm_toLp_comp_measurePreserving q hq v 2).symm.trans_le
    (schwartz_norm_toLp_le_sum_of_postcomp 2 tensorRowInclusion g row hreassemble)

variable {n r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [IsSmoothComplexBundle (n := n) (r := r) E]

namespace SmoothBundlePresentation


omit [T2Space M] [SecondCountableTopology M] [IsSmoothComplexBundle (n := n) (r := r) E] in
/-- The original fiber H⁰ family norm is the finite sum of its joint coordinate L² norms. -/
theorem norm_sobolevZero_family_sq {m : ℕ}
    (L : SmoothBundlePresentation (n := n) (r := r) E)
    (u : (Fin m → ℝ) → smoothSections (n := n) (r := r) E)
    (hu : MemLp (fun x ↦ L.smoothToSobolev 0 (u x)) 2 (volume : Measure (Fin m → ℝ)))
    (f : Fin L.size → 𝓢((Fin m → ℝ) × EuclideanSpace ℝ (Fin n),
      EuclideanSpace ℂ (Fin r)))
    (hf : ∀ j x y, f j (x, y) = L.localize j (u x) y) :
    letI : Measure.IsAddHaarMeasure
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
      Measure.prod.instIsAddHaarMeasure _ _
    ‖hu.toLp (fun x ↦ L.smoothToSobolev 0 (u x))‖ ^ 2 =
      ∑ j, ‖(f j).toLp 2 ((volume : Measure (Fin m → ℝ)).prod volume)‖ ^ 2 := by
  classical
  let X := Fin m → ℝ
  let Y := EuclideanSpace ℝ (Fin n)
  let W := EuclideanSpace ℂ (Fin r)
  let : Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure Y)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  -- Work with the exact L² representatives before applying Fubini to the original values.
  have hFamily : ‖hu.toLp (fun x ↦ L.smoothToSobolev 0 (u x))‖ ^ 2 =
      ∫ x : X, ‖L.smoothToSobolev 0 (u x)‖ ^ 2 := by
    let : InnerProductSpace ℝ (L.SobolevSpace 0) :=
      InnerProductSpace.rclikeToReal ℂ (L.SobolevSpace 0)
    let g := hu.toLp (fun x ↦ L.smoothToSobolev 0 (u x))
    calc
      ‖g‖ ^ 2 = inner ℝ g g := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ x : X, ‖g x‖ ^ 2 := by
        simp only [L2.inner_def, real_inner_self_eq_norm_sq]
        rfl
      _ = ∫ x : X, ‖L.smoothToSobolev 0 (u x)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hu.coeFn_toLp] with x hx
        exact congrArg (fun v ↦ ‖v‖ ^ 2) hx
  have hcoord (v : 𝓢(Y, W)) :
      ‖schwartzSobolevCoordinate 0 v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 := by
    rw [schwartzSobolevCoordinate_zero]
    rw [SchwartzMap.norm_toLp' (by simp) (by simp)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    exact integral_nonneg fun y ↦ sq_nonneg _
  have hpoint (x : X) : ‖L.smoothToSobolev 0 (u x)‖ ^ 2 =
      ∑ j, ∫ y : Y, ‖f j (x, y)‖ ^ 2 := by
    rw [L.norm_smoothToSobolev_sq]
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoord]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hf j x y).symm)
  -- Joint Schwartz coordinates have integrable squared norms, so every finite sum is legitimate.
  have hInt (j : Fin L.size) :
      Integrable (fun p : X × Y ↦ ‖f j p‖ ^ 2) ((volume : Measure X).prod volume) := by
    have h := ((f j).memLp 2 (by norm_num) ((volume : Measure X).prod volume)).norm_rpow
      (by norm_num) (by norm_num)
    exact memLp_one_iff_integrable.mp (by simpa using h)
  have hIter (j : Fin L.size) : Integrable (fun x : X ↦ ∫ y : Y, ‖f j (x, y)‖ ^ 2) :=
    (hInt j).integral_prod_left
  calc
    ‖hu.toLp (fun x ↦ L.smoothToSobolev 0 (u x))‖ ^ 2 =
        ∫ x : X, ‖L.smoothToSobolev 0 (u x)‖ ^ 2 := hFamily
    _ = ∫ x : X, ∑ j, ∫ y : Y, ‖f j (x, y)‖ ^ 2 := by
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑ j, ∫ x : X, ∫ y : Y, ‖f j (x, y)‖ ^ 2 :=
      integral_finsetSum Finset.univ (fun j _ ↦ hIter j)
    _ = ∑ j, ‖(f j).toLp 2 ((volume : Measure (Fin m → ℝ)).prod volume)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_prod _ (hInt j)]
      symm
      rw [SchwartzMap.norm_toLp' (by simp) (by simp)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      exact integral_nonneg fun x ↦ sq_nonneg _

end SmoothBundlePresentation

end AtiyahSinger
