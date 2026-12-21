/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.CollisionStop
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.ContinuousOptionalSampling
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.ProductConditionalDeterminant
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Order.Preorder.Finite

/-!
# Ordered tests for the Karlin–McGregor identity

The determinant prediction in `eq:KMGmg1` is a bounded continuous martingale.
Stopping at the first collision gives the ordered test identity in `prop:KMG`.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set

private abbrev pathPast {a b : ℝ} (u : Icc a b) : MeasurableSpace C(Icc a b, ℝ) :=
  ⨆ v : {v : Icc a b // v ≤ u},
    (borel ℝ).comap (fun X : C(Icc a b, ℝ) => X v.val)

private theorem pathPast_le {a b : ℝ} (u : Icc a b) :
    pathPast u ≤ (inferInstance : MeasurableSpace C(Icc a b, ℝ)) := by
  refine iSup_le fun v => ?_
  exact (continuous_eval_const v.val).measurable.comap_le

private theorem pathPast_mono {a b : ℝ} {u v : Icc a b} (huv : u ≤ v) :
    pathPast u ≤ pathPast v := by
  refine iSup_le fun w => ?_
  exact le_iSup_of_le ⟨w.val, w.property.trans huv⟩ le_rfl

private theorem pathPast_eval {a b : ℝ} (u v : Icc a b) (hvu : v ≤ u) :
    @Measurable _ _ (pathPast u) inferInstance (fun X : C(Icc a b, ℝ) => X v) := by
  exact measurable_iff_comap_le.mpr (le_iSup (fun w : {w : Icc a b // w ≤ u} =>
    (borel ℝ).comap (fun X : C(Icc a b, ℝ) => X w.val)) ⟨v, hvu⟩)

/-- Strict order throughout a compact time interval is a Borel path event,
as used by the stopped test in `prop:KMG`. -/
theorem measurableSet_ordered_paths {n : ℕ} {a b : ℝ} :
    MeasurableSet {X : Fin n → C(Icc a b, ℝ) |
      ∀ u : Icc a b, StrictMono (fun i => X i u)} := by
  -- A failed strict inequality is a closed event projected along compact time.
  have hclosed : IsClosed
      {p : (Fin n → C(Icc a b, ℝ)) × Icc a b |
        ∃ i j : Fin n, i < j ∧ p.1 j p.2 ≤ p.1 i p.2} := by
    simp only [ofPred_exists]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    by_cases hij : i < j
    · simp only [hij, true_and]
      exact isClosed_le (by fun_prop) (by fun_prop)
    · simp only [hij, false_and, ofPred_false]
      exact isClosed_empty
  have hp := isClosedMap_fst_of_compactSpace _ hclosed
  have hcomp : {X : Fin n → C(Icc a b, ℝ) |
      ∀ u : Icc a b, StrictMono (fun i => X i u)} =
      (Prod.fst '' {p : (Fin n → C(Icc a b, ℝ)) × Icc a b |
        ∃ i j : Fin n, i < j ∧ p.1 j p.2 ≤ p.1 i p.2})ᶜ := by
    ext X
    constructor
    · intro hX ⟨⟨Y, u⟩, ⟨i, j, hij, hle⟩, heq⟩
      change Y = X at heq
      subst Y
      exact (hX u hij).not_ge hle
    · intro hX u i j hij
      by_contra hnot
      exact hX ⟨(X, u), ⟨i, j, hij, le_of_not_gt hnot⟩, rfl⟩
  rw [hcomp]
  exact hp.measurableSet.compl

private theorem det_ordered_test {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i j, i < j → ∀ u ∈ Function.support (φ i),
      ∀ v ∈ Function.support (φ j), u < v) :
    Matrix.det (fun i j => φ j (x i)) = ∏ i, φ i (x i) := by
  classical
  -- Every nonidentity permutation has a zero factor, by the ordered supports.
  change (Matrix.of fun i j => φ j (x i)).det = _
  rw [Matrix.det_apply']
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) : ∏ i, φ i (x (σ i)) = 0 := by
    by_contra hprod
    have hnonzero (i : Fin n) : φ i (x (σ i)) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    have hmono : StrictMono σ := fun i j hij => hx.lt_iff_lt.mp
      (hφ i j hij _ (hnonzero i) _ (hnonzero j))
    exact hσ (Equiv.ext (fun i => hmono.apply_eq))
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.one_apply, Matrix.of_apply]
  · intro σ _ hσ
    simp only [Matrix.of_apply]
    rw [hzero σ hσ, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Common continuous transition predictions give the ordered survival test
identity of `prop:KMG`, by the martingale in `eq:KMGmg1`. -/
theorem karlin_mcgregor_test {n : ℕ} {a b : ℝ} (h : a < b)
    (Q : Fin n → ProbabilityMeasure C(Icc a b, ℝ))
    (y : Fin n → ℝ) (hy : StrictMono y)
    (hpin : ∀ i, ∀ᵐ X ∂(Q i).toMeasure,
      X (⟨a, le_rfl, h.le⟩ : Icc a b) = y i)
    (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i j, i < j → ∀ x ∈ Function.support (φ i),
      ∀ y ∈ Function.support (φ j), x < y)
    (g : Fin n → Icc a b → ℝ → ℝ)
    (hc : ∀ j, Continuous (fun p : Icc a b × ℝ => g j p.1 p.2))
    (hb : ∀ j, ∃ C : ℝ, ∀ u x, |g j u x| ≤ C)
    (hend : ∀ j x, g j (⟨b, h.le, le_rfl⟩ : Icc a b) x = φ j x)
    (hce : ∀ i j (u : Icc a b),
      condExp (⨆ v : {v : Icc a b // v ≤ u},
        (borel ℝ).comap (fun X : C(Icc a b, ℝ) => X v.val)) (Q i).toMeasure
        (fun X => φ j (X (⟨b, h.le, le_rfl⟩ : Icc a b))) =ᵐ[(Q i).toMeasure]
        fun X => g j u (X u)) :
    let A := {X : Fin n → C(Icc a b, ℝ) |
      ∀ u : Icc a b, StrictMono (fun i => X i u)}
    let f := A.indicator
      (fun X => ∏ i, φ i (X i (⟨b, h.le, le_rfl⟩ : Icc a b)))
    MeasurableSet A ∧ Integrable f (Measure.pi (fun i => (Q i).toMeasure)) ∧
      (∫ X, f X ∂Measure.pi (fun i => (Q i).toMeasure)) =
        Matrix.det (fun i j => g j (⟨a, le_rfl, h.le⟩ : Icc a b) (y i)) := by
  classical
  let lo : Icc a b := ⟨a, le_rfl, h.le⟩
  let hi : Icc a b := ⟨b, h.le, le_rfl⟩
  let ν := Measure.pi (fun i => (Q i).toMeasure)
  let ℱ : Filtration (Icc a b)
      (inferInstance : MeasurableSpace (Fin n → C(Icc a b, ℝ))) :=
    { seq := fun u => ⨆ i : Fin n,
        (pathPast u).comap (fun X : Fin n → C(Icc a b, ℝ) => X i)
      mono' := fun _ _ huv => iSup_mono fun _ =>
        MeasurableSpace.comap_mono (pathPast_mono huv)
      le' := fun u => iSup_mono fun _ => MeasurableSpace.comap_mono (pathPast_le u) }
  let M := fun (u : Icc a b) (X : Fin n → C(Icc a b, ℝ)) =>
    Matrix.det (fun i j => g j u (X i u))
  have hev (u v : Icc a b) (hvu : v ≤ u) :
      @Measurable _ _ (ℱ u) inferInstance
        (fun X : Fin n → C(Icc a b, ℝ) => fun i => X i v) := by
    let : MeasurableSpace (Fin n → C(Icc a b, ℝ)) := ℱ u
    exact measurable_pi_iff.mpr fun i => (pathPast_eval u v hvu).comp
      (@measurable_pi_apply (Fin n) (fun _ => C(Icc a b, ℝ)) (fun _ => pathPast u) i)
  -- Product conditioning identifies the determinant with a terminal conditional expectation.
  have hφc (j : Fin n) : Continuous (φ j) := by
    have hh := (hc j).comp ((continuous_const (y := hi)).prodMk continuous_id)
    change Continuous (fun x => g j hi x) at hh
    simpa only [hi, hend] using hh
  have hdet (u : Icc a b) :
      condExp (ℱ u) ν (fun X => Matrix.det (fun i j => φ j (X i hi))) =ᵐ[ν] M u := by
    exact (condExp_pi_det Q (fun _ => pathPast u) (fun _ => pathPast_le u)
      (fun j X => φ j (X hi)) (fun _ j X => g j u (X u))
      (fun j => ⟨(hφc j).measurable.comp (continuous_eval_const hi).measurable,
        by obtain ⟨C, hC⟩ := hb j; exact ⟨C, fun X => by rw [← hend]; exact hC hi (X hi)⟩⟩)
      (fun _ j => ⟨(hc j).measurable.comp
        (measurable_const.prodMk (pathPast_eval u u le_rfl)),
        by obtain ⟨C, hC⟩ := hb j; exact ⟨C, fun X => hC u (X u)⟩⟩)
      (fun i j => hce i j u)).2.2
  have hadapt : StronglyAdapted ℱ M := by
    intro u
    let : MeasurableSpace (Fin n → C(Icc a b, ℝ)) := ℱ u
    apply Measurable.stronglyMeasurable
    have hmatrix : @Measurable _ _ (ℱ u) inferInstance
        (fun X : Fin n → C(Icc a b, ℝ) => fun i j => g j u (X i u)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
        (hc j).measurable.comp
          (measurable_const.prodMk ((measurable_pi_apply i).comp (hev u u le_rfl)))
    exact (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp (continuous_apply i))).measurable.comp hmatrix
  have hM : Martingale M ℱ ν :=
    (martingale_condExp (fun X => Matrix.det (fun i j => φ j (X i hi))) ℱ ν).congr
      hadapt hdet
  -- The chosen determinant version is continuous on every realized path and uniformly bounded.
  have hcont (X : Fin n → C(Icc a b, ℝ)) : Continuous (fun u => M u X) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (hc j).comp (continuous_id.prodMk (X i).continuous)
  choose C hC using hb
  let K := ∑ j, |C j|
  have hbound : ∃ D : ℝ, ∀ u X, |M u X| ≤ D := by
    refine ⟨n.factorial • K ^ n, fun u X => ?_⟩
    have hk (i j : Fin n) : |g j u (X i u)| ≤ K :=
      (hC j u (X i u)).trans ((le_abs_self (C j)).trans
        (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ j)))
    simpa only [Fintype.card_fin, AbsoluteValue.abs_apply] using
      (Matrix.det_le (abv := AbsoluteValue.abs) hk)
  -- Stop at a collision, including a collision at the right endpoint.
  obtain ⟨τ, hτ, hhit, hnone⟩ := exists_capped_collision_stop h.le ℱ hev
  obtain ⟨_, hintτ, hstop⟩ := integral_at_bounded_stop ν h.le ℱ M hM hcont hbound τ hτ
  have hpins : ∀ᵐ X ∂ν, ∀ i, X i lo = y i :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
      (μ := fun i => (Q i).toMeasure) (i := i)).eventually (hpin i)
  let A := {X : Fin n → C(Icc a b, ℝ) |
    ∀ u : Icc a b, StrictMono (fun i => X i u)}
  let f := A.indicator (fun X => ∏ i, φ i (X i hi))
  have hstopped : (fun X => M (τ X) X) =ᵐ[ν] f := by
    filter_upwards [hpins] with X hX
    have hstart : StrictMono (fun i => X i lo) := by
      simpa only [hX] using hy
    by_cases hcollision : ∃ u : Icc a b, ∃ i j : Fin n, i ≠ j ∧ X i u = X j u
    · obtain ⟨i, j, hij, heq⟩ := hhit X hcollision
      have hnot : X ∉ A := by
        intro horder
        exact ((no_collision_iff_strictMono h.le X hstart).mpr horder) hcollision
      rw [show f X = 0 from indicator_of_notMem hnot _,
        show M (τ X) X = 0 from Matrix.det_zero_of_row_eq hij (by
          funext k; exact congrArg (g k (τ X)) heq)]
    · have horder := (no_collision_iff_strictMono h.le X hstart).mp hcollision
      change M (τ X) X = f X
      rw [hnone X hcollision, show f X = ∏ i, φ i (X i hi) from
        indicator_of_mem (show X ∈ A from horder) _]
      change (Matrix.of fun i j => g j hi (X i hi)).det = _
      simp only [hi, hend]
      exact det_ordered_test _ (horder hi) φ hφ
  -- The initial pins make the starting determinant constant.
  have hstart : M lo =ᵐ[ν] fun _ => Matrix.det (fun i j => g j lo (y i)) := by
    filter_upwards [hpins] with X hX
    simp only [M, hX]
  refine ⟨measurableSet_ordered_paths, hintτ.congr hstopped, ?_⟩
  calc
    (∫ X, f X ∂ν) = ∫ X, M (τ X) X ∂ν := (integral_congr_ae hstopped).symm
    _ = ∫ X, M lo X ∂ν := hstop.symm
    _ = Matrix.det (fun i j => g j lo (y i)) := by
      rw [integral_congr_ae hstart, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end PathLaws
