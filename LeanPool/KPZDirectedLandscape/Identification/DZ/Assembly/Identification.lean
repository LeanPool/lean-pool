/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.GridComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Existence.IncrementIndependent
import LeanPool.KPZDirectedLandscape.Identification.Existence.MetricComposition
import LeanPool.KPZDirectedLandscape.Identification.Independence.TouchingSlices
import LeanPool.KPZDirectedLandscape.Identification.Transport.OrthantLaw
import Mathlib.Probability.Independence.Basic

/-!
# The final identification (A-K4 node U12)

Dauvergne–Zhang (arXiv:2412.13032, §3.2, first paragraph): by the metric composition law and
independence of increments, to identify a law it suffices that its two-time slabs have the
same laws as the directed landscape's. Here:

* `eq_of_slab_law_eq`: two field laws with `incrementIndependent` and `metricComposition`
  whose slabs `K_{s,t}` have the same laws for all `s < t` are equal. On a finite time grid the
  adjacent slabs are independent (touching independence) with equal laws, and every field value
  on the grid is a measurable function of them (`ae_fieldAt_eq_gridComp`); finitely many
  values of a field always lie on one grid.
* `map_fieldSlab_eq_of_slabFddAgree`: DZ Proposition 3.7 (equal finite-dimensional laws of a
  slab) gives equal slab laws.
* `uniqueness_of_slabFddAgree`: a law satisfying `IsDLLaw` whose slabs have the
  finite-dimensional laws of the transported DOV landscape is the transported DOV law.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL.Draft

/-- Adjacent cells of a strictly increasing grid have disjoint interiors. -/
theorem pairwise_disjoint_Ioo_grid {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) :
    Pairwise fun i j : Fin (n - 1) =>
      Disjoint (Ioo (t ⟨i, by omega⟩) (t ⟨i + 1, by omega⟩))
        (Ioo (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩)) := by
  intro i j hij
  rw [Ioo_disjoint_Ioo]
  rcases lt_or_gt_of_ne hij with h | h
  · have : t ⟨i + 1, by omega⟩ ≤ t ⟨j, by omega⟩ :=
      ht.monotone (Fin.mk_le_mk.mpr (Fin.lt_def.mp h))
    exact (min_le_left _ _).trans (this.trans (le_max_right _ _))
  · have : t ⟨j + 1, by omega⟩ ≤ t ⟨i, by omega⟩ :=
      ht.monotone (Fin.mk_le_mk.mpr (Fin.lt_def.mp h))
    exact (min_le_right _ _).trans (this.trans (le_max_left _ _))

/-- The adjacent slabs of a grid have the same joint law under two laws with independent
increments and equal slab laws. -/
theorem map_gridSlabs_eq {μ ν : FieldLaw} (hμ : incrementIndependent μ)
    (hν : incrementIndependent ν)
    (hslab : ∀ s t (hst : s < t),
      (μ : Measure Field).map (fieldSlab s t hst) = (ν : Measure Field).map (fieldSlab s t hst))
    {n : ℕ} (t : Fin n → ℝ) (ht : StrictMono t) :
    (μ : Measure Field).map (gridSlabs t ht) = (ν : Measure Field).map (gridSlabs t ht) := by
  have hlt : ∀ j : Fin (n - 1), t ⟨j, by omega⟩ < t ⟨j + 1, by omega⟩ :=
    fun j => ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hind (ρ : FieldLaw) (hρ : incrementIndependent ρ) :
      iIndepFun (fun j K => gridSlabs t ht K j) (ρ : Measure Field) :=
    Independence.iIndepFun_slice_of_disjoint_Ioo hρ (n - 1) _ _ hlt
      (pairwise_disjoint_Ioo_grid ht)
  have hmeas : ∀ j : Fin (n - 1), AEMeasurable (fun K => gridSlabs t ht K j) (μ : Measure Field) :=
    fun j => (measurable_fieldSlab _ _ _).aemeasurable
  have hmeas' : ∀ j : Fin (n - 1), AEMeasurable (fun K => gridSlabs t ht K j) (ν : Measure Field) :=
    fun j => (measurable_fieldSlab _ _ _).aemeasurable
  change (μ : Measure Field).map (fun K j => gridSlabs t ht K j) =
    (ν : Measure Field).map (fun K j => gridSlabs t ht K j)
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp (hind μ hμ),
    (iIndepFun_iff_map_fun_eq_pi_map hmeas').mp (hind ν hν)]
  congr 1
  funext j
  exact hslab _ _ _

/-- **U12, abstract form.** Two field laws with independent increments and the metric
composition law whose two-time slabs have the same laws are equal. -/
theorem eq_of_slab_law_eq {μ ν : FieldLaw} (hμi : incrementIndependent μ)
    (hμc : metricComposition μ) (hνi : incrementIndependent ν) (hνc : metricComposition ν)
    (hslab : ∀ s t (hst : s < t),
      (μ : Measure Field).map (fieldSlab s t hst) = (ν : Measure Field).map (fieldSlab s t hst)) :
    μ = ν := by
  classical
  refine fieldLaw_eq_of_cdf_eq (D := univ) dense_univ fun m a b => ?_
  set pts : Fin m → R4up := fun i => (a i : R4up)
  set times : Finset ℝ := Finset.univ.image (fun i => (pts i).val.2.1) ∪
    Finset.univ.image (fun i => (pts i).val.2.2.2)
  set tg : Fin times.card ↪o ℝ := times.orderEmbOfFin rfl
  have hrange : range tg = (times : Set ℝ) := Finset.range_orderEmbOfFin _ _
  have hex (v : ℝ) (hv : v ∈ times) : ∃ p, tg p = v := by
    have : v ∈ range tg := by rw [hrange]; exact hv
    exact this
  choose p hp using fun i => hex (pts i).val.2.1 (by simp [times])
  choose q hq using fun i => hex (pts i).val.2.2.2 (by simp [times])
  have hpq : ∀ i, p i < q i := fun i =>
    tg.strictMono.lt_iff_lt.mp (by rw [hp, hq]; exact (pts i).property)
  set Ψ : (Fin (times.card - 1) → C(ℝ × ℝ, ℝ)) → Fin m → ℝ := fun S i =>
    gridComp S (p i) (q i - p i - 1) (pts i).val.1 (pts i).val.2.2.1
  have hΨ : Measurable Ψ := Measurable.of_eval fun i => measurable_gridComp _ _ _ _
  have hset : MeasurableSet {S | ∀ i, Ψ S i ≤ b i} := by
    have : {S | ∀ i, Ψ S i ≤ b i} = ⋂ i, {S | Ψ S i ≤ b i} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).comp hΨ) measurable_const
  have hae (ρ : FieldLaw) (hρ : metricComposition ρ) :
      {K : Field | ∀ i, K (pts i) ≤ b i} =ᵐ[(ρ : Measure Field)]
        gridSlabs tg tg.strictMono ⁻¹' {S | ∀ i, Ψ S i ≤ b i} := by
    filter_upwards [ae_fieldAt_eq_gridComp tg tg.strictMono hρ] with K hK
    have hval : ∀ i, K (pts i) = Ψ (gridSlabs tg tg.strictMono K) i := fun i => by
      exact (fieldAt_congr (hp i).symm (hq i).symm (pts i).property _ _ _).trans
        (hK (p i) (q i) (hpq i) _ _)
    change (∀ i, K (pts i) ≤ b i) ↔ ∀ i, Ψ (gridSlabs tg tg.strictMono K) i ≤ b i
    simp only [hval]
  change (μ : Measure Field).real {K | ∀ i, K (pts i) ≤ b i} =
    (ν : Measure Field).real {K | ∀ i, K (pts i) ≤ b i}
  rw [measureReal_congr (hae μ hμc), measureReal_congr (hae ν hνc),
    ← map_measureReal_apply (measurable_gridSlabs _ _) hset,
    ← map_measureReal_apply (measurable_gridSlabs _ _) hset,
    map_gridSlabs_eq hμi hνi hslab tg tg.strictMono]

/-- DZ Proposition 3.7's conclusion on the slab `(s, t)`: the finite-dimensional laws of the
slab agree. -/
@[expose] def SlabFddAgree (μ ν : FieldLaw) (s t : ℝ) (hst : s < t) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → ℝ),
    (μ : Measure Field).map (fun K i => fieldAt K s t hst (x i) (y i)) =
      (ν : Measure Field).map (fun K i => fieldAt K s t hst (x i) (y i))

/-- Equal finite-dimensional laws of a slab give equal slab laws. -/
theorem map_fieldSlab_eq_of_slabFddAgree {μ ν : FieldLaw} {s t : ℝ} {hst : s < t}
    (h : SlabFddAgree μ ν s t hst) :
    (μ : Measure Field).map (fieldSlab s t hst) = (ν : Measure Field).map (fieldSlab s t hst) := by
  have hF := measurable_fieldSlab s t hst
  have hlaw : μ.map (fieldSlab s t hst) = ν.map (fieldSlab s t hst) := by
    refine fieldLaw_eq_of_cdf_eq_on_dense (D := univ) dense_univ fun m a b => ?_
    simp only [ProbabilityMeasure.toMeasure_map]
    have hpre : MeasurableSet {f : C(ℝ × ℝ, ℝ) | ∀ i, f (a i) ≤ b i} := by
      have : {f : C(ℝ × ℝ, ℝ) | ∀ i, f (a i) ≤ b i} = ⋂ i, {f | f (a i) ≤ b i} := by
        ext; simp
      rw [this]
      exact (isClosed_iInter fun i =>
        isClosed_le (continuous_eval_const _) continuous_const).measurableSet
    have hvec (k : ℕ) (x y : Fin k → ℝ) :
        Measurable fun K : Field => fun i => fieldAt K s t hst (x i) (y i) :=
      Measurable.of_eval fun i => (continuous_eval_const _).measurable
    have key := congrArg (fun ρ : Measure (Fin m → ℝ) => ρ.real (Iic b))
      (h m (fun i => (a i : ℝ × ℝ).1) (fun i => (a i : ℝ × ℝ).2))
    rw [map_measureReal_apply (hvec _ _ _) measurableSet_Iic,
      map_measureReal_apply (hvec _ _ _) measurableSet_Iic] at key
    rw [map_measureReal_apply hF hpre, map_measureReal_apply hF hpre]
    convert key using 2 <;> ext K <;> simp [Pi.le_def, fieldSlab_apply]
  simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hlaw

/-- **U12.** A law satisfying `IsDLLaw` whose slabs all have the finite-dimensional laws of the
transported Dauvergne–Ortmann–Virág landscape (DZ Proposition 3.7 on every slab) is the
transported DOV law. -/
theorem uniqueness_of_slabFddAgree {μ : FieldLaw} (hμ : IsDLLaw μ)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (h : ∀ s t (hst : s < t), SlabFddAgree μ (dovFieldLaw P) s t hst) :
    μ = dovFieldLaw P :=
  eq_of_slab_law_eq hμ.1 hμ.2.1 (Existence.increment_independent_dovFieldLaw P hP)
    (Existence.metric_composition_dovFieldLaw P hP) fun s t hst =>
      map_fieldSlab_eq_of_slabFddAgree (h s t hst)

end KPZIdentification.DZ

end
