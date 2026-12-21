/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.CameronMartin
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.AeColumn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.Transfer
import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.Localize
import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.AeHorizon
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Fin.Tuple.Sort

/-!
# DZ Proposition 3.7 from Proposition 3.8 (A-K4 node U11)

Dauvergne–Zhang (arXiv:2412.13032), §3.4, proof of Proposition 3.7. Given the stationary
agreement (22) for every finite family of slopes (`StationaryAgree μ P`), the finite-dimensional
laws of the slab `K_{0,1}` agree for a pre-landscape `μ` and the directed landscape
`dovFieldLaw P` (`tiltStepStatement`).

For `x₀ ≤ ⋯ ≤ x_{k-1}` (any `x` after sorting), take slopes `a_i = i` and the tilted inputs
`B + φⁿ` of `tiltFamily` (`S = n`, `N = (k + 2) n`). Their horizon `Rⁿ` has a law absolutely
continuous with respect to the stationary horizon (Cameron–Martin, `CameronMartin.lean`), so (22)
holds for `Rⁿ` (`Transfer.lean`): the vectors `(Rⁿ_i ◇ K_{0,1}(y_i) - Rⁿ_i(x_i))_i` have the same
law for `K ~ μ` and `K ~ dovFieldLaw P`. Almost surely they converge to `(K(x_i, 0; y_i, 1))_i`
(`tendsto_tilt_leftComp`, with the a.s. inputs of `AeHorizon.lean` and `AeColumn.lean`), so the
limit laws agree.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace KPZIdentification.DZ.Tilt

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft KPZIdentification.DZ

/-- The slab values `(K(x_i, 0; y_i, 1))_i`. -/
@[expose] def slabVec {k : ℕ} (x y : Fin k → ℝ) (K : Field) : Fin k → ℝ :=
  fun i => fieldAt K 0 1 zero_lt_one (x i) (y i)

theorem measurable_slabVec {k : ℕ} (x y : Fin k → ℝ) : Measurable (slabVec x y) :=
  measurable_pi_iff.2 fun _ => (continuous_eval_const _).measurable

/-- The statistic `(R_i ◇ K_{0,1}(y_i) - R_i(x_i))_i`. -/
@[expose] noncomputable def tiltStat {k : ℕ} (x y : Fin k → ℝ)
    (p : (Fin k → C(ℝ, ℝ)) × Field) : Fin k → ℝ :=
  fun i => leftComp (p.1 i) (fieldSlab 0 1 zero_lt_one p.2) (y i) - p.1 i (x i)

private theorem measurable_compVec {k : ℕ} (y : Fin k → ℝ) :
    Measurable fun p : (Fin k → C(ℝ, ℝ)) × Field =>
      fun i => leftComp (p.1 i) (fieldSlab 0 1 zero_lt_one p.2) (y i) :=
  measurable_pi_iff.2 fun i => by
    have hp : Measurable fun p : (Fin k → C(ℝ, ℝ)) × Field =>
        (p.1 i, fieldSlab 0 1 zero_lt_one p.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_fieldSlab 0 1 zero_lt_one).comp measurable_snd)
    exact (measurable_leftComp (y i)).comp hp

private theorem measurable_shiftVec {k : ℕ} (x : Fin k → ℝ) :
    Measurable fun q : (Fin k → C(ℝ, ℝ)) × (Fin k → ℝ) => fun i => q.2 i - q.1 i (x i) :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_snd).sub
    ((continuous_eval_const (x i)).measurable.comp ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_tiltStat {k : ℕ} (x y : Fin k → ℝ) : Measurable (tiltStat x y) :=
  (measurable_shiftVec x).comp (measurable_fst.prodMk (measurable_compVec y))

/-- The tilted horizon map `B ↦ Rⁿ = horizon (B + φⁿ)`. -/
@[expose] noncomputable def tiltHorizon {k : ℕ} (T : ℝ≥0) (x : Fin k → ℝ) (n : ℕ)
    (B : Fin k → C(ℝ, ℝ)) : Fin k → C(ℝ, ℝ) :=
  horizon (tiltFamily T (n : ℝ) (((k : ℝ) + 2) * (n : ℝ)) x B)

theorem measurable_tiltHorizon {k : ℕ} (T : ℝ≥0) (x : Fin k → ℝ) (n : ℕ) :
    Measurable (tiltHorizon T x n) :=
  (measurable_horizon k).comp (measurable_tiltFamily _ _ _ _)

/-- The slopes `a_i = i`. -/
@[expose] def unitSlopes (k : ℕ) : Fin k → ℝ := fun i => (i : ℕ)

theorem strictMono_unitSlopes (k : ℕ) : StrictMono (unitSlopes k) :=
  fun i j hij => by simp only [unitSlopes]; exact_mod_cast hij

/-- Along the tilt, the integral of a bounded continuous test function of the statistic converges
to its integral against the slab values. -/
theorem tendsto_integral_tiltStat {k : ℕ} {T : ℝ≥0} {x : Fin k → ℝ} (hx : Monotone x)
    (hxT : ∀ i, |x i| + k + 2 ≤ T) (y : Fin k → ℝ) (ρ : Measure Field) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ K ∂ρ, ∀ i, ColumnDecay (fieldColumn 0 1 zero_lt_one (y i) K))
    (h : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ v, h v ∂((((brownianFamilyLaw (unitSlopes k)).map
        (tiltHorizon T x n)).prod ρ).map (tiltStat x y))) atTop
      (𝓝 (∫ v, h v ∂(ρ.map (slabVec x y)))) := by
  set PB := brownianFamilyLaw (unitSlopes k)
  have hmapn : ∀ n : ℕ, ∫ v, h v ∂(((PB.map (tiltHorizon T x n)).prod ρ).map (tiltStat x y)) =
      ∫ p, h (tiltStat x y (tiltHorizon T x n p.1, p.2)) ∂(PB.prod ρ) := fun n => by
    rw [integral_map (measurable_tiltStat x y).aemeasurable
      h.continuous.aestronglyMeasurable]
    rw [show (PB.map (tiltHorizon T x n)).prod ρ =
        (PB.prod ρ).map (Prod.map (tiltHorizon T x n) id) by
      rw [← Measure.map_prod_map _ _ (measurable_tiltHorizon T x n) measurable_id, Measure.map_id]]
    rw [integral_map ((measurable_tiltHorizon T x n).prodMap measurable_id).aemeasurable
      (h.continuous.comp_aestronglyMeasurable
        (measurable_tiltStat x y).aestronglyMeasurable)]
    rfl
  have hlim : ∫ v, h v ∂(ρ.map (slabVec x y)) = ∫ p, h (slabVec x y p.2) ∂(PB.prod ρ) := by
    rw [integral_map (measurable_slabVec x y).aemeasurable h.continuous.aestronglyMeasurable]
    have hsnd : (PB.prod ρ).map Prod.snd = ρ := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    conv_lhs => rw [← hsnd]
    rw [integral_map measurable_snd.aemeasurable
      (h.continuous.comp_aestronglyMeasurable (measurable_slabVec x y).aestronglyMeasurable)]
  simp only [hmapn, hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun p => h.norm_coe_le_norm _) ?_
  · exact h.continuous.comp_aestronglyMeasurable
      ((measurable_tiltStat x y).comp
        ((measurable_tiltHorizon T x n).prodMap measurable_id)).aestronglyMeasurable
  · have hB := (Measure.quasiMeasurePreserving_fst (ν := ρ)).ae
      (ae_brownianFamily_slopes (unitSlopes k))
    have hK := (Measure.quasiMeasurePreserving_snd (μ := PB)).ae hρ
    filter_upwards [hB, hK] with p hpB hpK
    refine (h.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    have hSh : ∀ A : ℝ, BddAbove (range fun z =>
        fieldSlab 0 1 zero_lt_one p.2 (z, y i) + A * |z|) := fun A => (hpK i).bddAbove A
    have key := tendsto_tilt_leftComp (T := T) (B := p.1) hx hxT
      (fun j => lppGood_of_slopes (strictMono_unitSlopes k) hpB j) i hSh
    exact key

/-- **DZ Proposition 3.7 for sorted starting points.** -/
theorem map_slabVec_eq_of_monotone {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hM : MarginalFact P) {μ : FieldLaw} (hμ : IsDLLaw μ)
    (hSA : StationaryAgree μ P) {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (y : Fin k → ℝ) :
    (μ : Measure Field).map (slabVec x y) = (dovFieldLaw P : Measure Field).map (slabVec x y) := by
  set T : ℝ≥0 := ⟨∑ i, |x i| + k + 2, by positivity⟩
  have hxT : ∀ i, |x i| + k + 2 ≤ T := fun i => by
    change |x i| + k + 2 ≤ ∑ j, |x j| + k + 2
    have := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
      (Finset.mem_univ i)
    linarith
  have hlaw : ∀ n : ℕ,
      (((brownianFamilyLaw (unitSlopes k)).map (tiltHorizon T x n)).prod (μ : Measure Field)).map
          (tiltStat x y) =
        (((brownianFamilyLaw (unitSlopes k)).map (tiltHorizon T x n)).prod
          (dovFieldLaw P : Measure Field)).map (tiltStat x y) := fun n => by
    have hac : (brownianFamilyLaw (unitSlopes k)).map (tiltHorizon T x n) ≪
        horizonLaw (unitSlopes k) := by
      unfold horizonLaw tiltHorizon
      rw [show (fun B => horizon (tiltFamily T (n : ℝ) (((k : ℝ) + 2) * (n : ℝ)) x B)) =
        horizon ∘ tiltFamily T (n : ℝ) (((k : ℝ) + 2) * (n : ℝ)) x from rfl,
        ← Measure.map_map (measurable_horizon k) (measurable_tiltFamily _ _ _ _)]
      exact (brownianFamilyLaw_map_tiltFamily_ac (unitSlopes k) T _ _ x).map
        (measurable_horizon k)
    exact map_prod_comp_eq_of_absolutelyContinuous (measurable_compVec y)
      (hSA k (unitSlopes k) (strictMono_unitSlopes k) y) hac (measurable_shiftVec x)
  have hρμ : ∀ᵐ K ∂(μ : Measure Field), ∀ i, ColumnDecay (fieldColumn 0 1 zero_lt_one (y i) K) :=
    ae_all_iff.2 fun i => ae_columnDecay hμ hP hM (y i)
  have hρν : ∀ᵐ K ∂(dovFieldLaw P : Measure Field),
      ∀ i, ColumnDecay (fieldColumn 0 1 zero_lt_one (y i) K) :=
    ae_all_iff.2 fun i => ae_dov_columnDecay hP (y i)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
  have h1 := tendsto_integral_tiltStat hx hxT y (μ : Measure Field) hρμ h
  have h2 := tendsto_integral_tiltStat hx hxT y (dovFieldLaw P : Measure Field) hρν h
  simp only [hlaw] at h1
  exact tendsto_nhds_unique h1 h2

/-- **DZ Proposition 3.7 on `[0, 1]`** for all starting points, by sorting. -/
theorem slabFddAgree_of_stationaryAgree {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hM : MarginalFact P) {μ : FieldLaw} (hμ : IsDLLaw μ)
    (hSA : StationaryAgree μ P) : SlabFddAgree μ (dovFieldLaw P) 0 1 zero_lt_one := by
  intro k x y
  set σ := Tuple.sort x
  have hperm : Measurable fun (v : Fin k → ℝ) (i : Fin k) => v (σ.symm i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hcomp : (fun K : Field => fun i => fieldAt K 0 1 zero_lt_one (x i) (y i)) =
      (fun (v : Fin k → ℝ) (i : Fin k) => v (σ.symm i)) ∘ slabVec (x ∘ σ) (y ∘ σ) := by
    funext K i
    simp [slabVec]
  rw [hcomp, ← Measure.map_map hperm (measurable_slabVec _ _),
    ← Measure.map_map hperm (measurable_slabVec _ _),
    map_slabVec_eq_of_monotone hP hM hμ hSA (Tuple.monotone_sort x) (y ∘ σ)]

/-- **[U11] DZ Proposition 3.7 on `[0, 1]` from Proposition 3.8** (`TiltStepStatement`). -/
theorem tiltStepStatement : TiltStepStatement :=
  fun _ hP hM _ hμ hSA => slabFddAgree_of_stationaryAgree hP hM hμ hSA

end KPZIdentification.DZ.Tilt

end
