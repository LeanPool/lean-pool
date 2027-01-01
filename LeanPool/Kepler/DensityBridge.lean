/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Bridge from the Flyspeck counting formulation of the Kepler conjecture
  (`Kepler.Statement.the_kepler_conjecture` / `Kepler.the_kepler_conjecture_e2e`)
  to BOTH:
    1. The `SAIR Mathathon P15 / Sphere-Packing-Lean` (`ℝ≥0∞`) formulation
       (`SpherePackingBridge.SpherePackingConstant 3 = ENNReal.ofReal (π / √18)`), and
    2. The `lean-eval` (`ℝ`) formulation
       (`LeanEvalBridge.Δ 3 = π / √18`).

  Also proves the unconditional FCC lattice lower bound (`≥ π / √18`) in both
  formulations using an elementary brick-covering argument (no `ZLattice` or
  `FundamentalDomain` overhead).

  All theorems in this file are pure Standard Three (`propext`,
  `Classical.choice`, `Quot.sound`) — zero `sorry`, zero `axiom`, zero
  `native_decide`.
-/
module

public import LeanPool.Kepler.Statement
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# Counting bounds and volumetric packing density

This module transfers the counting bound to volume fractions in expanding balls
and proves the matching lower bound with a face-centered cubic packing.

The definitions in `LeanEvalBridge` follow Kim Morrison's benchmark formulation
in `LeanEval/Geometry/KeplerConjecture.lean` (Apache-2.0, leanprover/lean-eval
pull request 351). The `SpherePackingBridge` definitions follow
`SpherePacking/Basic/SpherePacking.lean` from Sphere-Packing-Lean by Sidharth
Hariharan and Gareth Ma (Apache-2.0, copyright 2024 Sidharth Hariharan).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped Pointwise

/-! ### 1. Exact `SAIR Mathathon P15 / Sphere-Packing-Lean` (`ℝ≥0∞`) definitions -/

namespace SpherePackingBridge

/-- A Euclidean packing represented by its centers and a positive separation. -/
structure SpherePacking (d : ℕ) where
  /-- Centers of the packed balls. -/
  centers : Set (EuclideanSpace ℝ (Fin d))
  /-- Minimum distance between distinct centers. -/
  separation : ℝ
  separation_pos : 0 < separation := by positivity
  centers_dist : Pairwise (separation ≤ dist · · : centers → centers → Prop)

/-- Union of open balls of radius half the prescribed separation. -/
noncomputable abbrev SpherePacking.balls {d : ℕ} (S : SpherePacking d) : Set (EuclideanSpace ℝ (Fin
  d)) :=
  ⋃ x : S.centers, Metric.ball (x : EuclideanSpace ℝ (Fin d)) (S.separation / 2)

/-- Fraction of the radius-`R` ball covered by the packing, in extended reals. -/
noncomputable def SpherePacking.finiteDensity {d : ℕ} (S : SpherePacking d) (R : ℝ) : ENNReal :=
  MeasureTheory.volume (S.balls ∩ Metric.ball 0 R) /
    (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))

/-- Limit superior of the covered volume fraction as the sample radius tends to infinity. -/
noncomputable def SpherePacking.density {d : ℕ} (S : SpherePacking d) : ENNReal :=
  Filter.limsup S.finiteDensity Filter.atTop

/-- Supremum of packing densities in the given dimension. -/
noncomputable def SpherePackingConstant (d : ℕ) : ENNReal :=
  ⨆ S : SpherePacking d, S.density

end SpherePackingBridge

/-! ### 2. Exact `lean-eval` (`ℝ`) definitions -/

namespace LeanEvalBridge

/-- Euclidean space of the specified dimension. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pairwise disjointness of the open unit balls about the given centers. -/
def IsPacking {d : ℕ} (X : Set (E d)) : Prop :=
  X.Pairwise (fun x y => Disjoint (Metric.ball x 1) (Metric.ball y 1))

/-- Real volume fraction of the sample ball covered by the unit-ball packing. -/
noncomputable def coveredFraction {d : ℕ} (X : Set (E d)) (R : ℝ) : ℝ :=
  (MeasureTheory.volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : E d) R)).toReal /
    (MeasureTheory.volume (Metric.ball (0 : E d) R)).toReal

/-- Limit superior of the covered volume fraction as the sample radius tends to infinity. -/
noncomputable def density {d : ℕ} (X : Set (E d)) : ℝ :=
  Filter.limsup (coveredFraction X) Filter.atTop

/-- Supremum of real asymptotic densities of unit-ball packings. -/
noncomputable def Δ (d : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ X : Set (E d), IsPacking X ∧ density X = δ}

end LeanEvalBridge

/-! ### 3. Counting formulation and bridge proofs -/

namespace Kepler.DensityBridge

open SpherePackingBridge LeanEvalBridge

/-- Flyspeck counting formulation of the Kepler conjecture, definitionally equal
    to the type of `Kepler.Statement.the_kepler_conjecture` and
    `Kepler.the_kepler_conjecture_e2e`. -/
def CountingKepler : Prop :=
  ∀ V : Set Kepler.Space3, Kepler.Packing V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
        Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2

/-! #### 3.1 Packing equivalences -/

lemma disjoint_ball_one_iff_two_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Disjoint (Metric.ball x 1) (Metric.ball y 1) ↔ 2 ≤ dist x y := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x + y)
    have hmx : m ∈ Metric.ball x 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : m - x = (1 / 2 : ℝ) • (y - x) := by
        dsimp [m]
        rw [smul_add, smul_sub]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          ← dist_eq_norm, dist_comm]
      linarith
    have hmy : m ∈ Metric.ball y 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : m - y = (1 / 2 : ℝ) • (x - y) := by
        dsimp [m]
        rw [smul_add, smul_sub]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj hmx hmy
  · intro hdist
    rw [Set.disjoint_left]
    intro w hwx hwy
    rw [Metric.mem_ball] at hwx hwy
    have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
    rw [dist_comm x w] at htri
    linarith

theorem isPacking_iff_packing (X : Set Kepler.Space3) :
    LeanEvalBridge.IsPacking X ↔ Kepler.Packing X := by
  constructor
  · intro hX u hu v hv hlt
    by_contra hne
    have hdisj := hX hu hv hne
    have hge := (disjoint_ball_one_iff_two_le_dist u v).mp hdisj
    linarith
  · intro hX u hu v hv hne
    exact (disjoint_ball_one_iff_two_le_dist u v).mpr (hX.dist_ge_two hu hv hne)

lemma packing_of_spherePacking_sep_two (S : SpherePacking 3) (hsep : S.separation = 2) :
    Kepler.Packing S.centers := by
  intro u hu v hv hlt
  by_contra hne
  have hne' : (⟨u, hu⟩ : S.centers) ≠ ⟨v, hv⟩ := fun h => hne (congrArg Subtype.val h)
  have hge : S.separation ≤ dist (⟨u, hu⟩ : S.centers) ⟨v, hv⟩ := S.centers_dist hne'
  rw [Subtype.dist_eq] at hge
  linarith

/-- Convert the distance-two packing convention to a separated-center packing. -/
def packingToSpherePacking (X : Set Kepler.Space3) (hX : Kepler.Packing X) :
    SpherePacking 3 where
  centers := X
  separation := 2
  separation_pos := by norm_num
  centers_dist := fun u v hne => by
    dsimp only
    rw [Subtype.dist_eq]
    exact hX.dist_ge_two u.property v.property (fun h => hne (Subtype.ext h))

lemma packingToSpherePacking_balls (X : Set Kepler.Space3) (hX : Kepler.Packing X) :
    (packingToSpherePacking X hX).balls = ⋃ x ∈ X, Metric.ball x 1 := by
  ext w
  simp [SpherePacking.balls, packingToSpherePacking]

/-! #### 3.2 Scaling invariance for `SpherePacking 3` -/

/-- Rescale a positive-separation packing to separation two. -/
noncomputable def rescaleSpherePacking (S : SpherePacking 3) : SpherePacking 3 where
  centers := ((2 / S.separation) • ·) '' S.centers
  separation := 2
  separation_pos := by norm_num
  centers_dist := by
    intro u v hne
    rw [Subtype.dist_eq]
    rcases u.property with ⟨x, hx, hxu⟩
    rcases v.property with ⟨y, hy, hyv⟩
    have hxy : x ≠ y := by
      intro h
      apply hne
      apply Subtype.ext
      rw [← hxu, ← hyv, h]
    have hsep : S.separation ≤ dist (⟨x, hx⟩ : S.centers) ⟨y, hy⟩ :=
      S.centers_dist (show (⟨x, hx⟩ : S.centers) ≠ ⟨y, hy⟩ from
        fun h => hxy (congrArg Subtype.val h))
    rw [Subtype.dist_eq] at hsep
    have hc : 0 < 2 / S.separation := div_pos (by norm_num) S.separation_pos
    rw [← hxu, ← hyv, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    calc (2 : ℝ) = (2 / S.separation) * S.separation := by
            field_simp [S.separation_pos.ne']
      _ ≤ (2 / S.separation) * dist x y := mul_le_mul_of_nonneg_left hsep hc.le

lemma rescaleSpherePacking_balls (S : SpherePacking 3) :
    (rescaleSpherePacking S).balls = (2 / S.separation) • S.balls := by
  have hsep : 0 < S.separation := S.separation_pos
  have hc : 0 < 2 / S.separation := div_pos (by norm_num) hsep
  ext w
  constructor
  · intro hw
    simp only [SpherePacking.balls, rescaleSpherePacking, Set.mem_iUnion, Subtype.exists] at hw
    rcases hw with ⟨x', ⟨x, hx, rfl⟩, hwx⟩
    rw [Metric.mem_ball] at hwx
    refine ⟨(2 / S.separation)⁻¹ • w, ?_, smul_inv_smul₀ hc.ne' w⟩
    simp only [SpherePacking.balls, Set.mem_iUnion, Subtype.exists]
    refine ⟨x, hx, ?_⟩
    rw [Metric.mem_ball]
    have hscale : dist w ((2 / S.separation) • x) =
        (2 / S.separation) * dist ((2 / S.separation)⁻¹ • w) x := by
      have h1 : w = (2 / S.separation) • ((2 / S.separation)⁻¹ • w) :=
        (smul_inv_smul₀ hc.ne' w).symm
      conv_lhs => rw [h1]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    rw [hscale] at hwx
    have hmul : (2 / S.separation) * dist ((2 / S.separation)⁻¹ • w) x <
        (2 / S.separation) * (S.separation / 2) := by
      have hprod : (2 / S.separation) * (S.separation / 2) = 1 := by
        field_simp [hsep.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul hc.le
  · intro hw
    rcases hw with ⟨y, hy, rfl⟩
    simp only [SpherePacking.balls, Set.mem_iUnion, Subtype.exists] at hy
    rcases hy with ⟨x, hx, hyx⟩
    rw [Metric.mem_ball] at hyx
    simp only [SpherePacking.balls, rescaleSpherePacking, Set.mem_iUnion, Subtype.exists]
    refine ⟨(2 / S.separation) • x, ⟨x, hx, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    have hprod : (2 / S.separation) * (S.separation / 2) = 1 := by
      field_simp [hsep.ne']
    have hlt : (2 / S.separation) * dist y x < (2 / S.separation) * (S.separation / 2) :=
      mul_lt_mul_of_pos_left hyx hc
    linarith

lemma smul_ball_zero {c : ℝ} (hc : 0 < c) (R : ℝ) :
    Metric.ball (0 : Kepler.Space3) (c * R) = c • Metric.ball (0 : Kepler.Space3) R := by
  ext w
  constructor
  · intro hw
    rw [Metric.mem_ball] at hw
    refine ⟨c⁻¹ • w, ?_, smul_inv_smul₀ hc.ne' w⟩
    rw [Metric.mem_ball]
    have h1 : dist w 0 = c * dist (c⁻¹ • w) 0 := by
      have hw' : w = c • (c⁻¹ • w) := (smul_inv_smul₀ hc.ne' w).symm
      conv_lhs => rw [hw', ← smul_zero c]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    rw [h1] at hw
    exact lt_of_mul_lt_mul_left hw hc.le
  · intro hw
    rcases hw with ⟨y, hy, rfl⟩
    rw [Metric.mem_ball] at hy ⊢
    rw [← smul_zero c, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left hy hc

lemma rescaleSpherePacking_finiteDensity (S : SpherePacking 3) (R : ℝ) :
    (rescaleSpherePacking S).finiteDensity ((2 / S.separation) * R) = S.finiteDensity R := by
  have hc : 0 < 2 / S.separation := div_pos (by norm_num) S.separation_pos
  unfold SpherePacking.finiteDensity
  rw [rescaleSpherePacking_balls, smul_ball_zero hc R, ← Set.smul_set_inter₀ hc.ne']
  rw [Measure.addHaar_smul_of_nonneg volume hc.le, Measure.addHaar_smul_of_nonneg volume hc.le]
  have hk0 : ENNReal.ofReal ((2 / S.separation) ^ Module.finrank ℝ Kepler.Space3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
  have hkt : ENNReal.ofReal ((2 / S.separation) ^ Module.finrank ℝ Kepler.Space3) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  exact ENNReal.mul_div_mul_left _ _ hk0 hkt

lemma map_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.map (fun R : ℝ => c * R) Filter.atTop = Filter.atTop := by
  refine le_antisymm ?_ ?_
  · exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨b / c, fun x hx => by
      have := mul_le_mul_of_nonneg_left hx hc.le
      rwa [mul_div_cancel₀ b hc.ne'] at this⟩
  · intro s hs
    rw [Filter.mem_map] at hs
    rw [Filter.mem_atTop_sets] at hs ⊢
    rcases hs with ⟨a, ha⟩
    refine ⟨c * a, fun y hy => ?_⟩
    have h1 : a ≤ c⁻¹ * y := by
      have := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)
      rwa [inv_mul_cancel_left₀ hc.ne'] at this
    have := ha (c⁻¹ * y) h1
    simpa [Set.mem_preimage, mul_inv_cancel_left₀ hc.ne'] using this

theorem rescaleSpherePacking_density (S : SpherePacking 3) :
    (rescaleSpherePacking S).density = S.density := by
  have hc : 0 < 2 / S.separation := div_pos (by norm_num) S.separation_pos
  unfold SpherePacking.density
  have hcomp : S.finiteDensity =
      (rescaleSpherePacking S).finiteDensity ∘ (fun R => (2 / S.separation) * R) :=
    funext fun R => (rescaleSpherePacking_finiteDensity S R).symm
  rw [hcomp, Filter.limsup_comp, map_const_mul_atTop hc]

/-! #### 3.3 Upper bound from `CountingKepler` -/

lemma tendsto_upper_bound_ratio (c : ℝ) :
    Tendsto
      (fun R : ℝ => (Real.pi * (R + 1) ^ 3 / Real.sqrt 18 + c * (R + 1) ^ 2) / R ^ 3)
      Filter.atTop
      (𝓝 (Real.pi / Real.sqrt 18)) := by
  have hinv : Tendsto (fun R : ℝ => R⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have h1 : Tendsto (fun R : ℝ => (1 : ℝ) + R⁻¹) Filter.atTop (𝓝 ((1 : ℝ) + 0)) :=
    tendsto_const_nhds.add hinv
  have hmain : Tendsto
      (fun R : ℝ => (Real.pi / Real.sqrt 18) * (1 + R⁻¹) ^ 3 + c * (1 + R⁻¹) ^ 2 * R⁻¹)
      Filter.atTop
      (𝓝 ((Real.pi / Real.sqrt 18) * (1 + 0) ^ 3 + c * (1 + 0) ^ 2 * 0)) := by
    exact (tendsto_const_nhds.mul (h1.pow 3)).add ((tendsto_const_nhds.mul (h1.pow 2)).mul hinv)
  have hlim : (Real.pi / Real.sqrt 18) * ((1 : ℝ) + 0) ^ 3 + c * ((1 : ℝ) + 0) ^ 2 * 0 =
      Real.pi / Real.sqrt 18 := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0]

theorem spherePacking_density_le_of_counting (hK : CountingKepler) (S : SpherePacking 3) :
    S.density ≤ ENNReal.ofReal (Real.pi / Real.sqrt 18) := by
  rw [← rescaleSpherePacking_density S]
  set S' := rescaleSpherePacking S
  have hsep : S'.separation = 2 := rfl
  have hP : Kepler.Packing S'.centers := packing_of_spherePacking_sep_two S' hsep
  obtain ⟨c, hc⟩ := hK S'.centers hP
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      S'.finiteDensity R ≤
        ENNReal.ofReal ((Real.pi * (R + 1) ^ 3 / Real.sqrt 18 + c * (R + 1) ^ 2) / R ^ 3) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hR1 : 1 ≤ R + 1 := by linarith
    have hcount := hc (R + 1) hR1
    have hfin : (S'.centers ∩ Metric.ball 0 (R + 1)).Finite := hP.finite_inter_ball (R + 1)
    have hsub : S'.balls ∩ Metric.ball 0 R ⊆ ⋃ x ∈ hfin.toFinset, Metric.ball x 1 := by
      intro w hw
      rcases hw with ⟨hwb, hwr⟩
      simp only [SpherePacking.balls, Set.mem_iUnion, Subtype.exists] at hwb
      rcases hwb with ⟨x, hx, hwx⟩
      rw [hsep, show (2 : ℝ) / 2 = 1 by norm_num] at hwx
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨x, ?_, hwx⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨hx, ?_⟩
      rw [Metric.mem_ball] at hwx hwr ⊢
      calc dist x 0 ≤ dist x w + dist w 0 := dist_triangle x w 0
        _ = dist w x + dist w 0 := by rw [dist_comm]
        _ < 1 + R := by linarith
        _ = R + 1 := by ring
    have hvol_le : volume (S'.balls ∩ Metric.ball 0 R) ≤
        ENNReal.ofReal ((S'.centers ∩ Metric.ball 0 (R + 1)).ncard : ℝ) *
          ENNReal.ofReal (Real.pi * 4 / 3) := by
      calc volume (S'.balls ∩ Metric.ball 0 R)
          ≤ volume (⋃ x ∈ hfin.toFinset, Metric.ball x 1) := measure_mono hsub
        _ ≤ ∑ x ∈ hfin.toFinset, volume (Metric.ball x 1) := measure_biUnion_finset_le _ _
        _ = ∑ _x ∈ hfin.toFinset, ENNReal.ofReal (Real.pi * 4 / 3) := by
            simp [EuclideanSpace.volume_ball_fin_three]
        _ = (hfin.toFinset.card : ENNReal) * ENNReal.ofReal (Real.pi * 4 / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((S'.centers ∩ Metric.ball 0 (R + 1)).ncard : ℝ) *
              ENNReal.ofReal (Real.pi * 4 / 3) := by
            rw [Set.ncard_eq_toFinset_card _ hfin, ENNReal.ofReal_natCast]
    have hball_vol : volume (Metric.ball (0 : Kepler.Space3) R) =
        ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := by
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_pow hR0.le]
    have hpi0 : ENNReal.ofReal (Real.pi * 4 / 3) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hpit : ENNReal.ofReal (Real.pi * 4 / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold SpherePacking.finiteDensity
    calc volume (S'.balls ∩ Metric.ball 0 R) / volume (Metric.ball (0 : Kepler.Space3) R)
        ≤ (ENNReal.ofReal ((S'.centers ∩ Metric.ball 0 (R + 1)).ncard : ℝ) *
            ENNReal.ofReal (Real.pi * 4 / 3)) /
          (ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3)) := by
          rw [hball_vol]
          exact ENNReal.div_le_div_right hvol_le _
      _ = ENNReal.ofReal ((S'.centers ∩ Metric.ball 0 (R + 1)).ncard : ℝ) /
            ENNReal.ofReal (R ^ 3) :=
          ENNReal.mul_div_mul_right _ _ hpi0 hpit
      _ = ENNReal.ofReal (((S'.centers ∩ Metric.ball 0 (R + 1)).ncard : ℝ) / R ^ 3) :=
          (ENNReal.ofReal_div_of_pos (pow_pos hR0 3)).symm
      _ ≤ ENNReal.ofReal ((Real.pi * (R + 1) ^ 3 / Real.sqrt 18 + c * (R + 1) ^ 2) / R ^ 3) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hcount (pow_nonneg hR0.le 3))
  have htend : Tendsto
      (fun R : ℝ =>
        ENNReal.ofReal ((Real.pi * (R + 1) ^ 3 / Real.sqrt 18 + c * (R + 1) ^ 2) / R ^ 3))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.pi / Real.sqrt 18))) :=
    ENNReal.tendsto_ofReal (tendsto_upper_bound_ratio c)
  calc S'.density
      ≤ Filter.limsup
          (fun R : ℝ =>
            ENNReal.ofReal ((Real.pi * (R + 1) ^ 3 / Real.sqrt 18 + c * (R + 1) ^ 2) / R ^ 3))
          Filter.atTop := Filter.limsup_le_limsup hbound
    _ = ENNReal.ofReal (Real.pi / Real.sqrt 18) := htend.limsup_eq

theorem spherePackingConstant_three_le (hK : CountingKepler) :
    SpherePackingConstant 3 ≤ ENNReal.ofReal (Real.pi / Real.sqrt 18) :=
  iSup_le (spherePacking_density_le_of_counting hK)

/-! #### 3.4 Unconditional FCC lattice lower bound via brick covering -/

/-- The lattice point `(√2 a, √2 b, √2 c)` in `ℝ³`. -/
noncomputable def fccPoint (a b c : ℤ) : Kepler.Space3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => Real.sqrt 2 * (a : ℝ)
    | ⟨1, _⟩ => Real.sqrt 2 * (b : ℝ)
    | ⟨2, _⟩ => Real.sqrt 2 * (c : ℝ))

/-- The FCC sphere-packing centers: `√2 · {(a, b, c) ∈ ℤ³ | 2 ∣ (a + b + c)}`. -/
def fccCenters : Set Kepler.Space3 :=
  { x : Kepler.Space3 | ∃ a b c : ℤ, Even (a + b + c) ∧ x = fccPoint a b c }

lemma dist_sq_space3 (x y : Kepler.Space3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [PiLp.dist_eq_of_L2]
  have hnonneg : 0 ≤ ∑ i : Fin 3, dist (x i) (y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.sq_sqrt hnonneg, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

theorem fcc_packing : Kepler.Packing fccCenters := by
  intro u hu v hv hlt
  rcases hu with ⟨a, b, c, habc, rfl⟩
  rcases hv with ⟨a', b', c', habc', rfl⟩
  by_contra hne
  have hdist_sq : dist (fccPoint a b c) (fccPoint a' b' c') ^ 2 =
      2 * (((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 : ℤ) : ℝ) := by
    rw [dist_sq_space3]
    change (Real.sqrt 2 * (a : ℝ) - Real.sqrt 2 * (a' : ℝ)) ^ 2 +
        (Real.sqrt 2 * (b : ℝ) - Real.sqrt 2 * (b' : ℝ)) ^ 2 +
        (Real.sqrt 2 * (c : ℝ) - Real.sqrt 2 * (c' : ℝ)) ^ 2 = _
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith [hs2]
  set da : ℤ := a - a'
  set db : ℤ := b - b'
  set dc : ℤ := c - c'
  have hnz : da ≠ 0 ∨ db ≠ 0 ∨ dc ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hda, hdb, hdc⟩
    have ha : a = a' := sub_eq_zero.mp hda
    have hb : b = b' := sub_eq_zero.mp hdb
    have hc : c = c' := sub_eq_zero.mp hdc
    exact hne (by subst ha; subst hb; subst hc; rfl)
  have hpos : 0 < da ^ 2 + db ^ 2 + dc ^ 2 := by
    rcases hnz with h | h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg db, sq_nonneg dc]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg da, sq_nonneg dc]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg da, sq_nonneg db]
  have heven_sum : Even (da + db + dc) := by
    rcases habc with ⟨m, hm⟩
    rcases habc' with ⟨m', hm'⟩
    refine ⟨m - m', ?_⟩
    dsimp [da, db, dc]
    linarith
  have heven_sq : Even (da ^ 2 + db ^ 2 + dc ^ 2) := by
    rcases heven_sum with ⟨m, hm⟩
    have hm2 : (da + db + dc) ^ 2 = 4 * m ^ 2 := by rw [hm]; ring
    refine ⟨2 * m ^ 2 - (da * db + db * dc + dc * da), ?_⟩
    linarith
  have hge2 : (2 : ℤ) ≤ da ^ 2 + db ^ 2 + dc ^ 2 := by
    rcases heven_sq with ⟨k, hk⟩
    omega
  have hge4 : (4 : ℝ) ≤ dist (fccPoint a b c) (fccPoint a' b' c') ^ 2 := by
    rw [hdist_sq]
    have hge2' : (2 : ℝ) ≤ ((da ^ 2 + db ^ 2 + dc ^ 2 : ℤ) : ℝ) := by exact_mod_cast hge2
    linarith
  have hlt4 : dist (fccPoint a b c) (fccPoint a' b' c') ^ 2 < 4 := by
    nlinarith [dist_nonneg (x := fccPoint a b c) (y := fccPoint a' b' c')]
  linarith

/-- The separated-center packing associated with the face-centered cubic lattice. -/
noncomputable def fccSpherePacking : SpherePacking 3 :=
  packingToSpherePacking fccCenters fcc_packing

/-- Lower corner of brick `B(a, b, k)`. -/
noncomputable def fccBrickLo (a b k : ℤ) : Fin 3 → ℝ
  | ⟨0, _⟩ => Real.sqrt 2 * (a : ℝ)
  | ⟨1, _⟩ => Real.sqrt 2 * (b : ℝ)
  | ⟨2, _⟩ => Real.sqrt 2 * (2 * (k : ℝ))

/-- Upper corner of brick `B(a, b, k)`. -/
noncomputable def fccBrickHi (a b k : ℤ) : Fin 3 → ℝ
  | ⟨0, _⟩ => Real.sqrt 2 * ((a : ℝ) + 1)
  | ⟨1, _⟩ => Real.sqrt 2 * ((b : ℝ) + 1)
  | ⟨2, _⟩ => Real.sqrt 2 * (2 * (k : ℝ) + 2)

/-- Brick `B(a, b, k) = [√2 a, √2 (a+1)) × [√2 b, √2 (b+1)) × [√2 (2k), √2 (2k+2))`
    of volume `4√2` containing a unique canonical FCC center. -/
noncomputable def fccBrick (a b k : ℤ) : Set Kepler.Space3 :=
  (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
    Set.pi Set.univ (fun i : Fin 3 => Set.Ico (fccBrickLo a b k i) (fccBrickHi a b k i))

/-- Canonical FCC center inside `fccBrick a b k`. -/
noncomputable def fccBrickCenter (a b k : ℤ) : Kepler.Space3 :=
  fccPoint a b (if Even (a + b) then 2 * k else 2 * k + 1)

lemma fccBrickCenter_mem (a b k : ℤ) : fccBrickCenter a b k ∈ fccCenters := by
  refine ⟨a, b, if Even (a + b) then 2 * k else 2 * k + 1, ?_, rfl⟩
  by_cases h : Even (a + b)
  · rw [ite_eq_left h]
    rcases h with ⟨m, hm⟩
    exact ⟨m + k, by linarith⟩
  · rw [ite_eq_right h]
    have hodd : Odd (a + b) := Int.not_even_iff_odd.mp h
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + k + 1, by linarith⟩

lemma fccBrickCenter_injective :
    Function.Injective (fun t : ℤ × ℤ × ℤ => fccBrickCenter t.1 t.2.1 t.2.2) := by
  intro ⟨a, b, k⟩ ⟨a', b', k'⟩ h
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 : Real.sqrt 2 * (a : ℝ) = Real.sqrt 2 * (a' : ℝ) := by
    exact congrArg (fun x : Kepler.Space3 => x 0) h
  have h1 : Real.sqrt 2 * (b : ℝ) = Real.sqrt 2 * (b' : ℝ) := by
    exact congrArg (fun x : Kepler.Space3 => x 1) h
  have h2 : Real.sqrt 2 * ((if Even (a + b) then 2 * k else 2 * k + 1 : ℤ) : ℝ) =
      Real.sqrt 2 * ((if Even (a' + b') then 2 * k' else 2 * k' + 1 : ℤ) : ℝ) := by
    exact congrArg (fun x : Kepler.Space3 => x 2) h
  have ha : a = a' := by exact_mod_cast mul_left_cancel₀ hs h0
  have hb : b = b' := by exact_mod_cast mul_left_cancel₀ hs h1
  subst ha; subst hb
  have hc : (if Even (a + b) then 2 * k else 2 * k + 1) =
      (if Even (a + b) then 2 * k' else 2 * k' + 1) := by
    exact_mod_cast mul_left_cancel₀ hs h2
  have hk : k = k' := by
    split_ifs at hc <;> omega
  subst hk
  rfl

lemma volume_fccBrick (a b k : ℤ) :
    volume (fccBrick a b k) = ENNReal.ofReal (4 * Real.sqrt 2) := by
  have hmeas : MeasurableSet
      (Set.pi Set.univ fun i : Fin 3 => Set.Ico (fccBrickLo a b k i) (fccBrickHi a b k i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [fccBrick, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet,
      Real.volume_pi_Ico, Fin.prod_univ_three]
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsub0 : fccBrickHi a b k 0 - fccBrickLo a b k 0 = Real.sqrt 2 := by
    dsimp [fccBrickHi, fccBrickLo]; ring
  have hsub1 : fccBrickHi a b k 1 - fccBrickLo a b k 1 = Real.sqrt 2 := by
    dsimp [fccBrickHi, fccBrickLo]; ring
  have hsub2 : fccBrickHi a b k 2 - fccBrickLo a b k 2 = 2 * Real.sqrt 2 := by
    dsimp [fccBrickHi, fccBrickLo]; ring
  rw [hsub0, hsub1, hsub2, ← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul (mul_nonneg hs0 hs0)]
  congr 1
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hs2]
  ring

lemma exists_mem_fccBrick (y : Kepler.Space3) :
    ∃ a b k : ℤ, y ∈ fccBrick a b k := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2s : 0 < 2 * Real.sqrt 2 := by positivity
  refine ⟨⌊y 0 / Real.sqrt 2⌋, ⌊y 1 / Real.sqrt 2⌋, ⌊y 2 / (2 * Real.sqrt 2)⌋, ?_⟩
  simp only [fccBrick, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  intro i
  fin_cases i
  · dsimp only [fccBrickLo, fccBrickHi]
    constructor
    · have h := Int.floor_le (y 0 / Real.sqrt 2)
      have := mul_le_mul_of_nonneg_left h hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    · have h := Int.lt_floor_add_one (y 0 / Real.sqrt 2)
      have := mul_lt_mul_of_pos_left h hs
      rwa [mul_div_cancel₀ _ hs.ne'] at this
  · dsimp only [fccBrickLo, fccBrickHi]
    constructor
    · have h := Int.floor_le (y 1 / Real.sqrt 2)
      have := mul_le_mul_of_nonneg_left h hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    · have h := Int.lt_floor_add_one (y 1 / Real.sqrt 2)
      have := mul_lt_mul_of_pos_left h hs
      rwa [mul_div_cancel₀ _ hs.ne'] at this
  · dsimp only [fccBrickLo, fccBrickHi]
    constructor
    · have h := Int.floor_le (y 2 / (2 * Real.sqrt 2))
      have := mul_le_mul_of_nonneg_left h h2s.le
      rw [mul_div_cancel₀ _ h2s.ne'] at this
      change Real.sqrt 2 * (2 * ↑⌊y 2 / (2 * Real.sqrt 2)⌋) ≤ y 2
      linarith
    · have h := Int.lt_floor_add_one (y 2 / (2 * Real.sqrt 2))
      have := mul_lt_mul_of_pos_left h h2s
      rw [mul_div_cancel₀ _ h2s.ne'] at this
      change y 2 < Real.sqrt 2 * (2 * ↑⌊y 2 / (2 * Real.sqrt 2)⌋ + 2)
      linarith

lemma dist_fccBrickCenter_lt_four {a b k : ℤ} {y : Kepler.Space3} (hy : y ∈ fccBrick a b k) :
    dist (fccBrickCenter a b k) y < 4 := by
  have hy0 : Real.sqrt 2 * (a : ℝ) ≤ y 0 ∧ y 0 < Real.sqrt 2 * ((a : ℝ) + 1) := by
    simpa [fccBrick, fccBrickLo, fccBrickHi] using hy 0
  have hy1 : Real.sqrt 2 * (b : ℝ) ≤ y 1 ∧ y 1 < Real.sqrt 2 * ((b : ℝ) + 1) := by
    simpa [fccBrick, fccBrickLo, fccBrickHi] using hy 1
  have hy2 : Real.sqrt 2 * (2 * (k : ℝ)) ≤ y 2 ∧ y 2 < Real.sqrt 2 * (2 * (k : ℝ) + 2) := by
    simpa [fccBrick, fccBrickLo, fccBrickHi] using hy 2
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (fccBrickCenter a b k 0 - y 0) ^ 2 ≤ 2 := by
    change (Real.sqrt 2 * (a : ℝ) - y 0) ^ 2 ≤ 2
    nlinarith [hy0.1, hy0.2, hs2]
  have h1 : (fccBrickCenter a b k 1 - y 1) ^ 2 ≤ 2 := by
    change (Real.sqrt 2 * (b : ℝ) - y 1) ^ 2 ≤ 2
    nlinarith [hy1.1, hy1.2, hs2]
  have h2 : (fccBrickCenter a b k 2 - y 2) ^ 2 ≤ 8 := by
    have hp : Real.sqrt 2 * (2 * (k : ℝ)) ≤ fccBrickCenter a b k 2 ∧
        fccBrickCenter a b k 2 ≤ Real.sqrt 2 * (2 * (k : ℝ) + 2) := by
      change Real.sqrt 2 * (2 * (k : ℝ)) ≤
          Real.sqrt 2 * ((if Even (a + b) then 2 * k else 2 * k + 1 : ℤ) : ℝ) ∧
        Real.sqrt 2 * ((if Even (a + b) then 2 * k else 2 * k + 1 : ℤ) : ℝ) ≤
          Real.sqrt 2 * (2 * (k : ℝ) + 2)
      split_ifs <;> push_cast <;> constructor <;> nlinarith [hs0]
    nlinarith [hp.1, hp.2, hy2.1, hy2.2, hs2]
  have hsq : dist (fccBrickCenter a b k) y ^ 2 < 4 ^ 2 := by
    rw [dist_sq_space3]
    linarith
  nlinarith [dist_nonneg (x := fccBrickCenter a b k) (y := y)]

lemma sqrt_eighteen_eq : Real.sqrt 18 = 3 * Real.sqrt 2 := by
  have h : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma fcc_finiteDensity_ge (R : ℝ) (hR : 6 ≤ R) :
    ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3) ≤
      fccSpherePacking.finiteDensity R := by
  classical
  have hR0 : 0 < R := by linarith
  have hR5 : 0 < R - 5 := by linarith
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  let M : ℤ := ⌈R⌉
  have hRM : R ≤ (M : ℝ) := Int.le_ceil R
  let I : Finset ℤ := Finset.Icc (-M - 2) (M + 2)
  let box : Finset (ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ I)
  let T : Finset (ℤ × ℤ × ℤ) :=
    box.filter fun t => (fccBrick t.1 t.2.1 t.2.2 ∩ Metric.ball (0 : Kepler.Space3) (R -
      5)).Nonempty
  have hcover : Metric.ball (0 : Kepler.Space3) (R - 5) ⊆ ⋃ t ∈ T, fccBrick t.1 t.2.1 t.2.2 := by
    intro y hy
    obtain ⟨a, b, k, hyb⟩ := exists_mem_fccBrick y
    have hy_norm : ‖y‖ < R - 5 := by
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hcoord : ∀ i : Fin 3, |y i| < R := fun i =>
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i) (by linarith)
    have hy0 : Real.sqrt 2 * (a : ℝ) ≤ y 0 ∧ y 0 < Real.sqrt 2 * ((a : ℝ) + 1) := by
      simpa [fccBrick, fccBrickLo, fccBrickHi] using hyb 0
    have hy1 : Real.sqrt 2 * (b : ℝ) ≤ y 1 ∧ y 1 < Real.sqrt 2 * ((b : ℝ) + 1) := by
      simpa [fccBrick, fccBrickLo, fccBrickHi] using hyb 1
    have hy2 : Real.sqrt 2 * (2 * (k : ℝ)) ≤ y 2 ∧ y 2 < Real.sqrt 2 * (2 * (k : ℝ) + 2) := by
      simpa [fccBrick, fccBrickLo, fccBrickHi] using hyb 2
    have haI : a ∈ I := by
      rw [Finset.mem_Icc]
      have h0 := abs_lt.mp (hcoord 0)
      have ha1 : (-M - 2 : ℝ) ≤ (a : ℝ) := by nlinarith [hy0.2, h0.1, hs1, hRM]
      have ha2 : (a : ℝ) ≤ (M + 2 : ℝ) := by nlinarith [hy0.1, h0.2, hs1, hRM]
      exact ⟨by exact_mod_cast ha1, by exact_mod_cast ha2⟩
    have hbI : b ∈ I := by
      rw [Finset.mem_Icc]
      have h1 := abs_lt.mp (hcoord 1)
      have hb1 : (-M - 2 : ℝ) ≤ (b : ℝ) := by nlinarith [hy1.2, h1.1, hs1, hRM]
      have hb2 : (b : ℝ) ≤ (M + 2 : ℝ) := by nlinarith [hy1.1, h1.2, hs1, hRM]
      exact ⟨by exact_mod_cast hb1, by exact_mod_cast hb2⟩
    have hkI : k ∈ I := by
      rw [Finset.mem_Icc]
      have h2 := abs_lt.mp (hcoord 2)
      have hk1 : (-M - 2 : ℝ) ≤ (k : ℝ) := by nlinarith [hy2.2, h2.1, hs1, hRM]
      have hk2 : (k : ℝ) ≤ (M + 2 : ℝ) := by nlinarith [hy2.1, h2.2, hs1, hRM]
      exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
    have htT : (a, b, k) ∈ T := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨haI, Finset.mem_product.mpr ⟨hbI, hkI⟩⟩, ⟨y, hyb, hy⟩⟩
    exact Set.mem_biUnion htT hyb
  -- Lower bound on `T.card` from brick volumes covering `ball 0 (R - 5)`
  have hcard_lb :
      volume (Metric.ball (0 : Kepler.Space3) (R - 5)) ≤
        (T.card : ENNReal) * ENNReal.ofReal (4 * Real.sqrt 2) := by
    calc volume (Metric.ball (0 : Kepler.Space3) (R - 5))
        ≤ volume (⋃ t ∈ T, fccBrick t.1 t.2.1 t.2.2) := measure_mono hcover
      _ ≤ ∑ t ∈ T, volume (fccBrick t.1 t.2.1 t.2.2) := measure_biUnion_finset_le _ _
      _ = ∑ _t ∈ T, ENNReal.ofReal (4 * Real.sqrt 2) := by
          simp [volume_fccBrick]
      _ = (T.card : ENNReal) * ENNReal.ofReal (4 * Real.sqrt 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Lower bound on `volume (fcc.balls ∩ ball 0 R)` from disjoint unit balls at `fccBrickCenter`
  have hdisj : (T : Set (ℤ × ℤ × ℤ)).PairwiseDisjoint
      (fun t => Metric.ball (fccBrickCenter t.1 t.2.1 t.2.2) 1) := by
    intro t₁ _ t₂ _ hne
    have hne' : fccBrickCenter t₁.1 t₁.2.1 t₁.2.2 ≠ fccBrickCenter t₂.1 t₂.2.1 t₂.2.2 :=
      fun h => hne (fccBrickCenter_injective h)
    exact (disjoint_ball_one_iff_two_le_dist _ _).mpr
      (fcc_packing.dist_ge_two (fccBrickCenter_mem _ _ _) (fccBrickCenter_mem _ _ _) hne')
  have hballs_sub :
      (⋃ t ∈ T, Metric.ball (fccBrickCenter t.1 t.2.1 t.2.2) 1) ⊆
        fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    rcases hw with ⟨t, htT, hwt⟩
    have hne : (fccBrick t.1 t.2.1 t.2.2 ∩ Metric.ball (0 : Kepler.Space3) (R - 5)).Nonempty :=
      (Finset.mem_filter.mp htT).2
    rcases hne with ⟨y, hyb, hyr⟩
    refine ⟨?_, ?_⟩
    · rw [fccSpherePacking, packingToSpherePacking_balls]
      exact Set.mem_biUnion (fccBrickCenter_mem t.1 t.2.1 t.2.2) hwt
    · rw [Metric.mem_ball] at hwt hyr ⊢
      have hpy : dist (fccBrickCenter t.1 t.2.1 t.2.2) y < 4 := dist_fccBrickCenter_lt_four hyb
      calc dist w 0 ≤ dist w (fccBrickCenter t.1 t.2.1 t.2.2) +
              dist (fccBrickCenter t.1 t.2.1 t.2.2) 0 := dist_triangle _ _ _
        _ ≤ dist w (fccBrickCenter t.1 t.2.1 t.2.2) +
              (dist (fccBrickCenter t.1 t.2.1 t.2.2) y + dist y 0) := by
            linarith [dist_triangle (fccBrickCenter t.1 t.2.1 t.2.2) y 0]
        _ < 1 + (4 + (R - 5)) := by linarith
        _ = R := by ring
  have hvol_lb :
      (T.card : ENNReal) * ENNReal.ofReal (Real.pi * 4 / 3) ≤
        volume (fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R) := by
    calc (T.card : ENNReal) * ENNReal.ofReal (Real.pi * 4 / 3)
        = ∑ _t ∈ T, ENNReal.ofReal (Real.pi * 4 / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ t ∈ T, volume (Metric.ball (fccBrickCenter t.1 t.2.1 t.2.2) 1) := by
          simp [EuclideanSpace.volume_ball_fin_three]
      _ = volume (⋃ t ∈ T, Metric.ball (fccBrickCenter t.1 t.2.1 t.2.2) 1) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
      _ ≤ volume (fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R) :=
          measure_mono hballs_sub
  -- Combine both bounds into `finiteDensity R`
  have hpi43_pos : 0 < Real.pi * 4 / 3 := by positivity
  have h4s2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hcomb :
      volume (Metric.ball (0 : Kepler.Space3) (R - 5)) * ENNReal.ofReal (Real.pi * 4 / 3) ≤
        volume (fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R) *
          ENNReal.ofReal (4 * Real.sqrt 2) := by
    calc volume (Metric.ball (0 : Kepler.Space3) (R - 5)) * ENNReal.ofReal (Real.pi * 4 / 3)
        ≤ ((T.card : ENNReal) * ENNReal.ofReal (4 * Real.sqrt 2)) *
            ENNReal.ofReal (Real.pi * 4 / 3) :=
          mul_le_mul_of_nonneg_right hcard_lb (bot_le)
      _ = ((T.card : ENNReal) * ENNReal.ofReal (Real.pi * 4 / 3)) *
            ENNReal.ofReal (4 * Real.sqrt 2) := by ring
      _ ≤ volume (fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R) *
            ENNReal.ofReal (4 * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right hvol_lb (bot_le)
  have hballR_ne0 : volume (Metric.ball (0 : Kepler.Space3) R) ≠ 0 := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR0.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hR0 3)).ne'
      (ENNReal.ofReal_pos.mpr hpi43_pos).ne'
  have hballR_net : volume (Metric.ball (0 : Kepler.Space3) R) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR0.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold SpherePacking.finiteDensity
  rw [ENNReal.le_div_iff_mul_le (Or.inl hballR_ne0) (Or.inl hballR_net)]
  have h4s2_ne0 : ENNReal.ofReal (4 * Real.sqrt 2) ≠ 0 := (ENNReal.ofReal_pos.mpr h4s2_pos).ne'
  have h4s2_net : ENNReal.ofReal (4 * Real.sqrt 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Multiply both sides by `ENNReal.ofReal (4 * √2)` to match `hcomb`
  suffices hmul :
      ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3) *
          volume (Metric.ball (0 : Kepler.Space3) R) * ENNReal.ofReal (4 * Real.sqrt 2) ≤
        volume (fccSpherePacking.balls ∩ Metric.ball (0 : Kepler.Space3) R) *
          ENNReal.ofReal (4 * Real.sqrt 2) by
    exact (ENNReal.mul_le_mul_iff_left h4s2_ne0 h4s2_net).mp hmul
  have hlhs_eq :
      ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3) *
          volume (Metric.ball (0 : Kepler.Space3) R) * ENNReal.ofReal (4 * Real.sqrt 2) =
        volume (Metric.ball (0 : Kepler.Space3) (R - 5)) * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three,
        ← ENNReal.ofReal_pow hR0.le, ← ENNReal.ofReal_pow hR5.le]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [sqrt_eighteen_eq]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hR0.ne', hs2_ne]
  rw [hlhs_eq]
  exact hcomb

lemma tendsto_lower_bound_ratio :
    Tendsto
      (fun R : ℝ => (Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3)
      Filter.atTop
      (𝓝 (Real.pi / Real.sqrt 18)) := by
  have hinv : Tendsto (fun R : ℝ => R⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hsub : Tendsto (fun R : ℝ => (1 : ℝ) - 5 * R⁻¹) Filter.atTop (𝓝 ((1 : ℝ) - 5 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hmain : Tendsto
      (fun R : ℝ => (Real.pi / Real.sqrt 18) * (1 - 5 * R⁻¹) ^ 3)
      Filter.atTop
      (𝓝 ((Real.pi / Real.sqrt 18) * ((1 : ℝ) - 5 * 0) ^ 3)) :=
    tendsto_const_nhds.mul (hsub.pow 3)
  have hlim : (Real.pi / Real.sqrt 18) * ((1 : ℝ) - 5 * 0) ^ 3 = Real.pi / Real.sqrt 18 := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp [hR.ne']

theorem fcc_density_ge :
    ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ fccSpherePacking.density := by
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3) ≤
        fccSpherePacking.finiteDensity R := by
    filter_upwards [Filter.eventually_ge_atTop (6 : ℝ)] with R hR
    exact fcc_finiteDensity_ge R hR
  have htend : Tendsto
      (fun R : ℝ => ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.pi / Real.sqrt 18))) :=
    ENNReal.tendsto_ofReal tendsto_lower_bound_ratio
  calc ENNReal.ofReal (Real.pi / Real.sqrt 18)
      = Filter.limsup
          (fun R : ℝ => ENNReal.ofReal ((Real.pi / Real.sqrt 18) * ((R - 5) / R) ^ 3))
          Filter.atTop := htend.limsup_eq.symm
    _ ≤ fccSpherePacking.density := Filter.limsup_le_limsup hbound

theorem spherePackingConstant_three_ge :
    ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ SpherePackingConstant 3 :=
  le_trans fcc_density_ge (le_iSup (fun S : SpherePacking 3 => S.density) fccSpherePacking)

theorem spherePackingConstant_three_eq (hK : CountingKepler) :
    SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18) :=
  le_antisymm (spherePackingConstant_three_le hK) spherePackingConstant_three_ge

/-! #### 3.5 Projection `ℝ≥0∞ → ℝ` for `lean-eval` -/

lemma spherePacking_finiteDensity_le_one (S : SpherePacking 3) (R : ℝ) :
    S.finiteDensity R ≤ 1 := by
  unfold SpherePacking.finiteDensity
  have hle : volume (S.balls ∩ Metric.ball (0 : Kepler.Space3) R) ≤
      volume (Metric.ball (0 : Kepler.Space3) R) :=
    measure_mono Set.inter_subset_right
  rcases eq_or_ne (volume (Metric.ball (0 : Kepler.Space3) R)) 0 with h0 | hne0
  · rw [h0] at hle ⊢
    rw [nonpos_iff_eq_zero.mp hle]
    simp
  · have hnet : volume (Metric.ball (0 : Kepler.Space3) R) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [ENNReal.div_le_iff hne0 hnet, one_mul]
    exact hle

lemma limsup_toReal_eq {f : ℝ → ENNReal} (hf : ∀ R, f R ≤ 1) :
    Filter.limsup (fun R => (f R).toReal) Filter.atTop =
      (Filter.limsup f Filter.atTop).toReal := by
  set L := Filter.limsup f Filter.atTop
  have hL1 : L ≤ 1 := Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall hf)
  have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hL1
  have hf_le1 : ∀ R, (f R).toReal ≤ 1 := fun R => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf R)
  have hf_ge0 : ∀ R, (0 : ℝ) ≤ (f R).toReal := fun R => ENNReal.toReal_nonneg
  have hbd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun R => (f R).toReal) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_le1)⟩
  have hcobd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun R => (f R).toReal) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hf_ge0
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hLlt : L < ENNReal.ofReal (L.toReal + ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hLtop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := L)])).mpr
        (by linarith)
    have hL_sInf : sInf { a : ENNReal | ∀ᶠ R in Filter.atTop, f R ≤ a } <
        ENNReal.ofReal (L.toReal + ε) := by
      simpa [L, Filter.limsup_eq] using hLlt
    obtain ⟨a, ha_ev, ha_lt⟩ := sInf_lt_iff.mp hL_sInf
    have hev : ∀ᶠ R in Filter.atTop, (f R).toReal ≤ L.toReal + ε := by
      filter_upwards [ha_ev] with R hR
      have hR' : f R ≤ ENNReal.ofReal (L.toReal + ε) := le_trans hR ha_lt.le
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR'
      rwa [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := L)])] at this
    exact Filter.limsup_le_of_le hcobd hev
  · refine Filter.le_limsup_of_le hbd fun b hb => ?_
    have hb0 : 0 ≤ b := by
      rcases hb.exists with ⟨R, hR⟩
      exact le_trans ENNReal.toReal_nonneg hR
    have hev : ∀ᶠ R in Filter.atTop, f R ≤ ENNReal.ofReal b := by
      filter_upwards [hb] with R hR
      have hf_top : f R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf R)
      rw [← ENNReal.ofReal_toReal hf_top]
      exact ENNReal.ofReal_le_ofReal hR
    have hLle : L ≤ ENNReal.ofReal b := Filter.limsup_le_of_le (by isBoundedDefault) hev
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLle
    rwa [ENNReal.toReal_ofReal hb0] at this

theorem leanEval_coveredFraction_eq (X : Set Kepler.Space3) (hX : LeanEvalBridge.IsPacking X)
    (R : ℝ) :
    LeanEvalBridge.coveredFraction X R =
      ((packingToSpherePacking X ((isPacking_iff_packing X).mp hX)).finiteDensity R).toReal := by
  unfold LeanEvalBridge.coveredFraction SpherePacking.finiteDensity
  rw [packingToSpherePacking_balls, ENNReal.toReal_div]

theorem leanEval_density_eq (X : Set Kepler.Space3) (hX : LeanEvalBridge.IsPacking X) :
    LeanEvalBridge.density X =
      ((packingToSpherePacking X ((isPacking_iff_packing X).mp hX)).density).toReal := by
  unfold LeanEvalBridge.density SpherePacking.density
  have hfun : LeanEvalBridge.coveredFraction X =
      fun R => ((packingToSpherePacking X ((isPacking_iff_packing X).mp hX)).finiteDensity R).toReal
        :=
    funext (leanEval_coveredFraction_eq X hX)
  rw [hfun]
  exact limsup_toReal_eq (spherePacking_finiteDensity_le_one _)

theorem leanEval_delta_three_ge :
    Real.pi / Real.sqrt 18 ≤ LeanEvalBridge.Δ 3 := by
  have hfcc_pack : LeanEvalBridge.IsPacking fccCenters :=
    (isPacking_iff_packing fccCenters).mpr fcc_packing
  have hbdd : BddAbove { δ : ℝ | ∃ X : Set (LeanEvalBridge.E 3),
      LeanEvalBridge.IsPacking X ∧ LeanEvalBridge.density X = δ } := by
    refine ⟨1, ?_⟩
    rintro δ ⟨X, hX, rfl⟩
    rw [leanEval_density_eq X hX]
    have hd1 : (packingToSpherePacking X ((isPacking_iff_packing X).mp hX)).density ≤ 1 :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall (spherePacking_finiteDensity_le_one _))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hd1
  have hmem : LeanEvalBridge.density fccCenters ∈
      { δ : ℝ | ∃ X : Set (LeanEvalBridge.E 3),
        LeanEvalBridge.IsPacking X ∧ LeanEvalBridge.density X = δ } :=
    ⟨fccCenters, hfcc_pack, rfl⟩
  have hfcc_top : fccSpherePacking.density ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (Filter.limsup_le_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall (spherePacking_finiteDensity_le_one fccSpherePacking)))
  have hge : Real.pi / Real.sqrt 18 ≤ LeanEvalBridge.density fccCenters := by
    rw [leanEval_density_eq fccCenters hfcc_pack]
    have h1 := ENNReal.toReal_mono hfcc_top fcc_density_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  exact le_trans hge (le_csSup hbdd hmem)

theorem leanEval_delta_three_le (hK : CountingKepler) :
    LeanEvalBridge.Δ 3 ≤ Real.pi / Real.sqrt 18 := by
  have hfcc_pack : LeanEvalBridge.IsPacking fccCenters :=
    (isPacking_iff_packing fccCenters).mpr fcc_packing
  have hne : ({ δ : ℝ | ∃ X : Set (LeanEvalBridge.E 3),
      LeanEvalBridge.IsPacking X ∧ LeanEvalBridge.density X = δ }).Nonempty :=
    ⟨LeanEvalBridge.density fccCenters, fccCenters, hfcc_pack, rfl⟩
  refine csSup_le hne ?_
  rintro δ ⟨X, hX, rfl⟩
  rw [leanEval_density_eq X hX]
  have hle := spherePacking_density_le_of_counting hK
    (packingToSpherePacking X ((isPacking_iff_packing X).mp hX))
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

theorem leanEval_delta_three_eq (hK : CountingKepler) :
    LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18 :=
  le_antisymm (leanEval_delta_three_le hK) leanEval_delta_three_ge

end Kepler.DensityBridge

end
