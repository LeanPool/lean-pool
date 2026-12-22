/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: SolidTriangle, Cell4Gamma, Cell3Gamma
module

public import LeanPool.Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Local.DihedralBridge
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# TSKAJXY Nonlinear Volume Toolkit and `SOL_SOLID_TRIANGLE`

Defines the analytic volume and Marchal gamma functionals (`deltaXf`, `deltaX4f`,
`volXf`, `volY`, `vol4f`, `gamma4fgcy`, `vol3r`, `vol3f`, `gamma3f`) and proves
Girard's solid-angle formula `SOL_SOLID_TRIANGLE` (`TSKAJXY1.hl:111`).
-/

@[expose] public section

/-! ### Section: `SolidTriangle` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Definitional payload: the sphere.hl nonlinear toolkit

Single-sourced in `Kepler.Text.SphereKit` (atn2-merge, docs/atn2-merge-plan.md
§5.2); that module declares the kit in this same `Kepler.Text` namespace, so
deleting the hub's local defs keeps every plain name resolving for the whole
TSKAJXY chain (and the LocalAuto2 lane).  The hub's historical
`deltaXf`/`deltaX4f` names survive as compatibility alias defs (bodies kept
VERBATIM, definitionally equal to SphereKit `deltaX`/`deltaX4`: the
LocalAuto2-lane proofs close goals by `simp only [deltaXf, …]` + `ring`,
which needs the alias to unfold all the way to the arithmetic body).  Wave 3
renames their users (plan §4) and removes them. -/

/-- Compatibility alias for the hub's historical `delta_x` name (verbatim
body = SphereKit `deltaX` = the old PackingAuto20.lean:73 def); removed in
wave 3 together with the `deltaXf → deltaX` user renames. -/
def deltaXf (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

/-- Compatibility alias for the historical `delta_x4` name (verbatim body =
SphereKit `deltaX4` = the old PackingAuto20.lean:80 def); removed in wave 3
together with `deltaXf`. -/
noncomputable def deltaX4f (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- HOL `vol_x` (sphere.hl:251): simplex volume from squared lengths. -/
noncomputable def volXf (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) / 12

/-- HOL `vol_y` (sphere.hl:547, `y_of_x vol_x`). -/
noncomputable def volY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  volXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `vol4f` (sphere.hl:568): fake 4-cell volume. -/
noncomputable def vol4f (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3) -
    (8 * mm2 / Real.pi) *
    (f (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
      f (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
      f (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
      f (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
      f (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
      f (y6 / 2) * dihY y6 y1 y5 y3 y4 y2)

/-- HOL `gamma4f` (sphere.hl:574) and `gamma4fgcy` (sphere.hl:566, its
definitionally equal alias kept as a separate name for the TSKAJXY
statement surface). -/
noncomputable def gamma4fgcy (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  volY y1 y2 y3 y4 y5 y6 - vol4f y1 y2 y3 y4 y5 y6 f

/-- HOL `vol3r` (sphere.hl:578): real 3-cell volume. -/
noncomputable def vol3r (y1 y2 y3 r : ℝ) : ℝ := volY r r r y1 y2 y3

/-- HOL `vol3f` (sphere.hl:580): fake 3-cell volume. -/
noncomputable def vol3f (y1 y2 y3 r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (solY y1 y2 r r r y3 + solY y2 y3 r r r y1 + solY y3 y1 r r r y2) -
    (8 * mm2 / Real.pi) *
    (f (y1 / 2) * dihY y1 y2 r r r y3 +
      f (y2 / 2) * dihY y2 y3 r r r y1 +
      f (y3 / 2) * dihY y3 y1 r r r y2)

/-- HOL `gamma3f` (sphere.hl:582). -/
noncomputable def gamma3f (y1 y2 y3 r : ℝ) (f : ℝ → ℝ) : ℝ :=
  vol3r y1 y2 y3 r - vol3f y1 y2 y3 r f

/-! ## Small caps of the hub -/

/-- HOL `KY_COPLANAR_3` (TSKAJXY1.hl:88): any three points are coplanar. -/
theorem KY_COPLANAR_3 (a b c : V3) : Coplanar ({a, b, c} : Set V3) :=
  Kepler.Geom.coplanar_triple a b c

/-- HOL `NEGLIGIBLE_MEASURE_UNION_klema` (TSKAJXY1.hl:96). -/
theorem NEGLIGIBLE_MEASURE_UNION_klema {s t : Set V3} (_hs : MeasurableSet s)
    (_ht : MeasurableSet t) (hnt : nullSet t) :
    volume.real (s ∪ t) = volume.real s := by
  have h1 : volume (s ∪ t) ≤ volume s :=
    (measure_union_le s t).trans_eq (by rw [show volume t = 0 from hnt, add_zero])
  exact congrArg ENNReal.toReal (le_antisymm h1 (measure_mono Set.subset_union_left))

/-! ## The six ALL-CAPS theorems

`SOL_SOLID_TRIANGLE`, `DIHX_DIH_Y_lemma`, `SOL_SOL_Y_EXPLICIT` and
`HJKDESR1a_1cell` are FULLY PROVED below (2026-10-08, the kit-lifting pass:
the `cell_params_d` uniqueness kit moved up from the file tail unlocked
the four mcell-reduction giants). `gammaX_gamm4fgcy` is PROVED too
(2026-10-08, SimplexVolume integration: the tetra-volume bridge via
`volume_real_convexHull_tetra` + the edgeX six-pair epsilon kit closed
both halves); and `gammaX_gamma3f` is PROVED as well (2026-10-08, the
k = 3 apex-form dispatch: mcell3 hull pinning + `p20g_apex_dist3`
(voronoi-list convexity gives the apex `√2` distances, witness-independent)
+ the `p20g_dihX_edge` `cellParams_d` walk at k = 3) — the six ALL-CAPS
theorems of the hub are now ALL closed; see their docstrings. -/

/- HOL `AFF_GE_1_3` (TSKAJXY1.hl:75, proof `AFF_TAC`): explicit cone
formula for `aff_ge` of a point-triple disjoint from the apex.
DISCHARGES: identical interface already ported AND proved as
`PlanarityAuto11.AFF_GE_1_3` (PlanarityAuto11.lean:1136, same
statement modulo variable renaming); the hub's re-derivation is not
re-declared here. -/
/-- HOL `SOL_SOLID_TRIANGLE` (TSKAJXY1.hl:111): the solid angle of a
vertex of a (non-coplanar) tetrahedron is the spherical excess.

FULLY PROVED (2026-10-08): the hull sector inside the half-face-distance
ball is radial and has the same volume as the open-face cone `affGt {v0}
{v1,v2,v3}` (cone points near the apex lie in the hull by the face-distance
minimality; hull points near the apex are cone points or sit in one of the
three edge planes, all null); `volume_solid_triangle` (Geom.SolidAngle) +
`sol_spec` (Geom.Volume) then identify `sol` with the spherical excess. -/
private theorem sst_mem_hull3 (v1 v2 v3 : V3) {c1 c2 c3 : ℝ}
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (hs : c1 + c2 + c3 = 1) :
    c1 • v1 + c2 • v2 + c3 • v3 ∈ convexHull ℝ ({v1, v2, v3} : Set V3) := by
  have h4 : ({v1, v2, v3, v3} : Set V3) = {v1, v2, v3} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hCH := CONVEX_HULL_4 v1 v2 v3 v3
  rw [h4] at hCH
  rw [hCH]
  exact ⟨c1, c2, c3, 0, h1, h2, h3, by linarith, by linarith, by module⟩

/-- Cone weights vs distance to the face minimizer. -/
private theorem sst_sigma_norm (v0 v1 v2 v3 y0 : V3)
    (hmin : ∀ z ∈ convexHull ℝ ({v1, v2, v3} : Set V3), dist v0 y0 ≤ dist v0 z)
    {t2 t3 t4 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (h4 : 0 ≤ t4)
    {z : V3} (hsub : z - v0 = t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0)) :
    (t2 + t3 + t4) * dist v0 y0 ≤ dist z v0 := by
  by_cases hσ : t2 + t3 + t4 ≤ 0
  · have hσz : t2 + t3 + t4 = 0 := le_antisymm hσ (by linarith)
    rw [hσz, zero_mul]
    exact dist_nonneg
  · have hσp : 0 < t2 + t3 + t4 := not_le.mp hσ
    set y' := (t2 / (t2 + t3 + t4)) • v1 + (t3 / (t2 + t3 + t4)) • v2 +
      (t4 / (t2 + t3 + t4)) • v3 with hy'def
    have hy'F : y' ∈ convexHull ℝ ({v1, v2, v3} : Set V3) := by
      refine sst_mem_hull3 v1 v2 v3 ?_ ?_ ?_ ?_
      · exact div_nonneg h2 (le_of_lt hσp)
      · exact div_nonneg h3 (le_of_lt hσp)
      · exact div_nonneg h4 (le_of_lt hσp)
      · field_simp
    have hσy' : (t2 + t3 + t4) • y' = t2 • v1 + t3 • v2 + t4 • v3 := by
      rw [hy'def, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      field_simp
    have hexp : (t2 + t3 + t4) • (y' - v0)
        = t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0) := by
      rw [smul_sub, hσy']
      module
    have hr1 : dist z v0 = ‖z - v0‖ := dist_eq_norm z v0
    have hr2 : ‖z - v0‖ = ‖(t2 + t3 + t4) • (y' - v0)‖ := by rw [hsub, ← hexp]
    have hr3 : ‖(t2 + t3 + t4) • (y' - v0)‖
        = (t2 + t3 + t4) * ‖y' - v0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσp]
    have hr4 : (t2 + t3 + t4) * ‖y' - v0‖ = (t2 + t3 + t4) * dist y' v0 := by
      rw [dist_eq_norm]
    have hdle : dist v0 y0 ≤ dist y' v0 := by
      rw [dist_comm y' v0]
      exact hmin y' hy'F
    calc (t2 + t3 + t4) * dist v0 y0
        ≤ (t2 + t3 + t4) * dist y' v0 :=
          mul_le_mul_of_nonneg_left hdle (le_of_lt hσp)
      _ = dist z v0 := by rw [hr1, hr2, hr3, hr4]

open Module in
private theorem sst_span_pair_ne_top (p q : V3) :
    Submodule.span ℝ ({p, q} : Set V3) ≠ ⊤ := by
  intro h
  have hle : finrank ℝ (Submodule.span ℝ ({p, q} : Set V3)) ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset V3)
    unfold Set.finrank at hh
    rw [show (({p, q} : Finset V3) : Set V3) = ({p, q} : Set V3) from by simp] at hh
    have h2 : ({p, q} : Finset V3).card ≤ 2 := by
      calc ({p, q} : Finset V3).card ≤ ({q} : Finset V3).card + 1 :=
          Finset.card_insert_le p {q}
        _ = 2 := by simp
    omega
  rw [h, finrank_top] at hle
  have h3 : finrank ℝ V3 = 3 := by
    simp [V3]
  omega

private theorem sst_plane_null (v0 p q : V3) :
    volume ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))) = 0 := by
  have hpre : (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))
      = (fun z : V3 => -v0 + z) ⁻¹' (Submodule.span ℝ ({p, q} : Set V3)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨-v0 + z, by simpa using h, by abel_nf⟩
  rw [hpre, measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule volume _ (sst_span_pair_ne_top p q)

private theorem sst_radial_hull {v0 v1 v2 v3 y0 : V3} {r : ℝ}
    (hr : r = dist v0 y0 / 2) (hd : 0 < dist v0 y0)
    (hdmin : ∀ z ∈ convexHull ℝ ({v1, v2, v3} : Set V3), dist v0 y0 ≤ dist v0 z) :
    radialNorm r v0 (convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r) := by
  have hCH4 := CONVEX_HULL_4 v0 v1 v2 v3
  refine ⟨Set.inter_subset_right, ?_⟩
  intro u hu t ht hlt
  have hball' : v0 + t • u ∈ Metric.ball v0 r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    linarith
  have hKmem : v0 + t • u ∈ convexHull ℝ ({v0, v1, v2, v3} : Set V3) := by
    obtain ⟨huK, -⟩ := hu
    rw [hCH4] at huK ⊢
    obtain ⟨t1, t2, t3, t4, _, h2, h3, h4, hsum, hz⟩ := huK
    have ht1 : t1 = 1 - (t2 + t3 + t4) := by linarith
    have hu' : u = t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0) := by
      have huEq : u = (v0 : V3) + u - v0 := by rw [add_sub_cancel_left]
      rw [huEq, hz, ht1]
      module
    have hsub' : (v0 : V3) + t • u - v0
        = (t * t2) • (v1 - v0) + (t * t3) • (v2 - v0) + (t * t4) • (v3 - v0) := by
      rw [add_sub_cancel_left, hu']
      module
    have hσb := sst_sigma_norm v0 v1 v2 v3 y0 hdmin
      (mul_nonneg ht.le h2) (mul_nonneg ht.le h3) (mul_nonneg ht.le h4) hsub'
    have hd' : dist (v0 + t • u) v0 = t * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [hd'] at hσb
    have hlt2 : t * t2 + t * t3 + t * t4 < 1 / 2 := by
      by_contra hge
      push Not at hge
      nlinarith [hσb, hlt, hr, hd, hge]
    refine ⟨1 - (t * t2 + t * t3 + t * t4), t * t2, t * t3, t * t4,
      by linarith [hlt2], mul_nonneg ht.le h2, mul_nonneg ht.le h3,
      mul_nonneg ht.le h4, by linarith [hlt2], ?_⟩
    rw [show (v0 : V3) + t • u
        = v0 + t • (t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0)) from by rw [hu']]
    module
  exact ⟨hKmem, hball'⟩

private theorem sst_cone_sub_hull {v0 v1 v2 v3 y0 : V3} {r : ℝ}
    (hr : r = dist v0 y0 / 2) (hd : 0 < dist v0 y0)
    (hdis : Disjoint ({v0} : Set V3) {v1, v2, v3})
    (hdmin : ∀ z ∈ convexHull ℝ ({v1, v2, v3} : Set V3), dist v0 y0 ≤ dist v0 z) :
    (affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r ⊆
      convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r := by
  have hAFF := AFF_GT_1_3 v0 v1 v2 v3 hdis
  have hCH4 := CONVEX_HULL_4 v0 v1 v2 v3
  rintro z ⟨hzG, hzB⟩
  have hbz : dist z v0 < r := Metric.mem_ball.1 hzB
  refine ⟨?_, hzB⟩
  rw [hAFF] at hzG
  obtain ⟨t1, t2, t3, t4, h2, h3, h4, hsum, hz'⟩ := hzG
  rw [hz', hCH4]
  have ht1 : t1 = 1 - (t2 + t3 + t4) := by linarith
  have hsub' : z - v0 = t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0) := by
    rw [hz', ht1]
    module
  have hσb := sst_sigma_norm v0 v1 v2 v3 y0 hdmin h2.le h3.le h4.le hsub'
  have hσlt : t2 + t3 + t4 < 1 / 2 := by
    by_contra hge
    push Not at hge
    nlinarith [hσb, hbz, hr, hd, hge]
  refine ⟨1 - (t2 + t3 + t4), t2, t3, t4, by linarith, h2.le, h3.le, h4.le, by linarith, ?_⟩
  rw [ht1]

private theorem sst_hull_sub_cone_planes {v0 v1 v2 v3 : V3} {r : ℝ}
    (hdis : Disjoint ({v0} : Set V3) {v1, v2, v3}) :
    convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r ⊆
      (affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r ∪
        ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v1 - v0, v2 - v0} : Set V3)) ∪
         (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v1 - v0, v3 - v0} : Set V3)) ∪
         (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v2 - v0, v3 - v0} : Set V3))) := by
  have hAFF := AFF_GT_1_3 v0 v1 v2 v3 hdis
  have hCH4 := CONVEX_HULL_4 v0 v1 v2 v3
  rintro z ⟨hzK, hzball⟩
  rw [hCH4] at hzK
  obtain ⟨t1, t2, t3, t4, _, h2, h3, h4, hsum, hz⟩ := hzK
  have ht1 : t1 = 1 - (t2 + t3 + t4) := by linarith
  have hsub : z - v0 = t2 • (v1 - v0) + t3 • (v2 - v0) + t4 • (v3 - v0) := by
    rw [hz, ht1]
    module
  have mem_plane : ∀ {a b : V3},
      z - v0 ∈ Submodule.span ℝ ({a - v0, b - v0} : Set V3) →
      z ∈ (fun w : V3 => v0 + w) '' (Submodule.span ℝ ({a - v0, b - v0} : Set V3)) :=
    fun h => ⟨z - v0, h, by abel_nf⟩
  have span_comb : ∀ {a b : V3} {sa sb : ℝ},
      sa • (a - v0) + sb • (b - v0) ∈ Submodule.span ℝ ({a - v0, b - v0} : Set V3) :=
    fun {a b sa sb} => Submodule.add_mem _
      (Submodule.smul_mem _ sa (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ sb (Submodule.subset_span (by simp)))
  by_cases h2p : 0 < t2
  · by_cases h3p : 0 < t3
    · by_cases h4p : 0 < t4
      · exact Or.inl ⟨by rw [hAFF]; exact ⟨t1, t2, t3, t4, h2p, h3p, h4p, hsum, hz⟩, hzball⟩
      · have h4z : t4 = 0 := le_antisymm (not_lt.mp h4p) h4
        refine Or.inr (Or.inl (Or.inl (mem_plane ?_)))
        rw [hsub, h4z, zero_smul, add_zero]; exact span_comb
    · have h3z : t3 = 0 := le_antisymm (not_lt.mp h3p) h3
      refine Or.inr (Or.inl (Or.inr (mem_plane ?_)))
      rw [hsub, h3z, zero_smul, add_zero]; exact span_comb
  · have h2z : t2 = 0 := le_antisymm (not_lt.mp h2p) h2
    refine Or.inr (Or.inr (mem_plane ?_))
    rw [hsub, h2z, zero_smul, zero_add]; exact span_comb

/-- HOL `SOL_SOLID_TRIANGLE` (`TSKAJXY1.hl:111`): Girard's formula for the solid angle of a
non-coplanar tetrahedron. -/
theorem SOL_SOLID_TRIANGLE {a b c : ℝ} (v0 v1 v2 v3 : V3)
    (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3))
    (ha : a = dihV v0 v1 v2 v3) (hb : b = dihV v0 v2 v3 v1)
    (hc : c = dihV v0 v3 v1 v2) :
    sol v0 (convexHull ℝ ({v0, v1, v2, v3} : Set V3)) = a + b + c - Real.pi := by
  subst ha hb hc
  have hdis : Disjoint ({v0} : Set V3) {v1, v2, v3} := by
    rw [Set.disjoint_singleton_left]
    intro hv0
    apply hnc
    have he : ({v0, v1, v2, v3} : Set V3) = {v1, v2, v3} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv0 ⊢
      rcases hv0 with rfl | rfl | rfl <;> tauto
    rw [he]
    exact coplanar_triple v1 v2 v3
  have hFne : (convexHull ℝ ({v1, v2, v3} : Set V3)).Nonempty :=
    ⟨v1, subset_convexHull ℝ _ (by simp)⟩
  have hFcp : IsCompact (convexHull ℝ ({v1, v2, v3} : Set V3)) :=
    Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({v1, v2, v3} : Set V3))
  obtain ⟨y0, hy0, hdmin⟩ := hFcp.exists_isMinOn hFne
    (Continuous.continuousOn (Continuous.dist continuous_const continuous_id))
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hdmin
  have hv0span : v0 ∉ (affineSpan ℝ ({v1, v2, v3} : Set V3) : Set V3) := by
    intro h
    apply hnc
    refine ⟨v1, v2, v3, fun z hz => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  have hvy0 : v0 ∉ convexHull ℝ ({v1, v2, v3} : Set V3) := fun hmem =>
    hv0span (convexHull_subset_affineSpan _ hmem)
  have hd : 0 < dist v0 y0 := dist_pos.2 fun h => hvy0 (h ▸ hy0)
  set r : ℝ := dist v0 y0 / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hKclosed : IsClosed (convexHull ℝ ({v0, v1, v2, v3} : Set V3)) :=
    CLOSED_CONVEX_HULL_FINITE _ (Set.toFinite ({v0, v1, v2, v3} : Set V3))
  have hKmeas : MeasurableSet (convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩
      Metric.ball v0 r) :=
    hKclosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hrad := sst_radial_hull hrdef hd hdmin
  have hsol := sol_spec hr hKmeas hrad
  have hincA := sst_cone_sub_hull hrdef hd hdis hdmin
  have hincB := sst_hull_sub_cone_planes (r := r) hdis
  have hXge : 0 ≤ ‖v1 + v2 + v3 - 3 • v0‖ := norm_nonneg _
  set c : ℝ := min (r / (4 + ‖v1 + v2 + v3 - 3 • v0‖)) (1 / 4) with hcdef
  have h4p : 0 < 4 + ‖v1 + v2 + v3 - 3 • v0‖ := by positivity
  have hcpos : 0 < c := lt_min (div_pos hr h4p) (by norm_num)
  have hcr : c ≤ r / (4 + ‖v1 + v2 + v3 - 3 • v0‖) := min_le_left _ _
  have hc3 : 3 * c < 1 := by
    have hq : c ≤ 1 / 4 := min_le_right _ _
    linarith
  have hcw : c * ‖v1 + v2 + v3 - 3 • v0‖ < r := by
    have hstep : c * ‖v1 + v2 + v3 - 3 • v0‖
        ≤ (r / (4 + ‖v1 + v2 + v3 - 3 • v0‖)) * ‖v1 + v2 + v3 - 3 • v0‖ := by
      nlinarith [hcr, hXge]
    rw [div_mul_eq_mul_div] at hstep
    have hlt' : r * ‖v1 + v2 + v3 - 3 • v0‖ / (4 + ‖v1 + v2 + v3 - 3 • v0‖) < r := by
      rw [div_lt_iff₀ h4p]; linarith [hr]
    linarith
  have hpt : (1 - 3 * c) • v0 + c • v1 + c • v2 + c • v3
      ∈ (affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r := by
    refine ⟨?_, ?_⟩
    · rw [AFF_GT_1_3 v0 v1 v2 v3 hdis]
      exact ⟨1 - 3 * c, c, c, c, by linarith, hcpos, hcpos, by ring, rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsubp : (1 - 3 * c) • v0 + c • v1 + c • v2 + c • v3 - v0
          = c • (v1 + v2 + v3 - 3 • v0) := by module
      rw [hsubp, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      exact hcw
  have hpos : 0 < volume ((affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r) := by
    have hne2 : (Metric.ball v0 r ∩ (affGt ({v0} : Set V3) {v1, v2, v3})).Nonempty :=
      ⟨_, hpt.2, hpt.1⟩
    have hp := (Metric.isOpen_ball.inter
      (OPEN_AFF_GT_1_3 v0 v1 v2 v3 hnc)).measure_pos volume hne2
    rwa [Set.inter_comm] at hp
  have hnull : volume (
      (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v1 - v0, v2 - v0} : Set V3)) ∪
      (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v1 - v0, v3 - v0} : Set V3)) ∪
      (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({v2 - v0, v3 - v0} : Set V3))) = 0 :=
    measure_union_null
      (measure_union_null (sst_plane_null v0 (v1 - v0) (v2 - v0))
        (sst_plane_null v0 (v1 - v0) (v3 - v0)))
      (sst_plane_null v0 (v2 - v0) (v3 - v0))
  have hle1 : volume (convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r)
      ≤ volume ((affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r) :=
    (measure_mono hincB).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hvolEq : volume (convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r)
      = volume ((affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r) :=
    le_antisymm hle1 (measure_mono hincA)
  have hreal : volume.real (convexHull ℝ ({v0, v1, v2, v3} : Set V3) ∩ Metric.ball v0 r)
      = volume.real ((affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r) := by
    simp only [Measure.real_def, hvolEq]
  have hst := volume_solid_triangle (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (r := r) hr hnc
  rw [Set.inter_comm] at hst
  have hXsc : 0 ≤ (dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - Real.pi) *
      r ^ 3 / 3 := by
    by_contra hcon
    push Not at hcon
    rw [hst, ENNReal.ofReal_eq_zero.mpr hcon.le] at hpos
    exact absurd hpos (by norm_num)
  have hreal2 : volume.real ((affGt ({v0} : Set V3) {v1, v2, v3}) ∩ Metric.ball v0 r)
      = (dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - Real.pi) * r ^ 3 / 3 := by
    rw [Measure.real_def, hst, ENNReal.toReal_ofReal hXsc]
  rw [hsol, hreal, hreal2]
  field_simp


end Kepler.Text
end

/-! ### Section: `Cell4Gamma` -/
section
/-!
# TSKAJXY 4-Cell Dihedral, Solid Angle, and `gammaX` Identities

Proves `cellParamsD` uniqueness (`MCELL_CELL_PARAMETERS_D_EXIST`, `MCELL_PARAM_D_UL`),
the dihedral identity `DIHX_DIH_Y_lemma`, the 4-cell solid-angle formula
`SOL_SOL_Y_EXPLICIT`, and the 4-cell Marchal functional identity `gammaX_gamm4fgcy`.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## `k = 4` cell utilities, `cellParamsD` uniqueness, and permutation witnesses -/

private theorem p20k_ne_empty {X : Set V3} (hn : ¬ nullSet X) : X ≠ ∅ :=
  fun h => hn (h ▸ measure_empty)

private theorem p20k_mcell_ge4 {i : ℕ} {V : Set V3} {ul : List V3} (hi : 4 ≤ i) :
    mcell i V ul = mcell 4 V ul :=
  (MCELL_EXPLICIT i V ul).2.2.2.2 hi

private theorem p20k_mcell4_hull {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    mcell 4 V ul = convexHull ℝ (ul.toFinset : Set V3) := by
  have hexp : mcell 4 V ul =
      if hl ul < Real.sqrt 2 then convexHull ℝ (ul.toFinset : Set V3) else (∅ : Set V3) := rfl
  rw [hexp] at hne ⊢
  split_ifs at hne ⊢
  · rfl
  · exact absurd rfl hne

theorem p20k_barV_distinct {V : Set V3} {x0 x1 x2 x3 : V3}
    (hb : barV V 3 [x0, x1, x2, x3]) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  have h0 : affDim (voronoiList V [x0]) + 1 = 4 := (hb.2 [x0] ⟨⟨[x1, x2, x3], rfl⟩, by simp⟩).2.2
  have h1 : affDim (voronoiList V [x0, x1]) + 2 = 4 := (hb.2 [x0, x1] ⟨⟨[x2, x3], rfl⟩, by
    simp⟩).2.2
  have h2 : affDim (voronoiList V [x0, x1, x2]) + 3 = 4 := (hb.2 [x0, x1, x2] ⟨⟨[x3], rfl⟩, by
    simp⟩).2.2
  have h3 : affDim (voronoiList V [x0, x1, x2, x3]) + 4 = 4 := (hb.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.2
  have contra : ∀ {ul vm : List V3} {m : ℤ}, affDim (voronoiList V ul) + (m + 1) = 4 →
      affDim (voronoiList V vm) + m = 4 →
      (ul.toFinset : Set V3) = (vm.toFinset : Set V3) → False := fun {ul vm _} hu hv hs => by
    have : voronoiList V ul = voronoiList V vm := congrArg (voronoiSet V) hs
    rw [this] at hu; omega
  refine ⟨fun h => contra h1 h0 (by subst h; ext z; simp),
    fun h => contra h2 h1 (by subst h; ext z; simp; tauto),
    fun h => contra h3 h2 (by subst h; ext z; simp; tauto),
    fun h => contra h2 h1 (by subst h; ext z; simp),
    fun h => contra h3 h2 (by subst h; ext z; simp; tauto),
    fun h => contra h3 h2 (by subst h; ext z; simp)⟩

private theorem p20k_VX_m4 (V : Set V3) (wl : List V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 wl)
    (hnull : ¬ nullSet (mcell 4 V wl)) :
    VX V (mcell 4 V wl) = (wl.toFinset : Set V3) := by
  rw [HDTFNFZ (v := 0) hs hp hb rfl hnull,
    LEPJBDJ V wl 4 hs hp hb (by omega) le_rfl (p20k_ne_empty hnull),
    TRUNCATE_SIMPLEX_REFL 3 wl hb.1]

/-- Swapping any two indices `i, j < 4` preserves `barV V 3` and `mcell 4`. -/
private theorem p20k_swap_wit {V : Set V3} {ul : List V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hne : mcell 4 V ul ≠ ∅)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    barV V 3 (leftActionList (Equiv.swap i j) ul) ∧
      mcell 4 V (leftActionList (Equiv.swap i j) ul) = mcell 4 V ul := by
  have hfix : ∀ k : ℕ, 4 ≤ k → Equiv.swap i j k = k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hperm : permutes (Equiv.swap i j) (Set.Icc 0 3) := fun k => by
    simp only [Set.mem_Icc, Nat.zero_le, true_and]
    rcases Nat.lt_or_ge k 4 with hk | hk
    · refine ⟨fun _ => ?_, fun _ => by omega⟩
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left]; omega
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; omega
    · rw [hfix k hk]
  exact ⟨QZKSYKG1 hs hp hb (by simp) hne hperm hfix rfl,
    RVFXZBU (by simp) hs hp hb hperm hfix⟩

private theorem p20k_swap01 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [b, a, c, d] ∧ mcell 4 V [b, a, c, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 0) (j := 1) (by omega) (by omega)

private theorem p20k_swap12 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, c, b, d] ∧ mcell 4 V [a, c, b, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 1) (j := 2) (by omega) (by omega)

private theorem p20k_swap23 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, b, d, c] ∧ mcell 4 V [a, b, d, c] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 2) (j := 3) (by omega) (by omega)

private theorem p20k_swap02 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [c, b, a, d] ∧ mcell 4 V [c, b, a, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 0) (j := 2) (by omega) (by omega)

private theorem p20k_swap13 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, d, c, b] ∧ mcell 4 V [a, d, c, b] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 1) (j := 3) (by omega) (by omega)

/-- Composed witness builders for the 6 edges of `[u0, u1, u2, u3]`. -/
private theorem p20k_wit_step {V : Set V3} {ul vl : List V3} {X : Set V3}
    (h1 : barV V 3 ul ∧ mcell 4 V ul = X)
    (hstep : barV V 3 ul → mcell 4 V ul ≠ ∅ → barV V 3 vl ∧ mcell 4 V vl = mcell 4 V ul)
    (hne : X ≠ ∅) : barV V 3 vl ∧ mcell 4 V vl = X := by
  have h2 := hstep h1.1 (h1.2 ▸ hne)
  exact ⟨h2.1, h2.2.trans h1.2⟩

private theorem p20k_cellParamsD_spec {V X : Set V3} {ul vl : List V3} {k : ℕ}
    (hk : k ≤ 4) (hX : X = mcell k V ul) (hb : barV V 3 ul) (his : initialSublist vl ul) :
    (cellParamsD V X vl).1 ≤ 4 ∧ barV V 3 (cellParamsD V X vl).2 ∧
      X = mcell (cellParamsD V X vl).1 V (cellParamsD V X vl).2 ∧
      initialSublist vl (cellParamsD V X vl).2 :=
  Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist vl p.2) ⟨(k, ul), hk, hb, hX, his⟩

theorem MCELL_CELL_PARAMETERS_D_EXIST (V : Set V3) (ul vl : List V3) (k : ℕ) (X : Set V3)
    (hk : k ≤ 4) (hp : Packing V) (hs : saturated V) (hX : X = mcell k V ul)
    (hb : barV V 3 ul) (his : initialSublist vl ul) (hn : ¬nullSet X) :
    (cellParamsD V X vl).1 = k := by
  have heps := p20k_cellParamsD_spec hk hX hb his
  exact (AJRIPQN V (cellParamsD V X vl).2 ul (cellParamsD V X vl).1 k hs hp heps.2.1 hb
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := heps.1; omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
    (by rw [← heps.2.2.1, ← hX, Set.inter_self]; exact hn)).1

theorem MCELL_PARAM_D_UL (V : Set V3) (ul ul' vl : List V3) (X : Set V3) (k : ℕ)
    (hk : k ≤ 4) (hp : Packing V) (hs : saturated V) (hX : X = mcell k V ul)
    (hb : barV V 3 ul) (hn : ¬nullSet X) (his : initialSublist ul' ul)
    (hvl : vl = (cellParamsD V X ul').2) :
    X = mcell k V vl ∧ barV V 3 vl ∧ initialSublist ul' vl := by
  have heps := p20k_cellParamsD_spec hk hX hb his
  subst hvl
  have hAj := AJRIPQN V ul (cellParamsD V X ul').2 k (cellParamsD V X ul').1 hs hp hb heps.2.1
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := heps.1; omega)
    (by rw [← heps.2.2.1, ← hX, Set.inter_self]; exact hn)
  exact ⟨by rw [hAj.1, ← hAj.2, ← hX], heps.2.1, heps.2.2.2⟩

private theorem p20k_dihX_m4 (V X : Set V3)
    (hp : Packing V) (hs : saturated V) (hn : ¬ nullSet X)
    (a b c d : V3) (hbarW : barV V 3 [a, b, c, d]) (hmW : mcell 4 V [a, b, c, d] = X) :
    dihX V X (a, b) = dihV a b c d := by
  have hVXw : VX V X = ({a, b, c, d} : Set V3) := by
    rw [← hmW, p20k_VX_m4 V [a, b, c, d] hp hs hbarW (hmW.symm ▸ hn)]
    ext z; simp
  have heps := p20k_cellParamsD_spec (vl := [a, b]) le_rfl hmW.symm hbarW ⟨[c, d], rfl⟩
  have hq1 : (cellParamsD V X [a, b]).1 = 4 :=
    MCELL_CELL_PARAMETERS_D_EXIST V [a, b, c, d] [a, b] 4 X le_rfl hp hs hmW.symm hbarW ⟨[c, d],
      rfl⟩ hn
  have hXw : X = mcell 4 V (cellParamsD V X [a, b]).2 := hq1 ▸ heps.2.2.1
  have hseteq : ((cellParamsD V X [a, b]).2.toFinset : Set V3) = ({a, b, c, d} : Set V3) := by
    rw [← p20k_VX_m4 V _ hp hs heps.2.1 (hXw ▸ hn), ← hXw, hVXw]
  rw [dihX]; simp only [hn, ↓reduceIte, hq1, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
  obtain ⟨yl, hy⟩ := heps.2.2.2
  have hbar := heps.2.1
  rcases yl with _ | ⟨v, _ | ⟨w, _ | _⟩⟩
  · rw [hy] at hbar; simp [barV] at hbar
  · rw [hy] at hbar; simp [barV] at hbar
  · rw [hy] at hbar hseteq
    have hdistW := p20k_barV_distinct hbar
    have hvin : v ∈ ({a, b, c, d} : Set V3) := hseteq ▸ (by simp : v ∈ ([a, b, v, w].toFinset : Set
      V3))
    have hwin : w ∈ ({a, b, c, d} : Set V3) := hseteq ▸ (by simp : w ∈ ([a, b, v, w].toFinset : Set
      V3))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvin hwin
    have hvcd : v = c ∨ v = d := by
      rcases hvin with h | h | h | h
      · exact absurd h.symm hdistW.2.1
      · exact absurd h.symm hdistW.2.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hwcd : w = c ∨ w = d := by
      rcases hwin with h | h | h | h
      · exact absurd h.symm hdistW.2.2.1
      · exact absurd h.symm hdistW.2.2.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    rcases hvcd with rfl | rfl <;> rcases hwcd with rfl | rfl
    · exact absurd rfl hdistW.2.2.2.2.2
    · rw [hy]; rfl
    · rw [hy]; exact (DIHV_SYM_2 _ _ _ _).symm
    · exact absurd rfl hdistW.2.2.2.2.2
  · rw [hy] at hbar; have hl := hbar.1; simp at hl

/-! ## Pair algebra, `dihX` swap, and `setSum` helpers -/

theorem p20k_pair_eq_pair {u v w z : V3} (huv : u ≠ v)
    (h : ({u, v} : Set V3) = {w, z}) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have hu : u = w ∨ u = z := by simpa using (Set.ext_iff.mp h u).mp (Or.inl rfl)
  have hv : v = w ∨ v = z := by simpa using (Set.ext_iff.mp h v).mp (Or.inr rfl)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

private theorem p20k_pair_ne_sh1 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w) (h : v ≠ w) :
    ({u, v} : Set V3) ≠ ({u, w} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h e.2) (fun e => huw e.1)

theorem p20k_pair_ne_gen {u v w z : V3} (huv : u ≠ v) (h1 : u ≠ w) (h2 : u ≠ z) :
    ({u, v} : Set V3) ≠ ({w, z} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h1 e.1) (fun e => h2 e.1)

theorem p20k_pair_ne_gen2 {u v w z : V3} (huv : u ≠ v) (h3 : v ≠ w) (h4 : v ≠ z) :
    ({u, v} : Set V3) ≠ ({w, z} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h4 e.2) (fun e => h3 e.2)

private theorem p20k_dihX_swap (V X : Set V3) (a b c d : V3)
    (hp : Packing V) (hs : saturated V) (hn : ¬ nullSet X)
    (hb : barV V 3 [a, b, c, d]) (hX : mcell 4 V [a, b, c, d] = X) :
    dihX V X (b, a) = dihX V X (a, b) := by
  have hfw := p20k_dihX_m4 V X hp hs hn a b c d hb hX
  obtain ⟨hbarR, hmR⟩ := p20k_swap01 hs hp hb (hX ▸ p20k_ne_empty hn)
  rw [p20k_dihX_m4 V X hp hs hn b a c d hbarR (hmR.trans hX), hfw, DIHV_SYM a b c d]

private theorem p20k_edge_term_eps {V X : Set V3} {u v : V3} (huv : u ≠ v) (f : ℝ → ℝ)
    (hsym : dihX V X (v, u) = dihX V X (u, v)) :
    dihX V X
        ((Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).1,
          (Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).2) *
      f (hl [(Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).1,
        (Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).2]) =
    dihX V X (u, v) * f (hl [u, v]) := by
  have hspec := Classical.epsilon_spec
    (p := fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}) ⟨(u, v), rfl⟩
  rcases p20k_pair_eq_pair huv hspec with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
  · rw [← e1, ← e2, hsym, HL_2, HL_2, dist_comm v u]

private theorem p20k_setSum_quad {α : Type*} {a b c d : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    setSum {a, b, c, d} f = f a + f b + f c + f d := by
  classical
  unfold setSum
  simp only [Set.toFinite ({a, b, c, d} : Set α), ↓reduceDIte, Set.Finite.toFinset_insert,
    Set.Finite.toFinset_singleton, hab, hac, had, hbc, hbd, hcd, Finset.mem_insert,
    Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem p20k_setSum_sext {α : Type*} {a b c d e g : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    setSum {a, b, c, d, e, g} f = f a + f b + f c + f d + f e + f g := by
  classical
  unfold setSum
  simp only [Set.toFinite ({a, b, c, d, e, g} : Set α), ↓reduceDIte, Set.Finite.toFinset_insert,
    Set.Finite.toFinset_singleton, hab, hac, had, hae, hag, hbc, hbd, hbe, hbg, hcd, hce, hcg,
    hde, hdg, heg, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-! ## Non-coplanarity and `DIHX_DIH_Y_lemma` -/

open Module in
private theorem p20k_span_pair_ne_top (p q : V3) :
    Submodule.span ℝ ({p, q} : Set V3) ≠ ⊤ := fun h => by
  have hle : finrank ℝ (Submodule.span ℝ ({p, q} : Set V3)) ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset V3)
    unfold Set.finrank at hh
    rw [Finset.coe_insert, Finset.coe_singleton] at hh
    exact hh.trans (Finset.card_insert_le p {q})
  rw [h, finrank_top, finrank_euclideanSpace_fin] at hle
  omega

theorem p20k_plane_null (v0 p q : V3) :
    volume ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))) = 0 := by
  have hpre : (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))
      = (fun z : V3 => -v0 + z) ⁻¹' (Submodule.span ℝ ({p, q} : Set V3)) :=
    Set.ext fun z => ⟨fun ⟨w, hw, hz⟩ => by simpa [← hz] using hw, fun h => ⟨-v0 + z, h,
      add_neg_cancel_left v0 z⟩⟩
  rw [hpre, measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule volume _ (p20k_span_pair_ne_top p q)

theorem p20k_cop_of_col {s : Set V3} {p q r w : V3} (hpq : p ≠ q)
    (hcol : Collinear ℝ ({p, q, r} : Set V3))
    (hmem : ∀ z : V3, z ∈ s → z ∈ ({p, q, r, w} : Set V3)) :
    Coplanar s :=
  ⟨p, q, w, fun z hz => by
    rcases hmem z hz with rfl | rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact (affineSpan_mono ℝ (show ({p, q} : Set V3) ⊆ {p, q, w} by
        intro x hx; rcases hx with rfl | rfl <;> simp))
        (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
    · exact subset_affineSpan ℝ _ (by simp)⟩

private theorem p20k_not_coplanar {V X : Set V3} {u0 u1 u2 u3 : V3}
    (hX4 : X = mcell 4 V [u0, u1, u2, u3]) (hn : ¬ nullSet X) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) := by
  rintro ⟨p, q, r, hsub⟩
  have hsub2 : convexHull ℝ ({u0, u1, u2, u3} : Set V3) ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set
    V3) :=
    convexHull_min hsub (affineSpan ℝ _).convex
  have hspan : (affineSpan ℝ ({p, q, r} : Set V3) : Set V3)
      ⊆ (fun z : V3 => p + z) '' (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
    have hW : affineSpan ℝ ({p, q, r} : Set V3) ≤
        AffineSubspace.mk' p (Submodule.span ℝ ({q - p, r - p} : Set V3)) := affineSpan_le.mpr <| by
      rintro z (rfl | rfl | rfl)
      · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    exact fun z hz => ⟨z -ᵥ p, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  have hvX : volume X ≤ 0 := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ p20k_ne_empty hn),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp]
    exact (measure_mono (hsub2.trans hspan)).trans_eq (p20k_plane_null p (q - p) (r - p))
  exact hn (le_antisymm hvX zero_le)

private theorem p20k_not_col_of_nc {u0 u1 u2 u3 p q r : V3} (w : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) (hpq : p ≠ q)
    (hsub : ({u0, u1, u2, u3} : Set V3) ⊆ {p, q, r, w}) :
    ¬ Collinear ℝ ({p, q, r} : Set V3) :=
  fun hcol => hnc (p20k_cop_of_col hpq hcol fun _ hz => hsub hz)

private theorem p20k_subset4 {a b c d p q r w : V3}
    (ha : a ∈ ({p, q, r, w} : Set V3)) (hb : b ∈ ({p, q, r, w} : Set V3))
    (hc : c ∈ ({p, q, r, w} : Set V3)) (hd : d ∈ ({p, q, r, w} : Set V3)) :
    ({a, b, c, d} : Set V3) ⊆ {p, q, r, w} := by
  rintro z (rfl | rfl | rfl | rfl) <;> assumption

theorem DIHX_DIH_Y_lemma (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    dihX V X (u0, u1) = dihY y1 y2 y3 y4 y5 y6 ∧
      dihX V X (u0, u2) = dihY y2 y3 y1 y5 y6 y4 ∧
      dihX V X (u0, u3) = dihY y3 y1 y2 y6 y4 y5 ∧
      dihX V X (u2, u3) = dihY y4 y3 y5 y1 y6 y2 ∧
      dihX V X (u1, u3) = dihY y5 y1 y6 y2 y4 y3 ∧
      dihX V X (u1, u2) = dihY y6 y1 y5 y3 y4 y2 := by
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hne : X ≠ ∅ := p20k_ne_empty hn
  have hnc := p20k_not_coplanar hX4 hn
  have w0 : barV V 3 [u0, u1, u2, u3] ∧ mcell 4 V [u0, u1, u2, u3] = X := ⟨hb, hX4.symm⟩
  have w02 : barV V 3 [u0, u2, u3, u1] ∧ mcell 4 V [u0, u2, u3, u1] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap12 hs hp) hne) (p20k_swap23 hs hp) hne
  have w03 : barV V 3 [u0, u3, u1, u2] ∧ mcell 4 V [u0, u3, u1, u2] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w23 : barV V 3 [u2, u3, u0, u1] ∧ mcell 4 V [u2, u3, u0, u1] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap02 hs hp) hne) (p20k_swap13 hs hp) hne
  have w13 : barV V 3 [u1, u3, u0, u2] ∧ mcell 4 V [u1, u3, u0, u2] = X :=
    p20k_wit_step (p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap13 hs hp) hne)
      (p20k_swap23 hs hp) hne
  have w12 : barV V 3 [u1, u2, u0, u3] ∧ mcell 4 V [u1, u2, u0, u3] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap12 hs hp) hne
  have t10 : dist u1 u0 = y1 := dist_comm u1 u0 ▸ hy1
  have t20 : dist u2 u0 = y2 := dist_comm u2 u0 ▸ hy2
  have t30 : dist u3 u0 = y3 := dist_comm u3 u0 ▸ hy3
  have t32 : dist u3 u2 = y4 := dist_comm u3 u2 ▸ hy4
  have t31 : dist u3 u1 = y5 := dist_comm u3 u1 ▸ hy5
  have t21 : dist u2 u1 = y6 := dist_comm u2 u1 ▸ hy6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p20k_dihX_m4 V X hp hs hn u0 u1 u2 u3 w0.1 w0.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u1 u2 u3
        (p20k_not_col_of_nc u3 hnc hd.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u2 hnc hd.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy1, hy2, hy3, hy4, hy5, hy6]
  · rw [p20k_dihX_m4 V X hp hs hn u0 u2 u3 u1 w02.1 w02.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u2 u3 u1
        (p20k_not_col_of_nc u1 hnc hd.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u3 hnc hd.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy2, hy3, hy1, t31, t21, hy4]
  · rw [p20k_dihX_m4 V X hp hs hn u0 u3 u1 u2 w03.1 w03.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u3 u1 u2
        (p20k_not_col_of_nc u2 hnc hd.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u1 hnc hd.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy3, hy1, hy2, hy6, t32, t31]
  · rw [p20k_dihX_m4 V X hp hs hn u2 u3 u0 u1 w23.1 w23.2, DIHV_SYM u2 u3 u0 u1,
      DIHV_EQ_DIH_Y_4PT_B u3 u2 u0 u1
        (p20k_not_col_of_nc u1 hnc hd.2.2.2.2.2.symm (p20k_subset4 (by simp) (by simp) (by simp) (by
          simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.2.2.symm (p20k_subset4 (by simp) (by simp) (by simp) (by
            simp))),
      t32, t30, t31, hy1, t21, t20]
  · rw [p20k_dihX_m4 V X hp hs hn u1 u3 u0 u2 w13.1 w13.2,
      DIHV_EQ_DIH_Y_4PT_B u1 u3 u0 u2
        (p20k_not_col_of_nc u2 hnc hd.2.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by
          simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by
            simp))),
      hy5, t10, hy6, hy2, t32, t30]
  · rw [p20k_dihX_m4 V X hp hs hn u1 u2 u0 u3 w12.1 w12.2,
      DIHV_EQ_DIH_Y_4PT_B u1 u2 u0 u3
        (p20k_not_col_of_nc u3 hnc hd.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by
          simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by
            simp))),
      hy6, t10, hy5, hy3, hy4, t20]

/-! ## Solid angles (`SOL_SOL_Y_EXPLICIT`) and `gammaX_gamm4fgcy` -/

theorem SOL_SOLID_TRIANGLE_probe {a b c : ℝ} (v0 v1 v2 v3 : V3)
    (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3))
    (ha : a = dihV v0 v1 v2 v3) (hb : b = dihV v0 v2 v3 v1)
    (hc : c = dihV v0 v3 v1 v2) :
    sol v0 (convexHull ℝ ({v0, v1, v2, v3} : Set V3)) = a + b + c - Real.pi :=
  SOL_SOLID_TRIANGLE v0 v1 v2 v3 hnc ha hb hc

theorem SOL_SOL_Y_EXPLICIT (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    sol u0 X = solY y1 y2 y3 y4 y5 y6 ∧
      sol u1 X = solY y1 y5 y6 y4 y2 y3 ∧
      sol u2 X = solY y4 y2 y6 y1 y5 y3 ∧
      sol u3 X = solY y4 y5 y3 y1 y2 y6 := by
  have _ := hs; have _ := hp
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hXhull : X = convexHull ℝ ({u0, u1, u2, u3} : Set V3) := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ p20k_ne_empty hn),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp]
  have hnc := p20k_not_coplanar hX4 hn
  have t10 : dist u1 u0 = y1 := dist_comm u1 u0 ▸ hy1
  have t20 : dist u2 u0 = y2 := dist_comm u2 u0 ▸ hy2
  have t30 : dist u3 u0 = y3 := dist_comm u3 u0 ▸ hy3
  have t32 : dist u3 u2 = y4 := dist_comm u3 u2 ▸ hy4
  have t31 : dist u3 u1 = y5 := dist_comm u3 u1 ▸ hy5
  have t21 : dist u2 u1 = y6 := dist_comm u2 u1 ▸ hy6
  have sol_perm : ∀ (v0 v1 v2 v3 : V3), ({u0, u1, u2, u3} : Set V3) = {v0, v1, v2, v3} →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 →
      sol v0 X = dihY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3) (dist v1 v3) (dist v1 v2)
        +
        dihY (dist v0 v2) (dist v0 v3) (dist v0 v1) (dist v3 v1) (dist v2 v1) (dist v2 v3) +
        dihY (dist v0 v3) (dist v0 v1) (dist v0 v2) (dist v1 v2) (dist v3 v2) (dist v3 v1) - Real.pi
          := by
    intro v0 v1 v2 v3 heq h01 h02 h03
    have hnc' : ¬ Coplanar ({v0, v1, v2, v3} : Set V3) := heq ▸ hnc
    have sub' : ∀ {a b c : V3} (d : V3), ({v0, v1, v2, v3} : Set V3) ⊆ {a, b, c, d} →
        a ≠ b → ¬ Collinear ℝ ({a, b, c} : Set V3) := fun d hs' hab =>
      p20k_not_col_of_nc d hnc' hab hs'
    rw [hXhull, heq, SOL_SOLID_TRIANGLE v0 v1 v2 v3 hnc' rfl rfl rfl,
      DIHV_EQ_DIH_Y_4PT_B v0 v1 v2 v3
        (sub' v3 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h01)
        (sub' v2 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h01),
      DIHV_EQ_DIH_Y_4PT_B v0 v2 v3 v1
        (sub' v1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h02)
        (sub' v3 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h02),
      DIHV_EQ_DIH_Y_4PT_B v0 v3 v1 v2
        (sub' v2 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h03)
        (sub' v1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h03)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sol_perm u0 u1 u2 u3 rfl hd.1 hd.2.1 hd.2.2.1,
      hy1, hy2, hy3, hy4, hy5, hy6, t31, t21, t32]; rfl
  · rw [sol_perm u1 u0 u3 u2 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.1.symm hd.2.2.2.2.1 hd.2.2.2.1,
      t10, hy5, hy6, t32, hy2, hy3, t20, t30, hy4]; rfl
  · rw [sol_perm u2 u1 u3 u0 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.2.2.2.1.symm hd.2.2.2.2.2
            hd.2.1.symm,
      t21, hy4, t20, t30, t10, hy5, hy1, t31, hy3]; unfold solY; ring
  · rw [sol_perm u3 u2 u1 u0 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.2.2.2.2.2.symm hd.2.2.2.2.1.symm
            hd.2.2.1.symm,
      t32, t31, t30, t10, t20, t21, hy2, hy6, hy1]; rfl

theorem gammaX_gamm4fgcy (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    volume.real X = volY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hne : X ≠ ∅ := p20k_ne_empty hn
  have hVX : VX V X = {u0, u1, u2, u3} := by
    rw [hX4, p20k_VX_m4 V _ hp hs hb (hX4 ▸ hn)]
    ext; simp
  have hvol : volume.real X = volY y1 y2 y3 y4 y5 y6 := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ hne),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp,
      volume_real_convexHull_tetra, hy1, hy2, hy3, hy4, hy5, hy6]
    simp only [volY, volXf, pow_two]
  obtain ⟨hs0, hs1, hs2, hs3⟩ := SOL_SOL_Y_EXPLICIT V X [u0, u1, u2, u3] u0 u1 u2 u3 i
    y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn rfl hy1 hy2 hy3 hy4 hy5 hy6
  obtain ⟨hd01, hd02, hd03, hd23, hd13, hd12⟩ := DIHX_DIH_Y_lemma V X [u0, u1, u2, u3]
    u0 u1 u2 u3 i y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn rfl hy1 hy2 hy3 hy4 hy5 hy6
  have w0 : barV V 3 [u0, u1, u2, u3] ∧ mcell 4 V [u0, u1, u2, u3] = X := ⟨hb, hX4.symm⟩
  have w02 := p20k_wit_step w0 (p20k_swap12 hs hp) hne
  have w03 := p20k_wit_step (p20k_wit_step w0 (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w23 := p20k_wit_step (p20k_wit_step w0 (p20k_swap02 hs hp) hne) (p20k_swap13 hs hp) hne
  have w13 := p20k_wit_step (p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne)
    (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w12 := p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap12 hs hp) hne
  have sw01 := p20k_dihX_swap V X u0 u1 u2 u3 hp hs hn w0.1 w0.2
  have sw02 := p20k_dihX_swap V X u0 u2 u1 u3 hp hs hn w02.1 w02.2
  have sw03 := p20k_dihX_swap V X u0 u3 u1 u2 hp hs hn w03.1 w03.2
  have sw23 := p20k_dihX_swap V X u2 u3 u0 u1 hp hs hn w23.1 w23.2
  have sw13 := p20k_dihX_swap V X u1 u3 u0 u2 hp hs hn w13.1 w13.2
  have sw12 := p20k_dihX_swap V X u1 u2 u0 u3 hp hs hn w12.1 w12.2
  have hedges : edgeX V X = ({({u0, u1} : Set V3), {u0, u2}, {u0, u3}, {u2, u3}, {u1, u3}, {u1, u2}}
    :
      Set (Set V3)) := by
    ext e
    simp only [edgeX, hVX, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, ha, hbv, hab⟩
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Set.pair_comm _ _)
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Set.pair_comm _ _))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))))
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _))))
      · exact absurd rfl hab
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨u0, u1, rfl, by simp, by simp, hd.1⟩
      · exact ⟨u0, u2, rfl, by simp, by simp, hd.2.1⟩
      · exact ⟨u0, u3, rfl, by simp, by simp, hd.2.2.1⟩
      · exact ⟨u2, u3, rfl, by simp, by simp, hd.2.2.2.2.2⟩
      · exact ⟨u1, u3, rfl, by simp, by simp, hd.2.2.2.2.1⟩
      · exact ⟨u1, u2, rfl, by simp, by simp, hd.2.2.2.1⟩
  refine ⟨hvol, ?_⟩
  unfold gammaX gamma4fgcy vol4f totalSolid
  rw [hvol, hVX, p20k_setSum_quad _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2,
    hs0, hs1, hs2, hs3, hedges,
    p20k_setSum_sext _
      (p20k_pair_ne_sh1 hd.1 hd.2.1 hd.2.2.2.1)
      (p20k_pair_ne_sh1 hd.1 hd.2.2.1 hd.2.2.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.1 hd.2.1)
      (p20k_pair_ne_sh1 hd.2.1 hd.2.2.1 hd.2.2.2.2.2)
      (p20k_pair_ne_gen hd.2.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.1 hd.1 hd.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.1 hd.2.1)
      (p20k_pair_ne_gen hd.2.2.2.2.2 hd.2.2.2.1.symm hd.2.2.2.2.2)
      (p20k_pair_ne_gen2 hd.2.2.2.2.2 hd.2.2.2.2.1.symm hd.2.2.2.2.2.symm)
      (p20k_pair_ne_sh1 hd.2.2.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.symm),
    p20k_edge_term_eps hd.1 lmfun sw01,
    p20k_edge_term_eps hd.2.1 lmfun sw02,
    p20k_edge_term_eps hd.2.2.1 lmfun sw03,
    p20k_edge_term_eps hd.2.2.2.2.2 lmfun sw23,
    p20k_edge_term_eps hd.2.2.2.2.1 lmfun sw13,
    p20k_edge_term_eps hd.2.2.2.1 lmfun sw12,
    hd01, hd02, hd03, hd23, hd13, hd12]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ↓reduceIte,
    HL_2, hy1, hy2, hy3, hy4, hy5, hy6]
  ring

end Kepler.Text
end

/-! ### Section: `Cell3Gamma` -/
section
/-!
# TSKAJXY 3-Cell `gammaX` Identity (`gammaX_gamma3f`) and `HJKDESR1a_1cell`

Proves the 3-cell Marchal functional identity `gammaX_gamma3f` (`TSKAJXY1.hl:3730`)
and the numeric 1-cell positivity seed `HJKDESR1a_1cell` (`TSKAJXY1.hl:5652`).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

private theorem p20g_isClosed_voronoiList (V : Set V3) (wl : List V3) :
    IsClosed (voronoiList V wl) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter fun K hK => ?_
  obtain ⟨w, _, rfl⟩ := hK
  have h : voronoiClosed V w = ⋂ u ∈ V, {x : V3 | dist x w ≤ dist x u} := by
    ext x; simp [voronoiClosed]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (Continuous.dist continuous_id continuous_const)
      (Continuous.dist continuous_id continuous_const)

private theorem p20g_closestPoint_mem {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : closestPoint K x ∈ K := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (Continuous.dist continuous_const continuous_id).continuousOn
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := by
        by_contra hc'; exact hz' (Metric.mem_closedBall.2 (dist_comm z x ▸ le_of_not_gt hc'))
      have h2 : dist x y ≤ dist x k0 := hmin ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      rw [dist_comm x k0] at h2; exact h2.trans hgt.le
  exact (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z)
    ⟨y, hy.1, hmin'⟩).1

private theorem p20g_hull4_coplanar_null {X : Set V3} {p q r t : V3}
    (hX : X = convexHull ℝ ({p, q, r, t} : Set V3))
    (hcop : Coplanar ({p, q, r, t} : Set V3)) : volume X = 0 := by
  obtain ⟨pl, ql, rl, hsub⟩ := hcop
  have hsub2 : X ⊆ (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3) := by
    rw [hX]
    refine convexHull_min (fun z hz => ?_) (affineSpan ℝ ({pl, ql, rl} : Set V3)).convex
    rcases hz with rfl | rfl | rfl | rfl <;> exact hsub (by simp)
  have hW : affineSpan ℝ ({pl, ql, rl} : Set V3) ≤
      AffineSubspace.mk' pl (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) := by
    rw [affineSpan_le]
    rintro z (rfl | rfl | rfl)
    · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
    · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
  have hspan : (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3) ⊆
      (fun z : V3 => pl + z) '' (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) :=
    fun z hz => ⟨z -ᵥ pl, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  exact le_antisymm ((measure_mono (hsub2.trans hspan)).trans_eq (p20k_plane_null pl _ _)) zero_le

private theorem p20g_mcell3_cond {V X : Set V3} {a b c d : V3}
    (hXW : X = mcell 3 V [a, b, c, d]) (hneX : X ≠ ∅) :
    hl (truncateSimplex 2 [a, b, c, d]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [a, b, c, d] := by
  by_contra hc
  exact hneX (by rw [hXW]; change mcell3 V [a, b, c, d] = ∅; simp [mcell3, hc])

private theorem p20g_apex_dist3 (V X : Set V3) (a b c d : V3)
    (hs : saturated V) (hp : Packing V) (hbarW : barV V 3 [a, b, c, d])
    (hXW : X = mcell 3 V [a, b, c, d]) (hneX : X ≠ ∅) :
    dist (mxi V [a, b, c, d]) a = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) b = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) c = Real.sqrt 2 := by
  obtain ⟨hlow, hhigh⟩ := p20g_mcell3_cond hXW hneX
  have hT2 := (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2
  have hT3 := TRUNCATE_SIMPLEX_EXPLICIT_3 a b c d
  have hsubV : ([a, b, c, d].toFinset : Set V3) ⊆ V := (hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by
    simp⟩).2.1
  have hK2ne : (voronoiList V [a, b, c]).Nonempty := affDim_nonneg_iff.1 <| by
    have h2 := (hbarW.2 [a, b, c] ⟨INITIAL_SUBLIST_APPEND [a, b, c] [d], by simp⟩).2.2
    simp only [List.length_cons, List.length_nil] at h2; omega
  have hK3ne : (voronoiList V [a, b, c, d]).Nonempty := affDim_nonneg_iff.1 <| by
    have h3 := (hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩).2.2
    simp only [List.length_cons, List.length_nil] at h3; omega
  have hw2 : omegaListN V [a, b, c, d] 2 ∈ voronoiList V [a, b, c] :=
    hT2 ▸ p20g_closestPoint_mem (hT2.symm ▸ hK2ne) (p20g_isClosed_voronoiList V _)
  have hw3 : omegaListN V [a, b, c, d] 3 ∈ voronoiList V [a, b, c] := by
    have h3 : omegaListN V [a, b, c, d] 3 ∈ voronoiList V (truncateSimplex 3 [a, b, c, d]) :=
      p20g_closestPoint_mem (hT3.symm ▸ hK3ne) (p20g_isClosed_voronoiList V _)
    rw [hT3] at h3
    unfold voronoiList voronoiSet at h3 ⊢
    refine Set.sInter_mono (fun K hK => ?_) h3
    obtain ⟨v, hv, rfl⟩ := hK
    refine ⟨v, ?_, rfl⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  obtain ⟨s, hseg, hdistS, hsmx⟩ :=
    MXI_EXPLICIT V [a, b, c, d] a b c d hs hp hbarW rfl hlow hhigh
  have hconv : Convex ℝ (voronoiList V [a, b, c]) :=
    convex_sInter fun K hK => by obtain ⟨w, _, rfl⟩ := hK; exact CONVEX_VORONOI_CLOSED V w
  have hmxi_mem : mxi V [a, b, c, d] ∈ voronoiList V [a, b, c] :=
    convexHull_min (s := {omegaListN V [a, b, c, d] 2, omegaListN V [a, b, c, d] 3})
      (fun _ hz => by rcases hz with rfl | rfl; exacts [hw2, hw3]) hconv
      (by rw [convexHull_pair, ← hsmx]; exact hseg)
  have hda : dist (mxi V [a, b, c, d]) a = Real.sqrt 2 := by
    rw [← hsmx, dist_comm]; exact hdistS
  have heq_dist : ∀ x ∈ ({a, b, c} : Set V3), dist (mxi V [a, b, c, d]) x = Real.sqrt 2 := by
    intro x hx
    have hcA : mxi V [a, b, c, d] ∈ voronoiClosed V a :=
      hmxi_mem _ ⟨a, by simp, rfl⟩
    have hx_list : x ∈ ([a, b, c].toFinset : Set V3) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    have hcX : mxi V [a, b, c, d] ∈ voronoiClosed V x := hmxi_mem _ ⟨x, hx_list, rfl⟩
    have hxV : x ∈ V := hsubV (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    have haV : a ∈ V := hsubV (by simp)
    rw [← hda]
    exact le_antisymm (hcX a haV) (hcA x hxV)
  exact ⟨hda, heq_dist b (by simp), heq_dist c (by simp)⟩

private theorem p20g_perm_wit3 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hne : mcell 3 V [u0, u1, u2, u3] ≠ ∅) (p : Equiv.Perm ℕ)
    (hperm : permutes p (Set.Icc 0 2)) (hfixp : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p [u0, u1, u2, u3]) ∧
      mcell 3 V (leftActionList p [u0, u1, u2, u3]) = mcell 3 V [u0, u1, u2, u3] :=
  ⟨QZKSYKG1 hs hp hb (by simp) hne hperm hfixp rfl,
   RVFXZBU (by simp) hs hp hb hperm hfixp⟩

private theorem p20g_swap_perm {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    permutes (Equiv.swap i j) (Set.Icc 0 2) ∧ ∀ k : ℕ, 3 ≤ k → Equiv.swap i j k = k := by
  refine ⟨fun x => ?_, fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  rw [Equiv.swap_apply_def]; split_ifs <;> simp <;> omega

private theorem p20g_dihX_edge (V X : Set V3) (u0 u1 u2 : V3)
    (hs : saturated V) (hp : Packing V) (hn : ¬ nullSet X)
    (hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3))
    {a b c d : V3} (hW : X = mcell 3 V [a, b, c, d])
    (hbarW : barV V 3 [a, b, c, d])
    (htri : ({a, b, c} : Set V3) = ({u0, u1, u2} : Set V3)) :
    dihX V X (a, b) =
      dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (dist b c) := by
  have hXne : X ≠ ∅ := fun h => hn (by rw [h]; exact measure_empty)
  have hnabc : ¬ Collinear ℝ ({a, b, c} : Set V3) := htri.symm ▸ hcol3
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [a, b] p.2 := ⟨(3, [a, b, c, d]), by omega, hbarW, hW, ⟨[c, d], rfl⟩⟩
  have heps : (cellParamsD V X [a, b]).1 ≤ 4 ∧ barV V 3 (cellParamsD V X [a, b]).2 ∧
      X = mcell (cellParamsD V X [a, b]).1 V (cellParamsD V X [a, b]).2 ∧
      initialSublist [a, b] (cellParamsD V X [a, b]).2 :=
    Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
      p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist [a, b] p.2) hex
  obtain ⟨_, hbarQ, hXw, ⟨yl, hy⟩⟩ := heps
  have hq1 : (cellParamsD V X [a, b]).1 = 3 :=
    MCELL_CELL_PARAMETERS_D_EXIST V [a, b, c, d] [a, b] 3 X (by omega) hp hs hW hbarW
      ⟨[c, d], rfl⟩ hn
  have hXQ : X = mcell 3 V (cellParamsD V X [a, b]).2 := hq1 ▸ hXw
  obtain ⟨v, w, hyl⟩ : ∃ v w, yl = [v, w] := by
    have hlen := hbarQ.1; rw [hy] at hlen
    rcases yl with _ | ⟨v, _ | ⟨w, _ | _⟩⟩ <;> simp at hlen
    exact ⟨v, w, rfl⟩
  have hq2 : (cellParamsD V X [a, b]).2 = [a, b, v, w] := by rw [hy, hyl]; rfl
  rw [hq2] at hbarQ hXQ
  have hsetQ : ([a, b, v].toFinset : Set V3) = ({a, b, c} : Set V3) := by
    have h3 : V ∩ X = ([a, b, v].toFinset : Set V3) := by
      rw [hXQ, ← (TRUNCATE_SIMPLEX_EXPLICIT_2 a b v w).2]
      exact LEPJBDJ V [a, b, v, w] 3 hs hp hbarQ (by omega) (by omega) (hXQ ▸ hXne)
    have h2 : V ∩ X = ([a, b, c].toFinset : Set V3) := by
      rw [hW, ← (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2]
      exact LEPJBDJ V [a, b, c, d] 3 hs hp hbarW (by omega) (by omega) (hW ▸ hXne)
    rw [← h3, h2]; ext z; simp
  have hdW := p20k_barV_distinct (x0 := a) (x1 := b) (x2 := v) (x3 := w) hbarQ
  have hvc : v = c := by
    have hvin : v ∈ ({a, b, c} : Set V3) := hsetQ ▸ (by simp : v ∈ ([a, b, v].toFinset : Set V3))
    rcases hvin with h | h | h
    · exact absurd h.symm hdW.2.1
    · exact absurd h.symm hdW.2.2.2.1
    · exact h
  rcases hvc with rfl
  obtain ⟨gpa, gpb, gpc⟩ := p20g_apex_dist3 V X a b v w hs hp hbarQ hXQ hXne
  have hncQ : ¬ Coplanar ({a, b, v, mxi V [a, b, v, w]} : Set V3) := fun hcop => by
    have hcq := p20g_mcell3_cond hXQ hXne
    have hxhull : X = convexHull ℝ ({a, b, v, mxi V [a, b, v, w]} : Set V3) := by
      rw [hXQ]; change mcell3 V [a, b, v, w] = _
      unfold mcell3; split_ifs with h
      · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 a b v w).2]
        congr 1; ext z; simp; tauto
      · exact absurd hcq h
    exact hn (p20g_hull4_coplanar_null hxhull hcop)
  have hnc2 : ¬ Collinear ℝ ({a, b, mxi V [a, b, v, w]} : Set V3) := fun hcol =>
    hncQ (p20k_cop_of_col (w := v) hdW.1 hcol (fun _ hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
  have f1 := DIHV_EQ_DIH_Y_4PT_B a b v (mxi V [a, b, v, w]) hnabc hnc2
  simp only [dihX, hn, ite_false, hq1, Nat.reduceEqDiff, ite_true, hq2, dihu3, elV,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [f1, dist_comm a (mxi V [a, b, v, w]), gpa, dist_comm v (mxi V [a, b, v, w]), gpc,
    dist_comm b (mxi V [a, b, v, w]), gpb]

private theorem p20g_dihY_rev (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a f e d c b := by
  unfold dihY dihXf
  rw [show deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
      deltaX (a * a) (f * f) (e * e) (d * d) (c * c) (b * b) by unfold deltaX; ring,
    show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
      deltaX4 (a * a) (f * f) (e * e) (d * d) (c * c) (b * b) by unfold deltaX4; ring]

private theorem p20g_edge_term_eps2 {V X : Set V3} {u v : V3} (huv : u ≠ v) (f : ℝ → ℝ)
    (hsym : dihX V X (v, u) = dihX V X (u, v)) (q : V3 × V3)
    (hq : ({u, v} : Set V3) = {q.1, q.2}) :
    dihX V X q * f (hl [q.1, q.2]) = dihX V X (u, v) * f (hl [u, v]) := by
  rcases q with ⟨a, b⟩
  rcases p20k_pair_eq_pair huv hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [hsym, HL_2, HL_2, dist_comm v u]

private theorem p20g_setSum_triple {α : Type*} {a b c : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setSum ({a, b, c} : Set α) f = f a + f b + f c := by
  classical
  unfold setSum
  simp only [Set.toFinite, dite_true, Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
  simp [hab, hac, hbc, add_assoc]

private theorem p20g_sol_tetra {X : Set V3} {p q r m : V3} {dpq dpr dqr : ℝ}
    (hX : X = convexHull ℝ ({p, q, r, m} : Set V3))
    (hnc : ¬ Coplanar ({p, q, r, m} : Set V3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hpm' : p ≠ m)
    (hdpq : dist p q = dpq) (hdpr : dist p r = dpr) (hdqr : dist q r = dqr)
    (hpm : dist p m = Real.sqrt 2) (hqm : dist q m = Real.sqrt 2) (hrm : dist r m = Real.sqrt 2) :
    sol p X = solY dpq dpr (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) dqr := by
  have hncf : ∀ {a b c : V3} (d : V3), a ≠ b →
      (∀ z, z ∈ ({p, q, r, m} : Set V3) → z ∈ ({a, b, c, d} : Set V3)) →
      ¬ Collinear ℝ ({a, b, c} : Set V3) :=
    fun d hab hsub hcol => hnc (p20k_cop_of_col (w := d) hab hcol hsub)
  have s := SOL_SOLID_TRIANGLE (a := dihV p q r m) (b := dihV p r m q) (c := dihV p m q r)
    p q r m hnc rfl rfl rfl
  rw [← hX] at s
  rw [DIHV_EQ_DIH_Y_4PT_B p q r m (hncf m hpq fun _ h => h)
      (hncf r hpq fun _ h => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        tauto),
    DIHV_EQ_DIH_Y_4PT_B p r m q
      (hncf q hpr fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto)
      (hncf m hpr fun _ h => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        tauto),
    DIHV_EQ_DIH_Y_4PT_B p m q r
      (hncf r hpm' fun _ h => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        tauto)
      (hncf q hpm' fun _ h => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
        tauto),
    hdpq, hdpr, hpm, hqm, hrm, dist_comm m r, hrm, dist_comm m q, hqm, hdqr,
    dist_comm r q, hdqr] at s
  exact s

/-- HOL `gammaX_gamma3f` (TSKAJXY1.hl:4178). -/
theorem gammaX_gamma3f (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hX : X = mcell 3 V ul) (hn : ¬ nullSet X) (hul : ul = [u0, u1, u2, u3])
    (hy4 : dist u1 u2 = y4) (hy5 : dist u0 u2 = y5) (hy6 : dist u0 u1 = y6) :
    volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 ∧
      sol u0 X = solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      sol u1 X = solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      sol u2 X = solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      gammaX V X lmfun = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun := by
  subst hul
  have hd := p20k_barV_distinct hb
  have e10 : dist u1 u0 = y6 := dist_comm u1 u0 ▸ hy6
  have e20 : dist u2 u0 = y5 := dist_comm u2 u0 ▸ hy5
  have e21 : dist u2 u1 = y4 := dist_comm u2 u1 ▸ hy4
  have hXne : X ≠ ∅ := fun h => hn (by rw [h]; exact measure_empty)
  set m := mxi V [u0, u1, u2, u3]
  obtain ⟨dm0, dm1, dm2⟩ := p20g_apex_dist3 V X u0 u1 u2 u3 hs hp hb hX hXne
  have d0m : dist u0 m = Real.sqrt 2 := dist_comm u0 m ▸ dm0
  have d1m : dist u1 m = Real.sqrt 2 := dist_comm u1 m ▸ dm1
  have d2m : dist u2 m = Real.sqrt 2 := dist_comm u2 m ▸ dm2
  have hcq := p20g_mcell3_cond hX hXne
  have hX3u : X = convexHull ℝ ({u0, u1, u2, m} : Set V3) := by
    rw [hX]; change mcell3 V [u0, u1, u2, u3] = _
    unfold mcell3; split_ifs with h
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      congr 1; ext z; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]; tauto
    · exact absurd hcq h
  have hnc : ¬ Coplanar ({u0, u1, u2, m} : Set V3) := fun hcop =>
    hn (p20g_hull4_coplanar_null hX3u hcop)
  have hVX : VX V X = ({u0, u1, u2} : Set V3) := by
    rw [HDTFNFZ (v := u0) hs hp hb hX hn, hX,
      LEPJBDJ V [u0, u1, u2, u3] 3 hs hp hb (by omega) (by omega) (hX ▸ hXne),
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    ext z; simp
  have hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3) := fun hcol =>
    hnc (p20k_cop_of_col hd.1 hcol (fun _ hz => hz))
  have hne_m : ∀ {x : V3}, dist x m = Real.sqrt 2 → x ≠ m := fun hdx h => by
    rw [h, dist_self] at hdx; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hvol : volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hX3m : X = convexHull ℝ ({m, u0, u1, u2} : Set V3) := by
      rw [hX3u]; congr 1; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hX3m, volume_real_convexHull_tetra m u0 u1 u2, dm0, dm1, dm2, hy4, hy5, hy6]
    simp [volY, volXf, sq]
  have eq021 : ({u0, u2, u1, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq102 : ({u1, u0, u2, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq210 : ({u2, u1, u0, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have s0 := p20g_sol_tetra (eq021.symm ▸ hX3u) (eq021.symm ▸ hnc)
    hd.2.1 hd.1 (hne_m d0m) hy5 hy6 e21 d0m d2m d1m
  have s1 := p20g_sol_tetra (eq102.symm ▸ hX3u) (eq102.symm ▸ hnc)
    hd.1.symm hd.2.2.2.1 (hne_m d1m) e10 hy4 hy5 d1m d0m d2m
  have s2 := p20g_sol_tetra (eq210.symm ▸ hX3u) (eq210.symm ▸ hnc)
    hd.2.2.2.1.symm hd.2.1.symm (hne_m d2m) e21 e20 e10 d2m d1m d0m
  -- Permutations of `[u0, u1, u2, u3]` fixing index 3
  have mk_dih : ∀ {a b c : V3} (p : Equiv.Perm ℕ),
      permutes p (Set.Icc 0 2) → (∀ j, 3 ≤ j → p j = j) →
      leftActionList p [u0, u1, u2, u3] = [a, b, c, u3] →
      ({a, b, c} : Set V3) = {u0, u1, u2} →
      dihX V X (a, b) =
        dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (dist b c) := by
    intro a b c p hpm hfx hla htri
    have hw := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb (hX ▸ hXne) p hpm hfx
    rw [hla] at hw
    exact p20g_dihX_edge V X u0 u1 u2 hs hp hn hcol3 (hX.trans hw.2.symm) hw.1 htri
  have hsw01 := p20g_swap_perm (i := 0) (j := 1) (by omega) (by omega)
  have hsw12 := p20g_swap_perm (i := 1) (j := 2) (by omega) (by omega)
  have hsw02 := p20g_swap_perm (i := 0) (j := 2) (by omega) (by omega)
  have dX01 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hcol3 hX hb rfl
  have dX10 := mk_dih (a := u1) (b := u0) (c := u2) (Equiv.swap 0 1) hsw01.1 hsw01.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX02 := mk_dih (a := u0) (b := u2) (c := u1) (Equiv.swap 1 2) hsw12.1 hsw12.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX21 := mk_dih (a := u2) (b := u1) (c := u0) (Equiv.swap 0 2) hsw02.1 hsw02.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX20 := mk_dih (a := u2) (b := u0) (c := u1) ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
    (fun x => (hsw01.1 x).trans (hsw02.1 _))
    (fun j hj => by simp [Equiv.trans_apply, hsw01.2 j hj, hsw02.2 j hj])
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def])
    (by ext; simp; tauto)
  have dX12 := mk_dih (a := u1) (b := u2) (c := u0) ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
    (fun x => (hsw02.1 x).trans (hsw01.1 _))
    (fun j hj => by simp [Equiv.trans_apply, hsw02.2 j hj, hsw01.2 j hj])
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def])
    (by ext; simp; tauto)
  have fD01 : dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX01, hy6, hy5, hy4]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD10 : dihX V X (u1, u0) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX10, e10, hy4, hy5]
  have fD02 : dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX02, hy5, hy6, e21]
  have fD20 : dihX V X (u2, u0) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX20, e20, e21, hy6]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD12 : dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX12, hy4, e10, e20]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD21 : dihX V X (u2, u1) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX21, e21, e20, e10]
  have hedges : edgeX V X = ({({u1, u0} : Set V3), {u0, u2}, {u2, u1}} : Set (Set V3)) := by
    ext e; simp only [edgeX, Set.mem_ofPred_eq, hVX]
    constructor
    · rintro ⟨a, b, rfl, ha, hbv, hab⟩
      rcases ha with rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [Set.pair_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨u1, u0, rfl, by simp, by simp, hd.1.symm⟩
      · exact ⟨u0, u2, rfl, by simp, by simp, hd.2.1⟩
      · exact ⟨u2, u1, rfl, by simp, by simp, hd.2.2.2.1.symm⟩
  refine ⟨hvol, s0, s1, s2, fD01, fD02, fD12, ?_⟩
  unfold gammaX gamma3f vol3r vol3f
  rw [hvol, show totalSolid V X = sol u0 X + sol u1 X + sol u2 X from by
      unfold totalSolid; rw [hVX]; exact p20g_setSum_triple _ hd.1 hd.2.1 hd.2.2.2.1,
    s0, s1, s2, hedges, p20g_setSum_triple _
      (p20k_pair_ne_gen hd.1.symm hd.1.symm hd.2.2.2.1)
      (p20k_pair_ne_gen2 hd.1.symm hd.2.1 hd.1)
      (p20k_pair_ne_gen hd.2.1 hd.2.1 hd.1)]
  rw [p20g_edge_term_eps2 hd.1.symm lmfun (fD01.trans fD10.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u1, u0} : Set V3) = {r.1, r.2}) ⟨(u1, u0),
          rfl⟩),
    p20g_edge_term_eps2 hd.2.1 lmfun (fD20.trans fD02.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u0, u2} : Set V3) = {r.1, r.2}) ⟨(u0, u2),
          rfl⟩),
    p20g_edge_term_eps2 hd.2.2.2.1.symm lmfun (fD12.trans fD21.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u2, u1} : Set V3) = {r.1, r.2}) ⟨(u2, u1),
          rfl⟩),
    fD10, fD02, fD21, HL_2, HL_2, HL_2, e10, hy5, e21]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ite_true]
  unfold solY; ring

/-- HOL `HJKDESR1a_1cell` (TSKAJXY1.hl:5652). -/
theorem HJKDESR1a_1cell : 0 < 8 * Real.pi * Real.sqrt 2 / 3 - 8 * mm1 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have ha : Real.arccos (1 / 3) ≤ Real.pi / 2 - 1 / 3 := by
    have hstep := Real.arccos_le_arccos
      ((Real.cos_pi_div_two_sub (1 / 3)).trans_le (Real.sin_lt (by norm_num)).le)
    rwa [Real.arccos_cos (by linarith) (by linarith)] at hstep
  have hsol : sol0 ≤ Real.pi / 2 - 1 := by change 3 * Real.arccos (1 / 3) - Real.pi ≤ _; linarith
  have htau : 0 < tau0 := by change 0 < 4 * Real.pi - 20 * sol0; linarith
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have key : 0 < Real.pi * tau0 - 6 * sol0 := by
    have h1 : Real.pi * tau0 - 6 * sol0 = 4 * Real.pi ^ 2 - (20 * Real.pi + 6) * sol0 := by
      change Real.pi * (4 * Real.pi - 20 * sol0) - 6 * sol0 = _; ring
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left hsol (show (0 : ℝ) ≤ 20 * Real.pi + 6 by positivity)
    nlinarith [hpi1, hpi2]
  change 0 < 8 * Real.pi * Real.sqrt 2 / 3 - 8 * (sol0 * Real.sqrt 8 / tau0)
  rw [h8, show 8 * Real.pi * Real.sqrt 2 / 3 - 8 * (sol0 * (2 * Real.sqrt 2) / tau0) =
    8 * Real.sqrt 2 / (3 * tau0) * (Real.pi * tau0 - 6 * sol0) by field_simp; ring]
  positivity

end Kepler.Text
end
