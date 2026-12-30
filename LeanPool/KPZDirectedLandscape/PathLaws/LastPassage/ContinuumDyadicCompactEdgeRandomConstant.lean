/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumCompactModulusDyadicBox
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeTails
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicStationarySymmetries
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMesh
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicPositiveEdgeTail

/-! # Continuum dyadic compact edge random constant -/

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

/-- The spatial and temporal exponents for the clipped grid use the anisotropic
lattice of DV, specialized here to the duration chart. -/
def compactEdgePower (j : Fin 4) : ℕ := if j.val < 2 then 2 else 3

/-- The base dyadic exponent in the compact box of DOV `P:mod-land`. -/
def compactEdgeBaseExponent (B : CompactModulusDyadicBox) (j : Fin 4) : ℤ :=
  if j.val < 2 then B.eH else B.eh

/-- The target grid refines its target coordinate at rate p and every other
coordinate at rate 2p, as in `clippedPositiveEdgeFamily_card`. -/
def compactEdgeRate (i j : Fin 4) : ℕ :=
  if j = i then compactEdgePower j else 2 * compactEdgePower j

/-- The initial absolute scale offset for a compact target grid. The exact
dyadic clipping and scale are Lean constructions implementing the geometry
needed for DOV `L:levy-est`. -/
def compactEdgeOffset (B : CompactModulusDyadicBox) (K : ℤ) (j : Fin 4) : ℕ :=
  ((compactEdgePower j : ℤ) * K - compactEdgeBaseExponent B j).toNat

/-- The number of positive mesh steps in each coordinate of a clipped target
level, using the box widths of `compactModulusBoxWidth`. -/
noncomputable def compactEdgeGridWidth (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (j : Fin 4) : ℕ :=
  compactModulusBoxWidth B j *
    2 ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j) n

/-- The exact positive edges of a clipped target grid, using DV's anisotropic
lattice. The clipping and integer exponents are Lean constructions. -/
noncomputable def compactEdgeFamily (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) :=
  anisotropicPositiveEdgeFamily (compactEdgeGridWidth B K i n)

/-- The actual changed coordinate determines the physical mesh of an edge,
using `clippedPhysicalMesh` (DOV `L:levy-est`). -/
noncomputable def compactEdgeMesh (B : CompactModulusDyadicBox) (K : ℤ)
    (i j : Fin 4) (n : ℕ) : ℝ :=
  clippedPhysicalMesh (compactEdgeBaseExponent B j) ((compactEdgePower j : ℤ) * K)
    (compactEdgeRate i j) n

/-- The physical lower endpoint of a positive edge, with the signed box
origin and mesh of its target grid (DOV `L:levy-est`). -/
noncomputable def compactEdgeLowerVertex (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) : Fin 4 → ℝ :=
  fun j => compactModulusBoxOrigin B j +
    (e.val.2 j : ℕ) * compactEdgeMesh B K i j n

/-- The physical upper endpoint increases the actual edge coordinate by one
mesh step, as in `anisotropicPositiveEdgeFamily` (DOV `L:levy-est`). -/
noncomputable def compactEdgeUpperVertex (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) : Fin 4 → ℝ :=
  fun j => compactEdgeLowerVertex B K i n e j +
    if j = e.val.1 then compactEdgeMesh B K i j n else 0

/-- Each clipped physical edge has positive length, by the integer-power
construction `clippedPhysicalMesh` (DOV `L:levy-est`). -/
theorem compactEdgeMesh_pos (B : CompactModulusDyadicBox) (K : ℤ)
    (i j : Fin 4) (n : ℕ) : 0 < compactEdgeMesh B K i j n := by
  simp only [compactEdgeMesh, clippedPhysicalMesh]
  positivity

/-- The exact clipped edge lists have the count from
`clippedPositiveEdgeFamily_card` (DOV `L:levy-est`). -/
theorem compactEdgeFamily_card (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) :
    (compactEdgeFamily B K i n).card ≤
      4 * (∏ j : Fin 4, (compactModulusBoxWidth B j + 1)) * 2 ^ (24 * n) := by
  apply clippedPositiveEdgeFamily_card
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [compactEdgeRate, compactEdgePower]

/-- When the common scale dominates the base exponent, the clipped mesh is
the box base mesh divided by the subdivision count, by
`clippedPhysicalMesh_eq_subdivision` (DOV `L:levy-est`). -/
theorem compactEdgeMesh_eq_subdivision (B : CompactModulusDyadicBox) (K : ℤ)
    (i j : Fin 4) (n : ℕ)
    (hK : compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K) :
    compactEdgeMesh B K i j n = compactModulusBoxMesh B j /
      2 ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j) n := by
  obtain ⟨_, _, _, _, hmesh₀, hmesh₁, hmesh₂, hmesh₃⟩ :=
    compactModulusBox_origin_mesh_dyadic B
  have hbase : (2 : ℝ) ^ compactEdgeBaseExponent B j = compactModulusBoxMesh B j := by
    fin_cases j
    · change (2 : ℝ) ^ B.eH = compactModulusBoxMesh B 0
      rw [hmesh₀]
    · change (2 : ℝ) ^ B.eH = compactModulusBoxMesh B 1
      rw [hmesh₁]
    · change (2 : ℝ) ^ B.eh = compactModulusBoxMesh B 2
      rw [hmesh₂]
    · change (2 : ℝ) ^ B.eh = compactModulusBoxMesh B 3
      rw [hmesh₃]
  rw [compactEdgeMesh, clippedPhysicalMesh_eq_subdivision _ _ hK, hbase]
  rfl

/-- Both endpoints of every listed edge belong to the physical compact box.
This applies `clippedPhysicalMesh_eq_subdivision` and the bounds encoded by
`anisotropicPositiveEdgeFamily` (DOV `L:levy-est`). -/
theorem compactEdgeVertices_mem (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) :
    compactEdgeLowerVertex B K i n e ∈ compactModulusBox B ∧
    compactEdgeUpperVertex B K i n e ∈ compactModulusBox B := by
  have hmesh (j : Fin 4) : 0 < compactModulusBoxMesh B j := by
    have hH : 0 < B.H := by rw [B.hHpow]; positivity
    have hh : 0 < B.h := by rw [B.hhpow]; positivity
    fin_cases j
    · exact hH
    · exact hH
    · exact hh
    · exact hh
  have hstep (j : Fin 4) := compactEdgeMesh_eq_subdivision B K i j n (hK j)
  have hbound (j : Fin 4) : (e.val.2 j : ℕ) ≤ compactEdgeGridWidth B K i n j := by
    exact Nat.lt_succ_iff.mp (e.val.2 j).isLt
  have hedge : (e.val.2 e.val.1 : ℕ) < compactEdgeGridWidth B K i n e.val.1 := by
    have he := e.property
    simpa [compactEdgeFamily, anisotropicPositiveEdgeFamily] using he
  have hcoord (j : Fin 4) (q : ℕ) (hq : q ≤ compactEdgeGridWidth B K i n j) :
      compactModulusBoxOrigin B j ≤ compactModulusBoxOrigin B j + q * compactEdgeMesh B K i j n ∧
      compactModulusBoxOrigin B j + q * compactEdgeMesh B K i j n ≤
        compactModulusBoxOrigin B j + compactModulusBoxWidth B j * compactModulusBoxMesh B j := by
    have hs : 0 < (2 : ℝ) ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i
      j) n := by positivity
    have hqR : (q : ℝ) ≤ (compactModulusBoxWidth B j : ℝ) *
        (2 : ℝ) ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j) n := by
      exact_mod_cast hq
    constructor
    · have hp := compactEdgeMesh_pos B K i j n
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hp.le)
    · rw [hstep j]
      have hh := (div_le_iff₀ hs).2 hqR
      have hp := mul_le_mul_of_nonneg_right hh (hmesh j).le
      have heq : (q : ℝ) * (compactModulusBoxMesh B j / 2 ^ clippedSubdivisionExponent
        (compactEdgeOffset B K j) (compactEdgeRate i j) n) =
          ((q : ℝ) / 2 ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j)
            n) * compactModulusBoxMesh B j := by ring
      rw [heq]
      simpa only [add_comm] using add_le_add_right hp (compactModulusBoxOrigin B j)
  constructor
  · intro j
    exact hcoord j _ (hbound j)
  · intro j
    by_cases hj : j = e.val.1
    · subst j
      have hc := hcoord e.val.1 ((e.val.2 e.val.1 : ℕ) + 1) (Nat.succ_le_iff.mpr hedge)
      simpa [compactEdgeUpperVertex, compactEdgeLowerVertex, Nat.cast_add, add_mul, add_assoc] using
        hc
    · simpa [compactEdgeUpperVertex, compactEdgeLowerVertex, hj] using hcoord j _ (hbound j)

/-- A common dyadic increment scale dominates every base mesh exponent and
is at most four times √b. This scale is constructed in Lean for the clipped
geometry implementing DOV `L:levy-est`, using `exists_dyadicScaleBracket`
and the bounds of `CompactModulusDyadicBox`. -/
theorem exists_compactEdge_scale (B : CompactModulusDyadicBox) :
    ∃ K : ℤ, (∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K) ∧
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b := by
  have hb : 0 < B.b := by linarith [B.hb]
  have hH : 0 < B.H := by linarith [B.hH.1, B.hb]
  have hd : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
  have hdle : B.d₀ ≤ 1 := B.hd₀.2.trans B.hε₁
  have hratio : B.d₀ / (2 * B.H) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * B.H)).2
    nlinarith [B.hH.1, B.hb]
  have hhle : B.h ≤ 1 := by
    have hp : (B.d₀ / (2 * B.H)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hratio
    exact B.hh.2.trans hp
  have hsq : 1 ≤ Real.sqrt B.H := by
    have hs := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ B.H by linarith [B.hH.1, B.hb])
    simpa using hs
  obtain ⟨k, hk₀, hk₁⟩ := exists_dyadicScaleBracket (Real.sqrt_pos.2 hH)
  let K := k + 1
  have hR : Real.sqrt B.H ≤ (2 : ℝ) ^ K := hk₁.le
  have hK : 0 ≤ K := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    simpa using hsq.trans hR
  have hHpow : B.eH ≤ 2 * K := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    rw [← B.hHpow]
    have hs := Real.sq_sqrt hH.le
    have hr : (Real.sqrt B.H) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
    rw [hs] at hr
    convert hr using 1
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
    ring
  have hhpow : B.eh ≤ 0 := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    simpa [← B.hhpow] using hhle
  refine ⟨K, ?_, hR, ?_⟩
  · intro j
    fin_cases j <;> simp [compactEdgeBaseExponent, compactEdgePower] <;> omega
  · have hRupper : (2 : ℝ) ^ K ≤ 2 * Real.sqrt B.H := by
      dsimp [K]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      nlinarith [hk₀]
    have hs : Real.sqrt B.H ≤ 2 * Real.sqrt B.b := by
      have hs₁ := Real.sqrt_le_sqrt B.hH.2
      have hs₂ : Real.sqrt (2 * B.b) ≤ 2 * Real.sqrt B.b := by
        have hsqb := Real.sq_sqrt hb.le
        have hsqd := Real.sq_sqrt (show 0 ≤ 2 * B.b by positivity)
        have hn := Real.sqrt_nonneg (2 * B.b)
        have hn2 := Real.sqrt_nonneg B.b
        nlinarith
      exact hs₁.trans hs₂
    nlinarith

-- Integer dyadic powers are dyadic clocks: negative exponents supply the
-- denominator and nonnegative exponents supply an integer numerator.
private theorem compactEdge_zpow_dyadic (a : ℤ) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * (2 : ℝ) ^ a = z := by
  cases a with
  | ofNat m =>
      refine ⟨0, (2 : ℤ) ^ m, ?_⟩
      simp
  | negSucc m =>
      refine ⟨m + 1, 1, ?_⟩
      simp only [zpow_negSucc, Int.cast_one, pow_succ]
      have h : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp

-- The clock closure operations keep affine dyadic vertex coordinates dyadic.
private theorem compactEdge_dyadic_add {x y : ℝ}
    (hx : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * x = z)
    (hy : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * y = z) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * (x + y) = z :=
  (dyadicClockAdd ⟨x, hx⟩ ⟨y, hy⟩).property

private theorem compactEdge_dyadic_nat_mul (q : ℕ) {x : ℝ}
    (hx : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * x = z) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * ((q : ℝ) * x) = z := by
  obtain ⟨k, z, hz⟩ := hx
  refine ⟨k, (q : ℤ) * z, ?_⟩
  push_cast
  rw [← hz]
  ring

private theorem compactEdge_dyadic_neg {x : ℝ}
    (hx : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * x = z) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * (-x) = z :=
  (dyadicClockNeg ⟨x, hx⟩).property

/-- Every coordinate of both physical clipped-edge vertices is dyadic. The
signed origins use `compactModulusBox_origin_mesh_dyadic`; affine vertices
and the integer-power formula for the clipped mesh are Lean constructions
for the exact dyadic clipping of DOV `L:levy-est`. -/
theorem compactEdgeVertices_dyadic (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (j : Fin 4) :
    (∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactEdgeLowerVertex B K i n e j = z) ∧
    (∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactEdgeUpperVertex B K i n e j = z) := by
  obtain ⟨ho₀, ho₁, ho₂, ho₃, _, _, _, _⟩ := compactModulusBox_origin_mesh_dyadic B
  have ho : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B j = z := by
    fin_cases j
    · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B (0 : Fin 4) = z
      rw [ho₀]; exact compactEdge_dyadic_neg (compactEdge_zpow_dyadic B.eH)
    · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B (1 : Fin 4) = z
      rw [ho₁]; exact compactEdge_dyadic_neg (compactEdge_zpow_dyadic B.eH)
    · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B (2 : Fin 4) = z
      rw [ho₂]; exact compactEdge_dyadic_neg (compactEdge_zpow_dyadic B.eH)
    · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B (3 : Fin 4) = z
      rw [ho₃]; exact compactEdge_zpow_dyadic B.ed
  have hm : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactEdgeMesh B K i j n = z := by
    exact compactEdge_zpow_dyadic _
  have hl : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactEdgeLowerVertex B K i n e j = z :=
    compactEdge_dyadic_add ho (compactEdge_dyadic_nat_mul _ hm)
  refine ⟨hl, ?_⟩
  by_cases hj : j = e.val.1
  · simpa [compactEdgeUpperVertex, hj] using compactEdge_dyadic_add hl hm
  · simpa [compactEdgeUpperVertex, hj] using hl

/-- The strict dyadic slab associated with either endpoint of a clipped edge.
Its endpoints are the chart time and time plus duration, using
`compactEdgeVertices_mem` and `compactEdgeVertices_dyadic`
(DOV `L:levy-est`). -/
noncomputable def compactEdgeSlab (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (upper : Bool) : DyadicInterval := by
  let p := if upper then compactEdgeUpperVertex B K i n e else compactEdgeLowerVertex B K i n e
  have hp : p ∈ compactModulusBox B := by
    cases upper <;> simp [p, (compactEdgeVertices_mem B K hK i n e).1,
      (compactEdgeVertices_mem B K hK i n e).2]
  have hdy (j : Fin 4) : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * p j = z := by
    cases upper <;> simp [p, (compactEdgeVertices_dyadic B K i n e j).1,
      (compactEdgeVertices_dyadic B K i n e j).2]
  have hd : 0 < p 3 := by
    have h := (compactModulusBox_spatial_duration_bounds B hp).2.2
    have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
    exact hd₀.trans_le h
  exact ⟨(⟨p 2, hdy 2⟩, ⟨p 2 + p 3, (dyadicClockAdd ⟨p 2, hdy 2⟩ ⟨p 3, hdy 3⟩).property⟩),
      by linarith⟩

/-- The absolute stationary-field difference across an actual clipped edge,
with `compactEdgeSlab` providing its dyadic time intervals (DOV `P:mod-land`). -/
noncomputable def compactEdgeIncrement (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (f : DyadicLandscape) : ℝ :=
  |dyadicStationary f (compactEdgeSlab B K hK i n e false)
      (compactEdgeLowerVertex B K i n e 0, compactEdgeLowerVertex B K i n e 1) -
    dyadicStationary f (compactEdgeSlab B K hK i n e true)
      (compactEdgeUpperVertex B K i n e 0, compactEdgeUpperVertex B K i n e 1)|

/-- Each actual edge increment is measurable, by `measurable_dyadicStationary`
and measurable evaluation (DOV `P:mod-land`). -/
theorem compactEdgeIncrement_measurable (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) :
    Measurable (compactEdgeIncrement B K hK i n e) := by
  have heval (I : DyadicInterval) (x : ℝ × ℝ) :
      Measurable (fun f : DyadicLandscape => dyadicStationary f I x) := by
    have hfield : Measurable (fun f : DyadicLandscape => dyadicStationary f I) :=
      (measurable_pi_apply I).comp measurable_dyadicStationary
    exact (ContinuousMap.measurable_eval x).comp hfield
  exact ((heval _ _).sub (heval _ _)).abs

/-- A positive edge changes exactly its listed coordinate by its physical
mesh, directly from `compactEdgeUpperVertex` (DOV `L:levy-est`). -/
theorem compactEdgeVertices_step (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (j : Fin 4) :
    compactEdgeUpperVertex B K i n e j - compactEdgeLowerVertex B K i n e j =
      if j = e.val.1 then compactEdgeMesh B K i j n else 0 := by
  simp [compactEdgeUpperVertex]

/-- A time or duration edge has endpoint displacement equal to its mesh,
and the mesh satisfies the compact cutoff, by `duration_chart_time_edge`,
`duration_chart_duration_edge`, and `clippedPhysicalMesh_le_base`
(DOV `P:mod-land`). -/
theorem compactEdge_time_parameters (B : CompactModulusDyadicBox) (K : ℤ)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n)
    (ht : 2 ≤ e.val.1.val) :
    compactModulusChartTau (compactEdgeLowerVertex B K i n e)
      (compactEdgeUpperVertex B K i n e) = compactEdgeMesh B K i e.val.1 n ∧
    compactEdgeMesh B K i e.val.1 n ≤ (B.d₀ / (2 * B.H)) ^ 3 := by
  have hm : compactEdgeMesh B K i e.val.1 n ≤ B.h := by
    have h := clippedPhysicalMesh_le_base (compactEdgeBaseExponent B e.val.1)
      ((compactEdgePower e.val.1 : ℤ) * K) (compactEdgeRate i e.val.1) n
    have hj : e.val.1 = 2 ∨ e.val.1 = 3 := by
      omega
    rcases hj with hj | hj <;> simpa [compactEdgeMesh, compactEdgeBaseExponent, hj, B.hhpow] using h
  refine ⟨?_, hm.trans B.hh.2⟩
  have hj : e.val.1 = 2 ∨ e.val.1 = 3 := by
    omega
  rcases hj with hj | hj
  · have ht₂ := compactEdgeVertices_step B K i n e 2
    have ht₃ := compactEdgeVertices_step B K i n e 3
    simp [hj] at ht₂ ht₃
    rw [compactModulusChartTau_time _ _ (by linarith)]
    rw [abs_of_nonpos (by linarith [compactEdgeMesh_pos B K i 2 n])]
    simpa [hj] using (show -(compactEdgeLowerVertex B K i n e 2 -
      compactEdgeUpperVertex B K i n e 2) = compactEdgeMesh B K i 2 n by linarith)
  · have ht₂ := compactEdgeVertices_step B K i n e 2
    have ht₃ := compactEdgeVertices_step B K i n e 3
    simp [hj] at ht₂ ht₃
    rw [compactModulusChartTau_duration _ _ (by linarith)]
    rw [abs_of_nonpos (by linarith [compactEdgeMesh_pos B K i 3 n])]
    simpa [hj] using (show -(compactEdgeLowerVertex B K i n e 3 -
      compactEdgeUpperVertex B K i n e 3) = compactEdgeMesh B K i 3 n by linarith)

/-- A spatial edge stays on the same slab, since its time and duration
coordinates do not change, and its maximum spatial displacement is its
physical mesh. This is a direct endpoint-coordinate reduction for the
compact box used in DOV `P:mod-land`. -/
theorem compactEdge_spatial_parameters (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n)
    (hs : e.val.1.val < 2) :
    compactEdgeSlab B K hK i n e false = compactEdgeSlab B K hK i n e true ∧
    max |compactEdgeLowerVertex B K i n e 0 - compactEdgeUpperVertex B K i n e 0|
      |compactEdgeLowerVertex B K i n e 1 - compactEdgeUpperVertex B K i n e 1| =
        compactEdgeMesh B K i e.val.1 n := by
  have hj : e.val.1 = 0 ∨ e.val.1 = 1 := by omega
  have h2 := compactEdgeVertices_step B K i n e 2
  have h3 := compactEdgeVertices_step B K i n e 3
  have h2eq : compactEdgeLowerVertex B K i n e 2 = compactEdgeUpperVertex B K i n e 2 := by
    rcases hj with hj | hj <;> simp [hj] at h2 <;> linarith
  have h3eq : compactEdgeLowerVertex B K i n e 3 = compactEdgeUpperVertex B K i n e 3 := by
    rcases hj with hj | hj <;> simp [hj] at h3 <;> linarith
  constructor
  · apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact h2eq
    · change compactEdgeLowerVertex B K i n e 2 + compactEdgeLowerVertex B K i n e 3 =
        compactEdgeUpperVertex B K i n e 2 + compactEdgeUpperVertex B K i n e 3
      rw [h2eq, h3eq]
  · have h0 := compactEdgeVertices_step B K i n e 0
    have h1 := compactEdgeVertices_step B K i n e 1
    rcases hj with hj | hj
    · simp [hj] at h0 h1
      have hm := compactEdgeMesh_pos B K i 0 n
      have hz : |compactEdgeLowerVertex B K i n e 1 - compactEdgeUpperVertex B K i n e 1| = 0 := by
        rw [abs_eq_zero]; linarith
      have he : |compactEdgeLowerVertex B K i n e 0 - compactEdgeUpperVertex B K i n e 0| =
          compactEdgeMesh B K i 0 n := by rw [abs_of_nonpos (by linarith)]; linarith
      simp [hj, hz, he, max_eq_left hm.le]
    · simp [hj] at h0 h1
      have hm := compactEdgeMesh_pos B K i 1 n
      have hz : |compactEdgeLowerVertex B K i n e 0 - compactEdgeUpperVertex B K i n e 0| = 0 := by
        rw [abs_eq_zero]; linarith
      have he : |compactEdgeLowerVertex B K i n e 1 - compactEdgeUpperVertex B K i n e 1| =
          compactEdgeMesh B K i 1 n := by rw [abs_of_nonpos (by linarith)]; linarith
      simp [hj, hz, he, max_eq_right hm.le]

/-- The actual normalized clipped-edge increments satisfy the coordinate
probability tails E:Ku and E:Ku2 of DOV `P:mod-land`, transported through
`dyadic_compact_coordinate_tails` to the exact clipped dyadic edges. The
continuous modulus is a conclusion of DOV `L:levy-est`; Lean supplies the
clipping and scale constructions. The compact-tail application on this
duration box uses the author-approved box repair in
`campaigns/directed-landscape/approvals/2026-12-16-dov-mod-land-box-inclusion.md`. -/
theorem compactEdge_normalized_tails
    (L : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw L σ) (hc : IsDyadicSheetCompositionLaw σ)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      L.toMeasure.real {F | m * Real.sqrt s <
        |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a*m^2))
    (hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (hexcess : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (B : CompactModulusDyadicBox) (K : ℤ)
        (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
        (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (u : ℝ), 0 < u →
        P.toMeasure.real {f | u < compactEdgeIncrement B K hK i n e f /
          (compactEdgeMesh B K i e.val.1 n) ^
            (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3)} ≤
          C * Real.exp (-D * u ^ (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2)) := by
  obtain ⟨C, D, hC, hD, hspace, htime⟩ :=
    dyadic_compact_coordinate_tails L σ hσ hc hdiag hterm hreflect hGaussian hunit hexcess P hP
  refine ⟨C, D, hC, hD, ?_⟩
  intro B K hK i n e u hu
  let p := compactEdgeLowerVertex B K i n e
  let q := compactEdgeUpperVertex B K i n e
  let I := compactEdgeSlab B K hK i n e false
  let J := compactEdgeSlab B K hK i n e true
  let ℓ := compactEdgeMesh B K i e.val.1 n
  have hℓ : 0 < ℓ := compactEdgeMesh_pos B K i e.val.1 n
  by_cases hs : e.val.1.val < 2
  · -- The spatial edge has one slab and displacement exactly ℓ.
    have hgeom := compactEdge_spatial_parameters B K hK i n e hs
    have hIJ : I = J := hgeom.1
    have hdist : max |p 0 - q 0| |p 1 - q 1| = ℓ := hgeom.2
    have htail := hspace I (p 0) (p 1) (q 0) (q 1) u hu
    rw [hdist] at htail
    have hroot : Real.sqrt ℓ = ℓ ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow ℓ
    rw [hroot] at htail
    have hpositive : 0 < ℓ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hℓ _
    simp only [hs, ite_true, Real.rpow_two]
    convert htail using 1
    congr 1
    ext f
    change u < compactEdgeIncrement B K hK i n e f / ℓ ^ ((1 : ℝ) / 2) ↔ _
    rw [lt_div_iff₀ hpositive]
    simp [compactEdgeIncrement, p, q, I, J, ← hIJ]
  · -- A time or duration edge retains x,y and its slab displacement is ℓ.
    have ht : 2 ≤ e.val.1.val := by omega
    have hgeom := compactEdge_time_parameters B K i n e ht
    have hmem := compactEdgeVertices_mem B K hK i n e
    have hp := compactModulusBox_spatial_duration_bounds B hmem.1
    have hq := compactModulusBox_spatial_duration_bounds B hmem.2
    have hd : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
    have hH : 2 ≤ B.H := B.hb.trans B.hH.1
    have hxstep := compactEdgeVertices_step B K i n e 0
    have hystep := compactEdgeVertices_step B K i n e 1
    have hx : p 0 = q 0 := by
      have hj : (0 : Fin 4) ≠ e.val.1 := by intro h; simp [← h] at ht
      simp [hj] at hxstep
      dsimp [p, q]; linarith
    have hy : p 1 = q 1 := by
      have hj : (1 : Fin 4) ≠ e.val.1 := by intro h; simp [← h] at ht
      simp [hj] at hystep
      dsimp [p, q]; linarith
    have hI : B.d₀ ≤ I.val.2.val - I.val.1.val := by
      change B.d₀ ≤ (p 2 + p 3) - p 2
      linarith [hp.2.2]
    have hJ : B.d₀ ≤ J.val.2.val - J.val.1.val := by
      change B.d₀ ≤ (q 2 + q 3) - q 2
      linarith [hq.2.2]
    have hτ : max |I.val.1.val - J.val.1.val| |I.val.2.val - J.val.2.val| = ℓ := hgeom.1
    have htail := htime I J (p 0) (p 1) B.H B.d₀ u hH hd hu hp.1 hp.2.1 hI hJ
    rw [hτ] at htail
    have htail := htail hgeom.2
    have hpositive : 0 < ℓ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hℓ _
    simp only [hs, ite_false]
    convert htail using 1
    congr 1
    ext f
    change u < compactEdgeIncrement B K hK i n e f / ℓ ^ ((1 : ℝ) / 3) ↔ _
    rw [lt_div_iff₀ hpositive]
    simp [compactEdgeIncrement, p, q, I, J, ← hx, ← hy]

/-- E:Ku and E:Ku2 of DOV `P:mod-land` give the coordinate tails, and DOV
`L:levy-est` supplies the continuous modulus conclusion. Lean supplies the
exact dyadic clipping and scale, then applies the DV-based countable edge
estimate `positiveEdge_random_constant_four_directions` to the transported
tails to produce the common measurable witness used in later chaining. The
finite edge witness and `compactModulusBox_cover_multiplier` give the
compact-box tail; applying it on this duration box uses the author-approved
box repair in
`campaigns/directed-landscape/approvals/2026-12-16-dov-mod-land-box-inclusion.md`. -/
theorem compactEdge_random_constant
    (L : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw L σ) (hc : IsDyadicSheetCompositionLaw σ)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      L.toMeasure.real {F | m * Real.sqrt s <
        |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a*m^2))
    (hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (hexcess : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
      ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
        Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
        ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
          (∀ᵐ f ∂P.toMeasure, ∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n),
            compactEdgeIncrement B K hK i n e f ≤
              A f * (compactEdgeMesh B K i e.val.1 n) ^
                (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
                ((n : ℝ) + 1) ^ (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) ∧
          ∀ m : ℝ, 0 < m → P.toMeasure.real {f | m < A f} ≤
            C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨c, d, hc₀, hd₀, htail⟩ :=
    compactEdge_normalized_tails L σ hσ hc hdiag hterm hreflect hGaussian hunit hexcess P hP
  obtain ⟨C, D, hC, hD, hshared⟩ :=
    positiveEdge_random_constant_four_directions c d 24 hc₀ hd₀ (by norm_num)
  refine ⟨4 * C * 4 * (9 * 4097 ^ 2), D, by positivity, hD, ?_⟩
  intro B
  obtain ⟨K, hK, hlow, hupp⟩ := exists_compactEdge_scale B
  -- Each finite edge list uses the changed coordinate stored in the edge.
  let E := fun (i : Fin 4) (n : ℕ) => ↥(compactEdgeFamily B K i n)
  let W : ℕ := ∏ j : Fin 4, (compactModulusBoxWidth B j + 1)
  have hW : 0 < W := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hcount (i : Fin 4) (n : ℕ) :
      (Fintype.card (E i n) : ℝ) ≤ (4 * (W : ℝ)) * (2 : ℝ) ^ (24 * (n : ℝ)) := by
    rw [show (24 : ℝ) * (n : ℝ) = ((24 * n : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast]
    exact_mod_cast (show Fintype.card (E i n) ≤ 4 * W * 2 ^ (24 * n) by
      change Fintype.card ↥(compactEdgeFamily B K i n) ≤ _
      rw [Fintype.card_coe]
      exact compactEdgeFamily_card B K i n)
  have hW₁ : 1 ≤ (4 : ℝ) * W := by exact_mod_cast (show 1 ≤ 4 * W by omega)
  obtain ⟨A, hA, hA₀, hbound, hAtail⟩ :=
    hshared P.toMeasure E (fun _ _ e => decide (e.val.1.val < 2))
      (fun i n e => compactEdgeMesh B K i e.val.1 n) (compactEdgeIncrement B K hK)
      (4 * W) hW₁ hcount (fun i n e => compactEdgeMesh_pos B K i e.val.1 n)
      (compactEdgeIncrement_measurable B K hK) (fun _ _ _ _ => abs_nonneg _)
      (by simpa only [decide_eq_true_eq] using htail B K hK)
  refine ⟨K, hK, hlow, hupp, A, hA, hA₀, ?_, ?_⟩
  · -- Clear the positive normalization on the single conull event.
    filter_upwards [hbound] with f hf
    intro i n e
    have hnormalized := hf i n e
    simp only [decide_eq_true_eq] at hnormalized
    have hmesh := Real.rpow_pos_of_pos (compactEdgeMesh_pos B K i e.val.1 n)
      (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3)
    simpa only [mul_right_comm] using (div_le_iff₀ hmesh).mp hnormalized
  · -- Apply the exact box cover and enlarge b⁸ to the stated b¹⁰ factor.
    intro m hm
    have hb : 1 ≤ B.b := by linarith [B.hb]
    have hbpow : B.b ^ 8 ≤ B.b ^ 10 := pow_le_pow_right₀ hb (by decide)
    have hcover : (W : ℝ) ≤ 9 * 4097 ^ 2 * B.b ^ 10 * B.ε⁻¹ ^ 6 :=
      (compactModulusBox_cover_multiplier B).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbpow (by norm_num))
          (by positivity))
    calc
      _ ≤ (4 * C) * (4 * W) * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := hAtail m hm
      _ ≤ (4 * C * 4 * (9 * 4097 ^ 2)) * B.b ^ 10 * B.ε⁻¹ ^ 6 *
          Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcover
          (show 0 ≤ 4 * C * 4 by positivity)) (Real.exp_pos (-D * m ^ ((3 : ℝ) / 2))).le
          using 1 <;> ring

end PathLaws.DL
