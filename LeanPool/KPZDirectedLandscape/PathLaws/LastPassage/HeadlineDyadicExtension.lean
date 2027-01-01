/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCoreUniformContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Headline dyadic extension -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace PathLaws.DL

/-- Lean floor stabilization for a dyadic coordinate, used in the omitted
pre-extension argument for the rational-core criterion in DOV line 2680. -/
private theorem dyadicMeshFloor_eventually_eq (t : DyadicClock) :
    ∀ᶠ n : ℕ in atTop, (dyadicMeshFloor n t.val : ℝ) = t.val := by
  obtain ⟨k, z, hz⟩ := t.property
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply dyadicMeshFloor_eq _ _ (z * 2 ^ l)
  rw [pow_add, mul_assoc, mul_comm ((2 : ℝ) ^ l), ← mul_assoc, hz]
  push_cast
  ring

/-- Lean floor stabilization for a dyadic coordinate above a signed dyadic
origin, used in the omitted pre-extension argument for DOV line 2680. -/
private theorem shiftedDyadicMeshFloor_eventually_eq (o t : DyadicClock) (h : o.val ≤ t.val) :
    ∀ᶠ n : ℕ in atTop,
      o.val + (((⌊(2 : ℝ) ^ n * (t.val - o.val)⌋ : ℤ).toNat : ℕ) : ℝ) /
        (2 : ℝ) ^ n = t.val := by
  let d : DyadicClock := dyadicClockAdd t (dyadicClockNeg o)
  have hd : d.val = t.val - o.val := by simp [d, dyadicClockAdd, dyadicClockNeg, sub_eq_add_neg]
  filter_upwards [dyadicMeshFloor_eventually_eq d] with n hn
  rw [dyadicMeshFloor_cast, hd] at hn
  have hf : 0 ≤ (⌊(2 : ℝ) ^ n * (t.val - o.val)⌋ : ℤ) :=
    Int.floor_nonneg.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  have hc : (((⌊(2 : ℝ) ^ n * (t.val - o.val)⌋ : ℤ).toNat : ℕ) : ℝ) =
      ((⌊(2 : ℝ) ^ n * (t.val - o.val)⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hf
  rw [hc]
  linarith


private theorem dyadic_div_zpow (t : DyadicClock) (b : ℤ) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * (t.val / (2 : ℝ) ^ b) = z := by
  obtain ⟨k, z, hz⟩ := t.property
  refine ⟨k + b.toNat, (2 : ℤ) ^ (-b).toNat * z, ?_⟩
  have hb : ((k + b.toNat : ℕ) : ℤ) - b = (k : ℤ) + ((-b).toNat : ℤ) := by omega
  calc
    (2 : ℝ) ^ (k + b.toNat) * (t.val / (2 : ℝ) ^ b) =
        ((2 : ℝ) ^ (k + b.toNat) / (2 : ℝ) ^ b) * t.val := by ring
    _ = (2 : ℝ) ^ (-b).toNat * ((2 : ℝ) ^ k * t.val) := by
      rw [← zpow_natCast (2 : ℝ) (k + b.toNat), ← zpow_sub₀ (by norm_num), hb,
        zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
      ring
    _ = _ := by rw [hz]; push_cast; rfl

private theorem dyadicBoxOrigin (B : CompactModulusDyadicBox) (j : Fin 4) :
    ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B j = z := by
  have hpow (a : ℤ) : ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * (2 : ℝ) ^ a = z := by
    simpa only [one_div, zpow_neg, inv_inv] using
      dyadic_div_zpow ⟨1, 0, 1, by simp⟩ (-a)
  obtain ⟨h₀, h₁, h₂, h₃, _, _, _, _⟩ := compactModulusBox_origin_mesh_dyadic B
  let H : DyadicClock := ⟨(2 : ℝ) ^ B.eH, hpow B.eH⟩
  fin_cases j
  · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B 0 = z
    rw [h₀]
    exact (dyadicClockNeg H).property
  · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B 1 = z
    rw [h₁]
    exact (dyadicClockNeg H).property
  · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B 2 = z
    rw [h₂]
    exact (dyadicClockNeg H).property
  · change ∃ k : ℕ, ∃ z : ℤ, (2 : ℝ) ^ k * compactModulusBoxOrigin B 3 = z
    rw [h₃]
    exact hpow B.ed

private theorem clippedFloor_eventually_eq (o t : DyadicClock) (h : o.val ≤ t.val)
    (b : ℤ) (offset rate : ℕ) (hrate : 0 < rate) :
    ∀ᶠ n : ℕ in atTop,
      o.val + (2 : ℝ) ^ b *
        ((⌊(2 : ℝ) ^ clippedSubdivisionExponent offset rate n / (2 : ℝ) ^ b *
          (t.val - o.val)⌋ : ℤ).toNat : ℝ) / 2 ^ clippedSubdivisionExponent offset rate n =
        t.val := by
  -- This Lean-specific floor calculation supplies the pre-extension limit
  -- needed by the rational-core criterion in DOV line 2680.
  -- Normalize by the dyadic base mesh and use the shifted-floor identity at zero.
  let d := dyadicClockAdd t (dyadicClockNeg o)
  let u : DyadicClock := ⟨d.val / (2 : ℝ) ^ b, dyadic_div_zpow d b⟩
  have hu : u.val = (t.val - o.val) / (2 : ℝ) ^ b := rfl
  let zero : DyadicClock := ⟨0, 0, 0, by simp⟩
  have hfloor := shiftedDyadicMeshFloor_eventually_eq zero u
    (show 0 ≤ u.val by rw [hu]; exact div_nonneg (sub_nonneg.mpr h) (by positivity))
  -- Positive refinement rates eventually reach every subdivision depth.
  have hrate_top : Tendsto (fun n : ℕ => rate * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hrate) tendsto_id
  have hdepth : Tendsto (clippedSubdivisionExponent offset rate) atTop atTop :=
    (tendsto_sub_atTop_nat offset).comp hrate_top
  filter_upwards [hdepth.eventually hfloor] with n hn
  change 0 + ((⌊(2 : ℝ) ^ clippedSubdivisionExponent offset rate n * (u.val - 0)⌋ : ℤ).toNat : ℝ) /
    2 ^ clippedSubdivisionExponent offset rate n = u.val at hn
  have harg (r : ℝ) : r * ((t.val - o.val) / (2 : ℝ) ^ b) =
      r / (2 : ℝ) ^ b * (t.val - o.val) := by ring
  rw [zero_add, sub_zero, hu, harg] at hn
  rw [mul_div_assoc, hn, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ b ≠ 0)]
  ring

private theorem compactBox_base (B : CompactModulusDyadicBox) (j : Fin 4) :
    (2 : ℝ) ^ compactEdgeBaseExponent B j = compactModulusBoxMesh B j := by
  fin_cases j <;> simp [compactEdgeBaseExponent, compactModulusBoxMesh, B.hHpow, B.hhpow]

private theorem compactEdgeRate_eq (i j : Fin 4) :
    compactEdgeRate i j = (if j = i then 1 else 2) * compactEdgePower j := by
  by_cases h : j = i <;> simp [compactEdgeRate, h]

private theorem compactBox_bounds (B : CompactModulusDyadicBox) {x : Fin 4 → ℝ}
    (hx : x ∈ compactModulusBox B) :
    ∀ j, compactModulusBoxOrigin B j ≤ x j ∧
      x j - compactModulusBoxOrigin B j ≤
        (compactModulusBoxWidth B j : ℝ) * (2 : ℝ) ^ compactEdgeBaseExponent B j := by
  intro j
  rw [compactBox_base]
  exact ⟨(hx j).1, sub_le_iff_le_add'.2 (hx j).2⟩

private theorem compactBox_floor_eventually_eq (B : CompactModulusDyadicBox) (K : ℤ)
    {z : Fin 4 → ℝ}
    (hz : ∀ j, compactModulusBoxOrigin B j ≤ z j)
    (hdy : ∀ j, z j ∈ range (Subtype.val : DyadicClock → ℝ)) (i : Fin 4) :
    let proj := fun n j => compactModulusBoxOrigin B j +
      (2 : ℝ) ^ compactEdgeBaseExponent B j *
        ((⌊(2 : ℝ) ^ clippedSubdivisionExponent (compactEdgeOffset B K j)
          (compactEdgeRate i j) n / (2 : ℝ) ^ compactEdgeBaseExponent B j *
          (z j - compactModulusBoxOrigin B j)⌋ : ℤ).toNat : ℝ) /
        2 ^ clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j) n
    ∀ᶠ n : ℕ in atTop, proj n = z := by
  intro proj
  have hcoord (j : Fin 4) : ∀ᶠ n : ℕ in atTop, proj n j = z j := by
    obtain ⟨t, ht⟩ := hdy j
    have hr : 0 < compactEdgeRate i j := by fin_cases i <;> fin_cases j <;> decide
    have htz : t.val = z j := ht
    simpa only [proj, htz] using
      clippedFloor_eventually_eq ⟨_, dyadicBoxOrigin B j⟩ t (htz.symm ▸ hz j)
        (compactEdgeBaseExponent B j) (compactEdgeOffset B K j) (compactEdgeRate i j) hr
  filter_upwards [eventually_all.mpr hcoord] with n hn
  exact funext hn

private theorem corePoint_mem_compactBox (m : ℕ) (B : CompactModulusDyadicBox)
    (hb : B.b = (2 : ℝ) ^ (m + 2)) (hε : B.ε = ((2 : ℝ) ^ (m + 2))⁻¹)
    (p : DyadicSpatialCore) (hp : dyadicSpatialCorePoint p ∈ strictTimeDurationBox (m + 1)) :
    (dyadicSpatialCorePoint p).val ∈ compactModulusBox B := by
  have hlo := hp.1
  have hhi := hp.2
  have h0 := hlo 0
  have h1 := hlo 1
  have h2 := hlo 2
  have h3 := hlo 3
  simp only [Fin.reduceEq, ite_false, ite_true] at h0 h1 h2 h3
  refine compactModulusBox_contains_target B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [hb] using h0
  · simpa only [hb] using hhi 0
  · simpa only [hb] using h1
  · simpa only [hb] using hhi 1
  · simpa only [hb] using h2
  · simpa only [hb] using hhi 2
  · simpa only [hε] using h3
  · rw [hb]
    exact (hhi 3).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem corePoint_coordinates_dyadic (p : DyadicSpatialCore)
    (hp : ((p.1.1 : ℝ) ∈ range (Subtype.val : DyadicClock → ℝ)) ∧
      ((p.1.2 : ℝ) ∈ range (Subtype.val : DyadicClock → ℝ))) :
    ∀ j, (dyadicSpatialCorePoint p).val j ∈ range (Subtype.val : DyadicClock → ℝ) := by
  intro j
  rw [dyadicSpatialCorePoint_val]
  fin_cases j
  · exact hp.1
  · exact hp.2
  · exact mem_range_self p.2.val.1
  · exact mem_range_self (dyadicClockAdd p.2.val.2 (dyadicClockNeg p.2.val.1))

private theorem scalar_modulus_tendsto_zero (R α γ : ℝ) (hR : 0 < R)
    (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun r : ℝ => r ^ α * (Real.log (R / r) / Real.log 2) ^ γ)
      (𝓝[>] 0) (𝓝 0) := by
  -- This Lean-specific scalar limit makes the clipped chaining modulus vanish
  -- in the omitted pre-extension argument at DOV line 2680.
  -- Factor out a positive power of the displacement before taking the logarithmic power.
  have hpow : Tendsto (fun r : ℝ => r ^ (α / γ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (α / γ)
      (Or.inr (div_pos hα hγ).le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow (div_pos hα hγ).ne'] using h
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (div_pos hα hγ)
  have hinner : Tendsto (fun r : ℝ =>
      (Real.log R * r ^ (α / γ) - Real.log r * r ^ (α / γ)) / Real.log 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero, zero_div] using
      ((hpow.const_mul (Real.log R)).sub hlog).div_const (Real.log 2)
  have houter : Tendsto (fun r : ℝ =>
      ((Real.log R * r ^ (α / γ) - Real.log r * r ^ (α / γ)) / Real.log 2) ^ γ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.comp hinner
  apply houter.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with r hr hrR
  have hr₀ : 0 < r := hr
  have hlog₀ : 0 ≤ Real.log (R / r) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div₀ hr₀).2 hrR.le)) (Real.log_nonneg (by norm_num))
  rw [← sub_mul, ← Real.log_div hR.ne' hr₀.ne', mul_comm (Real.log (R / r)), mul_div_assoc,
    Real.mul_rpow (Real.rpow_nonneg hr₀.le _) hlog₀, ← Real.rpow_mul hr₀.le,
    div_mul_cancel₀ α hγ.ne']

private theorem parabolic_uniformContinuousOn (B : CompactModulusDyadicBox) :
    UniformContinuousOn (fun x : Fin 4 → ℝ => (x 0 - x 1) ^ 2 / x 3)
      (compactModulusBox B) := by
  -- The rectangle is compact and its duration is bounded away from zero.
  have hbox : compactModulusBox B = Icc (compactModulusBoxOrigin B)
      (fun j => compactModulusBoxOrigin B j + compactModulusBoxWidth B j * compactModulusBoxMesh B
        j) := by
    ext x
    simp only [compactModulusBox, mem_ofPred_eq, mem_Icc, Pi.le_def, forall_and]
  have hcompact : IsCompact (compactModulusBox B) := hbox ▸ isCompact_Icc
  apply hcompact.uniformContinuousOn_of_continuous
  apply (((continuous_apply 0).sub (continuous_apply 1)).pow 2).continuousOn.div
    (continuous_apply 3).continuousOn
  intro x hx
  have hd : 0 < B.d₀ := B.hd₀pow ▸ zpow_pos (by norm_num) B.ed
  exact (hd.trans_le (compactModulusBox_spatial_duration_bounds B hx).2.2).ne'

local notation "Depth[" B "," K "," i "," n "," j "]" =>
  clippedSubdivisionExponent (compactEdgeOffset B K j) (compactEdgeRate i j) n

private theorem compactEdgeMesh_base_div (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i j : Fin 4) (n : ℕ) :
    compactEdgeMesh B K i j n =
      (2 : ℝ) ^ compactEdgeBaseExponent B j / 2 ^ Depth[B,K,i,n,j] := by
  rw [compactEdgeMesh_eq_subdivision B K i j n (hK j), compactBox_base]

private theorem compactEdge_realize (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) :
    (fun j => compactModulusBoxOrigin B j + (2 : ℝ) ^ compactEdgeBaseExponent B j *
      (e.val.2 j : ℕ) / 2 ^ Depth[B,K,i,n,j]) = compactEdgeLowerVertex B K i n e ∧
    (fun j => compactModulusBoxOrigin B j + (2 : ℝ) ^ compactEdgeBaseExponent B j *
      (anisotropicReplaceCoordinate (fun l => (e.val.2 l : ℕ)) e.val.1 ((e.val.2 e.val.1 : ℕ) +
          1) j : ℝ) /
        2 ^ Depth[B,K,i,n,j]) = compactEdgeUpperVertex B K i n e := by
  constructor
  · funext j
    rw [compactEdgeLowerVertex, compactEdgeMesh_base_div B K hK]
    ring
  · funext j
    by_cases hj : j = e.val.1
    · subst j
      simp only [compactEdgeUpperVertex, compactEdgeLowerVertex, anisotropicReplaceCoordinate,
        ite_true, Nat.cast_add, Nat.cast_one, compactEdgeMesh_base_div B K hK]
      ring
    · simp only [compactEdgeUpperVertex, compactEdgeLowerVertex, anisotropicReplaceCoordinate,
        hj, ite_false, add_zero, compactEdgeMesh_base_div B K hK]
      ring

local notation "Parabola[" x "]" => (((x : Fin 4 → ℝ) 0 - x 1) ^ 2 / x 3)

local notation "Field" => C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ)

/-- The `L:mod-sk` edge tails feed
`ClippedAssembly.clipped_mesh_uniform_two_point_of_tendsto`, the positive
displacement estimate from `L:levy-est` (DOV line 752), to prove the
rational-core criterion at line 2680. The measurable extension construction
then gives the dyadic agreement asserted at line 2735. Floor stabilization
and the scalar zero limit for the clipped chaining bound are Lean details.
The conditional inputs are `clipped_mesh_uniform_two_point_of_tendsto` from
DL-PROVE-HL-CHAINING and `compactEdgeSlab_endpoints` from
DL-PROVE-HL-EDGE-READOUT. -/
theorem exists_continuumDyadicExtension_of_edge_bounds_of_deps
    (h_clipped_mesh_uniform_two_point_of_tendsto : ∀ (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L p :
    Fin 4 → ℕ) (K : ℤ) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ) (S : Fin 4 → Set ℝ) (_hp : ∀ j, p j = 2 ∨ p j
    = 3) (_hb : ∀ j, b j ≤ (p j : ℤ) * K) (_hx : (∀ j, (o) j ≤ (x) j ∧ (x) j - (o) j ≤ ((L) j : ℝ)
    * (2 : ℝ) ^ (b) j)) (_hy : (∀ j, (o) j ≤ (y) j ∧ (y) j - (o) j ≤ ((L) j : ℝ) * (2 : ℝ) ^ (b)
    j)) (_hxS : ∀ j, x j ∈ S j) (_hyS : ∀ j, y j ∈ S j) (_hclose : ∀ j, |y j - x j| ≤ (2 : ℝ) ^ b
    j) (_hH : 0 ≤ H) (_hlim : ∀ (z : Fin 4 → ℝ), (∀ j, (o) j ≤ (z) j ∧ (z) j - (o) j ≤ ((L) j : ℝ)
    * (2 : ℝ) ^ (b) j) → (∀ j, z j ∈ S j) → ∀ i : Fin 4, Tendsto (fun n : ℕ => F ((fun coordPoint
    => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * (((fun coordFloors => (⌊((2 : ℝ) ^
    (clippedSubdivisionExponent (((((p)) (coordFloors) : ℤ) * ((K)) - ((b)) (coordFloors)).toNat)
    ((if (coordFloors) = ((i)) then 1 else 2) * ((p)) (coordFloors)) ((n))) / (2 : ℝ) ^ (b)
    coordFloors) * ((z) coordFloors - (o) coordFloors)⌋ : ℤ).toNat)) coordPoint : ℝ) / 2 ^
    (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) - ((b)) (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n)))))) atTop (𝓝 (F z))) (_he
    : ∀ (i : Fin 4) (n : ℕ) (j : Fin 4) (v : AnisotropicGridVertex (fun coordWidths => (L)
    coordWidths * 2 ^ (clippedSubdivisionExponent (((((p)) (coordWidths) : ℤ) * ((K)) - ((b))
    (coordWidths)).toNat) ((if (coordWidths) = ((i)) then 1 else 2) * ((p)) (coordWidths))
    ((n))))), (j, v) ∈ anisotropicPositiveEdgeFamily (fun coordWidths => (L) coordWidths * 2 ^
    (clippedSubdivisionExponent (((((p)) (coordWidths) : ℤ) * ((K)) - ((b)) (coordWidths)).toNat)
    ((if (coordWidths) = ((i)) then 1 else 2) * ((p)) (coordWidths)) ((n)))) →
      |F ((fun coordPoint => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * ((
        anisotropicReplaceCoordinate (fun l => (v l : ℕ)) j ((v j : ℕ) + 1)) coordPoint : ℝ) / 2 ^
          (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) - ((b))
          (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n))))) -
        F ((fun coordPoint => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * ((fun l => (v l : ℕ))
          coordPoint : ℝ) / 2 ^ (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) -
          ((b)) (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n)))))| ≤
        H * ((2 : ℝ) ^ b j / 2 ^ (clippedSubdivisionExponent ((((p) (j) : ℤ) * (K) - (b) (j)).toNat)
    ((if (j) = (i) then 1 else 2) * (p) (j)) (n))) ^ (1 / (p j : ℝ)) *
          ((n : ℝ) + 1) ^ (1 - 1 / (p j : ℝ))),
    |F x - F y| ≤ 2 * (504 * (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) + 1) * H *
      ∑ j : Fin 4, if x j = y j then 0 else
        |y j - x j| ^ (1 / (p j : ℝ)) *
        (Real.log (2 * ((2 : ℝ) ^ K) ^ p j / |y j - x j|) / Real.log 2) ^ (1 - 1 / (p j : ℝ)))
    (h_compactEdgeSlab_endpoints : ∀ (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (upper : Bool),
    let p := if upper then compactEdgeUpperVertex B K i n e
      else compactEdgeLowerVertex B K i n e
    let I := compactEdgeSlab B K hK i n e upper
    I.val.1.val = p 2 ∧ I.val.2.val = p 2 + p 3)
    (P : ProbabilityMeasure DyadicLandscape) (hEdges : (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B :
      CompactModulusDyadicBox,
    ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
      ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
        (∀ᵐ f ∂(P).toMeasure, (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤ (A (f)) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) * ((n : ℝ) +
            1) ^ (1 / (if e.val.1.val
        < 2 then (2 : ℝ) else (3 : ℝ) / 2)))) ∧ ∀ m : ℝ, 0 < m → (P).toMeasure.real {f | m < A f}
        ≤ C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)))) :
    ∃ G : DyadicLandscape → Field, Measurable G ∧ ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = (f) I) := by
  classical
  apply exists_measurable_continuumDyadicExtension P
  obtain ⟨C, D, _, _, hboxes⟩ := hEdges
  -- Choose all the exhaustion boxes and their scale and random edge constants.
  choose B hb hε using fun m : ℕ =>
    exists_compactModulusDyadicBox ((2 : ℝ) ^ (m + 2)) (((2 : ℝ) ^ (m + 2))⁻¹) (by simpa using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ m + 2 by omega)))
      (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  choose K hK _ _ A _ hA hEdge _ using fun m => hboxes (B m)
  -- Take the countable intersection before constructing the sample-path modulus.
  filter_upwards [ae_all_iff.mpr hEdge] with f hf
  apply uniformContinuous_dyadicSpatialCoreBox_of_dyadic_modulus f
  intro m ε hεpos
  -- Chaining takes a total field argument. Its values here are used at chart
  -- points whose dyadic start and end times determine a unique slab.
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → ℝ) → ℝ,
      ∀ z (I : DyadicInterval), (I.val.1.val = z 2 ∧ I.val.2.val = z 2 + z 3) →
        F z = dyadicStationary f I (z 0, z 1) := by
    refine ⟨fun z => if hz : ∃ I : DyadicInterval, I.val.1.val = z 2 ∧ I.val.2.val = z 2 + z 3 then
      dyadicStationary f (Classical.choose hz) (z 0, z 1) else 0, ?_⟩
    intro z I hI
    let hz : ∃ J : DyadicInterval, J.val.1.val = z 2 ∧ J.val.2.val = z 2 + z 3 := ⟨I, hI⟩
    have hends := Classical.choose_spec hz
    have hsame : Classical.choose hz = I :=
      Subtype.ext (Prod.ext (Subtype.ext (hends.1.trans hI.1.symm))
        (Subtype.ext (hends.2.trans hI.2.symm)))
    simp only [dite_eq_left hz, hsame]
  let S : Fin 4 → Set ℝ := fun _ => range (Subtype.val : DyadicClock → ℝ)
  have hpower (j : Fin 4) : compactEdgePower j = 2 ∨ compactEdgePower j = 3 := by
    fin_cases j <;> decide
  -- On each target grid the signed-origin projections eventually fix the whole point.
  have hlim (z : Fin 4 → ℝ) (hz : ∀ j, compactModulusBoxOrigin (B m) j ≤ z j) (hzS : ∀ j, z j ∈ S
      j) (i : Fin 4) : Tendsto (fun n : ℕ => F (fun j => compactModulusBoxOrigin (B m) j + (2 : ℝ)
      ^ compactEdgeBaseExponent (B m) j * ((⌊(2 : ℝ) ^ Depth[B m,K m,i,n,j] / (2 : ℝ) ^
      compactEdgeBaseExponent (B m) j * (z j - compactModulusBoxOrigin (B m) j)⌋ : ℤ).toNat : ℝ) /
      2 ^ Depth[B m,K m,i,n,j])) atTop (𝓝 (F z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [compactBox_floor_eventually_eq (B m) (K m) hz hzS i] with n hn
    exact (congrArg F hn).symm
  -- Identify the two realized grid vertices and their stationary slab values.
  have hgrid (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B m) (K m) i n) :
      |F (compactEdgeUpperVertex (B m) (K m) i n e) -
        F (compactEdgeLowerVertex (B m) (K m) i n e)| ≤
        A m f * (compactEdgeMesh (B m) (K m) i e.val.1 n) ^ (1 / (compactEdgePower e.val.1 : ℝ)) *
          ((n : ℝ) + 1) ^ (1 - 1 / (compactEdgePower e.val.1 : ℝ)) := by
    have hlo := hF _ _ (h_compactEdgeSlab_endpoints (B m) (K m) (hK m) i n e false)
    have hhi := hF _ _ (h_compactEdgeSlab_endpoints (B m) (K m) (hK m) i n e true)
    simp only [Bool.false_eq_true, ite_false] at hlo
    simp only [ite_true] at hhi
    rw [hlo, hhi, abs_sub_comm]
    have he := hf m i n e
    unfold compactEdgeIncrement at he
    by_cases h : e.val.1.val < 2 <;> norm_num [compactEdgePower, h] at he ⊢ <;> exact he
  -- This Lean scalar limit makes the clipped chaining bound from DOV
  -- `L:levy-est` (line 752) vanish near zero for a common radius.
  let W : ℝ := 2 * (504 * (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) + 1) * A m f
  have hradius (j : Fin 4) : ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      W * (r ^ (1 / (compactEdgePower j : ℝ)) *
        (Real.log (2 * ((2 : ℝ) ^ K m) ^ compactEdgePower j / r) / Real.log 2) ^
          (1 - 1 / (compactEdgePower j : ℝ))) < ε / 8 := by
    have hα : 0 < 1 / (compactEdgePower j : ℝ) := by
      rcases hpower j with h | h <;> norm_num [h]
    have hγ : 0 < 1 - 1 / (compactEdgePower j : ℝ) := by
      rcases hpower j with h | h <;> norm_num [h]
    have hsmall := (scalar_modulus_tendsto_zero
      (2 * ((2 : ℝ) ^ K m) ^ compactEdgePower j) _ _ (by positivity) hα hγ).const_mul W
    rw [mul_zero] at hsmall
    obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsmall (ε / 8) (by positivity)
    refine ⟨δ, hδ, fun r hr hlt => ?_⟩
    have hdist : dist r 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr]
    have hh := hbound hr hdist
    rw [Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  choose δ hδ hmod using hradius
  let radii := Finset.univ.image (fun j => min (δ j) ((2 : ℝ) ^ compactEdgeBaseExponent (B m) j))
  have hne : radii.Nonempty := Finset.univ_nonempty.image _
  let ρ := radii.min' hne
  have hρ : 0 < ρ := by
    apply (Finset.lt_min'_iff _ _).2
    rintro _ hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact lt_min (hδ j) (by positivity)
  have hρj (j : Fin 4) : ρ ≤ min (δ j) ((2 : ℝ) ^ compactEdgeBaseExponent (B m) j) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  -- Choose a common radius for chaining and for the parabolic correction.
  obtain ⟨η, hη, hpar⟩ := Metric.uniformContinuousOn_iff.mp
    (parabolic_uniformContinuousOn (B m)) (ε / 2) (half_pos hεpos)
  refine ⟨min ρ η, lt_min hρ hη, ?_⟩
  intro p q hp hq hpdy hqdy hpq
  let x := (dyadicSpatialCorePoint p).val
  let y := (dyadicSpatialCorePoint q).val
  have hx := corePoint_mem_compactBox m (B m) (hb m) (hε m) p hp
  have hy := corePoint_mem_compactBox m (B m) (hb m) (hε m) q hq
  have hxy : dist x y < min ρ η := hpq
  have hcoord (j : Fin 4) : |y j - x j| < ρ := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y x j).trans_lt (by rw [dist_comm]; exact hxy.trans_le (min_le_left _ _))
  have hclose (j : Fin 4) :
      |y j - x j| ≤ (2 : ℝ) ^ compactEdgeBaseExponent (B m) j :=
    ((hcoord j).trans_le ((hρj j).trans (min_le_right _ _))).le
  -- Apply the floor-limit version of the Lévy estimate on this dyadic pair.
  have hch := h_clipped_mesh_uniform_two_point_of_tendsto (compactModulusBoxOrigin (B m)) x y
    (compactEdgeBaseExponent (B m)) (compactModulusBoxWidth (B m)) compactEdgePower
    (K m) (A m f) F S hpower (hK m) (compactBox_bounds _ hx) (compactBox_bounds _ hy)
    (corePoint_coordinates_dyadic p hpdy) (corePoint_coordinates_dyadic q hqdy) hclose (hA m f)
    (by
      intro z hz hzS i
      simpa only [compactEdgeOffset, compactEdgeRate_eq] using hlim z (fun j => (hz j).1) hzS i)
    (by
      intro i n
      have hwidth : (fun j => compactModulusBoxWidth (B m) j * 2 ^ clippedSubdivisionExponent
            (((compactEdgePower j : ℤ) * K m - compactEdgeBaseExponent (B m) j).toNat)
            ((if j = i then 1 else 2) * compactEdgePower j) n) =
          compactEdgeGridWidth (B m) (K m) i n := by
        funext j
        simp only [compactEdgeGridWidth, compactEdgeOffset, compactEdgeRate_eq]
      rw [hwidth]
      intro j v hv
      let e : compactEdgeFamily (B m) (K m) i n := ⟨(j, v), hv⟩
      obtain ⟨hlo, hhi⟩ := compactEdge_realize (B m) (K m) (hK m) i n e
      have he := hgrid i n e
      rw [← hlo, ← hhi, compactEdgeMesh_base_div (B m) (K m) (hK m)] at he
      simpa only [e, compactEdgeOffset, compactEdgeRate_eq] using he)
  have hstationary : |F x - F y| ≤ ε / 2 := by
    apply hch.trans
    change W * _ ≤ ε / 2
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j : Fin 4, ε / 8 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : x j = y j
        · simp only [h, ite_true, mul_zero]
          positivity
        · rw [ite_eq_right h]
          exact (hmod j _ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))
            ((hcoord j).trans_le ((hρj j).trans (min_le_left _ _)))).le
      _ = ε / 2 := by simp; ring
  -- Subtract the correction before transferring the dyadic estimate to the rational core.
  have hvalue (v : DyadicSpatialCore) : f v.2 (v.1.1, v.1.2) =
        F (dyadicSpatialCorePoint v).val - Parabola[(dyadicSpatialCorePoint v).val] := by
    rw [hF _ v.2]
    · simp [dyadicStationary, dyadicSpatialCorePoint_val]
    · rw [dyadicSpatialCorePoint_val]
      simp
  have hparabolic : |Parabola[x] - Parabola[y]| < ε / 2 :=
    hpar x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [hvalue p, hvalue q]
  change |(F x - Parabola[x]) - (F y - Parabola[y])| ≤ ε
  rw [show (F x - Parabola[x]) - (F y - Parabola[y]) =
    (F x - F y) - (Parabola[x] - Parabola[y]) by ring]
  exact (abs_sub _ _).trans (by linarith only [hstationary, hparabolic])

end PathLaws.DL
