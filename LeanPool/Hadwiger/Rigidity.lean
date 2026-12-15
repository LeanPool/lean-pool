/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Polytope.Combinatorial
public import LeanPool.Hadwiger.AntipodalEquality
public import LeanPool.Hadwiger.Covering
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The sharp fractional illumination bound

The limit of the energy bound gives the sharp constant. Its equality case uses the
flat convolution density, exposed points, and the Danzer–Grünbaum equality case.
-/

open Filter Set MeasureTheory ConvexGeom
open scoped ENat ENNReal Pointwise Topology

namespace Hadwiger

public section

/-- Parallelotopes are preserved by translation. -/
theorem isParallelotope_translate_iff {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    IsParallelotope (translateBody z K) ↔ IsParallelotope K := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (AffineEquiv.constVAdd ℝ _ (-z)), ?_⟩
    change (fun x => -z +ᵥ f x) '' _ = _
    rw [← Set.image_image, hf, coe_translateBody]
    change -z +ᵥ (z +ᵥ (K : Set (EuclideanSpace ℝ (Fin d)))) = _
    rw [← add_vadd, neg_add_cancel, zero_vadd]
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (AffineEquiv.constVAdd ℝ _ z), ?_⟩
    change (fun x => z +ᵥ f x) '' _ = _
    rw [← Set.image_image, hf, coe_translateBody]
    rfl

section Centered

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At each proper scale, the minimum energy bounds the fractional illumination number. -/
theorem fractionalIlluminationNumber_le_dilate_energy [Nontrivial E]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    fractionalIlluminationNumber K ≤ volume (r • (K : Set E)) /
      minimumOverlapEnergy (K : Set E) (r • (K : Set E)) := by
  have hT := K.isCompact.smul r
  have hVol : volume (r • (K : Set E)) ≠ 0 := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.1.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne'
      (Measure.measure_pos_of_nonempty_interior _ ⟨0, hK⟩).ne'
  obtain ⟨ν, hν, hCover, _, hSupport, hMass, _⟩ :=
    exists_coveringMeasure overlapMinimization K.isCompact K.nonempty hT hVol
  let _ := hν
  have hSupportCompact : IsCompact ((K : Set E) - r • (K : Set E)) := by
    rw [sub_eq_add_neg]
    exact K.isCompact.add hT.neg
  exact (fractionalIlluminationNumber_le_coveringMeasure hK hr
    hSupportCompact hSupport hCover).trans_eq hMass

/-- Minimum energy converges at scale one by the uniform nested-tile comparison. -/
theorem tendsto_minimumOverlapEnergy_smul
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    Tendsto (fun r : ℝ => minimumOverlapEnergy (K : Set E) (r • (K : Set E)))
      (𝓝[Ioo 0 1] 1) (𝓝 (minimumOverlapEnergy (K : Set E) (K : Set E))) := by
  let B : Set E := K
  let e := minimumOverlapEnergy B B
  let F : Filter ℝ := 𝓝[Ioo 0 1] 1
  let err (r : ℝ) : ℝ≥0∞ := 2 * (volume B - volume (r • B))
  have hVol0 := (Measure.measure_pos_of_nonempty_interior volume ⟨0, hK⟩).ne'
  have hVolT : volume B ≠ ⊤ := K.isCompact.measure_lt_top.ne
  obtain ⟨μ, hμ, hEnergy, _⟩ := overlapMinimization K.isCompact K.nonempty K.isCompact hVol0
  change overlapEnergy B (μ : Measure E) = e at hEnergy
  have heT : e ≠ ⊤ := by
    rw [← hEnergy]
    exact ((overlapEnergy_le_volume B μ).trans_lt K.isCompact.measure_lt_top).ne
  have hVol : Tendsto (fun r : ℝ => volume (r • B)) F (𝓝 (volume B)) :=
    (tendsto_volume_smul_at_one B).mono_left nhdsWithin_le_nhds
  have hDiff :
      Tendsto (fun r : ℝ => volume B - volume (r • B)) F (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume B)) hVol (Or.inl hVolT)
  have hErr : Tendsto err F (𝓝 0) := by
    simpa [err] using ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2 : ℝ≥0∞)))
      (Or.inl (by norm_num)) hDiff (Or.inr (by norm_num))
  have hLower : Tendsto (fun r => e - err r) F (𝓝 e) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := e)) hErr (Or.inl heT)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo 0 1)] with r hr
    have hSB : r • B ⊆ B := (smul_body_subset_interior hK hr).trans interior_subset
    have hS : IsCompact (r • B) := K.isCompact.smul r
    have hS0 : volume (r • B) ≠ 0 := by
      rw [Measure.addHaar_smul_of_nonneg volume hr.1.le]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne' hVol0
    obtain ⟨ν, hν, hνe, _⟩ := overlapMinimization K.isCompact K.nonempty hS hS0
    apply tsub_le_iff_right.mpr
    calc
      e ≤ overlapEnergy B (ν : Measure E) := minimumOverlapEnergy_le hν
      _ ≤ overlapEnergy (r • B) (ν : Measure E) + 2 * volume (B \ r • B) :=
        overlapEnergy_le_add_volume_sdiff ν
      _ = _ := by
        rw [hνe, measure_sdiff hSB hS.isClosed.measurableSet.nullMeasurableSet hS.measure_lt_top.ne]
  · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo 0 1)] with r hr
    have hSB : r • B ⊆ B := (smul_body_subset_interior hK hr).trans interior_subset
    exact (minimumOverlapEnergy_le hμ).trans ((overlapEnergy_mono hSB _).trans_eq hEnergy)

/-- Letting the scale tend to one gives the energy bound used in the equality argument. -/
theorem fractionalIlluminationNumber_le_energy [Nontrivial E]
    {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    fractionalIlluminationNumber K ≤ volume (K : Set E) /
      minimumOverlapEnergy (K : Set E) (K : Set E) := by
  have hVol0 := (Measure.measure_pos_of_nonempty_interior volume ⟨0, hK⟩).ne'
  have hVolTop : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  let F : Filter ℝ := 𝓝[Ioo 0 1] 1
  have : F.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have hToVol : Tendsto (fun r : ℝ => volume (r • (K : Set E))) F (𝓝 (volume (K : Set E))) :=
    (tendsto_volume_smul_at_one (K : Set E)).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ENNReal.Tendsto.div hToVol (Or.inl hVol0)
    (tendsto_minimumOverlapEnergy_smul hK) (Or.inr hVolTop))
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo 0 1)] with r hr
  exact fractionalIlluminationNumber_le_dilate_energy hK hr

end Centered

/-- The flat-density condition (6) on a probability measure in the rigidity argument. -/
@[expose]
def HasFlatDensity {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ᵐ x ∂volume,
    translateMass (K : Set (EuclideanSpace ℝ (Fin d))) μ x =
      ((2 : ℝ) • (K : Set (EuclideanSpace ℝ (Fin d)))).indicator (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) x

section FlatDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If the first two moments have zero variance, the translation mass is the constant
density on its support. -/
theorem ae_translateMass_eq_indicator_of_moments {A T : Set E} (hA : IsCompact A)
    (hT : IsCompact T) {μ : ProbabilityMeasure E} (hμ : (μ : Measure E) Aᶜ = 0)
    {c : ℝ} (hMean : (volume T).toReal = c * (volume (A + T)).toReal)
    (hSquare : (overlapEnergy T (μ : Measure E)).toReal = c * c * (volume (A + T)).toReal) :
    ∀ᵐ x ∂volume,
      translateMass T (μ : Measure E) x = (A + T).indicator (fun _ => ENNReal.ofReal c) x := by
  let W := A + T
  let m := (volume : Measure E).restrict W
  let f := translateMass T (μ : Measure E)
  let g (x : E) := (f x).toReal
  have hm : MeasurableSet W := (hA.add hT).isClosed.measurableSet
  have hM : IsFiniteMeasure m := ⟨by
    change (volume.restrict W) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (hA.add hT).measure_lt_top⟩
  have hf : Measurable f := measurable_translateMass T hT.isClosed.measurableSet (μ : Measure E)
  have hg : Measurable g := hf.ennreal_toReal
  have hf₁ (x : E) : f x ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hfTop (x : E) : f x < ⊤ := (hf₁ x).trans_lt ENNReal.one_lt_top
  have hg₁ (x : E) : g x ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf₁ x)
  have hZero {x : E} (hx : x ∉ W) : f x = 0 := translateMass_eq_zero_of_notMem_add hμ hx
  have hLin : ∫⁻ x, f x ∂m = volume T := by
    rw [← lintegral_indicator hm]
    have hInd : W.indicator f = f := by
      ext x
      by_cases hx : x ∈ W <;> simp [hx, hZero]
    rw [hInd]
    exact (lintegral_translateMass hT.isClosed.measurableSet _).trans (by simp)
  have hLin2 : ∫⁻ x, f x ^ 2 ∂m = overlapEnergy T (μ : Measure E) := by
    rw [← lintegral_indicator hm, overlapEnergy_eq_lintegral_sq hT]
    refine lintegral_congr fun x => ?_
    change W.indicator (fun y => f y ^ (2 : ℕ)) x = f x ^ (2 : ℕ)
    by_cases hx : x ∈ W
    · simp [hx]
    · simp [hx, hZero hx]
  have hi : ∫ x, g x ∂m = (volume T).toReal := by
    rw [integral_toReal hf.aemeasurable (ae_of_all _ hfTop), hLin]
  have hi2 : ∫ x, g x ^ 2 ∂m = (overlapEnergy T (μ : Measure E)).toReal := by
    have hmeas : Measurable (fun x => f x ^ (2 : ℕ)) := hf.pow_const _
    have ht (x : E) : f x ^ 2 < ⊤ := ENNReal.pow_lt_top (hfTop x)
    simpa only [ENNReal.toReal_pow, hLin2] using
      integral_toReal (μ := m) hmeas.aemeasurable (ae_of_all _ ht)
  have hiG : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable 1 <|
    ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hg₁ x
  have hiG2 : Integrable (fun x => g x ^ 2) m :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable 1 <| ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ ENNReal.toReal_nonneg (hg₁ x)
  have hiG' : Integrable (fun x => (2 * c) * g x) m := hiG.const_mul _
  have hev : ∀ᵐ x ∂m, (g x - c) ^ 2 = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ?_).mp
    · have hpoly (x : E) : (g x - c) ^ 2 = g x ^ 2 - (2 * c) * g x + c ^ 2 := by ring
      simp_rw [hpoly]
      have hAdd :
          (∫ x, g x ^ 2 - (2 * c) * g x + c ^ 2 ∂m) =
            (∫ x, g x ^ 2 - (2 * c) * g x ∂m) + ∫ _ : E, c ^ 2 ∂m :=
        integral_add (f := fun x => g x ^ 2 - (2 * c) * g x) (hiG2.sub hiG')
          (integrable_const _)
      have hSub :
          (∫ x, g x ^ 2 - (2 * c) * g x ∂m) = (∫ x, g x ^ 2 ∂m) - ∫ x, (2 * c) * g x ∂m :=
        integral_sub hiG2 hiG'
      rw [hAdd, hSub, integral_const_mul, integral_const, hi, hi2, hMean, hSquare]
      change _ + ((volume.restrict W) univ).toReal * c ^ 2 = _
      rw [Measure.restrict_apply_univ]
      ring
    · have hpoly : (fun x => (g x - c) ^ 2) =
          fun x => g x ^ 2 - (2 * c) * g x + c ^ 2 := by funext x; ring
      rw [hpoly]
      exact (hiG2.sub hiG').add (integrable_const _)
  filter_upwards [(ae_restrict_iff' hm).mp hev] with x hx
  by_cases hxW : x ∈ W
  · have hEq : g x = c := by nlinarith only [hx hxW]
    rw [Set.indicator_of_mem hxW, ← hEq, ENNReal.ofReal_toReal (hfTop x).ne]
  · rw [Set.indicator_of_notMem hxW]
    exact hZero hxW

end FlatDensity

/-- Equality in the energy bound forces the flat density in (6). -/
theorem hasFlatDensity_of_overlapEnergy_eq {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : (μ : Measure _) (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hEq : overlapEnergy (K : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure _) =
      volume (K : Set (EuclideanSpace ℝ (Fin d))) / (2 : ℝ≥0∞) ^ d) :
    HasFlatDensity K (μ : Measure _) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := K
  let n : ℝ := 2 ^ d
  let c : ℝ := n⁻¹
  have hn : 0 < n := by positivity
  have he : B + B = (2 : ℝ) • B := by
    simpa [B, one_add_one_eq_two] using (K.convex.add_smul
      (p := (1 : ℝ)) (q := (1 : ℝ)) zero_le_one zero_le_one).symm
  have hV : (volume (B + B)).toReal = n * (volume B).toReal := by
    rw [he, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)]
    simp [n, ENNReal.toReal_mul]
  have hMean : (volume B).toReal = c * (volume (B + B)).toReal := by
    rw [hV, show c = n⁻¹ from rfl, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have hSquare : (overlapEnergy B (μ : Measure _)).toReal = c * c * (volume (B + B)).toReal := by
    rw [hEq, ENNReal.toReal_div, ENNReal.toReal_pow, hV]
    norm_num
    change (volume B).toReal / n = c * c * (n * (volume B).toReal)
    rw [show c = n⁻¹ from rfl]
    field_simp [hn.ne']
  have hcoe : ENNReal.ofReal c = ((2 : ℝ≥0∞) ^ d)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hn]
    simp [n, ENNReal.ofReal_pow]
  have h := ae_translateMass_eq_indicator_of_moments (A := B) (T := B)
    K.isCompact K.isCompact hμ hMean hSquare
  rw [he, hcoe] at h
  exact h

section AtomHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_mem_of_volume_ae {S : Set E} (hS : MeasurableSet S)
    (hVol : 0 < volume S) {p : E → Prop} (hp : ∀ᵐ x ∂volume, p x) : ∃ x ∈ S, p x := by
  have : NeZero ((volume : Measure E).restrict S) := ⟨fun he => by
    have hu := congrArg (fun m : Measure E => m univ) he
    rw [Measure.restrict_apply_univ, zero_apply] at hu
    exact hVol.ne' hu⟩
  exact ((ae_restrict_mem hS).and (ae_restrict_of_ae hp)).exists

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_cap_subset_open {B : Set E} (hB : IsCompact B) {v : E}
    {ℓ : E →L[ℝ] ℝ} (hℓ : ∀ y ∈ B, ℓ y ≤ ℓ v ∧ (ℓ v ≤ ℓ y → y = v))
    {U : Set E} (hU : IsOpen U) (hvU : v ∈ U) :
    ∃ a : ℝ, a < ℓ v ∧ ∀ y ∈ B, a < ℓ y → y ∈ U := by
  by_cases hN : (B \ U).Nonempty
  · obtain ⟨z, hz, hzM⟩ := (hB.diff hU).exists_isMaxOn hN ℓ.continuous.continuousOn
    have hzv : ℓ z < ℓ v :=
      lt_of_le_of_ne (hℓ z hz.1).1 fun he => hz.2 ((hℓ z hz.1).2 he.ge ▸ hvU)
    refine ⟨ℓ z, hzv, fun y hy hgt => ?_⟩
    by_contra hyU
    exact hgt.not_ge (hzM ⟨hy, hyU⟩)
  · refine ⟨ℓ v - 1, by linarith, fun y hy _ => ?_⟩
    by_contra hyU
    exact hN ⟨y, hy, hyU⟩

end AtomHelpers

/-- Each exposed point carries exactly the constant mass in the flat convolution. -/
theorem measure_exposed_singleton_of_flatDensity {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : (μ : Measure _) (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hFlat : HasFlatDensity K (μ : Measure _))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ (K : Set (EuclideanSpace ℝ (Fin d))).exposedPoints ℝ) :
    (μ : Measure _) {v} = ((2 : ℝ≥0∞) ^ d)⁻¹ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := K
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ d)⁻¹
  let W := (2 : ℝ) • B
  obtain ⟨hvB, ℓ, hℓ⟩ := exposed_point_def.mp hv
  change v ∈ B at hvB
  have hBB : B + B = W := by
    simpa [B, W, one_add_one_eq_two] using (K.convex.add_smul
      (p := (1 : ℝ)) (q := (1 : ℝ)) zero_le_one zero_le_one).symm
  have hPoint {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) (ho : O.Nonempty)
      (hOW : O ⊆ W) : ∃ x ∈ O, translateMass B (μ : Measure _) x = q := by
    obtain ⟨x, hx, hr⟩ := exists_mem_of_volume_ae hO.measurableSet (hO.measure_pos volume ho) hFlat
    exact ⟨x, hx, hr.trans (Set.indicator_of_mem (hOW hx) _)⟩
  refine le_antisymm ?_ ?_
  · let O := v +ᵥ interior B
    have hOW : O ⊆ W := by
      rintro x ⟨y, hy, rfl⟩
      rw [← hBB]
      exact Set.add_mem_add hvB (interior_subset hy)
    obtain ⟨x, hx, hEq⟩ := hPoint (isOpen_interior.vadd _) hK.vadd_set hOW
    refine le_trans (measure_mono ?_) (le_of_eq hEq)
    intro z hz
    have hz' : z = v := mem_singleton_iff.mp hz
    subst z
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    change v + y - v ∈ B
    have hyB : y ∈ B := interior_subset hy
    simpa [add_comm] using hyB
  · by_contra hn
    obtain ⟨U, hVU, hU, hUq⟩ := ({v} : Set (EuclideanSpace ℝ (Fin d))).exists_isOpen_lt_of_lt
      (μ := (μ : Measure _)) q (lt_of_not_ge hn)
    obtain ⟨a, ha, hCap⟩ := exists_cap_subset_open K.isCompact hℓ hU (hVU (mem_singleton v))
    let P : Set (EuclideanSpace ℝ (Fin d)) := {z | ℓ v + a < ℓ z}
    let O := interior W ∩ P
    have hP : IsOpen P := isOpen_lt continuous_const ℓ.continuous
    have hO : IsOpen O := isOpen_interior.inter hP
    have hWcl : closure (interior W) = W := by
      have hWint : (interior W).Nonempty := by
        dsimp [W]
        rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact hK.smul_set
      exact ((K.convex.smul (2 : ℝ)).closure_interior_eq_closure_of_nonempty_interior hWint).trans
        (K.isCompact.smul (2 : ℝ)).isClosed.closure_eq
    have hvCl : (2 : ℝ) • v ∈ closure (interior W) := by
      rw [hWcl]
      exact Set.smul_mem_smul_set hvB
    have hvP : (2 : ℝ) • v ∈ P := by
      change ℓ v + a < ℓ ((2 : ℝ) • v)
      rw [map_smul, smul_eq_mul]
      linarith
    have hON : O.Nonempty := by
      obtain ⟨z, hzP, hzI⟩ := (mem_closure_iff.mp hvCl) P hP hvP
      exact ⟨z, hzI, hzP⟩
    obtain ⟨x, hx, hEq⟩ := hPoint hO hON (inter_subset_left.trans interior_subset)
    have hle : translateMass B (μ : Measure _) x ≤ (μ : Measure _) U := by
      apply measure_mono_ae
      filter_upwards [show ∀ᵐ y ∂(μ : Measure _), y ∈ B from ae_iff.mpr hμ] with y hy hxy
      change x - y ∈ B at hxy
      have hℓy := (hℓ (x - y) hxy).1
      rw [map_sub] at hℓy
      exact hCap y hy (by linarith [show ℓ v + a < ℓ x from hx.2])
    exact hUq.not_ge (hEq ▸ hle)

private theorem exists_flatDensity_point {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hFlat : HasFlatDensity K μ) {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : IsOpen O) (ho : O.Nonempty)
    (hOW : O ⊆ (2 : ℝ) • (K : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ x ∈ O, translateMass (K : Set (EuclideanSpace ℝ (Fin d))) μ x = ((2 : ℝ≥0∞) ^ d)⁻¹ := by
  obtain ⟨x, hx, hr⟩ := exists_mem_of_volume_ae hO.measurableSet (hO.measure_pos volume ho) hFlat
  exact ⟨x, hx, hr.trans (Set.indicator_of_mem (hOW hx) _)⟩

private theorem sub_mem_of_mem_vadd {E : Type*} [AddCommGroup E]
    {B : Set E} {x y : E} (h : x ∈ y +ᵥ B) : x - y ∈ B := by
  simpa only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using h

private theorem vadd_interior_subset_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} {v : E} (hv : v ∈ K) :
    v +ᵥ interior (K : Set E) ⊆ (2 : ℝ) • (K : Set E) := by
  have he : (K : Set E) + (K : Set E) = (2 : ℝ) • (K : Set E) := by
    simpa [one_add_one_eq_two] using (K.convex.add_smul
      (p := (1 : ℝ)) (q := (1 : ℝ)) zero_le_one zero_le_one).symm
  rintro _ ⟨z, hz, rfl⟩
  rw [← he]
  exact Set.add_mem_add hv (interior_subset hz)

/-- Once the exposed points generate the body, flatness forces the measure to be
carried by those points. Any other point of its support would give positive excess
mass on an open portion of a vertex translate. -/
theorem measure_compl_exposedPoints_eq_zero_of_flatDensity {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hHull : convexHull ℝ ((K : Set (EuclideanSpace ℝ (Fin d))).exposedPoints ℝ) =
      (K : Set (EuclideanSpace ℝ (Fin d))))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : (μ : Measure _) (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hFlat : HasFlatDensity K (μ : Measure _)) :
    (μ : Measure _) ((K : Set (EuclideanSpace ℝ (Fin d))).exposedPoints ℝ)ᶜ = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := K
  let V := B.exposedPoints ℝ
  let m : Measure (EuclideanSpace ℝ (Fin d)) := μ
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ d)⁻¹
  have hBmem : B ∈ ae m := ae_iff.mpr hμ
  have hSuppB : m.support ⊆ B := Measure.support_subset_of_isClosed K.isClosed hBmem
  have hSuppV : m.support ⊆ V := by
    intro y hy
    by_contra hyV
    have hyB := hSuppB hy
    have hyHull : y ∈ convexHull ℝ V := hHull.symm ▸ hyB
    obtain ⟨v, hv, hDiff⟩ :=
      exists_interior_difference_of_mem_convexHull hK exposedPoints_subset hyHull
    have hvB : v ∈ B := exposedPoints_subset hv
    have hne : y ≠ v := fun h => hyV (h.symm ▸ hv)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (interior_sub_self_subset K.convex hK hDiff)
    let x := v + a
    have hxv : x ∈ v +ᵥ interior B := Set.mem_vadd_set.mpr ⟨a, ha, rfl⟩
    have hxy : x - y ∈ interior B := by
      have he : x - y = b := by
        dsimp [x]
        calc
          v + a - y = (a - b) + (v - y) + b := by abel
          _ = b := by rw [hab]; abel
      exact he ▸ hb
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior (x - y) hxy
    let U := Metric.ball y (ε / 3) \ {v}
    let O := Metric.ball x (ε / 3) ∩ (v +ᵥ interior B)
    have hε3 : 0 < ε / 3 := by positivity
    have hUo : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
    have hyU : y ∈ U := ⟨Metric.mem_ball_self hε3, hne⟩
    have hUm : 0 < m U := (Measure.mem_support_iff_forall y).mp hy U (hUo.mem_nhds hyU)
    have hOo : IsOpen O := Metric.isOpen_ball.inter (isOpen_interior.vadd _)
    have hOn : O.Nonempty := ⟨x, Metric.mem_ball_self hε3, hxv⟩
    obtain ⟨z, hz, hzM⟩ := exists_flatDensity_point K hFlat hOo hOn
      (inter_subset_right.trans (vadd_interior_subset_two_smul hvB))
    have hFit : U ∪ {v} ⊆ (fun u => z - u) ⁻¹' B := by
      intro u hu
      rcases hu with hu | hu
      · apply interior_subset (hBall (Metric.mem_ball.mpr ?_))
        have huε : dist u y < ε / 3 := hu.1
        have hzε : dist z x < ε / 3 := hz.1
        have hdist := dist_sub_sub_le z u x y
        linarith
      · have hu' : u = v := hu
        subst u
        change z - v ∈ B
        exact interior_subset (sub_mem_of_mem_vadd hz.2)
    have hSep : Disjoint U ({v} : Set _) :=
      Set.disjoint_left.mpr fun _ hu hv' => hu.2 hv'
    have hAtom : m {v} = q := measure_exposed_singleton_of_flatDensity K hK μ hμ hFlat hv
    have hq : q ≠ ⊤ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))
    have hLe := measure_mono (μ := m) hFit
    change m (U ∪ {v}) ≤ translateMass B m z at hLe
    rw [measure_union hSep (measurableSet_singleton v), hAtom, hzM, add_comm] at hLe
    exact (ENNReal.lt_add_right hq hUm.ne').not_ge hLe
  exact measure_mono_null (compl_subset_compl.mpr hSuppV) Measure.measure_compl_support

/-- Distinct exposed-point translates cannot overlap in their interiors under flatness. -/
theorem antipodal_exposedPoints_of_flatDensity {d : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : (μ : Measure _) (K : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hFlat : HasFlatDensity K (μ : Measure _)) :
    IsAntipodal ((K : Set (EuclideanSpace ℝ (Fin d))).exposedPoints ℝ) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := K
  let m : Measure (EuclideanSpace ℝ (Fin d)) := μ
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ d)⁻¹
  intro v hv w hw hNe
  have hvB : v ∈ B := exposedPoints_subset hv
  have hwB : w ∈ B := exposedPoints_subset hw
  have hNo : w - v ∉ interior (B - B) := by
    intro hDiff
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (interior_sub_self_subset K.convex hK hDiff)
    let x := v + a
    let O := (v +ᵥ interior B) ∩ (w +ᵥ interior B)
    have hO : IsOpen O := (isOpen_interior.vadd _).inter (isOpen_interior.vadd _)
    have hxO : x ∈ O := by
      refine ⟨Set.mem_vadd_set.mpr ⟨a, ha, rfl⟩, Set.mem_vadd_set.mpr ⟨b, hb, ?_⟩⟩
      change w + b = x
      dsimp [x]
      calc
        w + b = v + ((w - v) + b) := by abel
        _ = v + a := by rw [← hab, sub_add_cancel]
    obtain ⟨z, hz, hEq⟩ := exists_flatDensity_point K hFlat hO ⟨x, hxO⟩
      (inter_subset_left.trans (vadd_interior_subset_two_smul hvB))
    have hFit : ({v} : Set _) ∪ {w} ⊆ (fun t => z - t) ⁻¹' B := by
      intro t ht
      rcases ht with ht | ht
      · have h : t = v := ht
        subst t
        change z - v ∈ B
        exact interior_subset (sub_mem_of_mem_vadd hz.1)
      · have h : t = w := ht
        subst t
        change z - w ∈ B
        exact interior_subset (sub_mem_of_mem_vadd hz.2)
    have hSep : Disjoint ({v} : Set _) {w} := Set.disjoint_singleton.mpr hNe
    have hq0 : q ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
    have hqT : q ≠ ⊤ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))
    have hLe := measure_mono (μ := m) hFit
    change m ({v} ∪ {w}) ≤ translateMass B m z at hLe
    rw [measure_union hSep (measurableSet_singleton _),
      measure_exposed_singleton_of_flatDensity K hK μ hμ hFlat hv,
      measure_exposed_singleton_of_flatDensity K hK μ hμ hFlat hw, hEq] at hLe
    exact (ENNReal.lt_add_right hqT hq0).not_ge hLe
  obtain ⟨ℓ, hlt, hRange⟩ := exists_opposite_support hK hwB hvB hNo
  exact ⟨ℓ, hlt, fun x hx => hRange x (exposedPoints_subset hx)⟩

private theorem measure_finset_eq_card_mul_of_uniform_atoms {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure X}
    {S : Finset X} {q : ℝ≥0∞} (hAtom : ∀ x ∈ S, μ {x} = q) :
    μ (S : Set X) = (S.card : ℝ≥0∞) * q := by
  rw [← sum_measure_singleton]
  calc
    _ = ∑ _x ∈ S, q := Finset.sum_congr rfl hAtom
    _ = _ := by simp [nsmul_eq_mul]

/-- A probability measure with equally weighted atoms on a set bounds the size of that set. -/
theorem encard_le_of_uniform_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X} {n : ℕ} (hn : n ≠ 0)
    (hAtom : ∀ x ∈ S, μ {x} = (n : ℝ≥0∞)⁻¹) : S.encard ≤ n := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hFin (T : Finset X) (hT : (T : Set X) ⊆ S) : T.card ≤ n := by
    have hMass : μ (T : Set X) = (T.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
      exact measure_finset_eq_card_mul_of_uniform_atoms fun x hx => hAtom x (hT hx)
    have hLe : (T.card : ℝ≥0∞) / n ≤ 1 := by
      rw [div_eq_mul_inv, ← hMass, ← measure_univ (μ := μ)]
      exact measure_mono (subset_univ _)
    have h := (ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hnT)).mp hLe
    simpa using h
  by_cases hS : S.Finite
  · rw [hS.encard_eq_coe_toFinset_card]
    exact_mod_cast hFin hS.toFinset (by simp)
  · obtain ⟨T, hT, hCard⟩ := Set.Infinite.exists_subset_card_eq hS (n + 1)
    have h := hFin T hT
    omega

/-- Proposition 2. Straszewicz's theorem is already supplied by Lean Convex Geometry. -/
theorem isParallelotope_of_minimumOverlapEnergy_eq {d : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hEq : minimumOverlapEnergy (K : Set (EuclideanSpace ℝ (Fin d)))
        (K : Set (EuclideanSpace ℝ (Fin d))) =
      volume (K : Set (EuclideanSpace ℝ (Fin d))) / (2 : ℝ≥0∞) ^ d) :
    IsParallelotope K := by
  have hK0 := (Measure.measure_pos_of_nonempty_interior volume hK).ne'
  obtain ⟨μ, hμ, hEnergy, _⟩ := overlapMinimization K.isCompact K.nonempty K.isCompact hK0
  have hFlat := hasFlatDensity_of_overlapEnergy_eq K μ hμ (hEnergy.trans hEq)
  let V := (K : Set (EuclideanSpace ℝ (Fin d))).exposedPoints ℝ
  have hAtoms : ∀ v ∈ V, (μ : Measure _) {v} = ((2 : ℝ≥0∞) ^ d)⁻¹ :=
    fun _ hv => measure_exposed_singleton_of_flatDensity K hK μ hμ hFlat hv
  have hAnti := antipodal_exposedPoints_of_flatDensity K hK μ hμ hFlat
  have hCard : V.encard ≤ ((2 : ℕ) ^ d : ℕ) :=
    encard_le_of_uniform_atoms (μ := (μ : Measure _)) (n := 2 ^ d)
      (pow_ne_zero _ (by norm_num)) (by simpa using hAtoms)
  have hFinite : V.Finite := Set.encard_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hCard)
  have hHull : convexHull ℝ V = (K : Set (EuclideanSpace ℝ (Fin d))) := by
    have hc := closure_convexHull_exposedPoints K.isCompact K.convex
    rwa [(isCompact_convexHull_of_isCompact hFinite.isCompact).isClosed.closure_eq] at hc
  have hSupp := measure_compl_exposedPoints_eq_zero_of_flatDensity K hK hHull μ hμ hFlat
  have hMass := measure_add_measure_compl (μ := (μ : Measure (EuclideanSpace ℝ (Fin d))))
    hFinite.measurableSet
  rw [show (μ : Measure _) Vᶜ = 0 from hSupp, add_zero, measure_univ] at hMass
  have hExact : V.encard = (2 : ℕ∞) ^ d := by
    have he : (μ : Measure _) V = (hFinite.toFinset.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ d)⁻¹ := calc
      (μ : Measure _) V = (μ : Measure _) (hFinite.toFinset : Set (EuclideanSpace ℝ (Fin d))) :=
        congrArg (μ : Measure (EuclideanSpace ℝ (Fin d))) hFinite.coe_toFinset.symm
      _ = _ := measure_finset_eq_card_mul_of_uniform_atoms
        fun x hx => hAtoms x (hFinite.mem_toFinset.mp hx)
    rw [hMass, ← div_eq_mul_inv] at he
    have h2₀ : (2 : ℝ≥0∞) ^ d ≠ 0 := by positivity
    have h2T : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hh := congrArg (fun x : ℝ≥0∞ => x * (2 : ℝ≥0∞) ^ d) he
    rw [one_mul, ENNReal.div_mul_cancel h2₀ h2T] at hh
    rw [hFinite.encard_eq_coe_toFinset_card]
    exact_mod_cast hh.symm
  let S := hFinite.toFinset
  have hS : (S : Set (EuclideanSpace ℝ (Fin d))) = V := hFinite.coe_toFinset
  have hSAnti : IsAntipodal (S : Set (EuclideanSpace ℝ (Fin d))) := by rwa [hS]
  have hSCard : S.card = 2 ^ d := by
    rw [hFinite.encard_eq_coe_toFinset_card] at hExact
    exact_mod_cast hExact
  have hSHull : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
      (K : Set (EuclideanSpace ℝ (Fin d))) := by rw [hS, hHull]
  have hSInt : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty := by
    rwa [hSHull]
  obtain ⟨f, hf⟩ :=
    antipodal_hull_eq_affineImage_cube d _ (by simp [finrank_euclideanSpace]) S hSAnti hSCard hSInt
  exact ⟨f, hf.trans hSHull⟩

/-- The sharp constant and the implication from equality to the energy equality. -/
theorem fractionalIlluminationNumber_le_two_pow_centered {d : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (K : Set (EuclideanSpace ℝ (Fin d)))) :
    fractionalIlluminationNumber K ≤ (2 : ℝ≥0∞) ^ d ∧
      (fractionalIlluminationNumber K = (2 : ℝ≥0∞) ^ d →
        minimumOverlapEnergy (K : Set (EuclideanSpace ℝ (Fin d)))
            (K : Set (EuclideanSpace ℝ (Fin d))) =
          volume (K : Set (EuclideanSpace ℝ (Fin d))) / (2 : ℝ≥0∞) ^ d) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := K
  let e := minimumOverlapEnergy B B
  let q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d
  have hVol0 := (Measure.measure_pos_of_nonempty_interior volume ⟨0, hK⟩).ne'
  have hVolT : volume B ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hq0 : q ≠ 0 := pow_ne_zero _ (by norm_num)
  have hqT : q ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  obtain ⟨μ, hμ, heq, _⟩ := overlapMinimization K.isCompact K.nonempty K.isCompact hVol0
  have hsquare := volume_sq_le_mul_overlapEnergy K.isCompact K.isCompact hμ
  change overlapEnergy B (μ : Measure _) = e at heq
  rw [heq] at hsquare
  have he0 : e ≠ 0 := by
    intro he
    rw [he, mul_zero, nonpos_iff_eq_zero] at hsquare
    exact mul_ne_zero hVol0 hVol0 hsquare
  have heT : e ≠ ⊤ := heq ▸ ((overlapEnergy_le_volume B μ).trans_lt
    K.isCompact.measure_lt_top).ne
  have hBB : (2 : ℝ) • B = B + B := by
    simpa [B, one_add_one_eq_two] using K.convex.add_smul
      (p := (1 : ℝ)) (q := (1 : ℝ)) zero_le_one zero_le_one
  have hVol : volume (B + B) = q * volume B := by
    rw [← hBB, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)]
    simp [q, ENNReal.ofReal_pow]
  have hLe : volume B ≤ q * e := by
    change volume B * volume B ≤ volume (B + B) * e at hsquare
    rw [hVol] at hsquare
    apply (ENNReal.mul_le_mul_iff_left hVol0 hVolT).mp
    change volume B * volume B ≤ (q * e) * volume B
    convert hsquare using 1
    ac_rfl
  have hRatio := fractionalIlluminationNumber_le_energy hK
  change fractionalIlluminationNumber K ≤ volume B / e at hRatio
  refine ⟨hRatio.trans ((ENNReal.div_le_iff_le_mul (Or.inl he0) (Or.inl heT)).mpr hLe), ?_⟩
  intro hi
  change fractionalIlluminationNumber K = q at hi
  rw [hi] at hRatio
  have hRev := (ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl heT)).mp hRatio
  change e = volume B / q
  rw [le_antisymm hLe hRev, mul_comm, ENNReal.mul_div_cancel_right hq0 hqT]

/-- The sharp upper bound in Theorem 1 for every full-dimensional convex body. -/
theorem fractionalIlluminationNumber_le_two_pow {d : ℕ} (hd : 0 < d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) :
    fractionalIlluminationNumber K ≤ (2 : ℝ≥0∞) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨p, hp⟩ := hK
  have hL : 0 ∈ interior (translateBody (-p) K : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_translateBody, interior_vadd]
    exact ⟨p, hp, neg_add_cancel p⟩
  simpa only [fractionalIlluminationNumber_translate] using
    (fractionalIlluminationNumber_le_two_pow_centered hL).1

/-- Parallelotopes attain the sharp bound by affine invariance of the cube calculation. -/
theorem fractionalIlluminationNumber_eq_two_pow_of_isParallelotope {d : ℕ} (hd : 0 < d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsParallelotope K) :
    fractionalIlluminationNumber K = (2 : ℝ≥0∞) ^ d := by
  obtain ⟨f, hf⟩ := hK
  exact (fractionalIlluminationNumber_affine (K := unitCube d) (L := K) f hf).trans
    (fractionalIlluminationNumber_unitCube hd)

/-- Theorem 1. The sharp fractional illumination bound and its equality case. -/
theorem fractionalIlluminationNumber_le_and_eq_iff {d : ℕ} (hd : 0 < d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) :
    fractionalIlluminationNumber K ≤ (2 : ℝ≥0∞) ^ d ∧
      (fractionalIlluminationNumber K = (2 : ℝ≥0∞) ^ d ↔ IsParallelotope K) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨p, hp⟩ := hK
  let L := translateBody (-p) K
  have hL : 0 ∈ interior (L : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_translateBody, interior_vadd]
    exact ⟨p, hp, neg_add_cancel p⟩
  have hTranslate := fractionalIlluminationNumber_translate (-p) K
  change fractionalIlluminationNumber L = fractionalIlluminationNumber K at hTranslate
  obtain ⟨hLe, hEq⟩ :=
    fractionalIlluminationNumber_le_two_pow_centered hL
  refine ⟨hTranslate ▸ hLe, ?_⟩
  constructor
  · intro h
    exact (isParallelotope_translate_iff (-p) K).mp
      (isParallelotope_of_minimumOverlapEnergy_eq ⟨0, hL⟩
        (hEq (hTranslate.trans h)))
  · exact fractionalIlluminationNumber_eq_two_pow_of_isParallelotope hd

end

end Hadwiger
