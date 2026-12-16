/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeCoordinates
public import LeanPool.OpaqueSets.ConeVolume
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Maximality of the cone ellipsoid among arbitrary, possibly tilted and
translated ellipsoids. Deshear the horizontal slices. The two points opposite
each other in any horizontal principal chord give a bound independent of its
center. Fubini then compares the volumes with the axisymmetric case. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

private theorem opposite_chord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) : 2 * ‖y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
  have h := norm_sub_le (x + y) (x - y)
  have he : (x + y) - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  simpa [he, norm_smul] using h

private theorem kernel_chord_bound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[ℝ] F) (w : E) (hw : ‖w‖ = 1) (p : F) (h d : ℝ) (hh : 0 < h)
    (hside : ∀ x : E, ‖x‖ ≤ 1 → ‖p + A x‖ + (d + h * ⟪w, x⟫_ℝ) ≤ 1)
    {u : E} (hu : ‖u‖ = 1) (horth : ⟪w, u⟫_ℝ = 0) :
    d + Real.sqrt (‖A u‖ ^ 2 + h ^ 2) ≤ 1 := by
  let s := Real.sqrt (‖A u‖ ^ 2 + h ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = ‖A u‖ ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  let a := ‖A u‖ / s
  let b := h / s
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hs.le
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]; field_simp [hs.ne']; nlinarith only [hs2]
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have test (v : E) (hv : ‖v‖ = 1) (ho : ⟪w, v⟫_ℝ = 0) :
      ‖(p + b • A w) + a • A v‖ + (d + h * b) ≤ 1 := by
    have hn : ‖b • w + a • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
        norm_smul, norm_smul, hw, hv]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      linarith only [hab]
    have hp := hside (b • w + a • v) (by nlinarith [sq_nonneg (‖b • w + a • v‖-1)])
    simpa only [map_add, map_smul, inner_add_right, real_inner_smul_right, hww, ho,
      mul_one, mul_zero, add_zero, add_assoc] using hp
  have h₁ := test u hu horth
  have h₂ := test (-u) (by simpa using hu) (by simp [horth])
  simp only [map_neg, smul_neg, ← sub_eq_add_neg] at h₂
  have hch := opposite_chord (p + b • A w) (a • A u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hch
  have hsum : a * ‖A u‖ + h * b = s := by
    dsimp only [a, b]; field_simp [hs.ne']; nlinarith only [hs2]
  change d + s ≤ 1
  linarith

/-- Slices at every height of an arbitrary inscribed ellipsoid can be
translated inside the slices of ONE inscribed axial ellipsoid, with the same
center height and vertical semiaxis. The competitor map may mix all its input
coordinates and may have any horizontal center. -/
theorem cone_ellipsoid_slice_envelope {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗ[ℝ] (F × ℝ)) (p : F × ℝ)
    (hin : (fun x => p + T x) '' Metric.closedBall (0 : E) 1 ⊆ unitSolidCone F) :
    ∃ r h : ℝ, 0 ≤ r ∧ 0 < h ∧ h ≤ p.2 ∧
      p.2 + Real.sqrt (r ^ 2 + h ^ 2) ≤ 1 ∧
      ∀ z : ℝ, ∃ q : F,
        (fun x : F => (x, z)) ⁻¹' ((fun y => p + T y) '' Metric.closedBall (0 : E) 1) ⊆
        (fun x : F => q + x) '' ((fun x : F => (x, z)) ⁻¹' coneAxialEllipsoid F r h p.2) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A := (LinearMap.fst ℝ F ℝ).comp T.toLinearMap
  let l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((LinearMap.snd ℝ F ℝ).comp T.toLinearMap)
  let v := (InnerProductSpace.toDual ℝ E).symm l
  have hv (x : E) : ⟪v, x⟫_ℝ = (T x).2 := InnerProductSpace.toDual_symm_apply
  have hne : v ≠ 0 := by
    intro hv0
    have hz := hv (T.symm (0, 1))
    simp [hv0] at hz
  let h := ‖v‖
  have hh : 0 < h := norm_pos_iff.mpr hne
  let w := h⁻¹ • v
  have hw : ‖w‖ = 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    exact inv_mul_cancel₀ hh.ne'
  have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hproj (x : E) : h * ⟪w, x⟫_ℝ = (T x).2 := by
    dsimp only [w]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul, hv]
  have support (x : E) (hx : ‖x‖ ≤ 1) :
      0 ≤ p.2 + h * ⟪w, x⟫_ℝ ∧ ‖p.1 + A x‖ + (p.2 + h * ⟪w, x⟫_ℝ) ≤ 1 := by
    rw [hproj]
    exact hin ⟨x, by simpa [Metric.mem_closedBall] using hx, rfl⟩
  have hbase := (support (-w) (by simp [hw])).1
  have htop := (support w hw.le).2
  simp only [inner_neg_right, hww, mul_neg, mul_one] at hbase htop
  have hhd : h ≤ p.2 := by linarith
  have hroom : h ≤ 1 - p.2 := by linarith [norm_nonneg (p.1 + A w)]
  have hroom0 := hh.le.trans hroom
  let r := Real.sqrt ((1 - p.2) ^ 2 - h ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (1 - p.2) ^ 2 - h ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hh.le hroom 2))
  have hside : p.2 + Real.sqrt (r ^ 2 + h ^ 2) ≤ 1 := by
    rw [hr2, sub_add_cancel, Real.sqrt_sq hroom0]; linarith
  have hunit (u : E) (hu : ‖u‖ = 1) (ho : ⟪w, u⟫_ℝ = 0) : ‖A u‖ ≤ r := by
    have hb := kernel_chord_bound A w hw p.1 h p.2 hh (fun x hx => (support x hx).2) hu ho
    have hs : Real.sqrt (‖A u‖ ^ 2 + h ^ 2) ≤ 1 - p.2 := by linarith
    have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by positivity)] at hs2
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by linarith [hr2])
  have hbound (u : E) (ho : ⟪w, u⟫_ℝ = 0) : ‖A u‖ ≤ r * ‖u‖ := by
    by_cases hz : u = 0
    · simp [hz]
    have hn := norm_pos_iff.mpr hz
    have ht := hunit (‖u‖⁻¹ • u) (by simp [norm_smul, hn.ne'])
      (by simp [real_inner_smul_right, ho])
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at ht
    rwa [← div_eq_inv_mul, div_le_iff₀ hn] at ht
  refine ⟨r, h, hr, hh, hhd, hside,?_⟩
  intro z
  let t := (z - p.2) / h
  refine ⟨p.1 + t • A w, ?_⟩
  rintro x ⟨y, hy, heq⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
  have hz : p.2 + (T y).2 = z := congrArg Prod.snd heq
  have hx : p.1 + A y = x := congrArg Prod.fst heq
  have hty : t = ⟪w, y⟫_ℝ := (div_eq_iff hh.ne').2 (by linarith [hproj y, hz, mul_comm h ⟪w, y⟫_ℝ])
  let u := y - t • w
  have hu : ⟪w, u⟫_ℝ = 0 := by
    dsimp only [u]
    rw [inner_sub_right, real_inner_smul_right, hww, mul_one, hty, sub_self]
  have hdec : t • w + u = y := by dsimp only [u]; abel
  have hlen : ‖u‖ ^ 2 + t ^ 2 ≤ 1 := by
    have hsq := norm_add_sq_real (t • w) u
    rw [hdec, real_inner_smul_left, hu, norm_smul, hw] at hsq
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero] at hsq
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hy1 2]
  have hab := hbound u hu
  have har : p.1 + t • A w + A u = x := by
    calc
      p.1 + t • A w + A u = p.1 + A (t • w + u) := by
        rw [A.map_add (t • w) u, A.map_smul t w, add_assoc]
      _ = x := by rw [hdec, hx]
  refine ⟨A u, ?_, har⟩
  by_cases hzero : r = 0
  · have hAu : A u = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hzero] using hab) (norm_nonneg _))
    refine ⟨(0, t), ?_, ?_⟩
    · have ht : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
      change ‖(0 : F)‖ ^ 2 + t ^ 2 ≤ 1
      simpa using ht
    · apply Prod.ext
      · change r • (0 : F) = A u
        rw [smul_zero, hAu]
      · change p.2 + h * t = z
        rw [hty, hproj, hz]
  · have hpos := lt_of_le_of_ne hr (Ne.symm hzero)
    have hf : ‖r⁻¹ • A u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul]
      exact (div_le_iff₀ hpos).2 (by rwa [mul_comm ‖u‖ r])
    refine ⟨(r⁻¹ • A u, t), ?_, ?_⟩
    · change ‖r⁻¹ • A u‖ ^ 2 + t ^ 2 ≤ 1
      linarith [pow_le_pow_left₀ (norm_nonneg _) hf 2]
    · apply Prod.ext
      · change r • (r⁻¹ • A u) = A u
        rw [smul_smul, mul_inv_cancel₀ hzero, one_smul]
      · change p.2 + h * t = z
        rw [hty, hproj, hz]

private theorem ballProduct_compact (k : ℕ) :
    IsCompact {p : Space k × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1} := by
  apply ((isCompact_closedBall (0 : Space k) 1).prod (isCompact_closedBall
    (0 : ℝ) 1)).of_isClosed_subset
  · exact isClosed_le (by fun_prop) continuous_const
  · rintro ⟨x, t⟩ hx
    change ‖x‖ ^ 2 + t ^ 2 ≤ 1 at hx
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [sq_nonneg t, sq_nonneg (‖x‖-1)]
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg (t - 1), sq_nonneg (t + 1)]

private theorem axial_compact (k : ℕ) (r h d : ℝ) :
    IsCompact (coneAxialEllipsoid (Space k) r h d) :=
  (ballProduct_compact k).image (by fun_prop)

private theorem axial_volume (k : ℕ) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (d : ℝ) :
    volume (coneAxialEllipsoid (Space k) r h d) =
      ENNReal.ofReal (h * r ^ k) * volume {p : Space k × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1} := by
  let D := (r • (LinearMap.id : Space k →ₗ[ℝ] Space k)).prodMap
    (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hdet : LinearMap.det D = h * r ^ k := by
    dsimp only [D]
    simp [LinearMap.det_prodMap, LinearMap.det_smul, mul_comm]
  have he : coneAxialEllipsoid (Space k) r h d =
      (fun x : Space k × ℝ => (0, d) + x) ''
        (D '' {p : Space k × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1}) := by
    rw [← image_comp]
    unfold coneAxialEllipsoid
    apply congrArg (fun f : (Space k × ℝ) → Space k × ℝ => f '' _)
    funext x; apply Prod.ext
    · change r • x.1 = 0 + r • x.1
      simp
    · rfl
  let μ := (volume : Measure (Space k)).prod (volume : Measure ℝ)
  let : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  change μ (coneAxialEllipsoid (Space k) r h d) = ENNReal.ofReal (h * r ^ k) * μ _
  rw [he, image_add_left, measure_preimage_add μ, Measure.addHaar_image_linearMap μ,
    hdet, abs_of_nonneg (mul_nonneg hh (pow_nonneg hr k))]

/-- The model cone's displayed axial ellipsoid dominates the ambient volume
of every translated, tilted, full-dimensional ellipsoid it contains. The
source of the competitor can be any finite-dimensional Euclidean space. -/
theorem greatest_inscribed_cone_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ)
    (T : E ≃ₗ[ℝ] Space (m + 1) × ℝ) (p : Space (m + 1) × ℝ)
    (hin : (fun x => p + T x) '' Metric.closedBall (0 : E) 1 ⊆ unitSolidCone (Space (m + 1))) :
    let h : ℝ := 1 / ((m : ℝ) + 3)
    let r : ℝ := Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 3))
    volume ((fun x => p + T x) '' Metric.closedBall (0 : E) 1) ≤
      volume (coneAxialEllipsoid (Space (m + 1)) r h h) := by
  dsimp only
  obtain ⟨r, h, hr, hh, hb, hs, hsections⟩ := cone_ellipsoid_slice_envelope T p hin
  have hc : IsCompact ((fun x => p + T x) '' Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall _ _).image (continuous_const.add
      T.toLinearMap.continuous_of_finiteDimensional)
  have hvol : volume ((fun x => p + T x) '' Metric.closedBall (0 : E) 1) ≤
      volume (coneAxialEllipsoid (Space (m + 1)) r h p.2) := by
    change (volume.prod volume) _ ≤ (volume.prod volume) _
    rw [Measure.prod_apply_symm hc.isClosed.measurableSet,
      Measure.prod_apply_symm (axial_compact _ _ _ _).isClosed.measurableSet]
    apply lintegral_mono
    intro z
    obtain ⟨q, hq⟩ := hsections z
    exact (measure_mono hq).trans_eq (by rw [image_add_left, measure_preimage_add])
  apply hvol.trans
  rw [axial_volume _ hr hh.le, axial_volume _ (Real.sqrt_nonneg _) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (coneAxis_volume_bound m hh.le hb hs)) bot_le

private theorem stretch_axial_description {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (hH : 0 < H) (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i)
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hrad : ∀ i, w i * r = a i.castSucc) (hver : H * h = a (Fin.last k)) :
    let T := stretchedConeMap w hw H hH
    let c := T (0, h)
    T '' coneAxialEllipsoid (Space k) r h h =
      {y : Space (k + 1) | ∑ i, (((y - c) i) / a i) ^ 2 ≤ 1} := by
  classical
  let T := stretchedConeMap w hw H hH
  let c := T (0, h)
  let G (q : Space k × ℝ) := T (r • q.1, h + h * q.2)
  have heval (q : Space k × ℝ) :
      (∑ i, (((G q - c) i) / a i) ^ 2) = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
    rw [Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      congr 1
      change ((joinHeight (diagonalMap w (r • q.1)) (H * (h + h * q.2))) i.castSucc -
        (joinHeight (diagonalMap w 0) (H * h)) i.castSucc) / a i.castSucc = q.1 i
      simp only [joinHeight_first, diagonalMap_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, mul_zero, sub_zero, ← mul_assoc, hrad]
      exact (mul_div_cancel_left₀ _ (ha _).ne')
    · congr 1
      change ((joinHeight (diagonalMap w (r • q.1)) (H * (h + h * q.2))) (Fin.last k) -
        (joinHeight (diagonalMap w 0) (H * h)) (Fin.last k)) / a (Fin.last k) = q.2
      rw [joinHeight_last, joinHeight_last, div_eq_iff (ha _).ne', ← hver]
      ring
  have hsur : Function.Surjective G := by
    intro y
    obtain ⟨⟨u, t⟩, rfl⟩ := T.surjective y
    refine ⟨(r⁻¹ • u, (t - h) / h), ?_⟩
    apply congrArg T; apply Prod.ext
    · simp [smul_smul, hr.ne']
    · change h + h * ((t - h) / h) = t
      field_simp [hh.ne']; ring
  change T '' ((fun p : Space k × ℝ => (r • p.1, h + h * p.2)) ''
    {q : Space k × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1}) = _
  rw [Set.image_image]
  change G '' {q : Space k × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1} = _
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (∑ i, (((G q - c) i) / a i) ^ 2) ≤ 1
    rwa [heval]
  · intro hy
    obtain ⟨q, rfl⟩ := hsur y
    refine ⟨q, ?_, rfl⟩
    change (∑ i, (((G q - c) i) / a i) ^ 2) ≤ 1 at hy
    rwa [heval] at hy

/-- A fixed linear change of ambient coordinates preserves comparisons of
volume, including between the product model and Euclidean coordinate space. -/
private theorem transfer_volume_le {k : ℕ} (T : (Space k × ℝ) ≃ₗ[ℝ] Space (k + 1))
    {s t : Set (Space k × ℝ)} (h : volume s ≤ volume t) :
    volume ((T : Space k × ℝ → Space (k + 1)) '' s) ≤ volume ((T : Space k × ℝ → Space
      (k + 1)) '' t) := by
  let ν : Measure (Space k × ℝ) := Measure.map (T.symm : Space (k + 1) → Space k × ℝ) volume
  let : Measure.IsAddHaarMeasure ν := Measure.MapLinearEquiv.isAddHaarMeasure volume T.symm
  have hin (U : Set (Space k × ℝ)) : ν U = volume ((T : Space k × ℝ → Space (k + 1)) '' U) := by
    rw [T.image_eq_preimage_symm]
    exact T.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.map_apply U
  rw [← hin s, ← hin t]
  let : (volume : Measure (Space k × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space k)) (volume : Measure ℝ)
  have hc := Measure.isAddLeftInvariant_eq_smul ν volume
  rw [hc]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h bot_le

/-- Every prescribed ordered tuple of positive semiaxes is realized as the
actual John axes of the corresponding stretched cone. All affine ellipsoids,
including nonaxial, translated and tilted competitors, enter the volume test. -/
theorem stretchedCone_johnAxes (m : ℕ) (a : Fin (m + 2) → ℝ) (ha : Antitone a)
    (hpos : ∀ i, 0 < a i) (w : Fin (m + 1) → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (hH : 0 < H)
    (hrad : ∀ i, w i * Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 3)) = a i.castSucc)
    (hver : H * (1 / ((m : ℝ) + 3)) = a (Fin.last (m + 1))) :
    JohnAxes (stretchedConeMap w hw H hH '' unitSolidCone (Space (m + 1))) a := by
  classical
  let r := Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 3))
  let h : ℝ := 1 / ((m : ℝ) + 3)
  let T := stretchedConeMap w hw H hH
  let c := T (0, h)
  obtain ⟨hh, hr, hcon⟩ := coneAxis_optimizer_feasible m
  have he := stretch_axial_description w hw H hH a hpos hr hh hrad hver
  let e := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have heunit : ‖e‖ = 1 := by simp [e]
  have hsub : coneAxialEllipsoid (Space (m + 1)) r h h ⊆ unitSolidCone (Space (m + 1)) :=
    (coneAxialEllipsoid_subset_iff e heunit hr.le hh.le).2 ⟨le_rfl, hcon.le⟩
  refine ⟨ha, hpos, c, LinearIsometryEquiv.refl ℝ _,?_,?_⟩
  · change {y : Space (m + 2) | ∑ i, (((y - c) i) / a i) ^ 2 ≤ 1} ⊆ T '' unitSolidCone _
    rw [← he]
    exact Set.image_mono hsub
  · intro L p
    dsimp only
    intro hfit
    let L' := L.trans T.symm
    let p' := T.symm p
    let B := Metric.closedBall (0 : Space (m + 2)) 1
    have hi : T '' ((fun y => p'+L' y) '' B) = (fun y => p + L y) '' B := by
      rw [Set.image_image]
      apply congrArg (fun f : Space (m + 2) → Space (m + 2) => f '' B)
      funext y
      simp [p', L']
    have hfit' : (fun y => p'+L' y) '' B ⊆ unitSolidCone (Space (m + 1)) := by
      intro y hy
      have hz : T y ∈ (fun z => p + L z) '' B := hi ▸ Set.mem_image_of_mem T hy
      obtain ⟨z, hz', heq⟩ := hfit hz
      simpa only [T.injective heq] using hz'
    have hvol := transfer_volume_le T (greatest_inscribed_cone_volume m L' p' hfit')
    change volume ((fun y => p + L y) '' B) ≤
      volume {y : Space (m + 2) | ∑ i, (((y - c) i) / a i) ^ 2 ≤ 1}
    rw [← hi, ← he]
    exact hvol

end OpaqueSets
