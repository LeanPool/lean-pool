/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Antipodal
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
public import LeanPool.Hadwiger.Geometry.Volume.Continuity
public import Mathlib.Analysis.Convex.Measure

/-!
# Packings at the antipodal bound

Antipodal points give interior-disjoint translates of the convex hull. At the
cardinality bound the translates tile twice the hull. The same packing with
Minkowski interpolants of the hull and its reflection gives central symmetry.
-/

open Filter Set MeasureTheory ConvexGeom
open scoped ENNReal Pointwise Topology

namespace Hadwiger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem volume_interior_eq {B : Set E} (hB : Convex ℝ B) (hBc : IsClosed B) :
    volume (interior B) = volume B := by
  have hFront : volume (frontier B) = 0 := hB.addHaar_frontier volume
  rw [← measure_sdiff_null (μ := volume) (s := B) hFront]
  congr 1
  rw [frontier, hBc.closure_eq, sdiff_sdiff_cancel_left interior_subset]

private theorem volume_translates_interior {B : Set E} {S : Finset E}
    (hB : Convex ℝ B) (hBc : IsClosed B)
    (hPack : (S : Set E).PairwiseDisjoint (fun x => x +ᵥ interior B)) :
    volume (⋃ x ∈ S, x +ᵥ interior B) = (S.card : ℝ≥0∞) * volume B := by
  rw [measure_biUnion_finset hPack (fun x _ => (isOpen_interior.vadd x).measurableSet)]
  simp [measure_vadd, volume_interior_eq hB hBc, nsmul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Opposite supporting values bound the same functional throughout the convex hull. -/
public theorem IsAntipodal.exists_hull_bounds {S : Set E} (hS : IsAntipodal S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ x < ℓ y ∧
      ∀ z ∈ convexHull ℝ S, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y := by
  obtain ⟨ℓ, hlt, hRange⟩ := hS x hx y hy hne
  refine ⟨ℓ, hlt, fun z hz => ?_⟩
  have hc : Convex ℝ (ℓ ⁻¹' Icc (ℓ x) (ℓ y)) :=
    (convex_Icc _ _).linear_preimage ℓ.toLinearMap
  have hSub : S ⊆ ℓ ⁻¹' Icc (ℓ x) (ℓ y) := fun w hw => hRange w hw
  exact convexHull_min hSub hc hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem IsAntipodal.disjoint_interpolated_translates {S : Set E}
    (hS : IsAntipodal S) {t : ℝ} (ht : t ∈ Icc 0 1) :
    S.PairwiseDisjoint
      (fun x => x +ᵥ interior ((1 - t) • convexHull ℝ S + t • (-convexHull ℝ S))) := by
  let B := convexHull ℝ S
  let Q := (1 - t) • B + t • (-B)
  intro x hx y hy hne
  obtain ⟨ℓ, hlt, hRange⟩ := hS.exists_hull_bounds hx hy hne
  have hWidth {u v : E} (hu : u ∈ Q) (hv : v ∈ Q) : ℓ u - ℓ v ≤ ℓ y - ℓ x := by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩ := Set.mem_add.mp hu
    obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ := Set.mem_add.mp hv
    have haB : -a' ∈ B := ha'
    have hbB : -b' ∈ B := hb'
    have haℓ := (hRange a ha).2
    have hbℓ := (hRange b hb).1
    have ha'ℓ := (hRange (-a') haB).1
    have hb'ℓ := (hRange (-b') hbB).2
    simp only [map_neg] at ha'ℓ hb'ℓ
    simp only [map_add, map_smul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub haℓ hbℓ) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub (le_neg.mp ha'ℓ) (neg_le.mp hb'ℓ)) ht.1
    linarith
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  obtain ⟨a, ha, hza⟩ := Set.mem_vadd_set.mp hz₁
  obtain ⟨b, hb, hzb⟩ := Set.mem_vadd_set.mp hz₂
  change x + a = z at hza
  change y + b = z at hzb
  have hWidthEq : ℓ a - ℓ b = ℓ y - ℓ x := by
    have h := congrArg ℓ (hza.trans hzb.symm)
    simp only [map_add] at h
    linarith
  have hne' : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  let δ := ε / (2 * ‖y - x‖)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have haUp : a + δ • (y - x) ∈ Q := by
    apply interior_subset (hBall (Metric.mem_ball.mpr ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have hδ' : δ * (2 * ‖y - x‖) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hUp := hWidth haUp (interior_subset hb)
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at hUp
  have hpos := mul_pos hδ (sub_pos.mpr hlt)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Each pair of antipodal vertices gives interior-disjoint translates of the hull. -/
public theorem IsAntipodal.disjoint_hull_translates {S : Set E} (hS : IsAntipodal S)
    (hn : S.Nonempty) :
    S.PairwiseDisjoint (fun x => x +ᵥ interior (convexHull ℝ S)) := by
  have hBn := hn.mono (subset_convexHull ℝ S)
  simpa [zero_smul_set hBn.neg] using
    hS.disjoint_interpolated_translates (t := 0) (by norm_num)

/-- A finite family of translates with disjoint interiors has volume equal to the sum
of the tile volumes. -/
public theorem volume_translates {B : Set E} {S : Finset E} (hB : Convex ℝ B)
    (hBc : IsClosed B)
    (hPack : (S : Set E).PairwiseDisjoint (fun x => x +ᵥ interior B)) :
    volume ((S : Set E) + B) = (S.card : ℝ≥0∞) * volume B := by
  have hU : (⋃ x ∈ S, x +ᵥ B) = (S : Set E) + B := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.mp hz
      exact Set.add_mem_add hx hy
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact mem_iUnion₂.mpr ⟨x, hx, Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩⟩
  have hUi : (⋃ x ∈ S, x +ᵥ interior B) ⊆ (S : Set E) + B := by
    rw [← hU]
    exact iUnion₂_mono fun x _ => Set.vadd_set_mono interior_subset
  apply le_antisymm
  · rw [← hU]
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    simp [measure_vadd, nsmul_eq_mul]
  · exact (volume_translates_interior hB hBc hPack).symm.le.trans (measure_mono hUi)

/-- At the antipodal bound, the hull translates cover twice the hull as sets. -/
public theorem IsAntipodal.add_hull_eq_double {S : Finset E} (hS : IsAntipodal (S : Set E))
    (hCard : S.card = 2 ^ Module.finrank ℝ E)
    (hInt : (interior (convexHull ℝ (S : Set E))).Nonempty) :
    (S : Set E) + convexHull ℝ (S : Set E) = (2 : ℝ) • convexHull ℝ (S : Set E) := by
  let B := convexHull ℝ (S : Set E)
  have hB : Convex ℝ B := convex_convexHull ℝ _
  have hBc : IsCompact B := S.finite_toSet.isCompact_convexHull ℝ
  have hn : (S : Set E).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (hCard.symm ▸ pow_pos (by decide : 0 < (2 : ℕ)) _))
  have hTwo : (2 : ℝ) • B = B + B := by
    simpa only [one_smul, one_add_one_eq_two] using hB.add_smul zero_le_one zero_le_one
  have hSub : (S : Set E) + B ⊆ (2 : ℝ) • B := by
    rw [hTwo]
    exact add_subset_add_right (subset_convexHull ℝ _)
  have hVol : volume ((S : Set E) + B) = volume ((2 : ℝ) • B) := by
    rw [volume_translates hB hBc.isClosed (hS.disjoint_hull_translates hn),
      Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2), hCard]
    simp
  have hTile : IsCompact ((S : Set E) + B) := S.finite_toSet.isCompact.add hBc
  have hNull : volume (((2 : ℝ) • B) \ ((S : Set E) + B)) = 0 := by
    rw [measure_sdiff hSub hTile.isClosed.measurableSet.nullMeasurableSet hTile.measure_lt_top.ne,
      hVol, tsub_self]
  have hIntSub : interior ((2 : ℝ) • B) ⊆ (S : Set E) + B := by
    intro x hx
    by_contra hx'
    have hOpen : IsOpen (interior ((2 : ℝ) • B) \ ((S : Set E) + B)) :=
      isOpen_interior.sdiff hTile.isClosed
    have hPos := hOpen.measure_pos (μ := volume) ⟨x, hx, hx'⟩
    exact hPos.ne' (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hNull)
  have hInt' : (interior ((2 : ℝ) • B)).Nonempty := by
    rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hInt.smul_set
  have hDense := (hB.smul (2 : ℝ)).closure_interior_eq_closure_of_nonempty_interior hInt'
  have hClosed : IsClosed ((2 : ℝ) • B) := (hBc.smul _).isClosed
  have hRev := closure_minimal hIntSub hTile.isClosed
  rw [hDense, hClosed.closure_eq] at hRev
  exact subset_antisymm hSub hRev

private theorem continuous_interpolated_hull_volume {S : Finset E} (hn : S.Nonempty) :
    Continuous (fun t : ℝ => volume ((1 - t) • convexHull ℝ (S : Set E) +
      t • (-convexHull ℝ (S : Set E)))) := by
  have : Nonempty S := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  let f (t : ℝ) (i : S × S) := (1 - t) • (i.1 : E) + t • (-(i.2 : E))
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)
  have hRange (t : ℝ) : Set.range (f t) = (1 - t) • (S : Set E) + t • (-(S : Set E)) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨_, Set.mem_smul_set.mpr ⟨a, a.property, rfl⟩, _,
        Set.mem_smul_set.mpr ⟨-(b : E), by simp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      have hb' : -b ∈ (S : Set E) := hb
      exact ⟨(⟨a, ha⟩, ⟨-b, hb'⟩), by simp [f]⟩
  have hCont := (continuous_addHaar_convexHull_range (E := E) (ι := S × S) volume).comp hf
  convert hCont using 1
  ext t
  change _ = volume (convexHull ℝ (Set.range (f t)))
  rw [hRange, convexHull_add, convexHull_smul, convexHull_smul, convexHull_neg]

/-- Equality in the antipodal packing bound forces central symmetry of the hull. -/
public theorem IsAntipodal.exists_neg_hull_eq_vadd {S : Finset E}
    (hS : IsAntipodal (S : Set E)) (hCard : S.card = 2 ^ Module.finrank ℝ E)
    (hInt : (interior (convexHull ℝ (S : Set E))).Nonempty) :
    ∃ v : E, -(convexHull ℝ (S : Set E)) = v +ᵥ convexHull ℝ (S : Set E) := by
  let B := convexHull ℝ (S : Set E)
  let Q (t : ℝ) := (1 - t) • B + t • (-B)
  have hB : Convex ℝ B := convex_convexHull ℝ _
  have hBc : IsCompact B := S.finite_toSet.isCompact_convexHull ℝ
  have hBn : B.Nonempty := hInt.mono interior_subset
  have hB0 : volume B ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hInt).ne'
  have hn : S.Nonempty := Finset.card_pos.mp (hCard.symm ▸ pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hQ0 : Q 0 = B := by
    dsimp [Q]
    rw [sub_zero, one_smul, zero_smul_set hBn.neg, add_zero]
  have hStep {t : ℝ} (ht : t ∈ Icc 0 1) : volume (Q t) ≤ volume (Q (t / 2)) := by
    have hConv : Convex ℝ (Q t) := (hB.smul _).add (hB.neg.smul _)
    have hComp : IsCompact (Q t) := (hBc.smul _).add (hBc.neg.smul _)
    have hPack := hS.disjoint_interpolated_translates ht
    have hSub : (S : Set E) + Q t ⊆ B + Q t :=
      add_subset_add_right (subset_convexHull ℝ _)
    have hSum : B + Q t = (2 : ℝ) • Q (t / 2) := by
      dsimp [Q]
      rw [smul_add, smul_smul, smul_smul, ← add_assoc,
        show B + (1 - t) • B = (1 + (1 - t)) • B from by
          simpa only [one_smul] using (hB.add_smul zero_le_one (sub_nonneg.mpr ht.2)).symm,
        show 2 * (1 - t / 2) = 1 + (1 - t) by ring, show 2 * (t / 2) = t by ring]
    have hLe := measure_mono (μ := volume) hSub
    rw [volume_translates hConv hComp.isClosed hPack, hSum,
      Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2), hCard] at hLe
    have hScale : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) =
        (2 : ℝ≥0∞) ^ Module.finrank ℝ E := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [hScale, Nat.cast_pow, Nat.cast_ofNat] at hLe
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.pow_ne_top (by norm_num))).mp hLe
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : r n ∈ Icc 0 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hRec (n : ℕ) : r (n + 1) = r n / 2 := by simp [r, pow_succ, div_eq_mul_inv, mul_comm]
  have hIncrease (n : ℕ) : volume (Q (1 / 2)) ≤ volume (Q (r (n + 1))) := by
    induction n with
    | zero => norm_num [r]
    | succ n ih =>
      apply ih.trans
      rw [hRec (n + 1)]
      exact hStep (hr (n + 1))
  have hLim : Tendsto (fun n => volume (Q (r (n + 1)))) atTop (𝓝 (volume B)) := by
    have hR : Tendsto (fun n => r (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    rw [← hQ0]
    exact (continuous_interpolated_hull_volume hn).continuousAt.tendsto.comp hR
  have hMid : volume (Q (1 / 2)) ≤ volume B :=
    ge_of_tendsto' hLim hIncrease
  have hNeg : volume (-B) = volume B := by
    have hSet : (-1 : ℝ) • B = -B := by
      simp only [← Set.image_smul, neg_one_smul, Set.image_neg_eq_neg]
    rw [← hSet, Measure.addHaar_smul]
    simp
  refine hB.exists_eq_vadd_of_volume_le hBc hB0 hB.neg hBc.neg ?_
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ?_
  · rwa [hNeg]
  · rw [hNeg, ← ENNReal.rpow_add _ _ hB0 hBc.measure_lt_top.ne,
      sub_add_cancel, ENNReal.rpow_one]
    exact hMid

end Hadwiger
