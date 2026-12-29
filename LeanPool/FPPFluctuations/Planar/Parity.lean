/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Planar.Approx.Grid
import LeanPool.FPPFluctuations.Planar.Parity.Lattice
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Geometry.PtCoords
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A side crossing of a planar curve

Sample the middle and exterior portions of the crossing curve separately.
The crossing count of the second curve is the winding number after closing
it by a vertical walk, whose vertical steps contribute zero to that count.
-/

public section

namespace FPPFluctuations.Planar

open Set Filter Metric
open scoped Topology

open IsotropicVariance.Paper.Pt


private theorem parity_sample_disjoint_closed {S T : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hT : IsClosed T) (hST : Disjoint S T) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Disjoint (approxSample e S) (approxSample e T) := by
  obtain ⟨d, hd, hdist⟩ := Metric.exists_pos_forall_lt_edist hS hT hST
  have hd' : (0 : ℝ) < d / 2 := by positivity
  filter_upwards [(eventually_lt_nhds hd').filter_mono nhdsWithin_le_nhds] with e he
  refine disjoint_left.mpr fun z ⟨x, hxS, hxz⟩ ⟨y, hyT, hyz⟩ => ?_
  have hxy : (d : ℝ) < dist x y := by
    have h := hdist x hxS y hyT
    rw [edist_dist] at h
    exact ENNReal.toReal_lt_of_lt_ofReal h
  linarith only [dist_triangle_right x y (approxGridPoint e z), mem_ball.mp hxz,
    mem_ball.mp hyz, hxy, he]

private def paritySegment (b t : ℝ) : Set (ℝ × ℝ) := {0} ×ˢ Icc b t

private def parityRays (b t : ℝ) : Set (ℝ × ℝ) := {0} ×ˢ (Iic b ∪ Ici t)

private theorem parity_index_vertical (e y : ℝ) :
    approxIndex e (0, y) = (0, ⌊y / e⌋) := by
  simp [approxIndex]

private theorem parity_segment_sample {e b t : ℝ} (he : 0 < e) (hbt : b ≤ t)
    {j : ℤ} (hb : ⌊b / e⌋ ≤ j) (ht : j < ⌊t / e⌋) :
    (0, j) ∈ approxSample e (paritySegment b t) := by
  have htu : e * (j : ℝ) ≤ t := by
    have hj : (j : ℝ) ≤ ↑⌊t / e⌋ := by exact_mod_cast ht.le
    have h := (le_div_iff₀ he).mp (hj.trans (Int.floor_le _))
    simpa only [mul_comm] using h
  have hbl : b < e * (j : ℝ) + e := by
    have hj : (↑⌊b / e⌋ : ℝ) ≤ j := by exact_mod_cast hb
    have h := (div_lt_iff₀ he).mp ((Int.lt_floor_add_one (b / e)).trans_le
      (add_le_add_left hj 1))
    linarith only [h, show ((j : ℝ) + 1) * e = e * j + e by ring]
  refine ⟨(0, max b (e * j)), ⟨rfl, le_max_left _ _, max_le hbt htu⟩, ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨by simpa [approxGridPoint] using he, ?_⟩
  change dist (max b (e * j)) (e * j) < e
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
  exact sub_lt_iff_lt_add'.mpr (max_lt hbl (lt_add_of_pos_right _ he))

private theorem parity_rays_sample {e b t : ℝ} (he : 0 < e) {j : ℤ}
    (hj : ¬ (⌊b / e⌋ ≤ j ∧ j < ⌊t / e⌋)) :
    (0, j) ∈ approxSample e (parityRays b t) := by
  by_cases hb : j < ⌊b / e⌋
  · have hj : (j : ℝ) ≤ ↑⌊b / e⌋ := by exact_mod_cast hb.le
    have h := (le_div_iff₀ he).mp (hj.trans (Int.floor_le _))
    refine ⟨approxGridPoint e (0, j), ⟨by simp [approxGridPoint], Or.inl ?_⟩, mem_ball_self he⟩
    change e * (j : ℝ) ≤ b
    simpa only [mul_comm] using h
  · have ht : ⌊t / e⌋ ≤ j := le_of_not_gt fun h => hj ⟨le_of_not_gt hb, h⟩
    have htc : (↑⌊t / e⌋ : ℝ) ≤ j := by exact_mod_cast ht
    have htu := (div_lt_iff₀ he).mp ((Int.lt_floor_add_one (t / e)).trans_le
      (add_le_add_left htc 1))
    refine ⟨(0, max t (e * j)), ⟨rfl, Or.inr (le_max_left _ _)⟩, ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [approxGridPoint] using he, ?_⟩
    change dist (max t (e * j)) (e * j) < e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
    apply sub_lt_iff_lt_add'.mpr (max_lt _ (lt_add_of_pos_right _ he))
    linarith only [htu, show ((j : ℝ) + 1) * e = e * j + e by ring]

private theorem parity_index_side {e : ℝ} (he : 0 < e) (x : ℝ × ℝ) :
    0 ≤ (approxIndex e x).1 ↔ 0 ≤ x.1 := by
  change (0 : ℤ) ≤ ⌊x.1 / e⌋ ↔ 0 ≤ x.1
  rw [Int.le_floor]
  simp only [Int.cast_zero]
  rw [le_div_iff₀ he, zero_mul]

private theorem parity_on_grid {b t M : ℝ} (hbt : b ≤ t) {B A L U : Set (ℝ × ℝ)}
    (hBc : IsCompact B) (hAc : IsCompact A) (hLc : IsCompact L) (hUc : IsCompact U)
    (hBcon : IsPreconnected B) (hAcon : IsPreconnected A)
    (hLcon : IsPreconnected L) (hUcon : IsPreconnected U)
    (hAB : Disjoint (L ∪ A ∪ U) B)
    (hAo : Disjoint A (parityRays b t))
    (hLo : Disjoint L (paritySegment b t)) (hUo : Disjoint U (paritySegment b t))
    (hb : (0, b) ∈ B) (ht : (0, t) ∈ B) (hM : ∀ x ∈ B, ‖x‖ ≤ M)
    {a₀ a₁ z₀ z₁ : ℝ × ℝ} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A)
    (hl : a₀.1 < 0) (hr : 0 < a₁.1)
    (haL : a₀ ∈ L) (haU : a₁ ∈ U) (hzL : z₀ ∈ L) (hzU : z₁ ∈ U)
    (hz₀ : M + 3 ≤ ‖z₀‖) (hz₁ : M + 3 ≤ ‖z₁‖) : False := by
  have evSmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) <
      1)).filter_mono
      nhdsWithin_le_nhds] with e hp hm
    exact ⟨hp, hm⟩
  have hRayC : IsClosed (parityRays b t) :=
    isClosed_singleton.prod (isClosed_Iic.union isClosed_Ici)
  have hSegC : IsClosed (paritySegment b t) := isClosed_singleton.prod isClosed_Icc
  have ev := evSmall.and
    ((approxSample_eventually_disjoint ((hLc.union hAc).union hUc) hBc hAB).and
    ((parity_sample_disjoint_closed hAc hRayC hAo).and
    ((parity_sample_disjoint_closed hLc hSegC hLo).and
      (parity_sample_disjoint_closed hUc hSegC hUo))))
  obtain ⟨e, ⟨he, he1⟩, hdB, hdA, hdL, hdU⟩ := ev.exists
  let I := approxIndex e
  let G := approxSample e
  have walk {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
      {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) : ApproxWalk (G S) (I x) (I y) :=
    approxSample_connected he hS _ (approxIndex_mem_sample he hx) _ (approxIndex_mem_sample he hy)
  have p := walk hBcon hb ht
  dsimp only [I] at p
  rw [parity_index_vertical _ _, parity_index_vertical _ _] at p
  obtain ⟨w, hw⟩ := parity_walk_of_approx p
  have hbt' : ⌊b / e⌋ ≤ ⌊t / e⌋ := Int.floor_mono (div_le_div_of_nonneg_right hbt he.le)
  have avoid {S : Set (ℝ × ℝ)} (hS : S ⊆ L ∪ A ∪ U) (z : ℤ × ℤ) (hz : z ∈ G S) :
      z ∉ w.support := fun h => disjoint_left.mp hdB (approxSample_mono hS hz) (hw z h)
  have exterior {S : Set (ℝ × ℝ)} (hd : Disjoint (G S) (G (paritySegment b t)))
      (j : ℤ) (hj : (0, j) ∈ G S) : (⌊b / e⌋ ≤ j ∧ j < ⌊t / e⌋) ↔ (0 : ℤ) = 1 :=
    ⟨fun h => (disjoint_left.mp hd hj (parity_segment_sample he hbt h.1 h.2)).elim,
      fun h => (zero_ne_one h).elim⟩
  have equalL := parity_crossSum_sub_of_approx w hbt'
    (avoid (subset_union_left.trans subset_union_left : L ⊆ L ∪ A ∪ U))
    0 (Or.inl rfl) (exterior hdL) (walk hLcon hzL haL)
  have equalU := parity_crossSum_sub_of_approx w hbt'
    (avoid (subset_union_right : U ⊆ L ∪ A ∪ U))
    0 (Or.inl rfl) (exterior hdU) (walk hUcon haU hzU)
  have jump := parity_crossSum_sub_of_approx w hbt'
    (avoid (subset_union_right.trans subset_union_left : A ⊆ L ∪ A ∪ U))
    1 (Or.inr rfl)
    (fun j hj => ⟨fun _ => rfl, fun _ => by
      by_contra hn
      exact disjoint_left.mp hdA hj (parity_rays_sample he hn)⟩)
    (walk hAcon ha₀ ha₁)
  have hbox (z : ℤ × ℤ) (hz : z ∈ w.support) : z ∈ LatBox (approxBoxRadius e M) := by
    have h := approxSample_subset_inner he hM (hw _ hz)
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩
  have zeroL := parity_crossSum_eq_zero_of_notMem_box w hbox (approxIndex_not_mem_box he he1 hz₀)
  have zeroU := parity_crossSum_eq_zero_of_notMem_box w hbox (approxIndex_not_mem_box he he1 hz₁)
  have hcolL : colRight (-1, 0) (I a₀) = 0 := by
    have h := (parity_index_side he a₀).not.mpr hl.not_ge
    simp [colRight, I, h]
  have hcolU : colRight (-1, 0) (I a₁) = 1 := by
    have h := (parity_index_side he a₁).mpr hr.le
    simp [colRight, I, h]
  rw [hcolL, hcolU] at jump
  dsimp only [I] at equalL equalU jump
  omega

private abbrev ParityPlane := IsotropicVariance.Pt 1

private noncomputable def parityCoordinates : ParityPlane ≃L[ℝ] ℝ × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))

private theorem parity_coordinates_apply (x : ParityPlane) :
    parityCoordinates x = (IsotropicVariance.Paper.Pt.lon x, Strip.trv x) := rfl

private noncomputable def parityTranslate (ξ : ℝ) (x : ParityPlane) : ℝ × ℝ :=
  parityCoordinates x - (ξ, 0)

private theorem parity_translate_apply (ξ : ℝ) (x : ParityPlane) :
    parityTranslate ξ x = (IsotropicVariance.Paper.Pt.lon x - ξ, Strip.trv x) := by
  rw [parityTranslate, parity_coordinates_apply]
  exact Prod.ext rfl (sub_zero _)

private theorem parity_translate_pt (ξ y : ℝ) :
    parityTranslate ξ (Strip.pt ξ y) = (0, y) := by
  rw [parity_translate_apply]
  simp [Strip.pt, Strip.trv]

private theorem parity_segment_in_ball {ξ b t R : ℝ} (hbt : b < t)
    (hb : Strip.pt ξ b ∈ closedBall 0 R) (ht : Strip.pt ξ t ∈ closedBall 0 R) :
    paritySegment b t ⊆ parityTranslate ξ '' closedBall 0 R := by
  rintro ⟨x, y⟩ ⟨hx, hy₁, hy₂⟩
  have hx' : x = 0 := hx
  subst x
  let r := (y - b) / (t - b)
  have hden := sub_pos.mpr hbt
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hy₁) hden.le
  have hr₁ : r ≤ 1 := (div_le_iff₀ hden).mpr (by linarith only [hy₂])
  have hry : r * (t - b) = y - b := div_mul_cancel₀ _ hden.ne'
  refine ⟨AffineMap.lineMap (Strip.pt ξ b) (Strip.pt ξ t) r,
    (convex_closedBall (0 : ParityPlane) R).lineMap_mem hb ht ⟨hr₀, hr₁⟩, ?_⟩
  rw [parity_translate_apply, AffineMap.lineMap_apply_module']
  simp only [lon_add, lon_smul, lon_sub, Strip.trv, tr_add_apply, tr_smul_apply, tr_sub_apply,
    Strip.pt, lon_mk, tr_mk]
  apply Prod.ext
  · simp
  · change r * (t - b) + b = y
    rw [hry, sub_add_cancel]

private theorem parity_radial_far {ξ M : ℝ} (hM : 0 ≤ M) {a : ParityPlane} (ha : a ≠ 0) :
    ∃ l : ℝ, 1 ≤ l ∧ M + 3 ≤ ‖parityTranslate ξ (l • a)‖ := by
  let w := parityCoordinates a
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun h =>
    ha (parityCoordinates.injective (h.trans parityCoordinates.map_zero.symm))
  let v : ℝ × ℝ := (ξ, 0)
  let l := 1 + (M + 3 + ‖v‖) / ‖w‖
  have hl : 1 ≤ l := le_add_of_nonneg_right (div_nonneg (by positivity) hw.le)
  refine ⟨l, hl, ?_⟩
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hnorm := norm_le_insert' (l • w) (l • w - v)
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl₀] at hnorm
  have hmul : l * ‖w‖ = ‖w‖ + M + 3 + ‖v‖ := by
    change (1 + (M + 3 + ‖v‖) / ‖w‖) * ‖w‖ = _
    rw [add_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    ring
  rw [parityTranslate, map_smul]
  change M + 3 ≤ ‖l • w - v‖
  linarith only [hnorm, hmul, hw]

/-- A path disjoint from the closing curve cannot cross its vertical closing segment
with an odd net number of passages. -/
theorem planar_side_crossing_false {ξ y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (α β : C(unitInterval, IsotropicVariance.Pt 1)) (hβ₀ : β 0 = Strip.pt ξ y₁) (hβ₁ : β 1 =
    Strip.pt ξ y₂)
    (hαβ : Disjoint (Set.range α) (Set.range β)) {s₀ s₁ : unitInterval} (hs : s₀ ≤ s₁)
    (hleft : IsotropicVariance.Paper.Pt.lon (α s₀) < ξ) (hright : ξ < IsotropicVariance.Paper.Pt.lon
    (α s₁))
    (hmid : ∀ s, s₀ ≤ s → s ≤ s₁ → IsotropicVariance.Paper.Pt.lon (α s) = ξ →
      y₁ < Strip.trv (α s) ∧ Strip.trv (α s) < y₂)
    (hout : ∀ s, (s < s₀ ∨ s₁ < s) → IsotropicVariance.Paper.Pt.lon (α s) = ξ →
      Strip.trv (α s) < y₁ ∨ y₂ < Strip.trv (α s))
    (hfar : ∃ R : ℝ, Set.range β ⊆ Metric.closedBall 0 R ∧ α 0 ∉ Metric.closedBall 0 R ∧
      α 1 ∉ Metric.closedBall 0 R) :
    False := by
  obtain ⟨R, hβR, hα₀, hα₁⟩ := hfar
  let F := parityTranslate ξ
  have hF : Continuous F := parityCoordinates.continuous.sub continuous_const
  have hFi : Function.Injective F := fun _ _ h => parityCoordinates.injective (sub_left_inj.mp h)
  let f := F ∘ α
  have hf : Continuous f := hF.comp α.continuous
  have hf_apply (s : unitInterval) : f s = (IsotropicVariance.Paper.Pt.lon (α s) - ξ, Strip.trv (α
  s)) :=
    parity_translate_apply ξ (α s)
  let B := F '' range β
  have hBc : IsCompact B := (isCompact_range β.continuous).image hF
  have hb : (0, y₁) ∈ B := by
    rw [← parity_translate_pt ξ y₁, ← hβ₀]
    exact mem_image_of_mem F (mem_range_self 0)
  have ht : (0, y₂) ∈ B := by
    rw [← parity_translate_pt ξ y₂, ← hβ₁]
    exact mem_image_of_mem F (mem_range_self 1)
  have hBcon : IsPreconnected B :=
    (isConnected_range β.continuous).isPreconnected.image F hF.continuousOn
  obtain ⟨m, hm⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hBc.isBounded
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (x : ℝ × ℝ) (hx : x ∈ B) : ‖x‖ ≤ M :=
    (by simpa only [mem_closedBall, dist_zero_right] using hm hx : ‖x‖ ≤ m).trans (le_max_left _ _)
  have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp (hβR (mem_range_self 0)))
  have hseg := parity_segment_in_ball hy (hβ₀ ▸ hβR (mem_range_self 0))
    (hβ₁ ▸ hβR (mem_range_self 1))
  let Ext (a : ParityPlane) (l : ℝ) := (fun r : ℝ => F (r • a)) '' Icc 1 l
  have extend (a : ParityPlane) (ha : a ∉ closedBall 0 R) :
      ∃ l : ℝ, F a ∈ Ext a l ∧ M + 3 ≤ ‖F (l • a)‖ ∧ F (l • a) ∈ Ext a l ∧
        Disjoint (Ext a l) (F '' closedBall 0 R) := by
    have han : a ≠ 0 := fun h => ha (h ▸ mem_closedBall_self hR)
    obtain ⟨l, hl, hlf⟩ := parity_radial_far (ξ := ξ) hM han
    refine ⟨l, ⟨1, ⟨le_rfl, hl⟩, by simp only [one_smul]⟩, hlf,
      ⟨l, ⟨hl, le_rfl⟩, rfl⟩, disjoint_left.mpr ?_⟩
    rintro _ ⟨r, hr, rfl⟩ ⟨q, hq, heq⟩
    have hrq := hFi heq
    have hna : R < ‖a‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using ha
    have hnq : ‖q‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hq
    rw [hrq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr.1)] at hnq
    exact (hna.trans_le (le_mul_of_one_le_left (norm_nonneg _) hr.1)).not_ge hnq
  obtain ⟨l₀, hstart₀, hfar₀, hend₀, hext₀⟩ := extend (α 0) hα₀
  obtain ⟨l₁, hstart₁, hfar₁, hend₁, hext₁⟩ := extend (α 1) hα₁
  let A := f '' Icc s₀ s₁
  let L₀ := f '' Icc 0 s₀
  let U₀ := f '' Icc s₁ 1
  let L := L₀ ∪ Ext (α 0) l₀
  let U := U₀ ∪ Ext (α 1) l₁
  have hαdis : Disjoint (range f) B := by
    rw [range_comp]
    exact disjoint_image_of_injective hFi hαβ
  have hBsub : B ⊆ F '' closedBall 0 R := image_mono hβR
  have hAB : Disjoint (L ∪ A ∪ U) B := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact disjoint_union_left.mpr
        ⟨hαdis.mono_left (image_subset_range _ _), hext₀.mono_right hBsub⟩
    · exact hαdis.mono_left (image_subset_range _ _)
    · exact disjoint_union_left.mpr
        ⟨hαdis.mono_left (image_subset_range _ _), hext₁.mono_right hBsub⟩
  have hAo : Disjoint A (parityRays y₁ y₂) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs', rfl⟩ hrays
    rw [hf_apply] at hrays
    have hcoord : IsotropicVariance.Paper.Pt.lon (α s) = ξ :=
      sub_eq_zero.mp (mem_singleton_iff.mp hrays.1)
    obtain ⟨hlo, hhi⟩ := hmid s hs'.1 hs'.2 hcoord
    exact hrays.2.elim hlo.not_ge hhi.not_ge
  have hLo₀ : Disjoint L₀ (paritySegment y₁ y₂) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs', rfl⟩ hseg'
    rw [hf_apply] at hseg'
    have hcoord : IsotropicVariance.Paper.Pt.lon (α s) = ξ :=
      sub_eq_zero.mp (mem_singleton_iff.mp hseg'.1)
    have hst : s < s₀ := hs'.2.lt_of_ne (fun h => hleft.ne (h ▸ hcoord))
    rcases hout s (Or.inl hst) hcoord with hlo | hhi
    · exact hlo.not_ge hseg'.2.1
    · exact hhi.not_ge hseg'.2.2
  have hUo₀ : Disjoint U₀ (paritySegment y₁ y₂) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs', rfl⟩ hseg'
    rw [hf_apply] at hseg'
    have hcoord : IsotropicVariance.Paper.Pt.lon (α s) = ξ :=
      sub_eq_zero.mp (mem_singleton_iff.mp hseg'.1)
    have hst : s₁ < s := hs'.1.lt_of_ne (fun h => hright.ne' (h ▸ hcoord))
    rcases hout s (Or.inr hst) hcoord with hlo | hhi
    · exact hlo.not_ge hseg'.2.1
    · exact hhi.not_ge hseg'.2.2
  have hLo : Disjoint L (paritySegment y₁ y₂) :=
    disjoint_union_left.mpr ⟨hLo₀, hext₀.mono_right hseg⟩
  have hUo : Disjoint U (paritySegment y₁ y₂) :=
    disjoint_union_left.mpr ⟨hUo₀, hext₁.mono_right hseg⟩
  have hcExt (a : ParityPlane) : Continuous (fun r : ℝ => F (r • a)) :=
    hF.comp (continuous_id.smul continuous_const)
  have hce (a : ParityPlane) (l : ℝ) : IsCompact (Ext a l) := isCompact_Icc.image (hcExt a)
  have hpe (a : ParityPlane) (l : ℝ) : IsPreconnected (Ext a l) :=
    isPreconnected_Icc.image _ (hcExt a).continuousOn
  have hlo : (0 : unitInterval) ≤ s₀ := s₀.property.1
  have hhi : s₁ ≤ (1 : unitInterval) := s₁.property.2
  have hLcon : IsPreconnected L :=
    (isPreconnected_Icc.image f hf.continuousOn).union (f 0)
      (mem_image_of_mem f ⟨le_rfl, hlo⟩) hstart₀ (hpe _ _)
  have hUcon : IsPreconnected U :=
    (isPreconnected_Icc.image f hf.continuousOn).union (f 1)
      (mem_image_of_mem f ⟨hhi, le_rfl⟩) hstart₁ (hpe _ _)
  exact parity_on_grid hy.le hBc (isCompact_Icc.image hf)
    ((isCompact_Icc.image hf).union (hce _ _)) ((isCompact_Icc.image hf).union (hce _ _))
    hBcon (isPreconnected_Icc.image f hf.continuousOn) hLcon hUcon hAB hAo hLo hUo hb ht hbound
    (mem_image_of_mem f ⟨le_rfl, hs⟩) (mem_image_of_mem f ⟨hs, le_rfl⟩)
    (by rw [hf_apply]; exact sub_neg.mpr hleft)
    (by rw [hf_apply]; exact sub_pos.mpr hright)
    (Or.inl (mem_image_of_mem f ⟨hlo, le_rfl⟩))
    (Or.inl (mem_image_of_mem f ⟨le_rfl, hhi⟩)) (Or.inr hend₀) (Or.inr hend₁) hfar₀ hfar₁

end FPPFluctuations.Planar
