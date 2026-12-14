/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Cells.Amp.Locality
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalExtension
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation

/-! # Independence of short prelimit steps in separated groups

Each step uses an influence slab around its initial time. Taking the union within
each group allows the steps of one group to be interleaved with those of another.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Cells FPPFluctuations.Tube

namespace FPPFluctuations.Arr

universe u

private theorem short_step_slabTime_eq {m M R a t : ℝ} (X : Setting.{u} 1) (hm : 0 < m)
    (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hR : R = (2 * max M 0 + 1) / m + 3) (ha : 1 ≤ a)
    (ω : X.Ω) {x y : Pt 1} (hx : Pt.lon x = t)
    (hy₁ : t ≤ Pt.lon y) (hy₂ : Pt.lon y ≤ t + a) (hd : dist x y ≤ 2 * a) :
    X.slabTime M (ampSlab R a t) ω x y = X.passTime ω x y := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hRa := mul_nonneg hR₀ ha₀
  have hxS : x ∈ (ampSlab R a t).set := by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩
  have hyS : y ∈ (ampSlab R a t).set := by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩
  rw [Infra.Slab.slabTime_eq_passageTime_ext X (fun ω x => (hρ ω x).2) _ ω hxS hyS]
  apply Classical.passage_eq_of_local_upper_extension X hm hρ
  · intro z
    unfold Infra.Slab.extDensity Slab.density
    split_ifs <;> first | exact (hρ ω z).2 | rfl
  · exact Infra.Slab.extDensity_le _ (fun z => (hρ ω z).2)
  · intro z hz
    rw [mem_closedBall] at hz
    have hr : (M * dist x y + 1) / m ≤ (R - 3) * a := by
      rw [hR, add_sub_cancel_right, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
      have h₁ := mul_le_mul_of_nonneg_right (le_max_left M 0) (dist_nonneg (x := x) (y := y))
      have h₂ := mul_le_mul_of_nonneg_left hd (le_max_right M 0)
      nlinarith only [h₁, h₂, ha]
    have hlon := (Infra.Slab.abs_lon_sub_le z x).trans (hz.trans hr)
    rw [hx] at hlon
    obtain ⟨hl, hu⟩ := abs_le.mp hlon
    have hmem : z ∈ (ampSlab R a t).set := by
      rw [amp_slab_set]
      exact ⟨by linarith only [hl, ha], by linarith only [hu, ha]⟩
    have hfar : ¬ infDist z (ampSlab R a t).faces ≤ 1 := by
      apply not_le.mpr
      change 1 < infDist z (e1Slab (t - R * a) ((2 * R + 1) * a)).faces
      have hfaces : (e1Slab (m := 1) (t - R * a) ((2 * R + 1) * a)).faces.Nonempty := by
        refine ⟨(t - R * a) • e₁, Gain.mem_e1Slab_faces.mpr (Or.inl ?_)⟩
        rw [Pt.lon_smul, Pt.lon_e₁, mul_one]
      refine lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_infDist hfaces).mpr ?_)
      intro p hp
      apply (show 2 ≤ |Pt.lon z - Pt.lon p| from ?_).trans (Infra.Slab.abs_lon_sub_le z p)
      rcases Gain.mem_e1Slab_faces.mp hp with hf | hf
      · rw [hf]
        exact (by linarith only [hl, ha] : 2 ≤ Pt.lon z - (t - R * a)).trans (le_abs_self _)
      · rw [hf]
        exact (by linarith only [hu, ha] : 2 ≤ -(Pt.lon z - (t - R * a +
          (2 * R + 1) * a))).trans (neg_le_abs _)
    simp only [Infra.Slab.extDensity_of_mem _ _ _ hmem, Slab.density, hfar, ↓reduceIte]

private theorem short_step_dist_le {L A N δ ε : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hε : ε = (δ / (2 * max 1 N)) ^ 2) (hAL : A ≤ ε * L)
    (p : TimePair) (hp : (p.dur : ℝ) ≤ δ) {x y : ℝ} (hx : |x| ≤ N) (hy : |y| ≤ N) :
    dist (pt (↑p.u * L) (x * arrW L A)) (pt (↑p.v * L) (y * arrW L A)) ≤ 2 * (δ * L) := by
  let k := δ / (2 * max 1 N)
  have hk : 0 < k := by dsimp [k]; positivity
  have hW : arrW L A ≤ k * L := by
    unfold arrW
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hk.le hL.le, ?_⟩
    calc
      L * A ≤ L * (ε * L) := mul_le_mul_of_nonneg_left hAL hL.le
      _ = (k * L) ^ 2 := by rw [hε]; dsimp [k]; ring
  have hxy : |x - y| ≤ 2 * max 1 N := by
    have hd := abs_sub_le x 0 y
    rw [sub_zero, zero_sub, abs_neg] at hd
    linarith [hx.trans (le_max_right 1 N), hy.trans (le_max_right 1 N)]
  have htr : |x * arrW L A - y * arrW L A| ≤ δ * L := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ arrW L A from Real.sqrt_nonneg _)]
    calc
      _ ≤ (2 * max 1 N) * (k * L) :=
        mul_le_mul hxy hW (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        have hn : 0 < max (1 : ℝ) N := zero_lt_one.trans_le (le_max_left _ _)
        dsimp [k]
        field_simp [hn.ne']
  have huv : (p.u : ℝ) ≤ p.v := by exact_mod_cast p.u_lt_v.le
  have hp' : (p.v : ℝ) - p.u ≤ δ := by simpa only [TimePair.dur, TimePair.v, TimePair.u,
    Rat.cast_sub] using hp
  have hlon : |(p.u : ℝ) * L - (p.v : ℝ) * L| ≤ δ * L := by
    rw [abs_sub_comm, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hL.le)]
    exact mul_le_mul_of_nonneg_right hp' hL.le
  have h := (tube_dist_bounds (pt (↑p.u * L) (x * arrW L A))
    (pt (↑p.v * L) (y * arrW L A))).2.2
  simp only [tube_lon_pt, tube_trv_pt] at h
  linarith only [h, hlon, htr]

private theorem short_step_slabs_disjoint {R a t t' : ℝ} (hgap : t + (2 * R + 1) * a < t') :
    Disjoint (ampSlab R a t).set (ampSlab R a t').set := by
  rw [amp_slab_set, amp_slab_set, Set.disjoint_left]
  intro z hz hz'
  linarith only [hz.2, hz'.1, hgap]

/-- Short prelimit steps in groups separated by a positive time gap are independent. -/
theorem iIndepFun_prelim_of_trialScale (m M : ℝ) : ∀ g : ℚ, 0 < g → ∃ δ : ℚ, 0 < δ ∧
    ∀ N : ℝ, ∃ ε₀ L₀ : ℝ, 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ (n : ℕ) (S : Fin n → Finset (TimePair × (ℝ × ℝ))),
      (∀ i, ∀ q ∈ S i, q.1.dur ≤ δ ∧ |q.2.1| ≤ N ∧ |q.2.2| ≤ N) →
      (∀ i j, i ≠ j → ∀ q ∈ S i, ∀ q' ∈ S j, q.1.v + g ≤ q'.1.u ∨ q'.1.v + g ≤ q.1.u) →
      iIndepFun (fun i ω (q : S i) =>
        prelimField X L A ω (q : TimePair × (ℝ × ℝ)).1 (q : TimePair × (ℝ × ℝ)).2) X.P := by
  classical
  intro g hg
  by_cases hm : 0 < m
  swap
  · exact ⟨1, one_pos, fun _ => ⟨1, 1, one_pos, fun _ _ h => (hm h).elim⟩⟩
  let R := (2 * max M 0 + 1) / m + 3
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : 0 < 2 * R + 1 := by linarith
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  obtain ⟨δ, hδ, hδg⟩ := exists_rat_btwn (div_pos hgR hR')
  have hgap : (2 * R + 1) * (δ : ℝ) < g := by
    simpa only [mul_comm] using (lt_div_iff₀ hR').mp hδg
  refine ⟨δ, by exact_mod_cast hδ, fun N => ?_⟩
  let ε₀ := ((δ : ℝ) / (2 * max 1 N)) ^ 2
  refine ⟨ε₀, 1 / (δ : ℝ), by dsimp [ε₀]; positivity, ?_⟩
  intro X _ _ hρ L A hL₀ htrial hAL n S hS hsep
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  let a := (δ : ℝ) * L
  have ha : 1 ≤ a := by simpa only [a, mul_comm] using (div_le_iff₀ hδ).mp hL₀
  let Q := TimePair × (ℝ × ℝ)
  let slab (q : Q) := ampSlab R a ((q.1.u : ℝ) * L)
  let region (i : Fin n) : Set (Pt 1) := ⋃ q ∈ S i, (slab q).set
  have hregion (i : Fin n) (q : S i) : (slab q).set ⊆ region i :=
    subset_iUnion₂_of_subset q.val q.property Subset.rfl
  have hregions : Pairwise (Function.onFun Disjoint region) := by
    intro i j hij
    change Disjoint (region i) (region j)
    simp only [region, disjoint_iUnion_left, disjoint_iUnion_right]
    intro q' hq' q hq
    have hstep {p p' : TimePair} (hp : p.v + g ≤ p'.u) :
        (p.u : ℝ) * L + (2 * R + 1) * a < (p'.u : ℝ) * L := by
      have hstart : p.u + g ≤ p'.u := (add_le_add_left p.u_lt_v.le g).trans hp
      have hstart' : (p.u : ℝ) + g ≤ p'.u := by exact_mod_cast hstart
      have hh := mul_lt_mul_of_pos_right ((add_lt_add_right hgap (p.u : ℝ)).trans_le hstart') hL
      simpa only [a, add_mul, mul_assoc] using hh
    rcases hsep i j hij q hq q' hq' with h | h
    · exact short_step_slabs_disjoint (hstep h)
    · exact (short_step_slabs_disjoint (hstep h)).symm
  have hind := X.iIndep_info (Fin n) region
    (fun i => (S i).measurableSet_biUnion fun q _ => Infra.Slab.measurableSet_slab_set (slab q))
    (fun i => measure_mono_null ((S i).frontier_biUnion_subset fun q => (slab q).set)
      ((measure_biUnion_null_iff (S i).countable_toSet).mpr fun q _ =>
        Infra.Slab.volume_frontier_slab_set (slab q)))
    (fun _ _ hij => (hregions hij).mono interior_subset interior_subset)
  choose V _hVm _hVc hVi hVae using fun q : Q =>
    Infra.Slab.exists_slabTime_version X (fun ω z => (hρ ω z).2 : X.IsUpperBound M) (slab q)
  let left (q : Q) := pt ((q.1.u : ℝ) * L) (q.2.1 * arrW L A)
  let right (q : Q) := pt ((q.1.v : ℝ) * L) (q.2.2 * arrW L A)
  let F (i : Fin n) (ω : X.Ω) (q : S i) :=
    (V q ω (left q, right q) - ((q.val.1.v : ℝ) - q.val.1.u) * L) / A
  have hF : iIndepFun F X.P := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le hind fun i => ?_
    have hFi : Measurable[X.info (region i)] (F i) := by
      refine @Measurable.of_eval _ _ _ (X.info (region i)) _ (F i) ?_
      intro q
      have hV : Measurable[X.info (slab q).set] (fun ω => V q ω (left q, right q)) :=
        (measurable_pi_apply (left q, right q)).comp (hVi q)
      exact ((hV.sub_const _).div_const _).mono (X.info_mono (hregion i q)) le_rfl
    exact hFi.comap_le
  apply iIndepFun_congr (f := F) (g := _) (fun i => ?_) |>.mp hF
  filter_upwards [ae_all_iff.mpr (fun q : S i => hVae q)] with ω hω
  funext q
  obtain ⟨hq, hx, hy⟩ := hS i q q.property
  have hd : (q.val.1.dur : ℝ) ≤ δ := by exact_mod_cast hq
  have ht : (q.val.1.u : ℝ) ≤ q.val.1.v := by exact_mod_cast q.val.1.u_lt_v.le
  have hl : Pt.lon (left q) = (q.val.1.u : ℝ) * L := rfl
  have hr : Pt.lon (right q) = (q.val.1.v : ℝ) * L := rfl
  have ht₁ := mul_le_mul_of_nonneg_right ht hL.le
  have ht₂ : (q.val.1.v : ℝ) * L ≤ (q.val.1.u : ℝ) * L + a := by
    have hv := mul_le_mul_of_nonneg_right hd hL.le
    rw [show (q.val.1.dur : ℝ) = (q.val.1.v : ℝ) - q.val.1.u from Rat.cast_sub .., sub_mul] at hv
    dsimp [a]
    linarith only [hv]
  have hRa : 0 ≤ R * a := mul_nonneg hR (zero_le_one.trans ha)
  have hxS : left q ∈ (slab q).set := by
    dsimp only [slab]
    rw [amp_slab_set, mem_ofPred_eq, hl]
    constructor <;> linarith only [hRa, ha]
  have hyS : right q ∈ (slab q).set := by
    dsimp only [slab]
    rw [amp_slab_set, mem_ofPred_eq, hr]
    constructor <;> linarith only [hRa, ht₁, ht₂]
  have hdist := short_step_dist_le hL hδ (rfl : ε₀ = _) hAL q.val.1 hd hx hy
  have hcost := short_step_slabTime_eq X hm hρ (rfl : R = _) ha ω hl
    (hr.symm ▸ ht₁) (hr.symm ▸ ht₂) hdist
  change F i ω q = (X.passTime ω (left q) (right q) -
    ((q.val.1.v : ℝ) - q.val.1.u) * L) / A
  dsimp only [F]
  rw [hω q _ hxS _ hyS, hcost]

end FPPFluctuations.Arr
