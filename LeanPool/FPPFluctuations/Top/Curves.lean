/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.Topology.Connected.PathConnected
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Strip.Prefixes
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-! # Arrival-time estimates on the strip portions of the three arms -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal

namespace FPPFluctuations.Strip

variable {m M : ℝ} (Fr : Frame m M)

private noncomputable def topDensity : Pt 1 → ℝ :=
  (e1Slab 0 Fr.n).density M Fr.σ

private theorem top_density_le (x : Pt 1) : topDensity Fr x ≤ M :=
  (Slab.density_le _ M Fr.bounds.upper x).trans_eq (max_self _)

private theorem top_cost_ne_top (γ : RectifiableCurve (Pt 1)) :
    γ.cost (fun x => ENNReal.ofReal (topDensity Fr x)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top γ.length_ne_top)
    (γ.cost_le_mul_length fun x => ENNReal.ofReal_le_ofReal (top_density_le Fr x))

private theorem top_exists_near_curve {u v : Pt 1} (hu : u ∈ strip Fr.n) (hv : v ∈ strip Fr.n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = u ∧ γ.toFun 1 = v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) ∧
      (γ.cost (fun x => ENNReal.ofReal (topDensity Fr x))).toReal ≤ Fr.d u v + δ := by
  let sl := e1Slab (m := 1) 0 Fr.n
  have heq : strip Fr.n = sl.set := strip_eq_set _
  have hfin : restrictedInf (topDensity Fr) sl.set u v ≠ ⊤ :=
    restrictedInf_ne_top (top_density_le Fr) (Infra.Slab.convex_slab_set sl)
      (heq ▸ hu) (heq ▸ hv)
  have hlt : restrictedInf (topDensity Fr) sl.set u v < ENNReal.ofReal (Fr.d u v + δ) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
    exact lt_add_of_pos_right _ hδ
  simp only [restrictedInf, iInf_lt_iff] at hlt
  obtain ⟨γ, h0, h1, hS, hγ⟩ := hlt
  have hnonneg : 0 ≤ Fr.d u v + δ :=
    add_nonneg ((mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist Fr.bounds hu hv)) hδ.le
  refine ⟨γ, h0, h1, fun t ht => heq.symm ▸ hS t ht, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le).trans_eq
    (ENNReal.toReal_ofReal hnonneg)

private theorem top_subcurve_distance (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Fr.d (γ.toFun a) (γ.toFun b) ≤
      ((γ.subcurve a b ha hab hb).cost (fun x => ENNReal.ofReal (topDensity Fr x))).toReal := by
  let η := γ.subcurve a b ha hab hb
  have hη (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : η.toFun t ∈ (e1Slab 0 Fr.n).set := by
    rw [← strip_eq_set]
    exact hS _ (Icc_subset_Icc ha hb (Infra.Curves.subParam_mapsTo hab ht))
  exact ENNReal.toReal_mono (top_cost_ne_top Fr η)
    (restrictedInf_le_cost η (RectifiableCurve.subcurve_start ..)
      (RectifiableCurve.subcurve_end ..) hη)

private theorem top_dist_add_dist_le_cost (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.d (γ.toFun 0) (γ.toFun t) + Fr.d (γ.toFun t) (γ.toFun 1) ≤
      (γ.cost (fun x => ENNReal.ofReal (topDensity Fr x))).toReal := by
  let ρ := fun x => ENNReal.ofReal (topDensity Fr x)
  have hρ : Measurable ρ := ((Slab.measurable_density _ _ Fr.bounds.measurable)).ennreal_ofReal
  let g := γ.subcurve 0 t le_rfl ht.1 ht.2
  let k := γ.subcurve t 1 ht.1 ht.2 le_rfl
  calc
    _ ≤ (g.cost ρ).toReal + (k.cost ρ).toReal :=
      add_le_add (top_subcurve_distance Fr γ hS le_rfl ht.1 ht.2)
        (top_subcurve_distance Fr γ hS ht.1 ht.2 le_rfl)
    _ = (γ.cost ρ).toReal := by
      rw [← ENNReal.toReal_add (top_cost_ne_top Fr g) (top_cost_ne_top Fr k)]
      change ((γ.subcurve 0 t le_rfl ht.1 ht.2).cost ρ +
        (γ.subcurve t 1 ht.1 ht.2 le_rfl).cost ρ).toReal = _
      rw [γ.cost_subcurve_add hρ le_rfl ht.1 ht.2 le_rfl, Proofs.Classical.cost_full_subcurve]

private theorem top_curve_image_pathConnected (γ : RectifiableCurve (Pt 1)) :
    IsPathConnected (γ.toFun '' Icc (0 : ℝ) 1) :=
  ((convex_Icc 0 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩).image' γ.continuousOn

private theorem top_prefix_progress {c h δ k : ℝ} {a p w : Pt 1}
    (hp : p ∈ strip Fr.n) (hw : w ∈ strip Fr.n) (hwp : dist w p ≤ h)
    (hDw : Fr.D c w = Fr.d a w + k) (hle : ∀ x, Fr.D c x ≤ Fr.d a x + k)
    (γ : RectifiableCurve (Pt 1)) (h0 : γ.toFun 0 = a) (h1 : γ.toFun 1 = w)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    (hnear : (γ.cost (fun x => ENNReal.ofReal (topDensity Fr x))).toReal ≤ Fr.d a w + δ)
    (hδ : δ ≤ h) :
    ∀ x ∈ γ.toFun '' Icc (0 : ℝ) 1, Fr.D c x ≤
      Fr.D c p + (2 * M + 2) * h - m * dist p x := by
  rintro x ⟨t, ht, rfl⟩
  have hx := hS t ht
  have hs := (top_dist_add_dist_le_cost Fr γ hS ht).trans hnear
  rw [h0, h1] at hs
  have hd := Fr.D_le_add c hw hp
  have hM := Fr.bounds.upper_pos.le
  have hmM := (Fr.bounds.lower p).trans (Fr.bounds.upper p)
  have hpw : dist p w ≤ h := (dist_comm _ _).le.trans hwp
  have hdp : Fr.d p w ≤ M * h := (stripDist_le_mul_dist Fr.bounds hp hw).trans
    (mul_le_mul_of_nonneg_left hpw hM)
  have hdx := mul_dist_le_stripDist Fr.bounds hx hw
  have hl := dist_triangle p w (γ.toFun t)
  rw [dist_comm p w, dist_comm w (γ.toFun t)] at hl
  have hl' := mul_le_mul_of_nonneg_left hl Fr.bounds.pos.le
  rw [mul_add] at hl'
  have hmwh := mul_le_mul_of_nonneg_left hwp Fr.bounds.pos.le
  have hMh := mul_le_mul_of_nonneg_right hmM (dist_nonneg.trans hwp)
  have hMhh := mul_nonneg hM (dist_nonneg.trans hwp)
  change m * dist (γ.toFun t) w ≤ Fr.d (γ.toFun t) w at hdx
  linarith only [hs, hd, hdp, hdx, hl', hmwh, hMh, hMhh, hDw, hle (γ.toFun t), hδ,
    dist_nonneg.trans hwp]

/-- A path from the first source to its nearby witness remains strictly first-source
and has the incoming arrival-time bound along its whole length. -/
theorem top_exists_prefix_A {c h : ℝ} {p w : Pt 1} (hh : 1 ≤ h)
    (hp : p ∈ strip Fr.n) (hw : w ∈ strip Fr.n) (hwp : dist w p ≤ h) (hA : Fr.IsTypeA c w) :
    ∃ P : Set (Pt 1), IsPathConnected P ∧ P ⊆ strip Fr.n ∧ pt 0 Fr.a ∈ P ∧ w ∈ P ∧
      ∀ x ∈ P, Fr.IsTypeA c x ∧
        Fr.D c x ≤ Fr.D c p + (2 * M + 2) * h - m * dist p x := by
  have ha := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hgap : 0 < Fr.B w + c - Fr.A w := sub_pos.mpr hA
  let δ : ℝ := min 1 ((Fr.B w + c - Fr.A w) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hgap)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ (Fr.B w + c - Fr.A w) / 2 := min_le_right _ _
  obtain ⟨γ, h0, h1, hS, hnear⟩ := top_exists_near_curve Fr ha hw hδ
  have htype := Fr.isTypeA_of_prefix c γ h0 hS (by rwa [h1]) (by
    rw [h1]
    linarith only [hδ₂, hgap])
  refine ⟨γ.toFun '' Icc (0 : ℝ) 1, top_curve_image_pathConnected γ, image_subset_iff.mpr hS,
    ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩, ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩, ?_⟩
  have hD : Fr.D c w = Fr.d (pt 0 Fr.a) w + 0 :=
    (min_eq_left hA.le).trans (add_zero _).symm
  have hle (x : Pt 1) : Fr.D c x ≤ Fr.d (pt 0 Fr.a) x + 0 :=
    (min_le_left _ _).trans_eq (add_zero _).symm
  have h := top_prefix_progress Fr hp hw hwp hD hle γ h0 h1 hS hnear (hδ₁.trans hh)
  rintro x ⟨t, ht, rfl⟩
  exact ⟨htype t ht, h _ ⟨t, ht, rfl⟩⟩

/-- A path to the second-source witness avoids strict first-source points and has the incoming
arrival-time bound. Only weak second-source preference is needed for disjointness. -/
theorem top_exists_prefix_B {c h : ℝ} {p w : Pt 1} (hh : 1 ≤ h)
    (hp : p ∈ strip Fr.n) (hw : w ∈ strip Fr.n) (hwp : dist w p ≤ h) (hB : Fr.IsTypeB c w) :
    ∃ P : Set (Pt 1), IsPathConnected P ∧ P ⊆ strip Fr.n ∧ pt 0 Fr.b ∈ P ∧ w ∈ P ∧
      ∀ x ∈ P, ¬ Fr.IsTypeA c x ∧
        Fr.D c x ≤ Fr.D c p + (2 * M + 2) * h - m * dist p x := by
  have ha := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hb := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b
  have hgap : 0 < Fr.A w - (Fr.B w + c) := sub_pos.mpr hB
  let δ : ℝ := min 1 (Fr.A w - (Fr.B w + c))
  have hδ : 0 < δ := lt_min zero_lt_one hgap
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ Fr.A w - (Fr.B w + c) := min_le_right _ _
  obtain ⟨γ, h0, h1, hS, hnear⟩ := top_exists_near_curve Fr hb hw hδ
  refine ⟨γ.toFun '' Icc (0 : ℝ) 1, top_curve_image_pathConnected γ, image_subset_iff.mpr hS,
    ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩, ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩, ?_⟩
  have hD : Fr.D c w = Fr.d (pt 0 Fr.b) w + c := min_eq_right hB.le
  have hle (x : Pt 1) : Fr.D c x ≤ Fr.d (pt 0 Fr.b) x + c := min_le_right _ _
  have h := top_prefix_progress Fr hp hw hwp hD hle γ h0 h1 hS hnear (hδ₁.trans hh)
  rintro x ⟨t, ht, rfl⟩
  refine ⟨?_, h _ ⟨t, ht, rfl⟩⟩
  intro hA
  have htri : Fr.A w ≤ Fr.A (γ.toFun t) + Fr.d (γ.toFun t) w :=
    stripDist_triangle Fr.bounds ha (hS t ht) hw
  have hs := (top_dist_add_dist_le_cost Fr γ hS ht).trans hnear
  rw [h0, h1] at hs
  change Fr.B (γ.toFun t) + Fr.d (γ.toFun t) w ≤ Fr.B w + δ at hs
  change Fr.A (γ.toFun t) < Fr.B (γ.toFun t) + c at hA
  linarith only [htri, hs, hA, hδ₂]

/-- A near-minimizing path from a contact to the terminal line has the outgoing arrival-time
bound, with its unit cost error absorbed into the contact allowance. -/
theorem top_exists_tail {c h : ℝ} {p : ℤ × ℤ} (hh : 1 ≤ h) (hp : Fr.IsContact h c p) :
    ∃ u ∈ terminal Fr.n, ∃ P : Set (Pt 1), IsPathConnected P ∧ P ⊆ strip Fr.n ∧
      label p ∈ P ∧ u ∈ P ∧
      ∀ x ∈ P, Fr.D c (label p) + m * dist (label p) x - (2 * M + 2) * h ≤ Fr.D c x := by
  have hn := zero_le_one.trans Fr.one_le_n
  have hterm (u : terminal Fr.n) : (u : Pt 1) ∈ strip Fr.n := by
    have hu : Pt.lon (u : Pt 1) = Fr.n := u.property
    exact ⟨hu.symm ▸ hn, hu.le⟩
  let : Nonempty (terminal Fr.n) := ⟨⟨pt Fr.n 0, rfl⟩⟩
  have hlt : (⨅ u : terminal Fr.n, Fr.d (label p) u) < Fr.V (label p) + 1 / 2 :=
    lt_add_of_pos_right _ (by norm_num)
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨γ, h0, h1, hS, hcost⟩ := top_exists_near_curve Fr hp.1 (hterm u)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨u, u.property, γ.toFun '' Icc (0 : ℝ) 1, top_curve_image_pathConnected γ,
    image_subset_iff.mpr hS, ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  have hx := hS t ht
  have hbelow : BddBelow (range fun y : terminal Fr.n => Fr.d (γ.toFun t) y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist Fr.bounds hx (hterm y))
  have hVu : Fr.V (γ.toFun t) ≤ Fr.d (γ.toFun t) u := ciInf_le hbelow u
  have hs := (top_dist_add_dist_le_cost Fr γ hS ht).trans hcost
  rw [h0, h1] at hs
  have hd := mul_dist_le_stripDist Fr.bounds hp.1 hx
  change m * dist (label p) (γ.toFun t) ≤ Fr.d (label p) (γ.toFun t) at hd
  have hM := mul_nonneg Fr.bounds.upper_pos.le (zero_le_one.trans hh)
  linarith only [Fr.U_le_D_add_V c hx, hp.2.1, hVu, hs, hd, hu, hM, hh]

end FPPFluctuations.Strip
