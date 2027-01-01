/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Concat
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import Mathlib.Tactic.Linarith

/-!
# Curve estimates for the gate

Splitting strip costs at intermediate times controls the incoming and terminal arrival profiles.
Near-minimizing curves provide the tails and routes used in Proposition `gate`
(`paper/growth.tex`, l.551–564 and l.622–658).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.Gate

open Strip

variable {m M : ℝ}

private theorem gate_density_le (Fr : Frame m M) (x : Pt 1) :
    (e1Slab (m := 1) 0 Fr.n).density M Fr.σ x ≤ M :=
  (Slab.density_le _ M Fr.bounds.upper x).trans_eq (max_self _)

private theorem gate_cost_density_measurable (Fr : Frame m M) :
    Measurable (fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)) :=
  (Slab.measurable_density _ _ Fr.bounds.measurable).ennreal_ofReal

theorem cost_ne_top (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) :
    γ.cost (fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top γ.length_ne_top)
    (γ.cost_le_mul_length fun x => ENNReal.ofReal_le_ofReal (gate_density_le Fr x))

private theorem gate_arcCost_eq_subcurve (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCost Fr γ t = curveCost Fr (γ.subcurve 0 t le_rfl ht.1 ht.2) := by
  let costThrough (u : Icc (0 : ℝ) 1) : ℝ :=
    curveCost Fr (γ.subcurve 0 u le_rfl u.property.1 u.property.2)
  change costThrough (projIcc 0 1 zero_le_one t) = costThrough ⟨t, ht⟩
  exact congrArg costThrough (projIcc_of_mem zero_le_one ht)

private theorem gate_curveCost_subcurve_add (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    curveCost Fr (γ.subcurve a b ha hab (hbc.trans hc)) +
      curveCost Fr (γ.subcurve b c (ha.trans hab) hbc hc) =
      curveCost Fr (γ.subcurve a c ha (hab.trans hbc) hc) := by
  unfold curveCost
  rw [← ENNReal.toReal_add (cost_ne_top Fr _) (cost_ne_top Fr _),
    γ.cost_subcurve_add (gate_cost_density_measurable Fr) ha hab hbc hc]

theorem arcCost_zero (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) : arcCost Fr γ 0 = 0 := by
  rw [gate_arcCost_eq_subcurve Fr γ (left_mem_Icc.mpr zero_le_one), curveCost,
    γ.cost_subcurve (gate_cost_density_measurable Fr) le_rfl le_rfl zero_le_one,
    ← restrict_Ioc_eq_restrict_Icc]
  simp only [Ioc_eq_empty_of_le le_rfl, Measure.restrict_empty, lintegral_zero_measure,
    ENNReal.toReal_zero]

theorem arcCost_one (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) :
    arcCost Fr γ 1 = curveCost Fr γ := by
  rw [gate_arcCost_eq_subcurve Fr γ (right_mem_Icc.mpr zero_le_one)]
  unfold curveCost
  rw [Proofs.Classical.cost_full_subcurve]

theorem arcCost_mono (Fr : Frame m M) (γ : RectifiableCurve (Pt 1)) :
    Monotone (arcCost Fr γ) := by
  intro s t hst
  let a := projIcc (0 : ℝ) 1 zero_le_one s
  let b := projIcc (0 : ℝ) 1 zero_le_one t
  have hab : (a : ℝ) ≤ b := monotone_projIcc zero_le_one hst
  change curveCost Fr (γ.subcurve 0 a le_rfl a.property.1 a.property.2) ≤
    curveCost Fr (γ.subcurve 0 b le_rfl b.property.1 b.property.2)
  rw [← gate_curveCost_subcurve_add Fr γ le_rfl a.property.1 hab b.property.2]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem d_le_curveCost (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) :
    Fr.d (γ.toFun 0) (γ.toFun 1) ≤ curveCost Fr γ := by
  simp_rw [strip_eq_set] at hS
  exact ENNReal.toReal_mono (cost_ne_top Fr γ) (restrictedInf_le_cost γ rfl rfl hS)

private theorem gate_d_le_subcurve_cost (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Fr.d (γ.toFun s) (γ.toFun t) ≤ curveCost Fr (γ.subcurve s t hs hst ht) := by
  have hSub (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      (γ.subcurve s t hs hst ht).toFun q ∈ strip Fr.n :=
    hS _ (Icc_subset_Icc hs ht (Infra.Curves.subParam_mapsTo hst hq))
  simpa only [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] using
    d_le_curveCost Fr (γ.subcurve s t hs hst ht) hSub

/-- Splitting at two parameters: the cost of an arc dominates the strip distance it spans. -/
theorem arcCost_add_d_le (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    arcCost Fr γ s + Fr.d (γ.toFun s) (γ.toFun t) ≤ arcCost Fr γ t := by
  rw [gate_arcCost_eq_subcurve Fr γ ⟨hs, hst.trans ht⟩,
    gate_arcCost_eq_subcurve Fr γ ⟨hs.trans hst, ht⟩,
    ← gate_curveCost_subcurve_add Fr γ le_rfl hs hst ht]
  exact add_le_add_right (gate_d_le_subcurve_cost Fr γ hS hs hst ht) _

private theorem gate_terminal_mem_strip (Fr : Frame m M) {y : Pt 1}
    (hy : y ∈ terminal Fr.n) : y ∈ strip Fr.n := by
  change Pt.lon y = Fr.n at hy
  change 0 ≤ Pt.lon y ∧ Pt.lon y ≤ Fr.n
  rw [hy]
  exact ⟨zero_le_one.trans Fr.one_le_n, le_rfl⟩

private theorem gate_V_le_d (Fr : Frame m M) {x y : Pt 1} (hx : x ∈ strip Fr.n)
    (hy : y ∈ terminal Fr.n) : Fr.V x ≤ Fr.d x y := by
  have hbelow : BddBelow (range fun z : terminal Fr.n => Fr.d x z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist Fr.bounds hx (gate_terminal_mem_strip Fr z.property))
  exact ciInf_le hbelow ⟨y, hy⟩

/-- The remaining cost of a curve ending on the terminal line dominates `V`. -/
theorem arcCost_add_V_le (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) (h1 : γ.toFun 1 ∈ terminal Fr.n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCost Fr γ t + Fr.V (γ.toFun t) ≤ curveCost Fr γ := by
  rw [← arcCost_one Fr γ]
  exact (add_le_add_right (gate_V_le_d Fr (hS t ht) h1) _).trans
    (arcCost_add_d_le Fr γ hS ht.1 ht.2 le_rfl)

theorem exists_curve_le (Fr : Frame m M) {u v : Pt 1} (hu : u ∈ strip Fr.n)
    (hv : v ∈ strip Fr.n) {η : ℝ} (hη : 0 < η) :
    ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = u ∧ γ.toFun 1 = v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) ∧ curveCost Fr γ ≤ Fr.d u v + η := by
  let sl := e1Slab (m := 1) 0 Fr.n
  have heq : strip Fr.n = sl.set := strip_eq_set _
  have hfin : restrictedInf (sl.density M Fr.σ) sl.set u v ≠ ⊤ :=
    restrictedInf_ne_top (gate_density_le Fr) (Infra.Slab.convex_slab_set sl)
      (heq ▸ hu) (heq ▸ hv)
  have hlt : restrictedInf (sl.density M Fr.σ) sl.set u v < ENNReal.ofReal (Fr.d u v + η) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
    exact lt_add_of_pos_right _ hη
  simp only [restrictedInf, iInf_lt_iff] at hlt
  obtain ⟨γ, h0, h1, hS, hγ⟩ := hlt
  have hnonneg : 0 ≤ Fr.d u v + η :=
    add_nonneg ((mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
      (mul_dist_le_stripDist Fr.bounds hu hv)) hη.le
  refine ⟨γ, h0, h1, fun t ht => heq.symm ▸ hS t ht, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ.le).trans_eq
    (ENNReal.toReal_ofReal hnonneg)

private theorem gate_exists_terminal_curve (Fr : Frame m M) {x : Pt 1} (hx : x ∈ strip Fr.n)
    {η : ℝ} (hη : 0 < η) :
    ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = x ∧ γ.toFun 1 ∈ terminal Fr.n ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) ∧ curveCost Fr γ ≤ Fr.V x + η := by
  let : Nonempty (terminal Fr.n) := ⟨⟨pt Fr.n 0, rfl⟩⟩
  have hlt : (⨅ y : terminal Fr.n, Fr.d x y) < Fr.V x + η / 2 :=
    lt_add_of_pos_right _ (half_pos hη)
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨γ, h0, h1, hS, hcost⟩ :=
    exists_curve_le Fr hx (gate_terminal_mem_strip Fr y.property) (half_pos hη)
  exact ⟨γ, h0, h1 ▸ y.property, hS, by linarith only [hy, hcost]⟩

theorem exists_isTail (Fr : Frame m M) {x : Pt 1} (hx : x ∈ strip Fr.n) :
    ∃ γ : RectifiableCurve (Pt 1), IsTail Fr x γ :=
  gate_exists_terminal_curve Fr hx zero_lt_one

/-- Every route from a source, with its starting time, dominates `D` along the way. -/
theorem D_le_startTime_add_arcCost (Fr : Frame m M) (c : ℝ) (i : Bool)
    (γ : RectifiableCurve (Pt 1)) (h0 : γ.toFun 0 = source Fr i)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.D c (γ.toFun t) ≤ startTime c i + arcCost Fr γ t := by
  have h := arcCost_add_d_le Fr γ hS le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h0] at h
  cases i
  · change min (Fr.A (γ.toFun t)) (Fr.B (γ.toFun t) + c) ≤ c + arcCost Fr γ t
    rw [add_comm c]
    exact (min_le_right _ _).trans (add_le_add_left h c)
  · change min (Fr.A (γ.toFun t)) (Fr.B (γ.toFun t) + c) ≤ 0 + arcCost Fr γ t
    rw [zero_add]
    exact (min_le_left _ _).trans h

theorem U_le_startTime_add_curveCost (Fr : Frame m M) (c : ℝ) (i : Bool)
    (γ : RectifiableCurve (Pt 1)) (h0 : γ.toFun 0 = source Fr i)
    (h1 : γ.toFun 1 ∈ terminal Fr.n) (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) :
    Fr.U c ≤ startTime c i + curveCost Fr γ := by
  have h := arcCost_add_V_le Fr γ hS h1 (left_mem_Icc.mpr zero_le_one)
  rw [arcCost_zero, zero_add, h0] at h
  cases i
  · change min Fr.Fa (Fr.Fb + c) ≤ c + curveCost Fr γ
    rw [add_comm c]
    exact (min_le_right _ _).trans (add_le_add_left h c)
  · change min Fr.Fa (Fr.Fb + c) ≤ 0 + curveCost Fr γ
    rw [zero_add]
    exact (min_le_left _ _).trans h

theorem exists_route (Fr : Frame m M) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (i : Bool) (γ : RectifiableCurve (Pt 1)), γ.toFun 0 = source Fr i ∧
      γ.toFun 1 ∈ terminal Fr.n ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) ∧
      startTime c i + curveCost Fr γ ≤ Fr.U c + η := by
  have hsource (i : Bool) : source Fr i ∈ strip Fr.n := by
    cases i
    · exact pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b
    · exact pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hmin : ∃ i : Bool, startTime c i + Fr.V (source Fr i) = Fr.U c := by
    rcases le_total Fr.Fa (Fr.Fb + c) with ha | hb
    · refine ⟨true, ?_⟩
      change 0 + Fr.Fa = min Fr.Fa (Fr.Fb + c)
      rw [zero_add, min_eq_left ha]
    · exact ⟨false, by rw [Frame.U, min_eq_right hb]; exact add_comm c Fr.Fb⟩
  obtain ⟨i, hi⟩ := hmin
  obtain ⟨γ, h0, h1, hS, hcost⟩ := gate_exists_terminal_curve Fr (hsource i) hη
  refine ⟨i, γ, h0, h1, hS, ?_⟩
  simpa only [← add_assoc, hi] using add_le_add_right hcost (startTime c i)

/-- Concatenation at `1/2` (AB `RectifiableCurve.concat`), with costs for every frame. -/
theorem exists_concat (γ₁ γ₂ : RectifiableCurve (Pt 1)) (h : γ₁.toFun 1 = γ₂.toFun 0) :
    ∃ γ : RectifiableCurve (Pt 1), γ.toFun 0 = γ₁.toFun 0 ∧ γ.toFun 1 = γ₂.toFun 1 ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), γ.toFun t = γ₁.toFun (2 * t)) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) 1, γ.toFun t = γ₂.toFun (2 * t - 1)) ∧
      ∀ Fr : Frame m M, curveCost Fr γ = curveCost Fr γ₁ + curveCost Fr γ₂ ∧
        arcCost Fr γ (1 / 2) = curveCost Fr γ₁ := by
  refine ⟨γ₁.concat γ₂ h, γ₁.concat_start γ₂ h, γ₁.concat_end γ₂ h, ?_, ?_, ?_⟩
  · intro t ht
    exact (γ₁.concatFun_left γ₂ ht.2).trans
      (γ₁.clamped_eq ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
  · intro t ht
    exact (γ₁.concatFun_right γ₂ h ht.1).trans
      (γ₂.clamped_eq ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
  · intro Fr
    constructor
    · unfold curveCost
      rw [γ₁.cost_concat γ₂ h (gate_cost_density_measurable Fr),
        ENNReal.toReal_add (cost_ne_top Fr γ₁) (cost_ne_top Fr γ₂)]
    · rw [gate_arcCost_eq_subcurve Fr (γ₁.concat γ₂ h) (by norm_num)]
      unfold curveCost
      rw [RectifiableCurve.cost_congr_curve (γ₁.concat_subcurve_left γ₂ h)]

theorem A_le_A_add_d (Fr : Frame m M) {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    Fr.A x ≤ Fr.A y + Fr.d y x :=
  stripDist_triangle Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hy hx

theorem B_le_B_add_d (Fr : Frame m M) {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    Fr.B x ≤ Fr.B y + Fr.d y x :=
  stripDist_triangle Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hy hx

/-- The witness-time bound (public form of the landed private `contact_witness_time`). -/
theorem D_add_V_le_of_isContact (Fr : Frame m M) {h c : ℝ} {p : ℤ × ℤ}
    (hp : Fr.IsContact h c p) {x : Pt 1} (hx : x ∈ strip Fr.n) (hxp : dist x (label p) ≤ h) :
    Fr.D c x + Fr.V x ≤ Fr.U c + (1 + 2 * M) * h := by
  have hpx : dist (label p) x ≤ h := (dist_comm _ _).le.trans hxp
  have hdx : Fr.d (label p) x ≤ M * h :=
    (stripDist_le_mul_dist Fr.bounds hp.1 hx).trans
      (mul_le_mul_of_nonneg_left hpx Fr.bounds.upper_pos.le)
  have hdp : Fr.d x (label p) ≤ M * h :=
    (stripDist_le_mul_dist Fr.bounds hx hp.1).trans
      (mul_le_mul_of_nonneg_left hxp Fr.bounds.upper_pos.le)
  have hd := Fr.D_le_add c hx hp.1
  have hv := toTerminal_le_add Fr.bounds hx hp.1
  change Fr.V x ≤ Fr.d x (label p) + Fr.V (label p) at hv
  linarith only [hd, hv, hdx, hdp, hp.2.1]

/-- Strict type `B` along near-optimal prefixes from the second source (mirror of the landed
`Strip.Frame.isTypeA_of_prefix`, l.105). -/
theorem isTypeB_of_prefix (Fr : Frame m M) (c : ℝ) {δ : ℝ} (γ : RectifiableCurve (Pt 1))
    (h0 : γ.toFun 0 = pt 0 Fr.b) (hS : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n)
    (hnear : curveCost Fr γ ≤ Fr.B (γ.toFun 1) + δ)
    (hmargin : Fr.B (γ.toFun 1) + c + δ < Fr.A (γ.toFun 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1, Fr.IsTypeB c (γ.toFun t) := by
  intro t ht
  have hprefix := arcCost_add_d_le Fr γ hS le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h0] at hprefix
  change Fr.B (γ.toFun t) ≤ arcCost Fr γ t at hprefix
  have hsuffix := arcCost_add_d_le Fr γ hS ht.1 ht.2 le_rfl
  rw [arcCost_one] at hsuffix
  have hA := A_le_A_add_d Fr (hS 1 (right_mem_Icc.mpr zero_le_one)) (hS t ht)
  unfold Frame.IsTypeB
  linarith only [hprefix, hsuffix, hA, hnear, hmargin]

end FPPFluctuations.Gate
