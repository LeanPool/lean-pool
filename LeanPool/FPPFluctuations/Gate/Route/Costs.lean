/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.NearOptimal
import Mathlib.Tactic.Linarith

/-! # Costs through the first and last visits (growth.tex, l.622–631) -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open scoped ENNReal

namespace FPPFluctuations.Gate

open Strip

variable {m M : ℝ}

private theorem route_cost_density_measurable (Fr : Frame m M) :
    Measurable (fun x => ENNReal.ofReal ((e1Slab 0 Fr.n).density M Fr.σ x)) :=
  (Slab.measurable_density _ _ Fr.bounds.measurable).ennreal_ofReal

private theorem route_arcCost_eq_subcurve (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCost Fr γ t = curveCost Fr (γ.subcurve 0 t le_rfl ht.1 ht.2) := by
  let costThrough (u : Icc (0 : ℝ) 1) : ℝ :=
    curveCost Fr (γ.subcurve 0 u le_rfl u.property.1 u.property.2)
  change costThrough (projIcc 0 1 zero_le_one t) = costThrough ⟨t, ht⟩
  exact congrArg costThrough (projIcc_of_mem zero_le_one ht)

private theorem route_cost_eq_of_avoids (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) (γ : RectifiableCurve (Pt 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (havoid : ∀ s ∈ Ioo a b, γ.toFun s ∉ S) :
    curveCost Fr' (γ.subcurve a b ha hab hb) = curveCost Fr (γ.subcurve a b ha hab hb) := by
  unfold curveCost
  congr 1
  rw [γ.cost_subcurve (route_cost_density_measurable Fr') ha hab hb,
    γ.cost_subcurve (route_cost_density_measurable Fr) ha hab hb,
    ← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [hn]
  simp only [Slab.density, hagree _ (havoid t ht)]

private theorem route_arcCost_eq_of_avoids (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) (γ : RectifiableCurve (Pt 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (havoid : ∀ s ∈ Ioo 0 t, γ.toFun s ∉ S) :
    arcCost Fr' γ t = arcCost Fr γ t := by
  rw [route_arcCost_eq_subcurve Fr' γ ht, route_arcCost_eq_subcurve Fr γ ht]
  exact route_cost_eq_of_avoids Fr Fr' hn hagree γ le_rfl ht.1 ht.2 havoid

private theorem route_V_le_suffix (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, γ.toFun s ∈ strip Fr.n)
    (hterminal : γ.toFun 1 ∈ terminal Fr.n) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    Fr.V (γ.toFun b) ≤ curveCost Fr (γ.subcurve b 1 hb.1 hb.2 le_rfl) := by
  let β := γ.subcurve b 1 hb.1 hb.2 le_rfl
  have hβs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : β.toFun s ∈ strip Fr.n :=
    hstrip _ (Icc_subset_Icc hb.1 le_rfl (Infra.Curves.subParam_mapsTo hb.2 hs))
  have hβt : β.toFun 1 ∈ terminal Fr.n := by
    simpa only [β, RectifiableCurve.subcurve_end] using hterminal
  simpa only [arcCost_zero, zero_add, β, RectifiableCurve.subcurve_start] using
    arcCost_add_V_le Fr β hβs hβt (left_mem_Icc.mpr zero_le_one)

private theorem route_split_suffix (Fr : Frame m M) (γ : RectifiableCurve (Pt 1))
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    arcCost Fr γ b + curveCost Fr (γ.subcurve b 1 hb.1 hb.2 le_rfl) = curveCost Fr γ := by
  rw [route_arcCost_eq_subcurve Fr γ hb]
  unfold curveCost
  rw [← ENNReal.toReal_add (cost_ne_top Fr _) (cost_ne_top Fr _),
    γ.cost_subcurve_add (route_cost_density_measurable Fr) le_rfl hb.1 hb.2 le_rfl,
    Proofs.Classical.cost_full_subcurve]

/-- A route arriving strictly earlier than the old terminal time has a first and last visit.
Its entrance cost is bounded below by the old prefix costs, and the rest of the route pays
the new distance between the visits and the old terminal cost after the last visit. -/
theorem route_exists_visit_cost_bounds (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x)
    (c : ℝ) (i : Bool) (γ : RectifiableCurve (Pt 1)) (h0 : γ.toFun 0 = source Fr i)
    (hterminal : γ.toFun 1 ∈ terminal Fr.n)
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, γ.toFun s ∈ strip Fr.n)
    (hfast : startTime c i + curveCost Fr' γ < Fr.U c) :
    ∃ a ∈ Icc (0 : ℝ) 1, γ.toFun a ∈ S ∧
      (∀ s ∈ Icc (0 : ℝ) a,
        Fr.D c (γ.toFun s) + Fr.d (γ.toFun s) (γ.toFun a) ≤
          startTime c i + arcCost Fr' γ a) ∧
      ∃ b ∈ Icc a 1, γ.toFun b ∈ S ∧
        arcCost Fr' γ a + Fr'.d (γ.toFun a) (γ.toFun b) + Fr.V (γ.toFun b) ≤ curveCost Fr' γ := by
  let T := Icc (0 : ℝ) 1 ∩ γ.clamped ⁻¹' S
  have hT : IsCompact T :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hS.preimage γ.continuous_clamped))
      inter_subset_left
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ T ↔ γ.toFun s ∈ S := by
    change (s ∈ Icc (0 : ℝ) 1 ∧ γ.clamped s ∈ S) ↔ _
    rw [γ.clamped_eq hs]
    exact and_iff_right hs
  have hne : T.Nonempty := by
    by_contra h
    have hc := route_arcCost_eq_of_avoids Fr Fr' hn hagree γ (right_mem_Icc.mpr zero_le_one)
      (fun s hs hv => h ⟨s, (hmem ⟨hs.1.le, hs.2.le⟩).2 hv⟩)
    rw [arcCost_one Fr', arcCost_one Fr] at hc
    rw [hc] at hfast
    exact hfast.not_ge (U_le_startTime_add_curveCost Fr c i γ h0 hterminal hstrip)
  obtain ⟨a, ha, hamin⟩ := hT.exists_isLeast hne
  obtain ⟨b, hb, hbmax⟩ := hT.exists_isGreatest hne
  have haI : a ∈ Icc (0 : ℝ) 1 := ha.1
  have hbI : b ∈ Icc (0 : ℝ) 1 := hb.1
  have hab : a ≤ b := hbmax ha
  have hprefix := route_arcCost_eq_of_avoids Fr Fr' hn hagree γ haI
    (fun s hs hv => hs.2.not_ge (hamin ((hmem ⟨hs.1.le, hs.2.le.trans haI.2⟩).2 hv)))
  refine ⟨a, haI, (hmem haI).1 ha, ?_, b, ⟨hab, hbI.2⟩, (hmem hbI).1 hb, ?_⟩
  · intro s hs
    have hD := D_le_startTime_add_arcCost Fr c i γ h0 hstrip ⟨hs.1, hs.2.trans haI.2⟩
    have hd := arcCost_add_d_le Fr γ hstrip hs.1 hs.2 haI.2
    linarith only [hD, hd, hprefix]
  · have hsuffix := route_cost_eq_of_avoids Fr Fr' hn hagree γ hbI.1 hbI.2 le_rfl
      (fun s hs hv => hs.1.not_ge (hbmax ((hmem ⟨hbI.1.trans hs.1.le, hs.2.le⟩).2 hv)))
    have hV := route_V_le_suffix Fr γ hstrip hterminal hbI
    have hsplit := route_split_suffix Fr' γ hbI
    have hstrip' : ∀ s ∈ Icc (0 : ℝ) 1, γ.toFun s ∈ strip Fr'.n := by simpa only [hn]
    have hd := arcCost_add_d_le Fr' γ hstrip' haI.1 hab hbI.2
    linarith only [hsuffix, hV, hsplit, hd]

end FPPFluctuations.Gate
