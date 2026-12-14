/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Flat.Defs
public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SetVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable
import Mathlib.Analysis.Convex.Measure

/-! # Local strip costs and agreement on the confinement event -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open FPPFluctuations.Strip FPPFluctuations.Shift FPPFluctuations.Flat FPPFluctuations.Direction
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The tube with a margin of two between the confinement width and its transverse faces. -/
def flatTube (n a b : ℝ) : Set (Pt 1) :=
  strip n ∩ trv ⁻¹' Icc (a - (b + 2)) (a + (b + 2))

private theorem flatTube_closed (n a b : ℝ) : IsClosed (flatTube n a b) :=
  (isClosed_Icc.preimage Pt.continuous_lon).inter
    (isClosed_Icc.preimage (Infra.Slab.continuous_tr_apply 0))

private theorem flatTube_convex (n a b : ℝ) : Convex ℝ (flatTube n a b) := by
  let lon : Pt 1 →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))
  let transversal : Pt 1 →ₗ[ℝ] ℝ :=
    { toFun := trv
      map_add' := fun x y => Pt.tr_add_apply x y 0
      map_smul' := fun c x => Pt.tr_smul_apply c x 0 }
  exact ((convex_Icc 0 n).linear_preimage lon).inter
    ((convex_Icc _ _).linear_preimage transversal)

private theorem flatTube_trv_pt (t a : ℝ) : trv (pt t a) = a := by
  simp only [trv, pt, Pt.tr_mk, PiLp.single_apply, ite_true]

private theorem flatTube_pt_eta (x : Pt 1) : pt (Pt.lon x) (trv x) = x := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact flatTube_trv_pt _ _

private theorem flatTube_mem_pt {n a b t y : ℝ} (ht : t ∈ Icc 0 n)
    (hy : y ∈ Icc (a - (b + 2)) (a + (b + 2))) : pt t y ∈ flatTube n a b := by
  exact ⟨ht, by simpa only [mem_preimage, flatTube_trv_pt] using hy⟩

private theorem flatTube_density_eq {n a b M : ℝ} (hn : 0 < n) {σ : Pt 1 → ℝ}
    (hM : ∀ y, σ y ≤ M) {x : Pt 1} (hxs : x ∈ strip n) (hx : |trv x - a| ≤ b) :
    setDensity M σ (flatTube n a b) x = (e1Slab (m := 1) 0 n).density M σ x := by
  rw [(e1Slab (m := 1) 0 n).density_eq_setDensity hn, ← strip_eq_set]
  have hfar : x ∉ cthickening 1 (frontier (trv ⁻¹' Icc (a - (b + 2)) (a + (b + 2)))) := by
    rw [mem_cthickening_iff]
    have hdist : ENNReal.ofReal (3 / 2) ≤
        infEDist x (frontier (trv ⁻¹' Icc (a - (b + 2)) (a + (b + 2)))) := by
      refine le_infEDist.mpr fun y hy => ?_
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      by_contra! h
      obtain ⟨_, htrv, _⟩ := FPPFluctuations.Tube.tube_dist_bounds x y
      obtain ⟨hl, hu⟩ := abs_le.mp hx
      obtain ⟨hd₁, hd₂⟩ := abs_le.mp htrv
      have hy' : y ∈ trv ⁻¹' Ioo (a - (b + 2)) (a + (b + 2)) := by
        exact ⟨by linarith, by linarith⟩
      exact hy.2 (interior_maximal (preimage_mono Ioo_subset_Icc_self)
        (isOpen_Ioo.preimage (Infra.Slab.continuous_tr_apply 0)) hy')
    exact fun h => (by norm_num : ¬ ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal 1) (hdist.trans h)
  by_cases hs : x ∈ cthickening 1 (frontier (strip n))
  · have hm : setDensity M σ (strip n) x = M := ite_eq_left hs
    have hmem : x ∈ flatTube n a b := ⟨hxs,
      ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩⟩
    refine le_antisymm ((setDensity_le hM _ _).trans hm.ge) ?_
    exact setDensity_mono hM (flatTube_closed n a b) inter_subset_left hmem
  · have h : x ∉ cthickening 1 (frontier (flatTube n a b)) := by
      intro hx'
      have hsub := cthickening_subset_of_subset 1
        ((frontier_inter_subset (strip n) (trv ⁻¹' Icc (a - (b + 2)) (a + (b + 2)))).trans
          (union_subset_union inter_subset_left inter_subset_right))
      change x ∈ cthickening 1 (frontier (strip n ∩ _)) at hx'
      rw [cthickening_union] at hsub
      exact (hsub hx').elim hs hfar
    exact (ite_eq_right h).trans (ite_eq_right hs).symm

private def flatTubeCost (X : Setting.{u} 1) (M n a b : ℝ) (ω : X.Ω) : ℝ :=
  ⨅ y : Icc (a - (b + 2)) (a + (b + 2)),
    X.setTime M (flatTube n a b) ω (pt 0 a) (pt n y)

private theorem flatTubeCost_agrees (X : Setting.{u} 1) {M n a b : ℝ}
    (hM : X.IsUpperBound M) (hn : 0 < n) (hb : 0 ≤ b)
    {ω : X.Ω} (hω : ω ∉ flatEscape X M n a b) :
    flatTubeCost X M n a b ω = flatRV X M n a ω := by
  let P := flatTube n a b
  let sl := e1Slab (m := 1) 0 n
  let F := flatRV X M n a ω
  let d := sl.density M (X.ρ ω)
  have ha : a ∈ Icc (a - (b + 2)) (a + (b + 2)) := ⟨by linarith, by linarith⟩
  have : Nonempty (Icc (a - (b + 2)) (a + (b + 2))) := ⟨⟨a, ha⟩⟩
  have : Nonempty (terminal n) := ⟨⟨pt n a, rfl⟩⟩
  have hstart : pt 0 a ∈ P := flatTube_mem_pt ⟨le_rfl, hn.le⟩ ha
  have hsub : P ⊆ sl.set := by rw [← strip_eq_set]; exact inter_subset_left
  have hbd : BddBelow (range fun y : terminal n => sl.passTime M (X.ρ ω) (pt 0 a) y) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hF : 0 ≤ F := le_ciInf fun _ => ENNReal.toReal_nonneg
  apply le_antisymm ?_ ?_
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt
      (f := fun y : terminal n => sl.passTime M (X.ρ ω) (pt 0 a) y)
      (show F < F + δ by linarith)
    have hystrip : (y : Pt 1) ∈ sl.set := by
      rw [← strip_eq_set]
      have h : Pt.lon (y : Pt 1) = n := y.property
      exact ⟨h.ge.trans' hn.le, h.le⟩
    have hfin := restrictedInf_ne_top (fun x => (sl.density_le M (hM ω) x).trans_eq (max_self M))
      (convex_e1Slab_set 0 n) (hsub hstart) hystrip
    have hy' : restrictedInf d sl.set (pt 0 a) y < ENNReal.ofReal (F + δ) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hy
    simp only [restrictedInf, iInf_lt_iff] at hy'
    obtain ⟨γ, h0, h1, hγ, hc⟩ := hy'
    have hroute : IsStripRoute M (X.ρ ω) n a 1 γ :=
      ⟨h0, by rw [h1]; exact y.property, fun t ht => (strip_eq_set n).symm ▸ hγ t ht,
        hc.le.trans (ENNReal.ofReal_le_ofReal (by
          have hd : δ ≤ 1 / 2 := min_le_right _ _
          change F + δ ≤ F + 1
          linarith))⟩
    have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |trv (γ.toFun t) - a| ≤ b :=
      le_of_not_gt fun h => hω ⟨γ, hroute, t, ht, h⟩
    have hγP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ.toFun t ∈ P :=
      ⟨hroute.2.2.1 t ht,
        ⟨by linarith [(abs_le.mp (hstay t ht)).1], by linarith [(abs_le.mp (hstay t ht)).2]⟩⟩
    have hyP : (y : Pt 1) ∈ P := h1 ▸ hγP 1 ⟨zero_le_one, le_rfl⟩
    let z : Icc (a - (b + 2)) (a + (b + 2)) := ⟨trv y, hyP.2⟩
    have hz : pt n (z : ℝ) = y := by
      change pt n (trv y) = y
      exact (congrArg (fun t => pt t (trv y)) y.property.symm).trans (flatTube_pt_eta y)
    have hcost : γ.cost (fun x => ENNReal.ofReal (setDensity M (X.ρ ω) P x)) =
        γ.cost (fun x => ENNReal.ofReal (d x)) :=
      γ.cost_congr fun t ht => congrArg ENNReal.ofReal
        (flatTube_density_eq hn (hM ω) (hroute.2.2.1 t ht) (hstay t ht))
    have htube : X.setTime M P ω (pt 0 a) y ≤ F + δ := by
      have hh := (restrictedInf_le_cost γ h0 h1 hγP).trans (hcost.le.trans hc.le)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh
    calc
      flatTubeCost X M n a b ω ≤ X.setTime M P ω (pt 0 a) (pt n z) :=
        ciInf_le ⟨0, by rintro _ ⟨z', rfl⟩; exact ENNReal.toReal_nonneg⟩ z
      _ ≤ F + δ := by rw [hz]; exact htube
      _ ≤ F + ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  · apply le_ciInf
    intro y
    have hy : pt n (y : ℝ) ∈ P := flatTube_mem_pt ⟨hn.le, le_rfl⟩ y.property
    have hle : F ≤ X.slabTime M sl ω (pt 0 a) (pt n y) :=
      ciInf_le hbd (⟨pt n y, rfl⟩ : terminal n)
    rw [← congrFun (congrFun (X.setTime_slab sl hn M ω) (pt 0 a)) (pt n y)] at hle
    exact hle.trans (X.setTime_le_setTime hM (flatTube_closed n a b)
      (flatTube_convex n a b) hsub ω hstart hy)

/-- A version of the restricted free-terminal cost in the information of its tube. -/
theorem exists_flatTubeCost_version (X : Setting.{u} 1) {M n a b : ℝ} (hM : X.IsUpperBound M)
    (hn : 0 < n) (hb : 0 ≤ b) :
    ∃ V : X.Ω → ℝ, Measurable[X.info (flatTube n a b)] V ∧
      ∀ᵐ ω ∂X.P, ω ∉ flatEscape X M n a b → V ω = flatRV X M n a ω := by
  let P := flatTube n a b
  let lo := a - (b + 2)
  let hi := a + (b + 2)
  have hlo : lo ≤ hi := by dsimp [lo, hi]; linarith
  have ha : a ∈ Icc lo hi := by dsimp [lo, hi]; exact ⟨by linarith, by linarith⟩
  have : Nonempty (Icc lo hi) := ⟨⟨a, ha⟩⟩
  let clamp (y : ℝ) : ℝ := max lo (min hi y)
  have hmclamp (y : ℝ) : clamp y ∈ Icc lo hi :=
    ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩
  have heclamp {y : ℝ} (hy : y ∈ Icc lo hi) : clamp y = y := by
    simp only [clamp, min_eq_right hy.2, max_eq_right hy.1]
  obtain ⟨U, _, hUc, hUm, hUae⟩ := Infra.Slab.exists_setTime_version X hM
    (flatTube_closed n a b) (flatTube_convex n a b)
  let V (ω : X.Ω) := ⨅ q : ℚ, U ω (pt 0 a, pt n (clamp q))
  refine ⟨V, (Measurable.iInf fun q : ℚ => (measurable_pi_apply (pt 0 a, pt n (clamp q))).comp
    hUm).mono
    (X.info_mono interior_subset) le_rfl, ?_⟩
  filter_upwards [hUae] with ω hω hgood
  have hpt : Continuous (pt n) := by
    unfold pt Pt.mk EuclideanSpace.single PiLp.single
    refine (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi
        fun j => ?_)))
    by_cases hj : j = (0 : Fin 1)
    · subst j
      simp only [Pi.single_eq_same]
      fun_prop
    · simpa only [Pi.single_eq_of_ne hj] using
        (continuous_const (y := (0 : ℝ)) : Continuous fun _ : ℝ => (0 : ℝ))
  have hc : Continuous (fun y : ℝ => U ω (pt 0 a, pt n (clamp y))) :=
    (hUc ω).comp (continuous_const.prodMk
      (hpt.comp (continuous_const.max (continuous_const.min continuous_id))))
  have hEq {y : ℝ} (hy : y ∈ Icc lo hi) :
      U ω (pt 0 a, pt n y) = X.setTime M P ω (pt 0 a) (pt n y) :=
    hω _ (flatTube_mem_pt ⟨le_rfl, hn.le⟩ ha) _ (flatTube_mem_pt ⟨hn.le, le_rfl⟩ hy)
  have hrat : BddBelow (range fun q : ℚ => U ω (pt 0 a, pt n (clamp q))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    change 0 ≤ U ω (pt 0 a, pt n (clamp q))
    rw [hEq (hmclamp _)]
    exact ENNReal.toReal_nonneg
  have hbdd : BddBelow (range fun y : Icc lo hi => X.setTime M P ω (pt 0 a) (pt n y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hV : V ω = flatTubeCost X M n a b ω := by
    apply le_antisymm
    · have hcont := isClosed_property Rat.denseRange_cast
        (isClosed_le (continuous_const (y := V ω)) hc) (fun q => ciInf_le hrat q)
      apply le_ciInf
      intro y
      have hh := hcont (y : ℝ)
      change V ω ≤ U ω (pt 0 a, pt n (clamp y)) at hh
      rwa [heclamp y.property, hEq y.property] at hh
    · apply le_ciInf
      intro q
      rw [hEq (hmclamp _)]
      exact ciInf_le hbdd (⟨clamp q, hmclamp _⟩ : Icc lo hi)
  exact hV.trans (flatTubeCost_agrees X hM hn hb hgood)

/-- Versions of two tube costs are independent when the two transverse ranges are disjoint. -/
theorem indepFun_flatTube_versions (X : Setting.{u} 1) {n b : ℝ} (hb : 2 < b)
    {V₀ V₁ : X.Ω → ℝ} (h₀ : Measurable[X.info (flatTube n 0 b)] V₀)
    (h₁ : Measurable[X.info (flatTube n (4 * b) b)] V₁) :
    IndepFun V₀ V₁ X.P := by
  let a (i : Bool) : ℝ := if i then 4 * b else 0
  let R (i : Bool) := flatTube n (a i) b
  have hdis : Disjoint (R false) (R true) := by
    apply Set.disjoint_left.mpr
    intro x h hx
    have hu : trv x ≤ b + 2 := by simpa only [a, Bool.false_eq_true, ite_false, zero_add] using
      h.2.2
    have hl : 4 * b - (b + 2) ≤ trv x := hx.2.1
    linarith
  have hpair : Pairwise (Function.onFun Disjoint fun i => interior (R i)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis.mono interior_subset interior_subset
    · exact hdis.symm.mono interior_subset interior_subset
    · exact (hij rfl).elim
  have hind := X.iIndep_info Bool R (fun i => (flatTube_closed n (a i) b).measurableSet)
    (fun i => (flatTube_convex n (a i) b).addHaar_frontier volume) hpair
  exact indep_of_indep_of_le (hind.indep (show false ≠ true by decide)) h₀.comap_le h₁.comap_le

end FPPFluctuations.Final
