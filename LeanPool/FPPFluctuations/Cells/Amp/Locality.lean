/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SlabVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalExtension
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.Translation
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.RowEnergySetup
import Mathlib.Tactic.Positivity

/-!
# Slab versions of the short-step passage costs

The slab profile construction adapts Scott Armstrong and Ahmed Bou-Rabee's development in
`nitromannitol/FPP-variance` at revision `95ee324efc21343ba0149ef092418dffaf728ace`.
Source file: `IsotropicVariance/Paper/Proofs/Profiles/RowEnergySetup.lean`.
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory ProbabilityTheory
  TopologicalSpace
open IsotropicVariance.Paper.Proofs

namespace FPPFluctuations.Cells

/-- Slab around a cut at longitudinal coordinate t with a margin R a at both ends. -/
def ampSlab (R a t : ℝ) : Slab 1 := e1Slab (t - R * a) ((2 * R + 1) * a)

theorem amp_slab_set (R a t : ℝ) :
    (ampSlab R a t).set = {x | t - R * a ≤ Pt.lon x ∧ Pt.lon x ≤ t + a + R * a} := by
  rw [ampSlab, e1Slab_set, show t - R * a + (2 * R + 1) * a = t + a + R * a by ring]

/-- At bounded slope, the entire deterministic influence ball is inside the slab and
is disjoint from the unit layers on the two faces. -/
theorem amp_slabTime_eq {m M B R a t : ℝ} (X : Setting 1) (hm : 0 < m)
    (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hB : 0 ≤ B)
    (hR : R = (M * (B + 2) + 1) / m + 3) (ha : 1 ≤ a)
    (ω : X.Ω) {x y : Pt 1} (hx : Pt.lon x = t) (hy : Pt.lon y = t + a)
    (hd : dist y x ≤ (B + 2) * a) :
    X.slabTime M (ampSlab R a t) ω x y = X.passTime ω x y := by
  have hM : 0 < M := hm.trans_le ((hρ ω 0).1.trans (hρ ω 0).2)
  have ha0 : 0 ≤ a := by linarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hRa : 0 ≤ R * a := mul_nonneg hR0 ha0
  have hxS : x ∈ (ampSlab R a t).set := by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩
  have hyS : y ∈ (ampSlab R a t).set := by rw [amp_slab_set]; exact ⟨by linarith, by linarith⟩
  rw [Infra.Slab.slabTime_eq_passageTime_ext X (fun ω x => (hρ ω x).2) _ ω hxS hyS]
  apply Classical.passage_eq_of_local_upper_extension X hm hρ
  · intro z
    unfold Infra.Slab.extDensity Slab.density
    split_ifs <;> first | exact (hρ ω z).2 | rfl
  · exact Infra.Slab.extDensity_le _ (fun z => (hρ ω z).2)
  · intro z hz
    rw [mem_closedBall, dist_comm x y] at hz
    have hr : (M * dist y x + 1) / m ≤ (R - 3) * a := by
      have hh := mul_le_mul_of_nonneg_left hd hM.le
      rw [hR, add_sub_cancel_right, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
      nlinarith only [hh, ha]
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

private def ampResidue {n : ℕ} (b : ℕ) (hb : 0 < b) (i : Fin n) : Fin b :=
  ⟨(i : ℕ) % b, Nat.mod_lt _ hb⟩

private theorem amp_slabs_disjoint {n b : ℕ} (hb : 0 < b) {R a : ℝ} (ha : 0 < a)
    (hbR : 2 * R + 1 < (b : ℝ)) {i j : Fin n} (hij : i ≠ j)
    (hr : ampResidue b hb i = ampResidue b hb j) :
    Disjoint (ampSlab R a ((i : ℝ) * a)).set (ampSlab R a ((j : ℝ) * a)).set := by
  wlog hij' : (i : ℕ) < (j : ℕ) generalizing i j
  · have hj : (j : ℕ) < (i : ℕ) := by
      exact lt_of_le_of_ne (Nat.le_of_not_gt hij') (Ne.symm (Fin.val_ne_of_ne hij))
    exact (this hij.symm hr.symm hj).symm
  have hmod : (i : ℕ) % b = (j : ℕ) % b := congrArg Fin.val hr
  have hstep : (i : ℕ) + b ≤ (j : ℕ) := by
    have hi := Nat.mod_add_div (i : ℕ) b
    have hj := Nat.mod_add_div (j : ℕ) b
    have hquot : (i : ℕ) / b < (j : ℕ) / b := by
      by_contra! h
      have hm := Nat.mul_le_mul_left b h
      omega
    have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hquot)
    rw [Nat.mul_succ] at h
    omega
  have hstepR : (i : ℝ) + (b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hstep
  have hstepA := mul_le_mul_of_nonneg_right hstepR ha.le
  have hbRa := mul_lt_mul_of_pos_right hbR ha
  rw [amp_slab_set, amp_slab_set, Set.disjoint_left]
  intro z hz hz'
  exact (not_lt_of_ge (hz'.1.trans hz.2)) (by linarith only [hstepA, hbRa])

/-- Measurable continuous slab versions, independent on each residue class. -/
theorem amp_exists_slab_versions (X : Setting 1) {M : ℝ} (hM : X.IsUpperBound M)
    {n b : ℕ} (hb : 0 < b) {R a : ℝ} (ha : 0 < a) (hbR : 2 * R + 1 < (b : ℝ)) :
    ∃ (color : Fin n → Fin b) (V : Fin n → X.Ω → Pt 1 × Pt 1 → ℝ),
      (∀ i, Measurable (V i)) ∧ (∀ i ω, Continuous (V i ω)) ∧
      (∀ r : Fin b, iIndepFun (fun i : {i // color i = r} => V i.val) X.P) ∧
      ∀ᵐ ω ∂X.P, ∀ i : Fin n, ∀ x ∈ (ampSlab R a ((i : ℝ) * a)).set,
        ∀ y ∈ (ampSlab R a ((i : ℝ) * a)).set,
          V i ω (x, y) = X.slabTime M (ampSlab R a ((i : ℝ) * a)) ω x y := by
  let color : Fin n → Fin b := ampResidue b hb
  choose V hVm hVc hVi hVae using fun i : Fin n =>
    Infra.Slab.exists_slabTime_version X hM (ampSlab R a ((i : ℝ) * a))
  refine ⟨color, V, fun i => Measurable.of_eval fun p =>
    (hVm i).comp (measurable_id.prodMk measurable_const), hVc, ?_, ae_all_iff.mpr hVae⟩
  intro r
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (X.iIndep_info {i // color i = r}
    (fun i => (ampSlab R a ((i.val : ℝ) * a)).set)
    (fun i => Infra.Slab.measurableSet_slab_set _) (fun i => Infra.Slab.volume_frontier_slab_set _)
    (fun i j hij => ?_)) (fun i => (hVi i.val).comap_le)
  exact (amp_slabs_disjoint hb ha hbR (fun h => hij (Subtype.ext h))
    (i.property.trans j.property.symm)).mono interior_subset interior_subset

/-- A countable dense subset of `I × J` used to evaluate the amplitude profile. -/
def ampProfileDense (I J : Set (Pt 1)) : Set (I × J) :=
  (exists_countable_dense (I × J)).choose

/-- The profile of a continuous endpoint function, sampled on a countable dense set. -/
def ampProfile (I J : Set (Pt 1)) (f : Pt 1 × Pt 1 → ℝ) : ℝ :=
  ⨆ p : ampProfileDense I J, |f (p.val.1, p.val.2) - dist p.val.1.val p.val.2.val|

theorem amp_measurable_profile (I J : Set (Pt 1)) : Measurable (ampProfile I J) := by
  have : Countable (ampProfileDense I J) := (exists_countable_dense (I ×
  J)).choose_spec.1.to_subtype
  exact Measurable.iSup fun p => continuous_abs.measurable.comp
    ((measurable_pi_apply _).sub_const _)

theorem amp_profile_eq (I J : Set (Pt 1)) [Nonempty (I × J)] {f : Pt 1 × Pt 1 → ℝ}
    (hf : Continuous f)
    (hb : BddAbove (range fun p : I × J => |f (p.1, p.2) - dist p.1.val p.2.val|)) :
    ampProfile I J f = ⨆ x : I, ⨆ y : J, |f (x, y) - dist x.val y.val| := by
  let g : I × J → Pt 1 × Pt 1 := fun q => (q.1, q.2)
  have hg : Continuous g := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)
  have hb' : BddAbove (range (fun q => |(f ∘ g - (fun p : Pt 1 × Pt 1 => dist p.1 p.2) ∘ g) q|)) :=
  by
    simpa only [Pi.sub_apply, Function.comp_apply, g] using hb
  have he := Profiles.iSup_eq_iSup_dense (exists_countable_dense (I × J)).choose_spec.2
    ((hf.comp hg).sub (continuous_dist.comp hg)).abs hb'
  rw [ciSup_prod hb'] at he
  simpa only [ampProfile, ampProfileDense, Pi.sub_apply, Function.comp_apply, g] using he.symm

end FPPFluctuations.Cells
