/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeMixedStoppedInput
public import LeanPool.C173.C173PathUniqueness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Physical no-exit locality on the exact mixed corrected input -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped NNReal BigOperators

namespace C173.Call46
open Pathwise
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The strict no-exit branch includes the entire closed physical window. -/
def noExitOn (R H : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ Icc 0 H, ‖x t‖ < R

/-- The same capped first radius hitting time as the accepted native stop,
expressed as a deterministic functional on the coupled path. -/
def stateFirstExit (R H : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  sInf (insert H (Icc 0 H ∩ {s | R ≤ ‖x s‖}))

private theorem firstExit_lower {R H : ℝ} (hH : 0 ≤ H) (x : ℝ → ι → ℝ) :
    stateFirstExit R H x ∈ Icc 0 H ∧
      ∀ t ∈ Icc 0 H, R ≤ ‖x t‖ → stateFirstExit R H x ≤ t := by
  let S := insert H (Icc 0 H ∩ {s | R ≤ ‖x s‖})
  have hb : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact hH
    · exact ht.1.1
  exact ⟨⟨le_csInf ⟨H, mem_insert _ _⟩ hb,
    csInf_le ⟨0, hb⟩ (mem_insert _ _)⟩,
    fun t ht hhit ↦ csInf_le ⟨0, hb⟩ (mem_insert_of_mem _ ⟨ht, hhit⟩)⟩

private theorem firstExit_hit {R H : ℝ} {x : ℝ → ι → ℝ}
    (hx : ContinuousOn x (Icc 0 H)) (hlt : stateFirstExit R H x < H) :
    R ≤ ‖x (stateFirstExit R H x)‖ := by
  let S := insert H (Icc 0 H ∩ {s | R ≤ ‖x s‖})
  have hc : IsCompact S :=
    (hx.norm.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc R).insert H
  have hm : stateFirstExit R H x ∈ S := hc.sInf_mem ⟨H, mem_insert _ _⟩
  rcases mem_insert_iff.mp hm with h | h
  · exact (hlt.ne h).elim
  · exact h.2

/-- On the exact no-exit event the stop is the horizon. The converse is
not claimed: a hit at precisely the final date also has capped stop H. -/
theorem stateFirstExit_eq_horizon_of_noExit {R H : ℝ} {x : ℝ → ι → ℝ}
    (h : noExitOn R H x) : stateFirstExit R H x = H := by
  have hempty : Icc 0 H ∩ {s | R ≤ ‖x s‖} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ (not_le_of_gt (h _ ht.1)) ht.2
  rw [stateFirstExit, hempty]
  simp

/-- Agreement up to the minimum exact exit implies a common exit and
coincident strict no-exit events, even for an initial or terminal hit. -/
theorem common_exit_of_agree_to_min {R H : ℝ} (hH : 0 ≤ H)
    {x y : ℝ → ι → ℝ} (hx : ContinuousOn x (Icc 0 H)) (hy : ContinuousOn y (Icc 0 H))
    (he : EqOn x y (Icc 0 (min (stateFirstExit R H x) (stateFirstExit R H y)))) :
    stateFirstExit R H x = stateFirstExit R H y ∧
      (noExitOn R H x ↔ noExitOn R H y) ∧
      (noExitOn R H x → EqOn x y (Icc 0 H)) := by
  have hX := firstExit_lower hH (R := R) x
  have hY := firstExit_lower hH (R := R) y
  have hEq : stateFirstExit R H x = stateFirstExit R H y := by
    apply le_antisymm
    · by_contra! h
      have ht : stateFirstExit R H y ∈ Icc 0 (min (stateFirstExit R H x) (stateFirstExit R H y)) :=
        ⟨hY.1.1, le_min h.le le_rfl⟩
      have hhit := firstExit_hit hy (h.trans_le hX.1.2)
      rw [← he ht] at hhit
      exact h.not_ge (hX.2 _ hY.1 hhit)
    · by_contra! h
      have ht : stateFirstExit R H x ∈ Icc 0 (min (stateFirstExit R H x) (stateFirstExit R H y)) :=
        ⟨hX.1.1, le_min le_rfl h.le⟩
      have hhit := firstExit_hit hx (h.trans_le hY.1.2)
      rw [he ht] at hhit
      exact h.not_ge (hY.2 _ hX.1 hhit)
  have hfull (h : stateFirstExit R H x = H) : EqOn x y (Icc 0 H) := by
    simpa only [← hEq, min_self, h] using he
  refine ⟨hEq, ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩, ?_⟩
  · rw [← hfull (stateFirstExit_eq_horizon_of_noExit h) ht]
    exact h t ht
  · rw [hfull (hEq.trans (stateFirstExit_eq_horizon_of_noExit h)) ht]
    exact h t ht
  · exact fun h ↦ hfull (stateFirstExit_eq_horizon_of_noExit h)

private theorem drift_mixed_split (K₀ K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) (i : ι) :
    drift K₀ 0 0 x i - extraForce K₀ K u x i = drift K (fun _ ↦ u) 0 x i := by
  simp only [drift, extraForce, Call33.deltaForce, Pi.zero_apply, zero_mul, sub_zero,
    sub_mul, Finset.sum_sub_distrib]
  ring

/-- Once a shifted target solution is seated on the exact corrected input
of a reference sample, both physical paths have the same first exit and
the same strict no-exit event. On that event the entire physical paths
agree. The endpoint comparison uses globally differentiable primitives,
not differentiation of the clipped correction beyond its exit. -/
theorem native_mixed_common_exit_on_graph (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) {u R H : ℝ} (hu : 0 ≤ u) (hH : 0 ≤ H) (w : Ω)
    (hnoise : ContinuousOn (additiveNoise path.noise T w) (Icc 0 H))
    (hRef : ∀ t ∈ Icc 0 H, ∀ i, HasDerivAt (fun s ↦ path.shifted w s i)
      (drift K₀ 0 0 (path.state t w) i) t)
    (hz0 : ∀ i, path.noise i 0 w = 0)
    (y : StatePath ι H)
    (hGraph : (mixedCorrectedInput path K u R H w, y) ∈ shiftedSolutionGraph hH K (fun _ ↦ u) 0) :
    let X := fun t ↦ path.state t w
    let Y := fun t ↦ extendPath hH y t + extendPath hH (mixedCorrectedInput path K u R H w).2 t
    radiusStop path R H w = stateFirstExit R H Y ∧
      (noExitOn R H X ↔ noExitOn R H Y) ∧
      (noExitOn R H X → EqOn X Y (Icc 0 H)) := by
  let X (t : ℝ) := path.state t w
  let ρ := radiusStop path R H w
  let z := extendPath hH (mixedCorrectedInput path K u R H w).2
  let Y (t : ℝ) := extendPath hH y t + z t
  let D (i : ι) (s : ℝ) := extraForce K₀ K u (X (projIcc 0 H hH s)) i
  let A (t : ℝ) (i : ι) := ∫ s in 0..t, D i s
  let v₀ (t : ℝ) := path.shifted w t - A t
  let v₁ (t : ℝ) (i : ι) := X 0 i + ∫ s in 0..t, drift K (fun _ ↦ u) 0 (Y s) i
  have hρ := radiusStop_mem_Icc path hH (R := R) w
  have hX : ContinuousOn X (Icc 0 H) :=
    (continuousOn_pi.2 fun i s hs ↦ (hRef s hs i).continuousAt.continuousWithinAt).add hnoise
  have hY : Continuous Y :=
    (y.continuous.comp continuous_projIcc).add
      (((mixedCorrectedInput path K u R H w).2).continuous.comp continuous_projIcc)
  have hD (i : ι) : Continuous (D i) := by
    have hf : Continuous (fun x : ι → ℝ ↦ extraForce K₀ K u x i) := by
      unfold extraForce Call33.deltaForce
      fun_prop
    apply hf.comp
    exact hX.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s ↦ (projIcc 0 H hH s).property)
  have hA (t : ℝ) (ht : t ∈ Icc 0 H) (i : ι) :
      A t i = ∫ s in 0..t, extraForce K₀ K u (X s) i := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hst : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [D, projIcc_of_mem hH hst]
  have hcorr : ContinuousOn (mixedCorrectedForce path K u R H w) (Icc 0 H) := by
    apply continuousOn_pi.2
    intro i
    have hcont : Continuous (fun t : ℝ ↦ A t i) :=
      continuous_iff_continuousAt.mpr fun t ↦ ((hD i).integral_hasStrictDerivAt 0
        t).hasDerivAt.continuousAt
    have hclip : Continuous (fun t : ℝ ↦ min ρ t) :=
      Continuous.min continuous_const continuous_id
    have hsum : ContinuousOn (fun t : ℝ ↦ additiveNoise path.noise T w t i + A (min ρ t) i)
        (Icc 0 H) :=
      ((continuous_apply i).comp_continuousOn hnoise).add (hcont.comp hclip).continuousOn
    apply hsum.congr
    intro t ht
    change additiveNoise path.noise T w t i +
      (∫ s in 0..min ρ t, extraForce K₀ K u (X s) i) =
      additiveNoise path.noise T w t i + A (min ρ t) i
    rw [hA (min ρ t) ⟨le_min hρ.1 ht.1, (min_le_right _ _).trans ht.2⟩ i]
  have hz (t : ℝ) (ht : t ∈ Icc 0 H) : z t = mixedCorrectedForce path K u R H w t := by
    have hc : Continuous (fun s : Horizon H ↦ mixedCorrectedForce path K u R H w (s : ℝ)) :=
      continuousOn_iff_continuous_domRestrict.mp hcorr
    unfold z extendPath
    rw [projIcc_of_mem hH ht]
    simp only [mixedCorrectedInput, GibbsQuarticPath.segment, dite_eq_left hc,
      ContinuousMap.coe_mk]
  have hphys (t : ℝ) (ht : t ∈ Icc 0 ρ) : v₀ t + z t = X t := by
    have ht' : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hρ.2⟩
    rw [hz t ht']
    funext i
    change path.shifted w t i - A t i +
      (additiveNoise path.noise T w t i +
        (∫ s in 0..min ρ t, extraForce K₀ K u (X s) i)) =
      path.shifted w t i + additiveNoise path.noise T w t i
    rw [min_eq_right ht.2, ← hA t ht' i]
    ring
  have hv (t : ℝ) (ht : t ∈ Icc 0 H) : v₁ t = extendPath hH y t := by
    funext i
    simpa only [v₁, Y, X, z, extendPath, projIcc_of_mem hH ht, mixedCorrectedInput,
      Pi.add_apply] using (hGraph ⟨t, ht⟩ i).symm
  have h0 : v₀ 0 = v₁ 0 := by
    funext i
    simp [v₀, v₁, A, X, GibbsQuarticPath.state, additiveNoise, hz0]
  let b := min ρ (stateFirstExit R H Y)
  have hb (t : ℝ) (ht : t ∈ Icc 0 b) : t ∈ Icc 0 ρ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hb' (t : ℝ) (ht : t ∈ Icc 0 b) : t ∈ Icc 0 H := ⟨ht.1, (hb t ht).2.trans hρ.2⟩
  have hd₀ (t : ℝ) (ht : t ∈ Icc 0 b) (i : ι) :
      HasDerivAt (fun s ↦ v₀ s i) (drift K (fun _ ↦ u) 0 (v₀ t + z t) i) t := by
    have ht' := hb' t ht
    have hEnd := (hRef t ht' i).sub ((hD i).integral_hasStrictDerivAt 0 t).hasDerivAt
    change HasDerivAt (fun s ↦ v₀ s i) (drift K₀ 0 0 (X t) i - D i t) t at hEnd
    have hDend : D i t = extraForce K₀ K u (X t) i := by
      simp only [D, projIcc_of_mem hH ht']
    rw [hDend, drift_mixed_split] at hEnd
    rw [hphys t (hb t ht)]
    exact hEnd
  have hd₁ (t : ℝ) (ht : t ∈ Icc 0 b) (i : ι) :
      HasDerivAt (fun s ↦ v₁ s i) (drift K (fun _ ↦ u) 0 (v₁ t + z t) i) t := by
    have hC : Continuous (fun s ↦ drift K (fun _ ↦ u) 0 (Y s) i) := by
      have h : Continuous (fun x : ι → ℝ ↦ drift K (fun _ ↦ u) 0 x i) := by
        unfold drift
        fun_prop
      exact h.comp hY
    rw [hv t (hb' t ht)]
    exact ((hC.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (X 0 i)
  have he := unshifted_ode_unique K (fun _ ↦ u) 0 (fun _ ↦ hu) z v₀ v₁
    (a := 0) (b := b) (congrArg (· + z 0) h0) hd₀ hd₁
  apply common_exit_of_agree_to_min hH hX hY.continuousOn
  intro t ht
  have ht' : t ∈ Icc 0 b := ht
  have e : v₀ t + z t = v₁ t + z t := he ht'
  rw [hphys t (hb t ht'), hv t (hb' t ht')] at e
  exact e

end C173.Call46
