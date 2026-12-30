/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonSingletonSubwindow
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGuardedSupportStoppingDomain

/-! # CH stopped rank one unequal pins -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
@[expose] public section

namespace PathLaws.DL

/-- The two interior heights of a free Brownian bridge differ almost surely.
This is the non-atomic increment supplied by `hasGaussianLaw_brownianBridgePath_eval`
for the rank-one application of Corwin–Hammond Definition 5.3. -/
theorem ch_freeBridge_two_interior_heights_ne {s t : ℝ} (h : s < t) (x y : ℝ) (u v : Icc s t)
    (hu : s < u.val) (huv : u.val < v.val) (hv : v.val < t) :
    (brownianBridgeLaw h x y standardWienerPathLaw : Measure C(Icc s t, ℝ))
      {p | p u = p v} = 0 := by
  -- Joint Gaussianity and the bridge covariance determine the increment law.
  let τ : Fin 2 → Icc s t := ![u, v]
  let P : Measure C(ℝ≥0, ℝ) := standardWienerPathLaw
  let X := fun (w : C(ℝ≥0, ℝ)) (i : Fin 2) => brownianBridgePath h x y w (τ i)
  have H := hasGaussianLaw_brownianBridgePath_eval h x y P
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal τ
  let D : (Fin 2 → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)
  have hg : HasGaussianLaw (fun w => X w 1 - X w 0) P := H.1.map_fun D
  have hl := (H.2.1 0).1
  have hr := (H.2.1 1).1
  have hvar : Var[fun w => X w 1 - X w 0; P] =
      (v.val-u.val) * (1 - (v.val-u.val)/(t-s)) := by
    rw [variance_fun_sub hr hl, ← covariance_self, ← covariance_self, H.2.2, H.2.2, H.2.2]
    · simp only [τ, Matrix.cons_val_zero, Matrix.cons_val_one, min_self,
        min_eq_right (show u.val - s ≤ v.val - s by linarith)]
      field_simp
      ring
    · exact hl.aemeasurable
    · exact hr.aemeasurable
  -- The elapsed time lies strictly between zero and the bridge duration.
  have hp : 0 < Var[fun w => X w 1 - X w 0; P] := by
    rw [hvar]
    have hd : 0 < v.val-u.val := by linarith
    have hlt : v.val-u.val < t-s := by linarith
    exact mul_pos hd (sub_pos.mpr ((div_lt_one (by linarith : 0 < t-s)).2 hlt))
  have hm := hg.map_eq_gaussianReal
  have hv' : (Var[fun w => X w 1 - X w 0; P]).toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hp)
  -- A Gaussian with positive variance is absolutely continuous.
  have hz : P {w | X w 1 - X w 0 = 0} = 0 := by
    have ha := gaussianReal_absolutelyContinuous (∫ w, X w 1 - X w 0 ∂P) hv'
    have hzero : (volume : Measure ℝ) {0} = 0 := measure_singleton 0
    have := ha hzero
    rw [← hm, Measure.map_apply_of_aemeasurable hg.aemeasurable (measurableSet_singleton 0)] at this
    exact this
  -- Transfer the zero mass through the bridge-path map.
  change P.map (brownianBridgePath h x y) {p | p u = p v} = 0
  rw [Measure.map_apply (measurable_brownianBridgePath h x y) (measurableSet_eq_fun
    (ContinuousMap.measurable_eval u) (ContinuousMap.measurable_eval v))]
  have he : (brownianBridgePath h x y) ⁻¹' {p | p u = p v} =
      {w | X w 1 - X w 0 = 0} := by
    ext w
    simp only [Set.mem_preimage, mem_ofPred_eq, X, τ, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_eq_zero]
    exact eq_comm
  rw [he]
  exact hz
/-- Conditioning a free bridge on an arbitrary event preserves the zero equality
mass established by `ch_freeBridge_two_interior_heights_ne`; this covers the
wall-avoidance conditioning in `rescaledMelon_singleton_subwindow_gibbs`. -/
theorem ch_conditionedBridge_two_interior_heights_ne {s t : ℝ} (h : s < t)
    (x y : ℝ) (u v : Icc s t) (hu : s < u.val) (huv : u.val < v.val) (hv : v.val < t)
    (E : Set C(Icc s t, ℝ)) :
    cond (brownianBridgeLaw h x y standardWienerPathLaw : Measure C(Icc s t, ℝ)) E
      {p | p u = p v} = 0 := by
  exact cond_absolutelyContinuous (ch_freeBridge_two_interior_heights_ne h x y u v hu huv hv)

/-- For the actual rescaled melon, the two guarded rank-one pins (including
an inward shift by any amount in `[0,1]`) differ almost surely. This discharges
the strict comparison in Corwin–Hammond Definition 5.3 at rank one, using
`rescaledMelon_singleton_subwindow_gibbs` and `chGuardedSupport_guards`. -/
theorem ch_rescaledMelon_guarded_rank_one_pins_ne
    (m : ℕ) {T U V : ℝ} (hT : 0 < T)
    (hU : U ≤ -(T + 3)) (hV : T + 3 ≤ V)
    (hclock : 0 < rescaledMelonTime ⟨m + 2, by omega⟩ U)
    (M d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    let hk : 1 < (m + 1) + 1 := by omega
    let hU' : U ≤ -(T + 2) := by linarith
    let hV' : T + 2 ≤ V := by linarith
    let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    ∀ᵐ X ∂P,
      let l := chGuardedSupportLeft hT hk hU' hV' M X + d
      let r := chGuardedSupportRight hT hk hU' hV' M X - d
      X ⟨0, by omega⟩ ⟨l, by
        have h := chGuardedSupport_guards hT hk (show U < -(T+2) by linarith)
          (show T+2 < V by linarith) M X
        dsimp at h ⊢; constructor <;> linarith [h.1.1, h.2.1, h.2.2.1, h.2.2.2]⟩ ≠
      X ⟨0, by omega⟩ ⟨r, by
        have h := chGuardedSupport_guards hT hk (show U < -(T+2) by linarith)
          (show T+2 < V by linarith) M X
        dsimp at h ⊢; constructor <;> linarith [h.1.1, h.1.2.1, h.1.2.2, h.2.2.2]⟩ := by
  classical
  intro hk hU' hV' P
  let A := T + 3
  have hA : 0 < A := by dsimp [A]; linarith
  let i : Fin (m + 2) := ⟨0, by omega⟩
  let I : Finset (Fin (m + 2)) := {i}
  let J := Icc (-A) A
  let O := rescaledMelonSubwindowObserve I U V (-A) A
  let s : J → Icc U V := fun t => ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩
  let Y : (Fin (m + 2) → C(Icc U V, ℝ)) → C(J, ℝ) :=
    fun X => ⟨fun t => X i (s t), by fun_prop⟩
  -- The singleton exterior retains the entire row immediately below the top.
  let row : {j // j ∉ I} := ⟨⟨1, by omega⟩, by simp [I, i]⟩
  let Q : RescaledMelonSubwindowObservation I U V (-A) A →
      C(Icc (-(T+2)) (T+2), ℝ) := fun o =>
    (o.2 row).comp ⟨fun t => ⟨t.val, hU'.trans t.property.1, t.property.2.trans hV'⟩, by fun_prop⟩
  let l : RescaledMelonSubwindowObservation I U V (-A) A → ℝ := fun o =>
    min (leftSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M) : ℝ)
      (-(T+2) + 1/2) + d
  let r : RescaledMelonSubwindowObservation I U V (-A) A → ℝ := fun o =>
    max (rightSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M) : ℝ)
      (T+2 - 1/2) - d
  -- Support membership and the clamps put both shifted cuts strictly inside.
  have hbounds (o : RescaledMelonSubwindowObservation I U V (-A) A) :
      -A < l o ∧ l o < r o ∧ r o < A := by
    have hl := (leftSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M)).property
    have hr := (rightSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M)).property
    have hll := le_min hl.1 (show -(T+2) ≤ -(T+2)+1/2 by linarith)
    have hrr := max_le hr.2 (show T+2-1/2 ≤ T+2 by linarith)
    have hli := min_le_right (↑(leftSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M)) : ℝ)
      (-(T+2)+1/2)
    have hri := le_max_right (↑(rightSupport (show -(T+2) ≤ T+2 by linarith) (Q o) (4*M)) : ℝ)
      (T+2-1/2)
    dsimp [l, r, A]; constructor <;> [skip; constructor] <;> linarith
  let L : RescaledMelonSubwindowObservation I U V (-A) A → J := fun o =>
    ⟨l o, (hbounds o).1.le, ((hbounds o).2.1.trans (hbounds o).2.2).le⟩
  let R : RescaledMelonSubwindowObservation I U V (-A) A → J := fun o =>
    ⟨r o, ((hbounds o).1.trans (hbounds o).2.1).le, (hbounds o).2.2.le⟩
  -- Restriction of the retained row and both support selections are measurable.
  have hQ : Measurable Q :=
    (ContinuousMap.continuous_precomp ⟨fun t : Icc (-(T+2)) (T+2) =>
      (⟨t.val, hU'.trans t.property.1, t.property.2.trans hV'⟩ : Icc U V), by
          fun_prop⟩).measurable.comp
        ((measurable_pi_apply row).comp measurable_snd)
  have hL : Measurable L := by
    apply Measurable.subtype_mk
    exact (((measurable_leftSupport (show -(T+2) ≤ T+2 by linarith) (4*M)).comp hQ).min
      measurable_const).add_const d
  have hR : Measurable R := by
    apply Measurable.subtype_mk
    exact (((measurable_rightSupport (show -(T+2) ≤ T+2 by linarith) (4*M)).comp hQ).max
      measurable_const).sub_const d
  have hO := measurable_rescaledMelonSubwindowObserve I U V (-A) A
  have hY : Measurable Y := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval (s t)).comp (measurable_pi_apply i)
  -- Joint continuous evaluation makes the moving inequality measurable.
  have hE : MeasurableSet {op : RescaledMelonSubwindowObservation I U V (-A) A × C(J, ℝ) |
      op.2 (L op.1) ≠ op.2 (R op.1)} := by
    have hl : Measurable (fun op : RescaledMelonSubwindowObservation I U V (-A) A × C(J,
      ℝ) => op.2 (L op.1)) :=
      continuous_eval.measurable.comp (measurable_snd.prodMk (hL.comp measurable_fst))
    have hr : Measurable (fun op : RescaledMelonSubwindowObservation I U V (-A) A × C(J,
      ℝ) => op.2 (R op.1)) :=
      continuous_eval.measurable.comp (measurable_snd.prodMk (hR.comp measurable_fst))
    exact (measurableSet_eq_fun hl hr).compl
  -- Integrate the fixed-cut conditioned bridge result over the actual exterior law.
  obtain ⟨K, hK, hcond, hjoint⟩ := rescaledMelon_singleton_subwindow_gibbs m i hU hA hV hclock
  let : IsMarkovKernel K := hK
  have ha : ∀ᵐ op ∂(P.map (fun X => (O X, Y X))), op.2 (L op.1) ≠ op.2 (R op.1) := by
    rw [hjoint]
    apply Measure.ae_compProd_of_ae_ae hE
    filter_upwards [hcond] with o ho
    rw [ho.2]
    exact measure_eq_zero_iff_ae_notMem.mp
      (ch_conditionedBridge_two_interior_heights_ne _ _ _ (L o) (R o)
        (hbounds o).1 (hbounds o).2.1 (hbounds o).2.2 _)
  -- Pull the joint-law statement back to the actual melon and its top row.
  have hb := (ae_map_iff (hO.prodMk hY).aemeasurable hE).1 ha
  filter_upwards [hb] with X hX
  exact hX
end PathLaws.DL
