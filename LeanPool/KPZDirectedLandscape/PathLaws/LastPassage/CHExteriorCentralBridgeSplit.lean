/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeThreeCellJointLaw

/-! # CH exterior central bridge split -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

/-- The exterior and centered middle observations in the three-cell decomposition
`ch_brownian_bridge_three_cell_joint_law` are jointly measurable, on their literal
physical interval subtypes. -/
theorem measurable_ch_bridge_exterior_central_observation
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T) :
    let cs : Icc (0 : ℝ) T := ⟨s, hs.le, (hst.trans htT).le⟩
    let ct : Icc (0 : ℝ) T := ⟨t, (hs.trans hst).le, htT.le⟩
    let cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
        (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
      p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))
    Measurable (fun p : C(Icc (0 : ℝ) T, ℝ) =>
      ((cut 0 s le_rfl (hst.trans htT).le p,
        cut t T (hs.trans hst).le le_rfl p),
        cut s t hs.le htT.le p -
          brownianBridgePath hst (p cs) (p ct) (ContinuousMap.const NNReal 0))) := by
  intro cs ct cut
  have hcut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) : Measurable (cut a b ha hb) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  have hchord : Measurable (fun p : C(Icc (0 : ℝ) T, ℝ) =>
      brownianBridgePath hst (p cs) (p ct) (ContinuousMap.const NNReal 0)) :=
    (continuous_brownianBridgePath_joint_provider hst).measurable.comp
      (((ContinuousMap.measurable_eval cs).prodMk (ContinuousMap.measurable_eval ct)).prodMk
        measurable_const)
  exact ((hcut 0 s le_rfl (hst.trans htT).le).prodMk
    (hcut t T (hs.trans hst).le le_rfl)).prodMk ((hcut s t hs.le htT.le).sub hchord)


-- Move the middle factor to the end without changing any of the other coordinates.
private theorem regroup_four {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B)
    (ρ : Measure C) (ξ : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] :
    (μ.prod (ν.prod (ρ.prod ξ))).map
      (fun z => ((z.1, (z.2.1, z.2.2.2)), z.2.2.1)) =
      (μ.prod (ν.prod ξ)).prod ρ := by
  let swapInner : B × (C × D) → (B × D) × C := fun z => ((z.1, z.2.2), z.2.1)
  have hswap : (ν.prod (ρ.prod ξ)).map swapInner = (ν.prod ξ).prod ρ := by
    have h₁ : (ν.prod (ρ.prod ξ)).map (Prod.map id Prod.swap) = ν.prod (ξ.prod ρ) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
        Measure.prod_swap]
    have h₂ := (measurePreserving_prodAssoc ν ξ ρ).symm
      (MeasurableEquiv.prodAssoc : (B × D) × C ≃ᵐ B × (D × C))
    calc
      _ = ((ν.prod (ρ.prod ξ)).map (Prod.map id Prod.swap)).map
          (MeasurableEquiv.prodAssoc : (B × D) × C ≃ᵐ B × (D × C)).symm := by
            rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
              (measurable_id.prodMap measurable_swap)]
            rfl
      _ = _ := by rw [h₁]; exact h₂.map_eq
  have hm : Measurable swapInner := by dsimp [swapInner]; fun_prop
  have hp : (μ.prod (ν.prod (ρ.prod ξ))).map (Prod.map id swapInner) =
      μ.prod ((ν.prod ξ).prod ρ) := by
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, hswap]
  have ha := (measurePreserving_prodAssoc μ (ν.prod ξ) ρ).symm
    (MeasurableEquiv.prodAssoc : (A × (B × D)) × C ≃ᵐ A × ((B × D) × C))
  calc
    _ = ((μ.prod (ν.prod (ρ.prod ξ))).map (Prod.map id swapInner)).map
        (MeasurableEquiv.prodAssoc : (A × (B × D)) × C ≃ᵐ A × ((B × D) × C)).symm := by
          rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            (measurable_id.prodMap hm)]
          rfl
    _ = _ := by rw [hp]; exact ha.map_eq


private def cutPath {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
  p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))

private theorem measurable_cutPath {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    Measurable (cutPath ha hb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

private noncomputable def chord {a b : ℝ} (h : a < b) (x y : ℝ) : C(Icc a b, ℝ) :=
  brownianBridgePath h x y (ContinuousMap.const NNReal 0)

private theorem measurable_chord {a b : ℝ} (h : a < b) :
    Measurable (fun z : ℝ × ℝ => chord h z.1 z.2) :=
  (continuous_brownianBridgePath_joint_provider h).measurable.comp
    (measurable_id.prodMk measurable_const)

private noncomputable def splitRow {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : ℝ) (p : C(Icc (0 : ℝ) T, ℝ)) :=
  let z := p ⟨s, hs.le, (hst.trans htT).le⟩
  let w := p ⟨t, (hs.trans hst).le, htT.le⟩
  (cutPath le_rfl (hst.trans htT).le p - chord hs x z,
    (z - (x + s / T * (y - x)),
      (cutPath hs.le htT.le p - chord hst z w,
        (w - (z + (t - s) / (T - s) * (y - z)),
          cutPath (hs.trans hst).le le_rfl p - chord htT w y))))

private theorem measurable_splitRow {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : ℝ) : Measurable (splitRow hs hst htT x y) := by
  let z := fun p : C(Icc (0 : ℝ) T, ℝ) => p ⟨s, hs.le, (hst.trans htT).le⟩
  let w := fun p : C(Icc (0 : ℝ) T, ℝ) => p ⟨t, (hs.trans hst).le, htT.le⟩
  have hz : Measurable z := ContinuousMap.measurable_eval _
  have hw : Measurable w := ContinuousMap.measurable_eval _
  have hc₁ : Measurable (fun p => chord hs x (z p)) := (measurable_chord hs).comp
    (measurable_const.prodMk hz)
  have hc₂ := (measurable_chord hst).comp (hz.prodMk hw)
  have hc₃ : Measurable (fun p => chord htT (w p) y) := (measurable_chord htT).comp (hw.prodMk
    measurable_const)
  exact ((measurable_cutPath le_rfl (hst.trans htT).le).sub hc₁).prodMk
    ((hz.sub_const _).prodMk (((measurable_cutPath hs.le htT.le).sub hc₂).prodMk
      ((hw.sub (hz.add ((measurable_const.mul (measurable_const.sub hz))))).prodMk
        ((measurable_cutPath (hs.trans hst).le le_rfl).sub hc₃))))

private noncomputable def rebuildOuter {s t T : ℝ} (hs : 0 < s) (_hst : s < t)
    (htT : t < T) (x y : ℝ)
    (q : C(Icc (0 : ℝ) s, ℝ) × (ℝ × (ℝ × C(Icc t T, ℝ)))) :=
  let z := x + s / T * (y - x) + q.2.1
  let w := z + (t - s) / (T - s) * (y - z) + q.2.2.1
  (q.1 + chord hs x z, q.2.2.2 + chord htT w y)

private theorem measurable_rebuildOuter {s t T : ℝ} (hs : 0 < s) (hst : s < t)
    (htT : t < T) (x y : ℝ) : Measurable (rebuildOuter hs hst htT x y) := by
  let z := fun q : C(Icc (0 : ℝ) s, ℝ) × (ℝ × (ℝ × C(Icc t T, ℝ))) =>
    x + s / T * (y - x) + q.2.1
  let w := fun q : C(Icc (0 : ℝ) s, ℝ) × (ℝ × (ℝ × C(Icc t T, ℝ))) =>
    z q + (t - s) / (T - s) * (y - z q) + q.2.2.1
  have hz : Measurable z := measurable_const.add (measurable_fst.comp measurable_snd)
  have hw : Measurable w := (hz.add (measurable_const.mul (measurable_const.sub hz))).add
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact (measurable_fst.add ((measurable_chord hs).comp (measurable_const.prodMk hz))).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).add
      ((measurable_chord htT).comp (hw.prodMk measurable_const)))


/-- The scalar three-cell law `ch_brownian_bridge_three_cell_joint_law` implies
that the physical exterior paths are independent of the centered middle bridge.
The exterior factor is the actual marginal of the original bridge law. -/
theorem ch_brownian_bridge_exterior_central_split_law
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T) (x y : ℝ) :
    let hT : 0 < T := hs.trans (hst.trans htT)
    let cs : Icc (0 : ℝ) T := ⟨s, hs.le, (hst.trans htT).le⟩
    let ct : Icc (0 : ℝ) T := ⟨t, (hs.trans hst).le, htT.le⟩
    let cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
        (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
      p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))
    let exterior := fun p : C(Icc (0 : ℝ) T, ℝ) =>
      (cut 0 s le_rfl (hst.trans htT).le p, cut t T (hs.trans hst).le le_rfl p)
    let middle := fun p : C(Icc (0 : ℝ) T, ℝ) =>
      cut s t hs.le htT.le p -
        brownianBridgePath hst (p cs) (p ct) (ContinuousMap.const NNReal 0)
    let μ : Measure C(Icc (0 : ℝ) T, ℝ) := brownianBridgeLaw hT x y standardWienerPathLaw
    μ.map (fun p => (exterior p, middle p)) =
      (μ.map exterior).prod (brownianBridgeLaw hst 0 0 standardWienerPathLaw) := by
  classical
  intro hT cs ct cut exterior middle μ
  let μ₁ : Measure C(Icc (0 : ℝ) s, ℝ) := brownianBridgeLaw hs 0 0 standardWienerPathLaw
  let μ₂ : Measure C(Icc s t, ℝ) := brownianBridgeLaw hst 0 0 standardWienerPathLaw
  let μ₃ : Measure C(Icc t T, ℝ) := brownianBridgeLaw htT 0 0 standardWienerPathLaw
  let g₁ := gaussianReal 0 (Real.toNNReal (s * (T - s) / T))
  let g₂ := gaussianReal 0 (Real.toNNReal ((t - s) * (T - t) / (T - s)))
  let row := splitRow hs hst htT x y
  let regroup := fun q : C(Icc (0 : ℝ) s, ℝ) ×
      (ℝ × (C(Icc s t, ℝ) × (ℝ × C(Icc t T, ℝ)))) =>
    ((q.1, (q.2.1, q.2.2.2)), q.2.2.1)
  let rebuild := rebuildOuter hs hst htT x y
  let outerLaw := μ₁.prod (g₁.prod (g₂.prod μ₃))
  have hrow : Measurable row := measurable_splitRow hs hst htT x y
  have hregroup : Measurable regroup := by dsimp [regroup]; fun_prop
  have hrebuild : Measurable rebuild := measurable_rebuildOuter hs hst htT x y
  have hrowLaw : μ.map row = μ₁.prod (g₁.prod (μ₂.prod (g₂.prod μ₃))) :=
    ch_brownian_bridge_three_cell_joint_law hs hst htT x y
  -- The two innovations recover the actual heights, in their conditional order.
  have hobs : ∀ p, (Prod.map rebuild id ∘ regroup ∘ row) p = (exterior p, middle p) := by
    intro p
    simp [row, splitRow, regroup, rebuild, rebuildOuter, exterior, middle, cut, cutPath,
      chord, cs, ct]
  -- First regroup independent factors, then reconstruct only the exterior.
  have hjoint : μ.map (fun p => (exterior p, middle p)) = (outerLaw.map rebuild).prod μ₂ := by
    rw [show (fun p => (exterior p, middle p)) = Prod.map rebuild id ∘ regroup ∘ row from
      funext fun p => (hobs p).symm]
    rw [← Measure.map_map (hrebuild.prodMap measurable_id) (hregroup.comp hrow),
      ← Measure.map_map hregroup hrow, hrowLaw]
    rw [show (μ₁.prod (g₁.prod (μ₂.prod (g₂.prod μ₃)))).map regroup = outerLaw.prod μ₂ from
      regroup_four μ₁ g₁ μ₂ (g₂.prod μ₃)]
    rw [← Measure.map_prod_map outerLaw μ₂ hrebuild measurable_id, Measure.map_id]
  have hm : Measurable (fun p => (exterior p, middle p)) :=
    measurable_ch_bridge_exterior_central_observation hs hst htT
  -- Projecting the joint law identifies the exterior factor with its actual marginal.
  have hout : μ.map exterior = outerLaw.map rebuild := by
    have h := congrArg (fun m => Measure.map Prod.fst m) hjoint
    rw [Measure.map_map measurable_fst hm] at h
    simpa only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul] using h
  rw [hjoint, hout]


/-- The independent bridge product in Corwin–Hammond Lemma 5.15 has its actual
exterior marginal independent of the product of centered middle bridges. This is
the finite-product form of `ch_brownian_bridge_exterior_central_split_law`. -/
theorem ch_brownian_bridge_vector_exterior_central_split_law
    {n : ℕ} {s t T : ℝ} (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin (n + 1) → ℝ) :
    let hT : 0 < T := hs.trans (hst.trans htT)
    let cs : Icc (0 : ℝ) T := ⟨s, hs.le, (hst.trans htT).le⟩
    let ct : Icc (0 : ℝ) T := ⟨t, (hs.trans hst).le, htT.le⟩
    let cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
        (p : C(Icc (0 : ℝ) T, ℝ)) : C(Icc a b, ℝ) :=
      p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))
    let exterior := fun p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) => fun i =>
      (cut 0 s le_rfl (hst.trans htT).le (p i),
        cut t T (hs.trans hst).le le_rfl (p i))
    let middle := fun p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) => fun i =>
      cut s t hs.le htT.le (p i) -
        brownianBridgePath hst (p i cs) (p i ct) (ContinuousMap.const NNReal 0)
    let μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
      Measure.pi (fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) T, ℝ)))
    Measurable (fun p => (exterior p, middle p)) ∧
      μ.map (fun p => (exterior p, middle p)) = (μ.map exterior).prod
        (Measure.pi fun _ : Fin (n + 1) =>
          (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc s t, ℝ))) := by
  classical
  intro hT cs ct cut exterior middle μ
  let E := C(Icc (0 : ℝ) s, ℝ) × C(Icc t T, ℝ)
  let M := C(Icc s t, ℝ)
  let row := fun p : C(Icc (0 : ℝ) T, ℝ) =>
    ((cut 0 s le_rfl (hst.trans htT).le p, cut t T (hs.trans hst).le le_rfl p),
      cut s t hs.le htT.le p -
        brownianBridgePath hst (p cs) (p ct) (ContinuousMap.const NNReal 0))
  let rowExt := fun p : C(Icc (0 : ℝ) T, ℝ) => (row p).1
  let rowLaw := fun i : Fin (n + 1) =>
    (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw : Measure C(Icc (0 : ℝ) T, ℝ))
  let extLaw := fun i => (rowLaw i).map rowExt
  let midLaw : Measure M := brownianBridgeLaw hst 0 0 standardWienerPathLaw
  let rows := fun p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) => fun i => row (p i)
  let gather := (MeasurableEquiv.arrowProdEquivProdArrow E M (Fin (n + 1)))
  have hr : Measurable row := measurable_ch_bridge_exterior_central_observation hs hst htT
  have hre : Measurable rowExt := measurable_fst.comp hr
  have hrs : Measurable rows := Measurable.of_eval fun i => hr.comp (measurable_pi_apply i)
  have hm : Measurable (fun p => (exterior p, middle p)) := gather.measurable.comp hrs
  refine ⟨hm, ?_⟩
  -- Map the scalar factorization independently in each row.
  have hpi : μ.map rows = Measure.pi (fun i => (extLaw i).prod midLaw) := by
    dsimp [μ, rows, rowLaw]
    rw [Measure.pi_map_pi (fun _ => hr.aemeasurable)]
    congr 1
    funext i
    exact ch_brownian_bridge_exterior_central_split_law hs hst htT (x i) (y i)
  -- Gather the exterior paths and the centered bridges into separate vectors.
  have hpair : μ.map (fun p => (exterior p, middle p)) =
      (Measure.pi extLaw).prod (Measure.pi fun _ : Fin (n + 1) => midLaw) := by
    change μ.map (gather ∘ rows) = _
    rw [← Measure.map_map gather.measurable hrs, hpi]
    exact (measurePreserving_arrowProdEquivProdArrow E M (Fin (n + 1)) extLaw
      (fun _ => midLaw)).map_eq
  -- The first vector factor is the marginal of the literal bridge product.
  have hext : μ.map exterior = Measure.pi extLaw := by
    change μ.map (fun p i => rowExt (p i)) = _
    dsimp [μ, extLaw, rowLaw]
    exact Measure.pi_map_pi (fun _ => hre.aemeasurable)
  rw [hpair, hext]

end PathLaws.DL
