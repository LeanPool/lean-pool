/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
public import LeanPool.KPZDirectedLandscape.Brownian.Anchor.HeightLaw
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.WedgeScatterKernel
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.AnchorGrid
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.TerminalExtension
import Mathlib.MeasureTheory.Integral.Prod

/-! Move the terminal points to a common enclosing interval, then reanchor
and translate the sampled heights. The resulting transform phase cancels the
observation phase before taking either contour integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private noncomputable def terminalWeight (h : FiniteWedge) {J : Finset ℝ} (hs : h.sites ⊆ J)
    (l t : J) (lam mu : ℂ) (Y : J → ℝ) : ℂ := by
  classical
  exact if ∃ i : h.sites, Y ⟨i, hs i.property⟩ ≤ h.height i
    then Complex.exp (lam * Y l + mu * Y t + (l.val : ℂ) * lam ^ 2 - (t.val : ℂ) * mu ^ 2)
    else 0

private theorem terminalWeight_measurable (h : FiniteWedge) {J : Finset ℝ} (hs : h.sites ⊆ J)
    (l t : J) (lam mu : ℂ) : Measurable (terminalWeight h hs l t lam mu) := by
  classical
  unfold terminalWeight
  apply Measurable.ite
  · rw [← Set.iUnion_ofPred]
    exact MeasurableSet.iUnion fun i : h.sites =>
      measurableSet_le (show Measurable (fun Y : J → ℝ => Y ⟨i, hs i.property⟩) from
        measurable_pi_apply _) (measurable_const (a := h.height i))
  · fun_prop
  · exact measurable_const

private theorem terminalWeight_restrict (h : FiniteWedge) {I J : Finset ℝ} (hs : h.sites ⊆ I)
    (hIJ : I ⊆ J) (l t : I) (lam mu : ℂ) (Y : J → ℝ) :
    terminalWeight h hs l t lam mu (fun i => Y ⟨i, hIJ i.property⟩) =
      terminalWeight h (hs.trans hIJ) ⟨l, hIJ l.property⟩ ⟨t, hIJ t.property⟩ lam mu Y := rfl

private theorem radius_nonneg (h : FiniteWedge) : 0 ≤ wedgeRadius h := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem grid_between (h : FiniteWedge) (y : wedgeGrid h) :
    -wedgeRadius h ≤ y.val ∧ y.val ≤ wedgeRadius h := by
  classical
  have hn := radius_nonneg h
  have hy := y.property
  simp only [wedgeGrid, Finset.mem_insert] at hy
  rcases hy with hy | hy | hy
  · rw [hy]
    exact ⟨le_rfl, by linarith⟩
  · rw [hy]
    exact ⟨by linarith, le_rfl⟩
  · have hh : |y.val| ≤ wedgeRadius h :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs hy))
    exact abs_le.mp hh

private theorem rootWeight (h : FiniteWedge) (lam mu : RightHalfPlane) (z : ℝ)
    (w : wedgeGrid h → ℝ) :
    terminalWeight h (fun _ hx => by simp [wedgeGrid, hx])
        ⟨-wedgeRadius h, by simp [wedgeGrid]⟩ ⟨wedgeRadius h, by simp [wedgeGrid]⟩
        lam mu (Brownian.gridHeights 0 0 z (wedgeGrid h) w) =
      wedgeTransformIntegrand h lam mu z w := by
  classical
  unfold terminalWeight wedgeTransformIntegrand
  simp only [Brownian.gridHeights, zero_mul, add_zero, ← recenter_rootGridBrownian_eq]
  split_ifs
  · congr 1
    push_cast
    ring
  · rfl

private theorem rootTransform (h : FiniteWedge) (lam mu : RightHalfPlane)
    (hint : Integrable (Function.uncurry (wedgeTransformIntegrand h lam mu))
      (volume.prod (gridGaussian (wedgeGrid h)))) :
    let hs : h.sites ⊆ wedgeGrid h := fun _ hx => by simp [wedgeGrid, hx]
    let l : wedgeGrid h := ⟨-wedgeRadius h, by simp [wedgeGrid]⟩
    let t : wedgeGrid h := ⟨wedgeRadius h, by simp [wedgeGrid]⟩
    Integrable (terminalWeight h hs l t lam mu) (Brownian.gridLebesgue 0 (wedgeGrid h)) ∧
      (∫ Y, terminalWeight h hs l t lam mu Y ∂Brownian.gridLebesgue 0 (wedgeGrid h)) =
        wedgeTransform h lam mu := by
  classical
  dsimp only
  unfold Brownian.gridLebesgue
  have hm := Brownian.measurable_gridHeights_joint 0 (wedgeGrid h)
  have hw := terminalWeight_measurable h (fun _ hx => by simp [wedgeGrid, hx])
    (⟨-wedgeRadius h, by simp [wedgeGrid]⟩ : wedgeGrid h)
    ⟨wedgeRadius h, by simp [wedgeGrid]⟩ lam mu
  constructor
  · rw [integrable_map_measure hw.aestronglyMeasurable hm.aemeasurable,
    ← recenter_rootGridGaussian_eq]
    exact hint.congr (Eventually.of_forall fun p => (rootWeight h lam mu p.1 p.2).symm)
  · let : IsProbabilityMeasure (gridGaussian (wedgeGrid h)) := by
      unfold gridGaussian
      infer_instance
    rw [integral_map hm.aemeasurable hw.aestronglyMeasurable, ← recenter_rootGridGaussian_eq]
    simp_rw [rootWeight]
    exact integral_prod _ hint

private theorem terminalWeight_extend (h : FiniteWedge) {J : Finset ℝ} (hs : h.sites ⊆ J)
    (l t : J) (lam mu : ℂ) (a s : ℝ) (left : Bool)
    (hout : if left then s < (l : ℝ) ∧ (l : ℝ) ≤ a ∧ ∀ x : J, (l : ℝ) ≤ x
      else (t : ℝ) < s ∧ a ≤ (t : ℝ) ∧ ∀ x : J, (x : ℝ) ≤ t)
    (hint : Integrable (terminalWeight h hs l t lam mu) (Brownian.gridLebesgue a J)) :
    let K := J ∪ {s}
    let inc (x : J) : K := ⟨x, Finset.mem_union_left _ x.property⟩
    let S : K := ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    let hk : h.sites ⊆ K := fun _ hx => Finset.mem_union_left _ (hs hx)
    let W := terminalWeight h hk (if left then S else inc l) (if left then inc t else S) lam mu
    Integrable W (_root_.KPZDirectedLandscape.Brownian.gridLebesgue a K) ∧
      (∫ Y, W Y ∂Brownian.gridLebesgue a K) =
        ∫ Y, terminalWeight h hs l t lam mu Y ∂Brownian.gridLebesgue a J := by
  classical
  dsimp only
  have hm := terminalWeight_measurable h hs l t lam mu
  cases left
  · have he := recenter_extendTerminal a s J t mu (Or.inr hout) _ hm hint
    dsimp only at he
    have hW (Y : ↥(J ∪ {s}) → ℝ) :
        terminalWeight h (fun _ hx => Finset.mem_union_left _ (hs hx))
          ⟨l, Finset.mem_union_left _ l.property⟩
          ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ lam mu Y =
        terminalWeight h hs l t lam mu (Y ∘ fun x => ⟨x, Finset.mem_union_left _ x.property⟩) *
          Complex.exp (mu * ((Y ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ -
            Y ⟨t, Finset.mem_union_left _ t.property⟩ : ℝ) : ℂ) - |s - t.val| * mu ^ 2) := by
      unfold terminalWeight
      dsimp only [Function.comp_apply]
      split_ifs
      · rw [← Complex.exp_add, abs_of_pos (sub_pos.mpr hout.1)]
        congr 1
        push_cast
        ring
      · rw [zero_mul]
    simpa only [Bool.false_eq_true, ite_false, funext hW] using he
  · have he := recenter_extendTerminal a s J l lam (Or.inl hout) _ hm hint
    dsimp only at he
    have hW (Y : ↥(J ∪ {s}) → ℝ) :
        terminalWeight h (fun _ hx => Finset.mem_union_left _ (hs hx))
          ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
          ⟨t, Finset.mem_union_left _ t.property⟩ lam mu Y =
        terminalWeight h hs l t lam mu (Y ∘ fun x => ⟨x, Finset.mem_union_left _ x.property⟩) *
          Complex.exp (lam * ((Y ⟨s, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ -
            Y ⟨l, Finset.mem_union_left _ l.property⟩ : ℝ) : ℂ) - |s - l.val| * lam ^ 2) := by
      unfold terminalWeight
      dsimp only [Function.comp_apply]
      split_ifs
      · rw [← Complex.exp_add, abs_of_neg (sub_neg.mpr hout.1)]
        congr 1
        push_cast
        ring
      · rw [zero_mul]
    simpa only [ite_true, funext hW] using he

private theorem enlargedTransform (h : FiniteWedge) (lam mu : RightHalfPlane)
    (hint : Integrable (Function.uncurry (wedgeTransformIntegrand h lam mu))
      (volume.prod (gridGaussian (wedgeGrid h))))
    {J : Finset ℝ} (hs : h.sites ⊆ J) (l t : J)
    (hl : (l : ℝ) < -wedgeRadius h) (ht : wedgeRadius h < (t : ℝ))
    (hJ : J ⊆ (wedgeGrid h ∪ {l.val}) ∪ {t.val}) :
    (∫ Y, terminalWeight h hs l t lam mu Y ∂Brownian.gridLebesgue 0 J) =
        wedgeTransform h lam mu := by
  classical
  obtain ⟨hi, he⟩ := rootTransform h lam mu hint
  let I := wedgeGrid h
  let K := I ∪ {l.val}
  let l₀ : I := ⟨-wedgeRadius h, by simp [I, wedgeGrid]⟩
  let t₀ : I := ⟨wedgeRadius h, by simp [I, wedgeGrid]⟩
  let hs₀ : h.sites ⊆ I := fun _ hx => by simp [I, wedgeGrid, hx]
  have hleft : (l : ℝ) < (l₀ : ℝ) ∧ (l₀ : ℝ) ≤ 0 ∧ ∀ y : I, (l₀ : ℝ) ≤ y :=
    ⟨hl, neg_nonpos.mpr (radius_nonneg h), fun y => (grid_between h y).1⟩
  obtain ⟨hlefti, hlefte⟩ :=
    terminalWeight_extend h hs₀ l₀ t₀ lam mu 0 l.val true hleft hi
  simp only [ite_true] at hlefti hlefte
  let l₁ : K := ⟨l, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let t₁ : K := ⟨t₀, Finset.mem_union_left _ t₀.property⟩
  let hs₁ : h.sites ⊆ K := fun _ hx => Finset.mem_union_left _ (hs₀ hx)
  have hright : (t₁ : ℝ) < (t : ℝ) ∧ 0 ≤ (t₁ : ℝ) ∧ ∀ y : K, (y : ℝ) ≤ t₁ := by
    refine ⟨ht, radius_nonneg h, fun y => ?_⟩
    rcases Finset.mem_union.mp y.property with hy | hy
    · exact (grid_between h ⟨y, hy⟩).2
    · change (y : ℝ) ≤ wedgeRadius h
      rw [Finset.mem_singleton.mp hy]
      linarith [radius_nonneg h]
  obtain ⟨_, hrighte⟩ :=
    terminalWeight_extend h hs₁ l₁ t₁ lam mu 0 t.val false hright hlefti
  simp only [Bool.false_eq_true, ite_false] at hrighte
  have hm : Measurable (fun (Y : ↥(K ∪ {t.val}) → ℝ) (x : J) => Y ⟨x, hJ x.property⟩) :=
    .of_eval fun _ => measurable_pi_apply _
  rw [← recenter_gridLebesgue_restrict 0 hJ,
    integral_map hm.aemeasurable (terminalWeight_measurable h hs l t lam mu).aestronglyMeasurable]
  simp_rw [terminalWeight_restrict]
  exact hrighte.trans (hlefte.trans he)

private theorem transform_phase
    (h_prod : ∀ (h : FiniteWedge) (lam mu : RightHalfPlane),
      Integrable (Function.uncurry (wedgeTransformIntegrand h lam mu))
        (volume.prod (gridGaussian (wedgeGrid h))))
    (h : FiniteWedge) (x : ℝ) (lam mu : RightHalfPlane) :
    wedgeTransform (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) lam mu =
      Complex.exp (-(x : ℂ) * ((lam : ℂ) ^ 2 - (mu : ℂ) ^ 2)) * wedgeTransform h lam mu := by
  classical
  let g := rescaleWedge ⟨1, zero_lt_one⟩ x 0 h
  let D := wedgeRadius h + wedgeRadius g + |x| + 1
  let J := (h.sites ∪ {-D}) ∪ {D}
  let K := J.image fun y => y - x
  let e := recenterGridEquiv x J
  let E := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  let hs : h.sites ⊆ J := fun _ hy => Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  let l : J := ⟨-D, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self
    _))⟩
  let t : J := ⟨D, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have hg : g.sites ⊆ K := by
    intro y hy
    rw [rescaleWedge_one_sites] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (e ⟨z, hs hz⟩).property
  have hJ : J ⊆ (wedgeGrid h ∪ {l.val}) ∪ {t.val} := by
    apply Finset.union_subset_union_left
    apply Finset.union_subset_union_left
    intro y hy
    simp [wedgeGrid, hy]
  have hK : K ⊆ (wedgeGrid g ∪ {(e l).val}) ∪ {(e t).val} := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    simp only [J, Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with (hz | rfl) | rfl
    · have hp : z - x ∈ g.sites := by
        rw [rescaleWedge_one_sites]
        exact Finset.mem_image_of_mem _ hz
      simp [wedgeGrid, hp]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hl : (l : ℝ) < -wedgeRadius h := by
    change -D < -wedgeRadius h
    linarith [radius_nonneg g, abs_nonneg x]
  have ht : wedgeRadius h < (t : ℝ) := by
    change wedgeRadius h < D
    linarith [radius_nonneg g, abs_nonneg x]
  have hgl : (e l : ℝ) < -wedgeRadius g := by
    change -D - x < -wedgeRadius g
    linarith [radius_nonneg h, neg_abs_le x]
  have hgt : wedgeRadius g < (e t : ℝ) := by
    change wedgeRadius g < D - x
    linarith [radius_nonneg h, le_abs_self x]
  rw [← enlargedTransform g lam mu (h_prod g lam mu) hg (e l) (e t) hgl hgt hK,
    ← enlargedTransform h lam mu (h_prod h lam mu) hs l t hl ht hJ]
  have hmap : (Brownian.gridLebesgue x J).map E = Brownian.gridLebesgue 0 K :=
    recenter_gridLebesgue_translate x J
  rw [← hmap, integral_map E.measurable.aemeasurable
    (terminalWeight_measurable g hg (e l) (e t) lam mu).aestronglyMeasurable,
    Brownian.gridLebesgue_reanchor J x 0, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  have hhit : (∃ i : g.sites, E Y ⟨i, hg i.property⟩ ≤ g.height i) ↔
      ∃ i : h.sites, Y ⟨i, hs i.property⟩ ≤ h.height i := by
    have hp (i : h.sites) (hi : i.val - x ∈ g.sites) :
        E Y ⟨i.val - x, hg hi⟩ = Y ⟨i, hs i.property⟩ := by
      change MeasurableEquiv.piCongrLeft (fun _ => ℝ) e Y (e ⟨i, hs i.property⟩) = _
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    constructor
    · rintro ⟨⟨i, hi⟩, hhit⟩
      have hi' := hi
      rw [rescaleWedge_one_sites] at hi'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi'
      exact ⟨⟨z, hz⟩, by
        rwa [hp ⟨z, hz⟩ hi, rescaleWedge_one_height x h ⟨z, hz⟩ hi] at hhit⟩
    · rintro ⟨i, hhit⟩
      have hi : i.val - x ∈ g.sites := by
        rw [rescaleWedge_one_sites]
        exact Finset.mem_image_of_mem _ i.property
      exact ⟨⟨i.val - x, hi⟩, by rwa [hp i hi, rescaleWedge_one_height x h i hi]⟩
  unfold terminalWeight
  by_cases hh : ∃ i : h.sites, Y ⟨i, hs i.property⟩ ≤ h.height i
  · rw [ite_eq_left (hhit.mpr hh), ite_eq_left hh, ← Complex.exp_add]
    change Complex.exp (lam.val * E Y (e l) + mu.val * E Y (e t) +
      ((l.val - x : ℝ) : ℂ) * lam.val ^ 2 - ((t.val - x : ℝ) : ℂ) * mu.val ^ 2) = _
    dsimp only [E]
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right (hhit.not.mpr hh), ite_eq_right hh, mul_zero]

/-- Joint translation of the wedge and observations preserves the series,
using the finite-grid transform integrability and the scattering kernel identity. -/
theorem mqrCdf_translate_of_inputs
    (h_integrable_wedgeTransform_prod : ∀ (h : FiniteWedge) (lam mu : RightHalfPlane),
      Integrable (Function.uncurry (wedgeTransformIntegrand h lam mu))
        (volume.prod (gridGaussian (wedgeGrid h))))
    (h_mqrExtendedKernel_eq_wedgeScatterKernel : ∀ {m : ℕ} (h : FiniteWedge)
      (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ),
      mqrExtendedKernel h r ξ hξ = wedgeScatterKernel h r ξ hξ)
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (x : ℝ) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    mqrCdf h r ξ hξ b =
      mqrCdf (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r (fun i => ξ i - x)
        (fun _ _ hij => sub_lt_sub_right (hξ hij) x) b := by
  have hscatter (u v : Fin m × ℝ) (a b' : ℝ) :
      wedgeScatterIntegrand (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r
        (fun i => ξ i - x) u v a b' = wedgeScatterIntegrand h r ξ u v a b' := by
    unfold wedgeScatterIntegrand
    dsimp only
    rw [transform_phase h_integrable_wedgeTransform_prod h x]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 5
    push_cast
    ring
  have hheat (u v : Fin m × ℝ) :
      orderedHeat (fun i => ξ i - x) (fun _ _ hij => sub_lt_sub_right (hξ hij) x)
        u.1 v.1 u.2 v.2 = orderedHeat ξ hξ u.1 v.1 u.2 v.2 := by
    unfold orderedHeat
    split_ifs
    · congr 1
      apply Subtype.ext
      dsimp only
      ring
    · rfl
  have hk : wedgeScatterKernel (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r
      (fun i => ξ i - x) (fun _ _ hij => sub_lt_sub_right (hξ hij) x) =
        wedgeScatterKernel h r ξ hξ := by
    funext u v
    simp only [wedgeScatterKernel, hheat, hscatter]
  have he : mqrExtendedKernel h r ξ hξ =
      mqrExtendedKernel (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h) r
        (fun i => ξ i - x) (fun _ _ hij => sub_lt_sub_right (hξ hij) x) :=
    (h_mqrExtendedKernel_eq_wedgeScatterKernel h r ξ hξ).trans
      (hk.symm.trans (h_mqrExtendedKernel_eq_wedgeScatterKernel _ _ _ _).symm)
  exact congrArg (fun K => ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor K z ∂fredholmMinorMeasure b k) he

end KPZDirectedLandscape.KPZFixedPoint
