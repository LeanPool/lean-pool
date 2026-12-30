/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Locality of the arrival and continuation arrays, and the law of the adaptive
replacement of a layer (pl:3378–3388). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem tel_layeredTime_congr (L : ℕ) (i j : ℤ) {ω ω' : Config 1}
    (h : ∀ e : Edge 1, ¬ IsJoiningVertical L e → i ≤ layerOf L e → layerOf L e < j → ω e = ω' e)
    (y w : ℤ) :
    layeredTime L i j ω y w = layeredTime L i j ω' y w := by
  unfold layeredTime
  congr 1
  funext p
  congr 1
  funext hp
  congr 1
  apply CurvatureVariance.Infra.FPP.walkCost_congr
  intro e he
  rw [SimpleGraph.Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  subst e
  exact h _ (hp.1 d hd).1 (hp.1 d hd).2.1 (hp.1 d hd).2.2

theorem tel_layerKernel_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i : ℤ) {ω ω' : Config 1}
    (h : ∀ e : Edge 1, InLayer L i e → ω e = ω' e) (y w : ℤ) :
    layerKernel μ t L i ω y w = layerKernel μ t L i ω' y w := by
  unfold layerKernel
  rw [tel_layeredTime_congr L i (i + 1) (fun e he ha hb => h e ⟨he, by omega⟩) y w]

theorem tel_arrival_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    {ω ω' : Config 1} (i : ℕ)
    (h : ∀ e : Edge 1, ¬ IsJoiningVertical L e → 0 ≤ layerOf L e → layerOf L e < i → ω e = ω' e)
    (J : Cls) (y : ℤ) : arrival μ t L pr J ω i y = arrival μ t L pr J ω' i y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    simp only [arrival]
    congr 1
    funext w
    rw [ih (fun e he hlo hhi => h e he hlo (by omega)) w]
    rw [tel_layerKernel_congr μ t L i (fun e ⟨he, hi⟩ => h e he (by omega) (by omega)) w y]

private theorem tel_contFromEnd_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    {ω ω' : Config 1} (k : ℕ)
    (h : ∀ e : Edge 1, ¬ IsJoiningVertical L e →
      (pr.m : ℤ) - k ≤ layerOf L e → layerOf L e < pr.m → ω e = ω' e)
    (y : ℤ) : contFromEnd μ t L pr ω k y = contFromEnd μ t L pr ω' k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [contFromEnd]
    congr 1
    funext w
    rw [ih (fun e he hlo hhi => h e he (by omega) hhi) w]
    rw [tel_layerKernel_congr μ t L ((pr.m : ℤ) - (k + 1))
      (fun e ⟨he, hk⟩ => h e he (by omega) (by omega)) y w]

theorem tel_continuation_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    {ω ω' : Config 1} (i : ℕ)
    (h : ∀ e : Edge 1, ¬ IsJoiningVertical L e → i ≤ layerOf L e → layerOf L e < pr.m → ω e = ω' e)
    (y : ℤ) : continuation μ t L pr ω i y = continuation μ t L pr ω' i y :=
  tel_contFromEnd_congr μ t L pr (pr.m - i) (fun e he hlo hhi => h e he (by omega) hhi) y

private theorem tel_cutoff_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (i : ℕ) {ω ω' : Config 1} (h : ∀ e, ¬ InLayer L i e → ω e = ω' e) (b : ℝ) :
    cutoff μ t L pr ω i b = cutoff μ t L pr ω' i b := by
  have ha (J : Cls) (y : ℤ) := tel_arrival_congr μ t L pr i
    (fun e _ _ hlt => h e fun he => (ne_of_lt hlt) he.2) J y
  unfold cutoff LabelOne
  simp_rw [ha]

private theorem tel_inLayer_vertical_shift (L : ℕ) (i : ℤ) (d : ℕ) (e : Edge 1) :
    InLayer L i (edgeShift (vtx 0 d) e) ↔ InLayer L i e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change (¬ ((x + vtx 0 d).1 = (y + vtx 0 d).1 ∧
        (L : ℤ) ∣ min (x + vtx 0 d).1 (y + vtx 0 d).1) ∧
        min (x + vtx 0 d).1 (y + vtx 0 d).1 / (L : ℤ) = i) ↔
      (¬ (x.1 = y.1 ∧ (L : ℤ) ∣ min x.1 y.1) ∧ min x.1 y.1 / (L : ℤ) = i)
    simp only [Prod.fst_add, vtx, add_zero]

private theorem tel_modLayer_congr_inside (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal)
    {ω ω' aux aux' : Config 1}
    (hω : ∀ e, InLayer L i e → ω e = ω' e)
    (haux : ∀ e, InLayer L i e → aux e = aux' e)
    {e : Edge 1} (he : InLayer L i e) :
    modLayer L t d i z ω aux e = modLayer L t d i z ω' aux' e := by
  simp only [modLayer, ite_eq_left he, hω e he, haux e he,
    hω _ ((tel_inLayer_vertical_shift L i d e).mpr he)]

/-- A cutoff selected from the past leaves the primary product law invariant. -/
theorem tel_measurePreserving_lagModField (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (i : ℕ) (b : ℝ) :
    MeasurePreserving (fun ω : RSample => lagModField μ t L d n pr ω i b) (sampleLaw F) P := by
  classical
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  let out (e : Edge 1) := ¬ InLayer L i e
  let past (c : RCoord) := c.1 = WeightKind.primary ∧ out c.2
  let splitSample := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RCoord => ℝ≥0) past
  let splitPrimary := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge 1 => ℝ≥0) out
  let ν (c : RCoord) := coordLaw F c.1
  let ν₁ := Measure.infinitePi fun c : Subtype past => ν c
  let ν₂ := Measure.infinitePi fun c : {c // ¬ past c} => ν c
  let ρ₁ := Measure.infinitePi fun _ : Subtype out => F
  let ρ₂ := Measure.infinitePi fun _ : {e // ¬ out e} => F
  have hs : MeasurePreserving splitSample (sampleLaw F) (ν₁.prod ν₂) :=
    measurePreserving_piEquivPiSubtypeProd_infinitePi ν past
  have hp : MeasurePreserving splitPrimary (Measure.infinitePi fun _ : Edge 1 => F)
      (ρ₁.prod ρ₂) :=
    measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ : Edge 1 => F) out
  let X := Subtype past → ℝ≥0
  let Y := {c // ¬ past c} → ℝ≥0
  let Z := {e // ¬ out e} → ℝ≥0
  let x₀ : X := fun _ => 0
  let y₀ : Y := fun _ => 0
  let z (x : X) := truncCut n (cutoff μ t L pr (primaryField (splitSample.symm (x, y₀))) i b)
  let fixed (u : EReal) (ω : RSample) := modLayer L t d i u (primaryField ω) (auxField ω)
  let f (x : X) (e : Subtype out) := x ⟨(.primary, e), rfl, e.property⟩
  let g (u : EReal) (y : Y) : Z := (splitPrimary (fixed u (splitSample.symm (x₀, y)))).2
  have hout (ω : RSample) (u : EReal) : (splitPrimary (fixed u ω)).1 = f (splitSample ω).1 := by
    funext e
    change modLayer L t d i u (primaryField ω) (auxField ω) e = primaryField ω e
    exact modLayer_apply_of_not_inLayer _ _ e.property
  have hin (ω : RSample) (u : EReal) : (splitPrimary (fixed u ω)).2 = g u (splitSample ω).2 := by
    funext e
    change fixed u ω e = fixed u (splitSample.symm (x₀, (splitSample ω).2)) e
    apply tel_modLayer_congr_inside L t d i u _ _ (not_not.mp e.property)
    · intro a ha
      change ω (.primary, a) = splitSample.symm (x₀, (splitSample ω).2) (.primary, a)
      rw [show ω = splitSample.symm (splitSample ω) from (splitSample.symm_apply_apply ω).symm] at *
      simp only [MeasurableEquiv.apply_symm_apply]
      simp [splitSample, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, past, out, ha]
    · intro a _
      change ω (.auxiliary, a) = splitSample.symm (x₀, (splitSample ω).2) (.auxiliary, a)
      conv_lhs => rw [← splitSample.symm_apply_apply ω]
      simp [splitSample, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, past]
  have hz (ω : RSample) :
      truncCut n (cutoff μ t L pr (primaryField ω) i b) = z (splitSample ω).1 := by
    congr 1
    apply tel_cutoff_congr μ t L pr i _ b
    intro e he
    change ω (.primary, e) = splitSample.symm ((splitSample ω).1, y₀) (.primary, e)
    conv_lhs => rw [← splitSample.symm_apply_apply ω]
    simp [splitSample, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, past, out, he]
  have hfixed (u : EReal) : MeasurePreserving (fixed u) (sampleLaw F)
      (Measure.infinitePi fun _ : Edge 1 => F) := by
    rw [← CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
    exact measurePreserving_modLayer_sample F L t d i u hP
  have hf : MeasurePreserving f ν₁ ρ₁ := by
    have h := (measurePreserving_fst (μ := ρ₁) (ν := ρ₂)).comp
      (hp.comp ((hfixed ⊥).comp (hs.symm splitSample)))
    have he : Prod.fst ∘ splitPrimary ∘ fixed ⊥ ∘ splitSample.symm = f ∘ Prod.fst := by
      funext q
      simp only [Function.comp_apply, hout, MeasurableEquiv.apply_symm_apply]
    have hm : Measurable f := by
      have hh := h.measurable
      rw [he] at hh
      exact hh.comp (measurable_id.prodMk
        (measurable_const : Measurable (fun _ : X => y₀)))
    exact ⟨hm, by
      rw [← (measurePreserving_fst (μ := ν₁) (ν := ν₂)).map_eq,
        Measure.map_map hm measurable_fst, ← he]
      exact h.map_eq⟩
  have hg (u : EReal) : Measure.map (g u) ν₂ = ρ₂ := by
    have h := (measurePreserving_snd (μ := ρ₁) (ν := ρ₂)).comp
      (hp.comp ((hfixed u).comp (hs.symm splitSample)))
    have he : Prod.snd ∘ splitPrimary ∘ fixed u ∘ splitSample.symm = g u ∘ Prod.snd := by
      funext q
      simp only [Function.comp_apply, hin, MeasurableEquiv.apply_symm_apply]
    have hm : Measurable (g u) := by
      have hh := h.measurable
      rw [he] at hh
      exact hh.comp ((measurable_const : Measurable (fun _ : Y => x₀)).prodMk measurable_id)
    rw [← (measurePreserving_snd (μ := ν₁) (ν := ν₂)).map_eq,
      Measure.map_map hm measurable_snd, ← he]
    exact h.map_eq
  have hzm : Measurable z :=
    (tel_measurable_truncCut n).comp ((tel_measurable_cutoff μ t L pr i).comp
      ((measurable_primaryField.comp (splitSample.symm.measurable.comp
        (measurable_id.prodMk measurable_const))).prodMk measurable_const))
  have hgm : Measurable (fun q : X × Y => g (z q.1) q.2) := by
    have hr : Measurable (fun q : X × Y => splitSample.symm (x₀, q.2)) :=
      splitSample.symm.measurable.comp (measurable_const.prodMk measurable_snd)
    exact (measurable_snd.comp splitPrimary.measurable).comp
      (tel_measurable_modLayer L t d i (hzm.comp measurable_fst)
        (measurable_primaryField.comp hr) (measurable_auxField.comp hr))
  have hlaw := (hp.symm splitPrimary).comp
    ((hf.skew_product (g := fun x => g (z x)) hgm (Eventually.of_forall fun x => hg (z x))).comp hs)
  convert hlaw using 1
  funext ω
  apply splitPrimary.injective
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, lagModField, hz]
  exact Prod.ext (hout ω _) (hin ω _)

end FPPCurvature
