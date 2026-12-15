/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.CompleteWindow
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.MatchArrays
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.TestedPieces

/-! Array matching after the through-site walks have been brought within the sharing test. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem splice_array_comp (W : Set ℤ) (a b : ℤ → EReal) (lift : ℤ → ℤ)
    (h : ArraysMatchOn (lift '' W) a b) :
    ArraysMatchOn W (fun y => a (lift y)) (fun y => b (lift y)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun y hy => hc _ ⟨y, hy, rfl⟩⟩

/-- For either window, complete the selected array optimizers, apply the sharing test,
and compare the exchanged pieces. The right window uses class A. -/
theorem splice_arrays_of_tested_competitors (μ : PtNorm 1) (t r h b D D₁ ξ D₀ : ℝ)
    {L d n ρ : ℕ} (hL : 1 ≤ L) (hr : 0 < r)
    (hrρ : r = (ρ : ℝ) * L) (hrs : r = 8 * n * (L : ℝ))
    (hW : 0 < scaleW μ r t) (hD : 0 ≤ D) (hD₁ : D₁ ≤ D)
    (o ō : Site) (e f : Bool) (z z' ζ : PairSample) (box : Fin 4 → Set (Vertex 1))
    (hchange : ∀ c, c ∉ pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex L d o))
      (siteShift L d o ō) → z' c = z c)
    (pe pf : LayerProblem) (budgetE budgetF : Cls → EReal) :
    let a := siteShift L d o ō
    let C := scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)
    let H := scaledBox t r (scaleW μ r t) h D (siteVertex L d o)
    let ω := assignment C a e f (completion H a z' ζ)
    let τ := sampleOf f z
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let s := ⌊h * r / (L : ℝ)⌋₊
    let cut := fun (o : Site) (right : Bool) => if right then o.1 + s else o.1 - s
    let W := fun (right : Bool) =>
      windowHeights t L d o r h b (scaleW μ r t) (if right then 1 else -1)
    let lift := fun (g : Bool) (y : ℤ) => y + if g then (ō.2 - o.2) * d else 0
    h * r = s * (L : ℝ) → s ≤ 2 * n →
    s ≤ oe.1 → s ≤ of.1 →
    (∀ right, 1 ≤ cut oe right ∧ cut oe right ≤ pe.m) →
    (∀ right, 1 ≤ cut of right ∧ cut of right ≤ pf.m) →
    (∀ i : Fin 4, ∀ x ∈ edgesWithin L (box i),
      x ∈ layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i)) →
    (∀ x : Edge 1, (∀ i, x ∉ edgesWithin L (box i)) →
      primaryField ω x = primaryField (assignment C a e f (completion H a z ζ)) x) →
    ArraysAttained μ t L pe ω → ArraysAttained μ t L pf τ →
    RadiusSharesEdges μ t L 0 pf.m (problemInitPrice μ t pf) (problemFinalPrice μ t pf)
      ξ D₀ (1 / 16) 4 ρ (siteVertex L d of) (primaryField τ) →
    (∀ J right y, y ∈ W right → ∃ V : FullWalk L pe.m,
      walkCutHeight L (cut oe right) V.walk = lift e y ∧
      fullValue μ t L pe J (primaryField ω) V ≤ budgetE J) →
    (∀ J right y, y ∈ W right → ∃ V : FullWalk L pf.m,
      walkCutHeight L (cut of right) V.walk = lift f y ∧
      fullValue μ t L pf J (primaryField τ) V ≤ budgetF J) →
    (∀ (J : Fin 2) (V : FullWalk L pe.m),
      fullValue μ t L pe (problemCls J) (primaryField ω) V ≤ budgetE (problemCls J) →
      ∃ (U : OptionWalk L d pe.m oe.1 ⟨none, false, false⟩) (R : FullWalk L pf.m),
      V.walk.darts = (U.pre.darts ++ U.mid.darts) ++ U.post.darts ∧
      (∀ x : Edge 1, InBands L r oe x →
        (x ∈ walkEdgeSet U.pre ∨ x ∈ walkEdgeSet U.post ↔
          edgeShift (siteShift L d oe of) x ∈ walkEdgeSet R.walk)) ∧
      IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
        ξ D₀ 4 ρ (siteVertex L d of) (primaryField τ) R.walk ∧
      (∀ x ∈ walkEdgeSet V.walk, (oe.1 : ℤ) - (4 * n : ℕ) ≤ layerOf L x →
        layerOf L x < (oe.1 : ℤ) + (4 * n : ℕ) →
        |relHeight t (siteVertex L d oe) (edgeMidpoint x)| < D / 2 * scaleW μ r t)) →
    (∀ (J : Fin 2) right y, y ∈ W right → ∀ V : FullWalk L pf.m,
      walkCutHeight L (cut of right) V.walk = lift f y →
      fullValue μ t L pf (problemCls J) (primaryField τ) V ≤ budgetF (problemCls J) →
      IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
        ξ D₀ 4 ρ (siteVertex L d of) (primaryField τ) V.walk ∧
      (∀ w ∈ V.walk.support, |scaledU (siteVertex L d of) r w| ≤ 8 →
        |scaledY μ t (siteVertex L d of) r w| ≤ D₁)) →
    (∀ J : Cls,
      ArraysMatchOn (W false)
        (fun y => arrival μ t L pf J (primaryField τ) (cut of false) (lift f y))
        (fun y => arrival μ t L pe J (primaryField ω) (cut oe false) (lift e y)) ∧
      ArraysMatchOn (W false)
        (fun y => secArrival μ t L pf J τ (cut of false) (lift f y))
        (fun y => secArrival μ t L pe J ω (cut oe false) (lift e y))) ∧
    ArraysMatchOn (W true)
      (fun y => continuation μ t L pf (primaryField τ) (cut of true) (lift f y))
      (fun y => continuation μ t L pe (primaryField ω) (cut oe true) (lift e y)) ∧
    ArraysMatchOn (W true)
      (fun y => secContinuation μ t L pf τ (cut of true) (lift f y))
      (fun y => secContinuation μ t L pe ω (cut oe true) (lift e y)) := by
  dsimp only
  intro hhs hs hse hsf hce hcf hbox hprimary hAe hAf htest hE hO hR hPass
  let a := siteShift L d o ō
  let C := scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)
  let H := scaledBox t r (scaleW μ r t) h D (siteVertex L d o)
  let ω := assignment C a e f (completion H a z' ζ)
  let τ := sampleOf f z
  let oe := pairSite o ō e
  let of := pairSite o ō f
  let s := ⌊h * r / (L : ℝ)⌋₊
  let cut := fun (o : Site) (right : Bool) => if right then o.1 + s else o.1 - s
  let W := fun (right : Bool) =>
    windowHeights t L d o r h b (scaleW μ r t) (if right then 1 else -1)
  let lift := fun (g : Bool) (y : ℤ) => y + if g then (ō.2 - o.2) * d else 0
  let k : ℤ := (oe.1 : ℤ) - of.1
  let v : ℤ := (oe.2 - of.2) * d
  have hcCast (o : Site) (ho : s ≤ o.1) (right : Bool) :
      (cut o right : ℤ) = if right then (o.1 : ℤ) + s else (o.1 : ℤ) - s := by
    cases right
    · exact Int.ofNat_sub ho
    · exact Nat.cast_add _ _
  have hcut (right : Bool) : (cut of right : ℤ) + k = cut oe right := by
    rw [hcCast of hsf, hcCast oe hse]
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> dsimp only [k] <;> omega
  have hlift (y : ℤ) : lift f y + v = lift e y := by
    cases e <;> cases f <;>
      simp only [lift, v, oe, of, pairSite, Bool.false_eq_true, ite_false, ite_true] <;> ring
  have hsPieces (J : Fin 2) (right : Bool) (w : ℤ) (hw : w ∈ W right)
      (Ve : FullWalk L pe.m) (Vf : FullWalk L pf.m)
      (hVe : fullValue μ t L pe (problemCls J) (primaryField ω) Ve ≤ budgetE (problemCls J))
      (hVf : fullValue μ t L pf (problemCls J) (primaryField τ) Vf ≤ budgetF (problemCls J))
      (hfCut : walkCutHeight L (cut of right) Vf.walk = lift f w) :
      ∀ {y : ℤ}
        (p : (latticeGraph 1).Walk (cutSite L 0 Ve.y₀) (cutSite L (cut oe right) y))
        (q : (latticeGraph 1).Walk (cutSite L (cut oe right) y) (cutSite L pe.m Ve.y₁))
        (p' : (latticeGraph 1).Walk (cutSite L 0 Vf.y₀) (cutSite L (cut of right) (lift f w)))
        (q' : (latticeGraph 1).Walk (cutSite L (cut of right) (lift f w)) (cutSite L pf.m Vf.y₁)),
      IsLayeredWalk L 0 (cut oe right) p → IsLayeredWalk L (cut oe right) pe.m q →
      IsLayeredWalk L 0 (cut of right) p' → IsLayeredWalk L (cut of right) pf.m q' →
      Ve.walk = p.append q → Vf.walk = p'.append q' →
      ∃ x : Edge 1, (if right then x ∈ walkEdgeSet q ∧ x ∈ walkEdgeSet (upperShiftWalk k v q')
        else x ∈ walkEdgeSet p ∧ x ∈ walkEdgeSet (upperShiftWalk k v p')) ∧
        ∀ y : Edge 1,
          (if right then y ∈ walkEdgeSet q ∨ y ∈ walkEdgeSet (upperShiftWalk k v q')
            else y ∈ walkEdgeSet p ∨ y ∈ walkEdgeSet (upperShiftWalk k v p')) →
          (if right then (cut oe right : ℤ) ≤ layerOf L y ∧ layerOf L y ≤ layerOf L x
            else layerOf L x ≤ layerOf L y ∧ layerOf L y < (cut oe right : ℤ)) →
          primaryField ω y = translate (-(vtx (k * L) v)) (primaryField τ) y ∧
            secondaryField ω y = translate (-(vtx (k * L) v)) (secondaryField τ) y := by
    obtain ⟨U, R, hU, hband, hRpass, hYe⟩ := hR J Ve hVe
    obtain ⟨hVpass, hYf⟩ := hPass J right w hw Vf hfCut hVf
    exact fun p q p' q' hp hq hp' hq' he hf =>
      splice_tested_pieces μ t r h D D₁ ξ D₀ hL hr hrρ hrs hhs hs hW hD hD₁
        o ō e f z z' ζ box hchange hbox hprimary pe pf right J htest R Vf hRpass hVpass
        Ve U hU hband (hcCast oe hse right) (hcCast of hsf right) p q p' q'
        hp hq hp' hq' he hf hYe hYf
  constructor
  · intro J
    let J' : Fin 2 := match J with | .A => 0 | .B => 1
    have hJ : problemCls J' = J := by cases J <;> rfl
    have h := splice_match_arrivals μ t hL pe pf (problemCls J') ω τ
      (hce false).1 (hce false).2 (hcf false).1 (hcf false).2 k v (hcut false)
      (lift f '' W false) hAe hAf
    obtain ⟨ha, ha₂⟩ := h (by
      intro y hy w hw u u' p p' hp hp' hpc hp'c
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨E, hEc, hEV⟩ := hE (problemCls J') false y hy
      obtain ⟨F, hFc, hFV⟩ := hO (problemCls J') false w hw
      obtain ⟨v₁, q, hq, hv, _⟩ := splice_complete_arrival hL μ t pe (problemCls J') ω hAe
        (hce false).2 p hp hpc E (hEc.trans (hlift y).symm)
      obtain ⟨v₂, q', hq', hv', hc'⟩ := splice_complete_arrival hL μ t pf (problemCls J') τ hAf
        (hcf false).2 p' hp' hp'c F hFc
      obtain ⟨x, ⟨hx, hx'⟩, hfields⟩ := hsPieces J' false w hw _ _
        (hv.trans hEV) (hv'.trans hFV) hc' p q p' q' hp hq hp' hq' rfl rfl
      exact ⟨x, hx, hx', fun j hj hlo hhi => hfields j hj ⟨hlo, hhi⟩⟩)
    rw [hJ] at ha ha₂
    constructor
    · simpa only [hlift, W, Bool.false_eq_true, ite_false, ite_true] using
      splice_array_comp _ _ _ (lift f) ha
    · simpa only [hlift, W, Bool.false_eq_true, ite_false, ite_true] using
      splice_array_comp _ _ _ (lift f) ha₂
  · have h := splice_match_continuations μ t hL pe pf ω τ (hce true).2 (hcf true).2
      k v (hcut true) (lift f '' W true) hAe hAf
    obtain ⟨ha, ha₂⟩ := h (by
      intro y hy w hw u u' q q' hq hq' hqc hq'c
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hw
      obtain ⟨E, hEc, hEV⟩ := hE .A true y hy
      obtain ⟨F, hFc, hFV⟩ := hO .A true w hw
      obtain ⟨v₁, p, hp, hv, _⟩ := splice_complete_continuation hL μ t pe .A ω hAe
        (hce true).1 (hce true).2 q hq hqc E (hEc.trans (hlift y).symm)
      obtain ⟨v₂, p', hp', hv', hc'⟩ := splice_complete_continuation hL μ t pf .A τ hAf
        (hcf true).1 (hcf true).2 q' hq' hq'c F hFc
      obtain ⟨x, ⟨hx, hx'⟩, hfields⟩ := hsPieces (0 : Fin 2) true w hw _ _
        (hv.trans hEV) (hv'.trans hFV) hc' p q p' q' hp hq hp' hq' rfl rfl
      exact ⟨x, hx, hx', fun j hj hlo hhi => hfields j hj ⟨hlo, hhi⟩⟩)
    constructor
    · simpa only [hlift, W, Bool.false_eq_true, ite_false, ite_true] using
      splice_array_comp _ _ _ (lift f) ha
    · simpa only [hlift, W, Bool.false_eq_true, ite_false, ite_true] using
      splice_array_comp _ _ _ (lift f) ha₂

end FPPCurvature
