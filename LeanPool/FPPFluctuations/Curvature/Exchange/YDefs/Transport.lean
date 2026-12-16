/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws

/-! Transport under assignments, changes and refills. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A completion of a pair by itself is the pair (`refill S y y = y`). -/
theorem completion_self (H : Set RCoord) (a : Vertex 1) (y : PairSample) :
    completion H a y y = y := by
  funext c
  by_cases hc : c ∈ pairRegion H a
  · exact refill_apply_of_mem y y hc
  · exact refill_apply_of_notMem y y hc

/-- Every assignment is law-preserving from the pair law to the sample law: a coordinate permutation
(`regionSwap`, CX-SWAP) followed by the selection of one sample (FOUND
  `measurePreserving_sampleOf`). -/
theorem measurePreserving_assignment (F : Measure ℝ≥0) [IsProbabilityMeasure F] (S : Set RCoord)
    (a : Vertex 1) (e f : Bool) :
    MeasurePreserving (assignment S a e f) (pairLaw F) (sampleLaw F) := by
  let : IsProbabilityMeasure (sampleLaw F) := by
    unfold sampleLaw
    infer_instance
  have hs : MeasurePreserving (sampleOf e) (pairLaw F) (sampleLaw F) := by
    cases e
    · exact measurePreserving_fst.comp (measurePreserving_sampleOf F)
    · exact measurePreserving_snd.comp (measurePreserving_sampleOf F)
  by_cases hef : e = f
  · subst f
    rw [show assignment S a e e = sampleOf e from funext (assignment_self S a e)]
    exact hs
  · have hswap : assignment S a e f = sampleOf e ∘ regionSwap S a := by
      funext x
      unfold assignment
      split
      · contradiction
      · rfl
    rw [hswap]
    exact hs.comp (measurePreserving_regionSwap F S a)

/-- The secondary weights are at least `1` almost surely (uniform on `[1, 2]`, pl:314; FOUND
`ae_secondaryLaw_mem_Icc`, countably many edges). With `ae_assignment_of_ae` and its variants this
supplies the hypotheses `hσ`, `hσ'` of i:equal (G1a X2 `siteVector_eq_of_matched`, AUD-PEQ) for
  original,
swapped, changed and completed samples. -/
theorem ae_one_le_secondaryField (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ∀ᵐ ω ∂sampleLaw F, ∀ x : Edge 1, 1 ≤ secondaryField ω x := by
  refine ae_all_iff.mpr fun x => ?_
  have h := (measurePreserving_eval_infinitePi (fun c : RCoord => coordLaw F c.1)
    (WeightKind.secondary, x)).quasiMeasurePreserving.ae ae_secondaryLaw_mem_Icc
  exact h.mono fun _ hw => hw.1

/-- Almost sure transport to the four assignments of a pair (finding X-11, pl:4651): a property that
holds almost surely under the sample law, in each sample, holds almost surely in every assignment.
-/
theorem ae_assignment_of_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {Q : Bool → RSample → Prop} (hQ : ∀ e, ∀ᵐ ω ∂sampleLaw F, Q e ω) (S : Set RCoord)
    (a : Vertex 1) :
    ∀ᵐ z ∂pairLaw F, ∀ e f : Bool, Q e (assignment S a e f z) := by
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun f => ?_
  exact (measurePreserving_assignment F S a e f).quasiMeasurePreserving.ae (hQ e)

/-- Almost sure transport through a change of bounded density (x:density, FOUND
`LocalChange.ae_comp`): the property holds almost surely in every assignment of the changed pair. -/
theorem ae_assignment_change_of_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {Q : Bool → RSample → Prop} (hQ : ∀ e, ∀ᵐ ω ∂sampleLaw F, Q e ω) (S : Set RCoord)
    (a : Vertex 1) {Sc : Set (Bool × RCoord)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) Sc C) :
    ∀ᵐ q ∂(pairLaw F).prod freshLaw, ∀ e f : Bool, Q e (assignment S a e f (T.toFun q)) := by
  exact T.ae_comp hC (ae_assignment_of_ae F hQ S a)

/-- Almost sure transport to the completions of the changed pair (FOUND `ae_ae_refill` after
`LocalChange.ae_comp`): for almost every changed pair, almost every completion of the hole `H` has
  the
property in every assignment. -/
theorem ae_ae_assignment_completion_change_of_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {Q : Bool → RSample → Prop} (hQ : ∀ e, ∀ᵐ ω ∂sampleLaw F, Q e ω) (S H : Set RCoord)
    (a : Vertex 1) {Sc : Set (Bool × RCoord)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) Sc C) :
    ∀ᵐ q ∂(pairLaw F).prod freshLaw, ∀ᵐ ζ ∂pairLaw F, ∀ e f : Bool,
      Q e (assignment S a e f (completion H a (T.toFun q) ζ)) := by
  exact T.ae_comp hC (ae_ae_refill (fun c : Bool × RCoord => coordLaw F c.2.1)
    (pairRegion H a) (ae_assignment_of_ae F hQ S a))

/-- **Admissible refill** (pl:4673–4675: "Require attainment including secondary minimizations, as
holds almost surely under product laws, fixed interchanges and changes of bounded density"). Given
almost sure attainment with finite minima for the two problems under the sample law (G1a X4
`ae_existsUnique_isLexOptimal` for `pr` and for the reference problem), for almost every changed
  pair
`T(z, u)` and almost every completion `ζ` of its hole, the completion is admissible as soon as y:Z
  holds
on the hole shells (modifications included) in its four assignments. -/
theorem ae_ae_admissibleCompletion_of_shellTest (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h : ℝ)
    (r : ℕ) (o ō : Site)
    (hatt : ∀ e : Bool, ∀ᵐ ω ∂sampleLaw F, (∀ J : Cls,
      (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J ω W) ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠ ⊥
      ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠ ⊤)
      ∧
      ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) ω)
    {Sc : Set (Bool × RCoord)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) Sc C) :
    ∀ᵐ q ∂(pairLaw F).prod freshLaw, ∀ᵐ ζ ∂pairLaw F,
      (∀ e f : Bool, ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))
          c₁ uStar ε Cε lam Z r (InHole (k ^ 19) h r) (pairSite o ō e)
          (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō) e f
            (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
              (siteShift (k ^ 19) (respShift μ k t) o ō) (T.toFun q) ζ))) →
      AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) (T.toFun q) ζ) := by
  have ha := ae_ae_assignment_completion_change_of_ae F hatt
    (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
    (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō) hC T
  filter_upwards [ha] with q hq
  filter_upwards [hq] with ζ hζ
  exact fun hs e f => ⟨hs e f, hζ e f⟩

/-- **Admissible refill of the changed pair itself** (the completion `ζ = T(z, u)`,
`completion_self`):
under the same almost sure attainment, almost every changed pair is an admissible completion of
  itself as
soon as y:Z holds on the hole shells in its four assignments. This is how x:sec applies y:main's
conclusion to the sampled pair (CX-TYPB, CX-PRESERVE). -/
theorem ae_admissibleCompletion_change (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h : ℝ)
    (r : ℕ) (o ō : Site)
    (hatt : ∀ e : Bool, ∀ᵐ ω ∂sampleLaw F, (∀ J : Cls,
      (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J ω W) ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠ ⊥
      ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (primaryField ω) ≠ ⊤)
      ∧
      ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) ω)
    {Sc : Set (Bool × RCoord)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) Sc C) :
    ∀ᵐ q ∂(pairLaw F).prod freshLaw,
      (∀ e f : Bool, ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 :
      ℝ))
          c₁ uStar ε Cε lam Z r (InHole (k ^ 19) h r) (pairSite o ō e)
          (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō) e f (T.toFun q))) →
      AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) (T.toFun q) (T.toFun q)) := by
  have ha := ae_assignment_change_of_ae F hatt
    (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō) hC T
  filter_upwards [ha] with q hq
  rw [completion_self]
  exact fun hs e f => ⟨hs e f, hq e f⟩

end FPPCurvature
