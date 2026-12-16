/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
public import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Confinement
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexSplit
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks

/-! Ordinary options and the cost of concatenating attained arrays at a window (pl:4869–4876). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Convert an ordinary full walk to an option and retain its exact decomposition into darts. -/
theorem splice_exists_ordinary_option_with_darts {L d : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) {i : ℕ} (hi : i < pr.m)
    (P : FullWalk L pr.m) :
    ∃ W : OptionWalk L d pr.m i ⟨none, false, false⟩,
      optionValue μ t L d pr J ω aux W = fullValue μ t L pr J ω P ∧
      (∀ c : ℕ, c ≤ pr.m → W.cutHeight c = walkCutHeight L c P.walk) ∧
      W.y₀ = P.y₀ ∧ P.walk.darts = (W.pre.darts ++ W.mid.darts) ++ W.post.darts := by
  have hi₀ : (0 : ℤ) ≤ i := Int.natCast_nonneg _
  have hii : (i : ℤ) ≤ i + 1 := by omega
  have him : (i : ℤ) + 1 ≤ pr.m := by omega
  obtain ⟨p, q, r, hP, hp, hq, hr⟩ := compact_two_cut_split hL hi₀ hii him P.walk P.layered
  let y := walkCutHeight L i P.walk
  let w := walkCutHeight L ((i : ℤ) + 1) P.walk
  have he (z : ℤ) : z = z - boolShift d false := (sub_zero z).symm
  let W : OptionWalk L d pr.m i ⟨none, false, false⟩ :=
    { y₀ := P.y₀
      y₁ := y
      y₂ := w
      y₃ := P.y₁
      pre := p
      mid := q.copy (congrArg (cutSite L i) (he y)) rfl
      post := r.copy (congrArg (cutSite L ((i : ℤ) + 1)) (he w)) rfl
      pre_layered := hp
      mid_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using hq
      post_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using hr }
  have hcopy {u v u' v' : Vertex 1} (s : (latticeGraph 1).Walk u v)
      (hu : u = u') (hv : v = v') :
      kernelCost μ t ω (s.copy hu hv) = kernelCost μ t ω s := by
    subst u' v'
    rw [Walk.copy_rfl_rfl]
  refine ⟨W, ?_, ?_, rfl, ?_⟩
  · simp only [optionValue, W, OptionKind.field, hcopy, fullValue, hP,
      options_kernelCost_append, EReal.coe_add, add_assoc]
  · intro c hc
    by_cases hci : c ≤ i
    · rw [OptionWalk.cutHeight, ite_eq_left hci, hP, ← Walk.append_assoc]
      exact (equal_cutHeight_append_left hL (Int.natCast_nonneg _) (by omega) (hii.trans him)
        p (q.append r) hp (hq.append hii him hr)).symm
    · rw [OptionWalk.cutHeight, ite_eq_right hci, hP]
      change walkCutHeight L c (r.copy (congrArg (cutSite L ((i : ℤ) + 1)) (he w)) rfl) = _
      rw [equal_cutHeight_append_right hL (hi₀.trans hii) (by omega) (by omega)
        _ _ (hp.append hi₀ hii hq) hr]
      rw [walkCutHeight, Walk.darts_copy, Walk.getVert_copy]
      rfl
  · rw [congrArg Walk.darts hP]
    simp only [W, Walk.darts_append, Walk.darts_copy]

/-- Regard an ordinary full walk as an option with neither displacement nor modification. -/
theorem splice_exists_ordinary_option {L d : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω aux : Config 1) {i : ℕ} (hi : i < pr.m)
    (P : FullWalk L pr.m) :
    ∃ W : OptionWalk L d pr.m i ⟨none, false, false⟩,
      optionValue μ t L d pr J ω aux W = fullValue μ t L pr J ω P ∧
      (∀ c : ℕ, c ≤ pr.m → W.cutHeight c = walkCutHeight L c P.walk) ∧
      W.y₀ = P.y₀ := by
  obtain ⟨W, hcost, hheight, hstart, _⟩ :=
    splice_exists_ordinary_option_with_darts (d := d) hL μ t pr J ω aux hi P
  exact ⟨W, hcost, hheight, hstart⟩

/-- The window arrays attained by the two pieces add to the value of their concatenation. -/
theorem splice_full_value_at_window {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J : Cls) (ω : RSample) (hA : ArraysAttained μ t L pr ω)
    {c : ℕ} (hc₁ : 1 ≤ c) (hc₂ : c ≤ pr.m) (y : ℤ) :
    ∃ (a b : ℝ) (y₀ y₁ : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
      (q : (latticeGraph 1).Walk (cutSite L c y) (cutSite L pr.m y₁))
      (hp : IsLayeredWalk L 0 c p) (hq : IsLayeredWalk L c pr.m q),
      arrival μ t L pr J (primaryField ω) c y = (a : EReal) ∧
      continuation μ t L pr (primaryField ω) c y = (b : EReal) ∧
      secArrival μ t L pr J ω c y = ((walkCost (secondaryField ω) p : ℝ) : EReal) ∧
      secContinuation μ t L pr ω c y = ((walkCost (secondaryField ω) q : ℝ) : EReal) ∧
      fullValue μ t L pr J (primaryField ω)
        ⟨y₀, y₁, p.append q, IsLayeredWalk.append (Int.natCast_nonneg c) (by omega) hp hq⟩ =
          ((a + b : ℝ) : EReal) ∧
      walkCutHeight L c (p.append q) = y := by
  obtain ⟨a, y₀, p, ha, hp, hap, hsp⟩ := hA.1 J c hc₁ hc₂ y
  obtain ⟨b, y₁, q, hb, hq, hbq, hsq⟩ := hA.2 c hc₂ y
  refine ⟨a, b, y₀, y₁, p, q, hp, hq, ha, hb, hsp, hsq, ?_, ?_⟩
  · rw [equal_fullValue_append μ t L pr J _ hc₂ p q hp hq, hap, hbq, EReal.coe_add]
  · exact walkCutHeight_eq_of_append hL _ _ hp hq

end FPPCurvature
