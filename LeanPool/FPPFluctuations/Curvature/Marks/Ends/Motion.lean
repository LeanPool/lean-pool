/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.WalkValue
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Free-terminal slack and motion at transition cuts. -/

public section

open SimpleGraph

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A class slack bound implies the same free-terminal slack when the competitor starts at the
chosen walk's actual start and the reduced cost uses the problem tilt. -/
theorem ends_reducedCost_le_of_fullValue_le (μ : PtNorm 1) (t tq : ℝ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) {L : ℕ} (W V : FullWalk L pr.m) (hy : W.y₀ = V.y₀)
    (hstart : W.y₀ ∈ pr.grp J) (hq : deriv (slopeCost μ) tq = pr.q) (b : ℝ)
    (hW : fullValue μ t L pr J ω W ≤ levelMin μ t L pr J ω + (b : EReal)) :
    reducedCost μ tq (deriv (slopeCost μ) tq) ω W.walk ≤
      reducedCost μ tq (deriv (slopeCost μ) tq) ω V.walk + b := by
  classical
  have h := hW.trans (add_le_add_left (ends_levelMin_le_fullValue μ t pr J ω V) (b : EReal))
  have hstart' : V.y₀ ∈ pr.grp J := hy ▸ hstart
  simp only [ends_fullValue_eq, ite_eq_left hstart', ← EReal.coe_add,
    EReal.coe_le_coe_iff, hy] at h
  have he (V : FullWalk L pr.m) :
      reducedCost μ tq (deriv (slopeCost μ) tq) ω V.walk =
        (walkCost ω V.walk : ℝ) - pr.q * ((V.y₁ : ℝ) - V.y₀) -
          (pr.m * (L : ℝ) * (slopeCost μ tq - pr.q * tq)) := by
    simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub, hq]
    ring
  rw [he W, he V]
  simp only [hy]
  linarith only [h]

private theorem ends_transition_idx_append {L : ℕ} {a b c : ℤ} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L a c p) (hq : IsLayeredWalk L c b q) :
    (p.append q).darts.findIdx (fun d => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)) = p.length :=
    by
  let f (d : (latticeGraph 1).Dart) := decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have hpre : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd => decide_eq_false (not_le_of_gt (hp.1 d hd).2.2)
  have hpost : q.darts.findIdx f = 0 := by
    cases he : q.darts with
    | nil => rfl
    | cons d ds =>
      have hd : d ∈ q.darts := by rw [he]; exact List.mem_cons_self
      rw [List.findIdx_cons]
      simp only [f, decide_eq_true (hq.1 d hd).2.1, ite_true]
  change (p.append q).darts.findIdx f = p.length
  rw [Walk.darts_append, List.findIdx_append, hpre, hpost]
  simp only [lt_irrefl, ite_false, Nat.zero_add, Walk.length_darts]

private theorem ends_transition_idx_mono {L : ℕ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a b : ℤ} (hab : a ≤ b) :
    p.darts.findIdx (fun d => decide (a ≤ layerOf L ⟨d.edge, d.edge_mem⟩)) ≤
      p.darts.findIdx (fun d => decide (b ≤ layerOf L ⟨d.edge, d.edge_mem⟩)) := by
  apply List.findIdx_le_findIdx
  intro d _ hd
  exact decide_eq_true (hab.trans (of_decide_eq_true hd))

private theorem ends_transition_getVert {L : ℕ} (hL : 1 ≤ L) {i j c a b : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j b))
    (hp : IsLayeredWalk L i j p) (hic : i ≤ c) (hcj : c ≤ j) :
    p.getVert (p.darts.findIdx (fun d => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩))) =
      cutSite L c (walkCutHeight L c p) := by
  obtain ⟨q, r, h, hq, hr⟩ := exists_append_walkCutHeight hL hic hcj p hp
  conv_lhs => rw [h, ends_transition_idx_append q r hq hr, Walk.getVert_append',
    ite_eq_left le_rfl, Walk.getVert_length]

/-- Restrict the motion estimate for vertex indices to a pair of ordered cuts. -/
theorem ends_motion_at_ordered_cuts {L : ℕ} (hL : 1 ≤ L) {m : ℕ}
    (μ : PtNorm 1) (t : ℝ) (W : FullWalk L m) (H : ℝ)
    (hmotion : ∀ i j : ℕ, i ≤ j → j ≤ W.walk.length →
      (W.walk.getVert i).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      (W.walk.getVert j).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      (L : ℝ) ≤ ((W.walk.getVert j).1 - (W.walk.getVert i).1 : ℤ) →
        |lineOffset t 0 (W.walk.getVert j - W.walk.getVert i)| ≤
          H * scaleW μ (((W.walk.getVert j).1 - (W.walk.getVert i).1 : ℤ) : ℝ) t)
    {i j : ℤ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ m) :
    |lineOffset t 0 (cutSite L j (walkCutHeight L j W.walk) -
        cutSite L i (walkCutHeight L i W.walk))| ≤ H * scaleW μ (((j - i) * L : ℤ) : ℝ) t := by
  let idx (c : ℤ) := W.walk.darts.findIdx fun d => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have hi' := ends_transition_getVert hL W.walk W.layered hi (hij.le.trans hj)
  have hj' := ends_transition_getVert hL W.walk W.layered (hi.trans hij.le) hj
  change W.walk.getVert (idx i) = _ at hi'
  change W.walk.getVert (idx j) = _ at hj'
  have hind := ends_transition_idx_mono (L := L) W.walk hij.le
  have hlen : idx j ≤ W.walk.length := by simpa only [← Walk.length_darts] using
  (List.findIdx_le_length (xs := W.walk.darts) (p := fun d => decide (j ≤ layerOf L ⟨d.edge,
  d.edge_mem⟩)))
  have hdist : (L : ℝ) ≤ (((j - i) * L : ℤ) : ℝ) := by
    exact_mod_cast (show (L : ℤ) ≤ (j - i) * L from
      (one_mul (L : ℤ)).symm.trans_le (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg
      L)))
  have he (c y : ℤ) : (cutSite L c y).1 = c * L := rfl
  specialize hmotion (idx i) (idx j) hind hlen
  rw [hi', hj', he, he, ← sub_mul] at hmotion
  exact hmotion ⟨i, rfl⟩ ⟨j, rfl⟩ hdist

/-- Change a cut displacement bound from the tilted chart to the original chart. -/
theorem ends_motion_change_slope (μ : PtNorm 1) {n s t tq K H : ℝ}
    (hs : 0 < s) (hsn : s ≤ n) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hscale : scaleR μ n t ≤ Real.sqrt (n / s) * scaleR μ s t)
    (hRn : 0 ≤ scaleR μ n t) (hRtq : 0 ≤ scaleR μ s tq)
    (hcompare : scaleR μ s tq ≤ K * scaleR μ s t)
    (hslope : |tq - t| ≤ K * scaleU μ n t) (z : Vertex 1) (hz : |(z.1 : ℝ)| = s)
    (hmove : |lineOffset tq 0 z| ≤ H * scaleW μ s tq) :
    |lineOffset t 0 z| ≤ (H * K^2 + K) * scaleW μ s t := by
  have hn : 0 < n := hs.trans_le hsn
  have hU : s * scaleU μ n t ≤ scaleW μ s t := by
    have hsq := pow_le_pow_left₀ hRn hscale 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hn.le hs.le)] at hsq
    unfold scaleU scaleW
    calc
      s * (scaleR μ n t ^ 2 / n) = (scaleR μ n t ^ 2 * s) / n := by ring
      _ ≤ _ := (div_le_iff₀ hn).2 (by
        have h := mul_le_mul_of_nonneg_right hsq hs.le
        rw [mul_right_comm, div_mul_cancel₀ _ hs.ne', mul_comm n] at h
        exact h)
  have hwidth : scaleW μ s tq ≤ K^2 * scaleW μ s t := by
    have h := pow_le_pow_left₀ hRtq hcompare 2
    simpa only [scaleW, mul_pow] using h
  have he : lineOffset t 0 z = lineOffset tq 0 z + (tq - t) * (z.1 : ℝ) := by
    unfold lineOffset
    ring
  calc
    _ ≤ |lineOffset tq 0 z| + |tq - t| * s := by rw [he, ← hz, ← abs_mul]; exact abs_add_le _ _
    _ ≤ H * (K^2 * scaleW μ s t) + K * scaleW μ s t := by
      exact add_le_add (hmove.trans (mul_le_mul_of_nonneg_left hwidth hH))
        ((mul_le_mul_of_nonneg_right hslope hs.le).trans (by
          rw [mul_assoc, mul_comm (scaleU μ n t) s]
          exact mul_le_mul_of_nonneg_left hU hK))
    _ = _ := by ring

/-- The transition cut at the entrance has the actual start height. -/
theorem ends_walkCutHeight_start {L m : ℕ} (W : FullWalk L m) :
    walkCutHeight L 0 W.walk = W.y₀ := by
  let f (d : (latticeGraph 1).Dart) := decide ((0 : ℤ) ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have he : W.walk.darts.findIdx f = 0 := by
    cases hd : W.walk.darts with
    | nil => rfl
    | cons d ds =>
      have hm : d ∈ W.walk.darts := by rw [hd]; exact List.mem_cons_self
      rw [List.findIdx_cons]
      simp only [f, decide_eq_true (W.layered.1 d hm).2.1, ite_true]
  change ((W.walk.getVert (W.walk.darts.findIdx f)).2 0) = W.y₀
  rw [he, Walk.getVert_zero]
  rfl

end FPPCurvature
