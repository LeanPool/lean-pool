/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finiteness
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Ordinary values of full walks and of walks constrained to pass through a cut. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem equal_levelMin_ne_bot_of_lexOptimal {μ : PtNorm 1} {t : ℝ} {L : ℕ}
    {pr : LayerProblem} {J : Cls} {ω : RSample} {W : FullWalk L pr.m}
    (hW : IsLexOptimal μ t L pr J ω W) :
    levelMin μ t L pr J (primaryField ω) ≠ ⊥ := by
  classical
  rw [← hW.1, fullValue, arrival]
  dsimp only
  split
  · rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  · rw [EReal.top_add_coe, EReal.top_add_coe]
    exact top_ne_bot

theorem equal_levelMin_eq_iInf_fullValue (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (J : Cls) (ω : Config 1)
    (hbot : levelMin μ t L pr J ω ≠ ⊥) :
    levelMin μ t L pr J ω = ⨅ W : FullWalk L pr.m, fullValue μ t L pr J ω W := by
  have hh (y : ℤ) := continuation_ne_bot_of_levelMin_ne_bot μ t L pr J ω hbot 0 y
  unfold levelMin
  have hterm (y : ℤ) :
      arrival μ t L pr J ω 0 y + continuation μ t L pr ω 0 y =
        ⨅ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
          (_ : IsLayeredWalk L 0 pr.m p),
          arrival μ t L pr J ω 0 y + (kernelCost μ t ω p : EReal) +
            ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal) := by
    let F (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L pr.m w))
        (_ : IsLayeredWalk L 0 pr.m p) : EReal :=
      (kernelCost μ t ω p : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * w) : ℝ) : EReal)
    let A := arrival μ t L pr J ω 0 y
    have hA : A ≠ ⊥ := options_arrival_ne_bot μ t L pr J ω 0 y
    have hC : (⨅ w, ⨅ p, ⨅ hp, F w p hp) ≠ ⊥ :=
      (continuation_eq_iInf_layeredWalk μ t L pr ω 0 (Nat.zero_le _) y).symm ▸ hh y
    rw [add_comm, continuation_eq_iInf_layeredWalk μ t L pr ω 0 (Nat.zero_le _) y]
    change (⨅ w, ⨅ p, ⨅ hp, F w p hp) + A = _
    rw [options_iInf_add _ _ (fun h => (hA h).elim) (fun _ => hC)]
    refine iInf_congr fun w => ?_
    have hw := ne_bot_of_le_ne_bot hC (iInf_le (fun z => ⨅ p, ⨅ hp, F z p hp) w)
    rw [options_iInf_add _ _ (fun h => (hA h).elim) (fun _ => hw)]
    refine iInf_congr fun p => ?_
    by_cases hp : IsLayeredWalk L 0 pr.m p
    · simp only [iInf_pos hp, F, A]
      ac_rfl
    · simp only [iInf_neg hp, EReal.top_add_of_ne_bot hA]
  simp_rw [hterm]
  apply le_antisymm
  · exact le_iInf fun W => iInf_le_of_le W.y₀ (iInf_le_of_le W.y₁
      (iInf_le_of_le W.walk (iInf_le _ W.layered)))
  · exact le_iInf fun y => le_iInf fun w => le_iInf fun p => le_iInf fun hp =>
      iInf_le (fun W => fullValue μ t L pr J ω W) ⟨y, w, p, hp⟩

private theorem equal_exists_fullWalk (L m : ℕ) (y : ℤ) :
    ∃ W : FullWalk L m, W.y₀ = y := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have he : cutSite 0 0 y = cutSite 0 m y := by simp only [cutSite, Nat.cast_zero, mul_zero]
    let p : (latticeGraph 1).Walk (cutSite 0 0 y) (cutSite 0 m y) := Walk.nil.copy rfl he
    have hp : IsLayeredWalk 0 0 m p := by simp [IsLayeredWalk, p]
    exact ⟨⟨y, y, p, hp⟩, rfl⟩
  · let ω : Config 1 := fun _ => 0
    obtain ⟨p, _, _, h⟩ := exists_layeredProfile_le_horizontal_cost (m := m) hL 0 y
    have hh : layeredProfile L m 0 ω y < ⊤ :=
      (h ω).trans_lt (EReal.coe_lt_top _)
    rw [layeredProfile] at hh
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hh
    have ht : layeredTime L 0 m ω y w < ⊤ := by
      by_contra! htop
      rw [top_unique htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hw
      exact lt_irrefl _ hw
    rw [layeredTime] at ht
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp ht
    obtain ⟨hq, _⟩ := iInf_lt_iff.mp hq
    exact ⟨⟨y, w, q, hq⟩, rfl⟩

theorem equal_levelMin_ne_top (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (hgrp : (pr.grp J).Nonempty)
    (hbot : levelMin μ t L pr J ω ≠ ⊥) :
    levelMin μ t L pr J ω ≠ ⊤ := by
  classical
  obtain ⟨y, hy⟩ := hgrp
  obtain ⟨W, hW⟩ := equal_exists_fullWalk L pr.m y
  rw [equal_levelMin_eq_iInf_fullValue μ t L pr J ω hbot]
  apply ne_top_of_le_ne_top _ (iInf_le _ W)
  simp only [fullValue, arrival, hW, ite_eq_left hy, ← EReal.coe_add]
  exact EReal.coe_ne_top _

theorem equal_levelMin_eq_cut (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (hbot : levelMin μ t L pr J ω ≠ ⊥) (c : ℕ) (hc : c ≤ pr.m) :
    levelMin μ t L pr J ω =
      ⨅ y : ℤ, arrival μ t L pr J ω c y + continuation μ t L pr ω c y := by
  let P (y : ℤ) (p : (x : ℤ) × OptionsLayerWalk L 0 c x y) :=
    arrival μ t L pr J ω 0 p.1 + (kernelCost μ t ω p.2.val : EReal)
  let Q (y : ℤ) (q : (w : ℤ) × OptionsLayerWalk L c pr.m y w) :=
    (kernelCost μ t ω q.2.val : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * q.1) : ℝ) : EReal)
  have hP (y : ℤ) : arrival μ t L pr J ω c y = ⨅ p, P y p := by
    rw [arrival_eq_iInf_layeredWalk, iInf_sigma]
    exact iInf_congr fun _ => (options_walk_iInf _).symm
  have hQ (y : ℤ) : continuation μ t L pr ω c y = ⨅ q, Q y q := by
    rw [continuation_eq_iInf_layeredWalk μ t L pr ω c hc, iInf_sigma]
    exact iInf_congr fun _ => (options_walk_iInf _).symm
  have hsum (y : ℤ) :
      arrival μ t L pr J ω c y + continuation μ t L pr ω c y =
        ⨅ p, ⨅ q, P y p + Q y q := by
    rw [hP, hQ, options_add_iInf_of_ne_bot]
    · rw [← hP]
      exact options_arrival_ne_bot μ t L pr J ω c y
    · rw [← hQ]
      exact continuation_ne_bot_of_levelMin_ne_bot μ t L pr J ω hbot c y
  rw [equal_levelMin_eq_iInf_fullValue μ t L pr J ω hbot]
  simp_rw [hsum]
  have hc₀ : (0 : ℤ) ≤ c := Int.natCast_nonneg _
  have hcm : (c : ℤ) ≤ pr.m := by exact_mod_cast hc
  apply le_antisymm
  · refine le_iInf fun y => le_iInf fun ⟨x, p⟩ => le_iInf fun ⟨w, q⟩ => ?_
    let W : FullWalk L pr.m := ⟨x, w, p.val.append q.val, p.property.append hc₀ hcm q.property⟩
    simpa only [W, fullValue, P, Q, options_kernelCost_append, EReal.coe_add, add_assoc]
      using iInf_le (fun W => fullValue μ t L pr J ω W) W
  · refine le_iInf fun W => ?_
    obtain ⟨y, p, q, h⟩ := options_layerWalk_split hc₀ hcm ⟨W.walk, W.layered⟩
    refine (iInf_le _ y).trans ((iInf₂_le ⟨W.y₀, p⟩ ⟨W.y₁, q⟩).trans_eq ?_)
    change W.walk = p.val.append q.val at h
    simp only [fullValue, P, Q, h, options_kernelCost_append, EReal.coe_add, add_assoc]

theorem equal_arrival_ne_top (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (pr : LayerProblem) (J : Cls) (ω : Config 1) (hgrp : (pr.grp J).Nonempty)
    {c : ℕ} (hc : 1 ≤ c) (y : ℤ) :
    arrival μ t L pr J ω c y ≠ ⊤ := by
  classical
  obtain ⟨x, hx⟩ := hgrp
  have ht := layeredTime_lt_top hL (show (0 : ℤ) < c by omega) ω x y
  rw [layeredTime] at ht
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp ht
  obtain ⟨hp, _⟩ := iInf_lt_iff.mp hp
  rw [arrival_eq_iInf_layeredWalk]
  apply ne_top_of_le_ne_top _ (iInf_le_of_le x (iInf₂_le p hp))
  simp only [arrival, ite_eq_left hx, ← EReal.coe_add]
  exact EReal.coe_ne_top _

theorem equal_continuation_ne_top (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (pr : LayerProblem) (ω : Config 1) {c : ℕ} (hc : c ≤ pr.m) (y : ℤ) :
    continuation μ t L pr ω c y ≠ ⊤ := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [continuation, Nat.sub_self, contFromEnd]
    exact EReal.coe_ne_top _
  have ht := layeredTime_lt_top hL (show (c : ℤ) < pr.m by omega) ω y y
  rw [layeredTime] at ht
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp ht
  obtain ⟨hp, _⟩ := iInf_lt_iff.mp hp
  rw [continuation_eq_iInf_layeredWalk μ t L pr ω c hc.le]
  apply ne_top_of_le_ne_top _ (iInf_le_of_le y (iInf₂_le p hp))
  rw [← EReal.coe_add]
  exact EReal.coe_ne_top _

theorem equal_siteCell_add_iff (d : ℕ) (j j' z : ℤ) :
    z + (j' - j) * d ∈ siteCell d j' ↔ z ∈ siteCell d j := by
  simp only [siteCell, Finset.mem_Ico]
  rw [sub_mul, add_mul, add_mul]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

end FPPCurvature
