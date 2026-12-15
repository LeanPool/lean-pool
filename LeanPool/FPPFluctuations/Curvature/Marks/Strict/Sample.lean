/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Cut
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Localization
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.LagFinish
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.NearMinimum
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Reroute
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Monotone
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Linarith

/-! Samplewise deduction of m:strict from the option, continuation, and layer bounds. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An option price is either real or `⊤`, because its only extended-real term is the start price.
-/
theorem strict_optionValue_ne_bot {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ) :
    optionValue μ t L d pr J ω aux W ≠ ⊥ := by
  have ha : arrival μ t L pr J ω 0 W.y₀ ≠ ⊥ := by
    classical
    simp only [arrival]
    split
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  apply ne_of_gt
  unfold optionValue
  exact EReal.bot_lt_add_iff.mpr ⟨EReal.bot_lt_add_iff.mpr ⟨EReal.bot_lt_add_iff.mpr
    ⟨EReal.bot_lt_add_iff.mpr ⟨bot_lt_iff_ne_bot.mpr ha, EReal.bot_lt_coe _⟩,
      EReal.bot_lt_coe _⟩, EReal.bot_lt_coe _⟩, EReal.bot_lt_coe _⟩

/-- The subthreshold localized option can be rerouted through either strict label.
All quantitative hypotheses concern the constituent one-layer or option estimates. -/
theorem strict_labels_on_sample {μ : PtNorm 1}
    {t R R₂ E B E₀ E₁ E₂ Efin V vp vm u : ℝ} {L d n i : ℕ}
    {pr : LayerProblem} {ω : RSample} {b : ℝ} (hi : i < pr.m)
    (hL : 2 ≤ L) (hn : 1 ≤ n) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hscale : 2 * R + 1 ≤ (n : ℝ) ^ 2)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w)
    (hstrict : ∀ y : ℤ, arrival μ t L pr .A (primaryField ω) i y ≠
      arrival μ t L pr .B (primaryField ω) i y + (b : EReal))
    (hstrict' : ∀ w : ℤ, arrival μ t L pr .A (primaryField ω) (i + 1) w ≠
      arrival μ t L pr .B (primaryField ω) (i + 1) w + (b : EReal))
    (hpv : vPlus μ t L d pr ω i b = (vp : EReal))
    (hmv : vMinus μ t L d n pr ω i b = (vm : EReal))
    (hdiff : vp ≠ vm) (hpu : vp < u) (hmu : vm < u)
    (hV : lagMin μ t L pr (primaryField ω) b = (V : EReal))
    (hB : u + E ≤ V + B) (hbudget : u - V + E₀ + E₁ + 4 * E₂ ≤ Efin)
    (hA : ∀ (J : Cls) (c : ℕ), 1 ≤ c → c ≤ pr.m → ∀ y : ℤ,
      arrival μ t L pr J (primaryField ω) c y ≠ ⊥ ∧ arrival μ t L pr J (primaryField ω) c y ≠ ⊤)
    (hH : ∀ c : ℕ, c ≤ pr.m → ∀ w : ℤ,
      continuation μ t L pr (primaryField ω) c w ≠ ⊥ ∧
        continuation μ t L pr (primaryField ω) c w ≠ ⊤)
    (hlevel : ∀ (J : Cls) (c : ℕ), c ≤ pr.m → levelMin μ t L pr J (primaryField ω) =
      ⨅ y : ℤ, arrival μ t L pr J (primaryField ω) c y +
        continuation μ t L pr (primaryField ω) c y)
    (hmin : ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible n → ∃ v M : ℝ,
      (⨅ (y : ℤ) (w : ℤ), optionMin μ t L d pr J (primaryField ω) (auxField ω) i κ y w) =
        (v : EReal) ∧ levelMin μ t L pr J (primaryField ω) = (M : EReal) ∧ |v - M| ≤ E₀)
    (hshift : ∀ w : ℤ, |(w : ℝ)| ≤ (n : ℝ) ^ 2 →
      continuation μ t L pr (primaryField ω) (i + 1) (w + d) ≤
        continuation μ t L pr (primaryField ω) (i + 1) w + (E : EReal))
    (hrepair : ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible n →
      ∀ W : OptionWalk L d pr.m i κ,
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W ≤
        levelMin μ t L pr J (primaryField ω) + (B : EReal) →
      |(W.y₁ : ℝ)| ≤ (n : ℝ) ^ 2 ∧ |(W.y₂ : ℝ)| ≤ (n : ℝ) ^ 2 ∧
      (∀ x ∈ W.mid.support, |lineOffset t 0 (x - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R) ∧
      ∃ p : (latticeGraph 1).Walk (cutSite L i W.y₁)
          (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)),
        IsLayeredWalk L i (i + 1) p ∧
          arrival μ t L pr J (primaryField ω) 0 W.y₀ +
            ((kernelCost μ t (primaryField ω) W.pre + kernelCost μ t (primaryField ω) p +
              kernelCost μ t (primaryField ω) W.post -
              (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) ≤
            levelMin μ t L pr J (primaryField ω) + (E₁ : EReal))
    (hcontrol : ∀ c : ℕ, c < pr.m → ∀ (J : Cls) (U : OptionWalk L d pr.m c ⟨none, false, false⟩),
      optionValue μ t L d pr J (primaryField ω) (auxField ω) U ≤
        levelMin μ t L pr J (primaryField ω) + (E₁ : EReal) →
        |(U.y₁ : ℝ)| ≤ (n : ℝ) ^ 2 ∧ |(U.y₂ : ℝ) - U.y₁ - t * L| ≤ R₂)
    (hkernel : ∀ c : ℕ, c < pr.m → ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * (n : ℝ) ^ 2 →
      |(w : ℝ) - y - t * L| ≤ R₂ + (2 * R + 2) →
      ((-E₂ : ℝ) : EReal) ≤ layerKernel μ t L c (primaryField ω) y w ∧
        layerKernel μ t L c (primaryField ω) y w ≤ (E₂ : EReal)) :
    1 ≤ i ∧ ∃ z : ℤ, cutoff μ t L pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
      |(z : ℝ)| ≤ 2 * (n : ℝ) ^ 2 ∧ |b - levelGap μ t L pr (primaryField ω)| ≤ Efin ∧
      arrival μ t L pr .A (primaryField ω) i z + continuation μ t L pr (primaryField ω) i z ≤
        levelMin μ t L pr .A (primaryField ω) + (Efin : EReal) ∧
      arrival μ t L pr .B (primaryField ω) i (z + 1) +
        continuation μ t L pr (primaryField ω) i (z + 1) ≤
          levelMin μ t L pr .B (primaryField ω) + (Efin : EReal) ∧
      ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z))
        (πB : (latticeGraph 1).Walk (cutSite L 0 a') (cutSite L i (z + 1))),
        IsLayeredWalk L 0 i πA → IsLayeredWalk L 0 i πB →
        arrival μ t L pr .A (primaryField ω) 0 a + (kernelCost μ t (primaryField ω) πA : EReal) =
          arrival μ t L pr .A (primaryField ω) i z →
        arrival μ t L pr .B (primaryField ω) 0 a' + (kernelCost μ t (primaryField ω) πB : EReal) =
          arrival μ t L pr .B (primaryField ω) i (z + 1) →
        ∀ e ∈ πA.edges, e ∉ πB.edges := by
  have hip := strict_cut_pos hstrict
  have hlabel := labelOne_iff_le_cutoff μ t L hL pr hsp (primaryField ω) i hip
    (fun J => hA J i hip hi.le) b
  have hval {J κ} (W : OptionWalk L d pr.m i κ) (v : ℝ)
      (hv : optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal))
      (h : v + strictCharge b J < u + E) :
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W ≤
        levelMin μ t L pr J (primaryField ω) + (B : EReal) := by
    have hle : lagMin μ t L pr (primaryField ω) b ≤
        levelMin μ t L pr J (primaryField ω) + (strictCharge b J : EReal) := by
      cases J with
      | A => simpa only [strictCharge, EReal.coe_zero, add_zero, lagMin] using
          (min_le_left (levelMin μ t L pr .A (primaryField ω))
            (levelMin μ t L pr .B (primaryField ω) + (b : EReal)))
      | B => exact min_le_right ..
    have hl := EReal.coe_le_coe_iff.mpr (h.le.trans hB)
    rw [EReal.coe_add, EReal.coe_add, hv.symm, ← hV] at hl
    apply (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
    exact hl.trans (by rw [add_right_comm]; exact add_le_add hle le_rfl)
  obtain ⟨z, hcut, hz, J, κ, W, v, hadm, hv, hvu, hnear⟩ :=
    strict_exists_localized_option hi hip hn hR hE hscale hlabel hstrict' hpv hmv hdiff hpu hmu
      (hH (i + 1) (by omega)) hshift
      (fun J κ hk W v hv h =>
        let hh := hrepair J κ hk W (hval W v hv h)
        ⟨hh.1, hh.2.1, hh.2.2.1⟩)
  obtain ⟨vmin, M, hvmin, hM, hminerr⟩ := hmin J κ hadm
  have hminv : vmin ≤ v := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hvmin, ← hv]
    exact (iInf_le_of_le W.y₁ (iInf_le _ W.y₂)).trans
      (strict_optionMin_le_optionValue hi W (hH (i + 1) (by omega) _).1)
  have hMv : M ≤ v + E₀ := by linarith only [hminv, (abs_le.mp hminerr).1]
  obtain ⟨p, hp, hpv⟩ := (hrepair J κ hadm W
    (hval W v hv (hvu.trans_le (le_add_of_nonneg_right hE)))).2.2.2
  obtain ⟨U, hUy, hUval⟩ := strict_exists_repaired_ordinary_option J W p hp
  have hU : optionValue μ t L d pr J (primaryField ω) (auxField ω) U ≤ ((M + E₁ : ℝ) : EReal) := by
    rw [hUval, EReal.coe_add, ← hM]
    exact hpv
  have hFin (J' : Cls) : ∃ m : ℝ, levelMin μ t L pr J' (primaryField ω) = (m : EReal) := by
    obtain ⟨_, m, _, hm, _⟩ := hmin J' κ hadm
    exact ⟨m, hm⟩
  obtain ⟨MA, hMA⟩ := hFin .A
  obtain ⟨MB, hMB⟩ := hFin .B
  have hzA : LabelOne μ t L pr (primaryField ω) i b z := (hlabel z).mpr (hcut ▸ le_rfl)
  have hzB : ¬LabelOne μ t L pr (primaryField ω) i b (z + 1) := by
    intro hb
    have hh := (hlabel _).mp hb
    rw [hcut, EReal.coe_le_coe_iff] at hh
    push_cast at hh
    linarith only [hh]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hip
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR₂ : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hnR
  have hUnear : |(U.y₁ : ℝ) - z| ≤ (2 * R + 2) - 1 := by rw [hUy]; linarith only [hnear]
  have hcost : M + E₁ + strictCharge b J ≤ V + (u - V + E₀ + E₁) := by
    linarith only [hMv, hvu]
  have ⟨hleft, hright⟩ := strict_competitors_of_repaired J hi U hUnear
    (show |(z : ℝ)| ≤ 3 * (n : ℝ) ^ 2 - 1 by linarith only [hz, hnR₂])
    hzA hzB hV hU hcost hbudget
    (fun c hc U h => by
      rw [EReal.coe_add, ← hM] at h
      obtain ⟨hy, hmove⟩ := hcontrol c hc J U h
      exact ⟨hy.trans (by nlinarith only [hnR₂]), hmove⟩) hkernel
  exact ⟨hip, z, hcut, hz, strict_lag_and_disjoint_of_competitors hip hcut hlabel
    (fun J => hA J _ hip hi.le) hMA hMB (fun J => hlevel J _ hi.le) hleft hright⟩

end FPPCurvature
