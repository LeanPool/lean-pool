/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Charges
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.ChargedValues
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Threshold
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.Monotone
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations

/-! Transfer of the near-level comparisons and the two restricted displaced minima. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter Set
open scoped Interval

private theorem equal_cutoff_iff_adjacent (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (pr : LayerProblem) (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w)
    (ω : RSample) {i : ℕ} (hi : 1 ≤ i) (b : ℝ) (z : ℤ) :
    cutoff μ t L pr (primaryField ω) i b = ((z : ℝ) : EReal) ↔
      equalLabelBit μ t L pr ω i b z = true ∧
        equalLabelBit μ t L pr ω i b (z + 1) ≠ true := by
  classical
  have hb (y : ℤ) : equalLabelBit μ t L pr ω i b y = true ↔
      ((y : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b := by
    rw [equalLabelBit, decide_eq_true_eq]
    exact labelOne_iff_le_cutoff μ t L hL pr hsp (primaryField ω) i hi
      (fun J y => ⟨options_arrival_ne_bot μ t L pr J (primaryField ω) i y,
        equal_arrival_ne_top μ t hL pr J (primaryField ω) (hgrp J) hi y⟩) b y
  simp only [ne_eq, hb]
  constructor
  · intro h
    rw [h]
    refine ⟨le_rfl, not_le_of_gt ?_⟩
    exact EReal.coe_lt_coe_iff.mpr (by exact_mod_cast (show z < z + 1 by omega))
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm _ hlo
    rw [cutoff, ite_eq_right (show ¬ i = 0 by omega)]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' := (hb y).mp (by simpa only [equalLabelBit, decide_eq_true_eq] using hy)
    have hlt : y < z + 1 := by
      by_contra! h
      exact hhi ((EReal.coe_le_coe_iff.mpr (by exact_mod_cast h)).trans hy')
    exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast (show y ≤ z by omega))

private theorem equal_truncCut_eq (n : ℕ) {z : ℤ} (hz : |(z : ℝ)| ≤ (n : ℝ) ^ 3) :
    truncCut n ((z : ℝ) : EReal) = ((z : ℝ) : EReal) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  simp only [truncCut, EReal.coe_lt_coe_iff, ite_eq_right (not_lt_of_ge h₁),
    ite_eq_right (not_lt_of_ge h₂)]

private theorem equal_lag_window_lt {V : EReal} {r x y : ℝ} (hV : V = (r : EReal))
    (hxy : x < y) : V + (x : EReal) < V + (y : EReal) := by
  rw [hV, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  exact add_lt_add_right hxy _

private theorem equal_real_charge_bound (M : Cls → ℝ) {v bL : ℝ} (hbL : 0 < bL)
    (hv : |v| ≤ bL) (J : Cls) :
    let b := M .A - M .B + v
    M J + equalClassCharge b J + bL ≤ min (M .A) (M .B + b) + 2 * bL := by
  intro b
  have hv₁ := (abs_le.mp hv).1
  have hv₂ := (abs_le.mp hv).2
  have hb : b = M .A - M .B + v := rfl
  cases J <;> dsimp only [equalClassCharge] <;>
    rw [← sub_le_iff_le_add, le_min_iff] <;> constructor <;> linarith only [hbL, hv₁, hv₂, hb]

private theorem equal_siteR_of_nearby_values (μ : PtNorm 1) (t : ℝ) (L d n : ℕ)
    (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (bL v b b' r shift : ℝ) (T : EReal)
    (hb : levelGap μ t L pr (primaryField ω) + v = b)
    (hb' : levelGap μ t L pr' (primaryField ω') + v = b')
    (hr : lagMin μ t L pr (primaryField ω) b = (r : EReal))
    (hr' : lagMin μ t L pr' (primaryField ω') b' = ((r + shift : ℝ) : EReal))
    (hTb : lagMin μ t L pr (primaryField ω) b + (bL : EReal) < T)
    (hstrict : ∀ y : ℤ, ∀ c ∈ [o.1, o.1 + 1],
      arrival μ t L pr .A (primaryField ω) c y ≠ arrival μ t L pr .B (primaryField ω) c y +
        ((levelGap μ t L pr (primaryField ω) + v : ℝ) : EReal))
    (hstrict' : ∀ y : ℤ, ∀ c ∈ [o'.1, o'.1 + 1],
      arrival μ t L pr' .A (primaryField ω') c y ≠ arrival μ t L pr' .B (primaryField ω') c y +
        ((levelGap μ t L pr' (primaryField ω') + v : ℝ) : EReal))
    (hNear : let s : ℤ := (o'.2 - o.2) * d
      ∀ J y, arrival μ t L pr J (primaryField ω) o.1 y +
          continuation μ t L pr (primaryField ω) o.1 y ≤
            levelMin μ t L pr J (primaryField ω) + (bL : EReal) ↔
        arrival μ t L pr' J (primaryField ω') o'.1 (y + s) +
          continuation μ t L pr' (primaryField ω') o'.1 (y + s) ≤
            levelMin μ t L pr' J (primaryField ω') + (bL : EReal))
    (hcut : let s : ℤ := (o'.2 - o.2) * d
      ∀ z : ℤ, arrival μ t L pr .A (primaryField ω) o.1 z +
            continuation μ t L pr (primaryField ω) o.1 z ≤
          levelMin μ t L pr .A (primaryField ω) + (bL : EReal) →
        arrival μ t L pr .B (primaryField ω) o.1 (z + 1) +
            continuation μ t L pr (primaryField ω) o.1 (z + 1) ≤
          levelMin μ t L pr .B (primaryField ω) + (bL : EReal) →
        (cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal) ↔
          cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal)))
    (hplus : let P := vPlus μ t L d pr ω o.1 b
      let P' := vPlus μ t L d pr' ω' o'.1 b' + ((-shift : ℝ) : EReal)
      P < T ∨ P' < T → P = P')
    (hminus : let s : ℤ := (o'.2 - o.2) * d
      let Q := vMinus μ t L d n pr ω o.1 b
      let Q' := vMinus μ t L d n pr' ω' o'.1 b' + ((-shift : ℝ) : EReal)
      ∀ z : ℤ, z ∈ siteCell d o.2 →
        cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal) →
        cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal) →
        Q < T ∨ Q' < T → Q = Q') :
    siteR μ t L d n pr' bL ω' o' v = siteR μ t L d n pr bL ω o v := by
  classical
  let M (J : Cls) := levelMin μ t L pr J (primaryField ω)
  let M' (J : Cls) := levelMin μ t L pr' J (primaryField ω')
  let s : ℤ := (o'.2 - o.2) * d
  let D (J : Cls) (y : ℤ) := arrival μ t L pr J (primaryField ω) o.1 y +
    continuation μ t L pr (primaryField ω) o.1 y
  let D' (J : Cls) (y : ℤ) := arrival μ t L pr' J (primaryField ω') o'.1 (y + s) +
    continuation μ t L pr' (primaryField ω') o'.1 (y + s)
  let P := vPlus μ t L d pr ω o.1 b
  let P' := vPlus μ t L d pr' ω' o'.1 b' + ((-shift : ℝ) : EReal)
  let Q := vMinus μ t L d n pr ω o.1 b
  let Q' := vMinus μ t L d n pr' ω' o'.1 b' + ((-shift : ℝ) : EReal)
  have hR : siteR μ t L d n pr bL ω o v =
      (if ContribOK μ t L d n pr bL ω o b then P.toReal - Q.toReal else 0) := by rw [siteR, hb]; rfl
  have hR' : siteR μ t L d n pr' bL ω' o' v =
      (if ContribOK μ t L d n pr' bL ω' o' b' then
        (vPlus μ t L d pr' ω' o'.1 b').toReal - (vMinus μ t L d n pr' ω' o'.1 b').toReal else 0) :=
          by
    rw [siteR, hb']
    rfl
  have compare (z : ℤ) (hz : z ∈ siteCell d o.2)
      (hc : cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal))
      (hc' : cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal))
      (h : (P < T ∨ P' < T) ∧ (Q < T ∨ Q' < T)) : P = P' ∧ Q = Q' :=
    ⟨hplus h.1, hminus z hz hc hc' h.2⟩
  have hx (x : ℝ) (h : |x - r| ≤ bL) : (x : EReal) < T := by
    apply lt_of_le_of_lt _ hTb
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [(abs_le.mp h).2]
  rw [hR, hR']
  by_cases hh : ContribOK μ t L d n pr bL ω o b
  · have hh₀ := hh
    obtain ⟨⟨z, hz, hc, _, _, h₁, h₂⟩, r₀, p, q, hr₀, hp, hq, hpB, hqB⟩ := hh
    have he : r₀ = r := EReal.coe_injective (hr₀.symm.trans hr)
    subst r₀
    have hc' := (hcut z h₁ h₂).mp hc
    have h₁' := (hNear .A z).mp h₁
    have h₂' := (hNear .B (z + 1)).mp h₂
    change P = (p : EReal) at hp
    change Q = (q : EReal) at hq
    have ⟨hp', hq'⟩ := compare z hz hc hc'
      ⟨Or.inl (hp.symm ▸ hx p hpB), Or.inl (hq.symm ▸ hx q hqB)⟩
    have hp'' : vPlus μ t L d pr' ω' o'.1 b' = ((p + shift : ℝ) : EReal) := by
      rw [EReal.coe_add, ← hp, hp']
      dsimp only [P']
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    have hq'' : vMinus μ t L d n pr' ω' o'.1 b' = ((q + shift : ℝ) : EReal) := by
      rw [EReal.coe_add, ← hq, hq']
      dsimp only [Q']
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    have hh' : ContribOK μ t L d n pr' bL ω' o' b' := by
      refine ⟨⟨z + s, (equal_siteCell_add_iff d o.2 o'.2 z).mpr hz, hc',
        fun y => ?_, fun y => ?_, h₁', ?_⟩,
      r + shift, p + shift, q + shift, hr', hp'', hq'', ?_, ?_⟩
      · simpa only [← hb'] using hstrict' y o'.1 (by simp only [List.mem_cons, true_or])
      · simpa only [← hb'] using hstrict' y (o'.1 + 1) (List.mem_cons_of_mem _ List.mem_cons_self)
      · simpa only [D', M', s,
          add_right_comm z 1 ((o'.2 - o.2) * d)] using h₂'
      · rwa [add_sub_add_right_eq_sub]
      · rwa [add_sub_add_right_eq_sub]
    rw [ite_eq_left hh₀, ite_eq_left hh', hp'', hq'', EReal.toReal_coe, EReal.toReal_coe,
      show P = (p : EReal) from hp, show Q = (q : EReal) from hq, EReal.toReal_coe,
        EReal.toReal_coe]
    exact add_sub_add_right_eq_sub ..
  · rw [ite_eq_right hh]
    apply ite_eq_right
    intro hh'
    obtain ⟨⟨z', hz', hc', _, _, h₁', h₂'⟩, r₀, p', q', hr₀, hp', hq', hpB, hqB⟩ := hh'
    have he : r₀ = r + shift := EReal.coe_injective (hr₀.symm.trans hr')
    subst r₀
    let z := z' - s
    have hzadd : z + s = z' := sub_add_cancel _ _
    have hz : z ∈ siteCell d o.2 := (equal_siteCell_add_iff d o.2 o'.2 z).mp (hzadd ▸ hz')
    have h₁ : D .A z ≤ M .A + (bL : EReal) := (hNear .A z).mpr (by
      change D' .A z ≤ M' .A + (bL : EReal)
      simpa only [D', M', hzadd] using h₁')
    have h₂ : D .B (z + 1) ≤ M .B + (bL : EReal) := (hNear .B (z + 1)).mpr (by
      change D' .B (z + 1) ≤ M' .B + (bL : EReal)
      simpa only [D', M', add_right_comm z 1 s, hzadd] using h₂')
    have hc'' : cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal) :=
      hzadd ▸ hc'
    have hc := (hcut z h₁ h₂).mpr hc''
    have hp : P' = ((p' - shift : ℝ) : EReal) := by dsimp only [P']; rw [hp', sub_eq_add_neg,
      EReal.coe_add]
    have hq : Q' = ((q' - shift : ℝ) : EReal) := by dsimp only [Q']; rw [hq', sub_eq_add_neg,
      EReal.coe_add]
    have hpB' : |p' - shift - r| ≤ bL := by rwa [sub_sub, add_comm (shift) r]
    have hqB' : |q' - shift - r| ≤ bL := by rwa [sub_sub, add_comm (shift) r]
    have ⟨heP, heQ⟩ := compare z hz hc hc''
      ⟨Or.inr (hp.symm ▸ hx _ hpB'), Or.inr (hq.symm ▸ hx _ hqB')⟩
    apply hh
    refine ⟨⟨z, hz, hc, fun y => ?_, fun y => ?_, h₁, h₂⟩, r, p' - shift, q' - shift,
      hr, heP.trans hp, heQ.trans hq, hpB', hqB'⟩
    · simpa only [← hb] using hstrict y o.1 (by simp only [List.mem_cons, true_or])
    · simpa only [← hb] using hstrict y (o.1 + 1) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem equal_siteR_at_lag_part1 (μ : PtNorm (1 : ℕ)) (t : ℝ) {L : ℕ} (hL : (2 : ℕ) ≤ L)
    (d n : ℕ) (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (bL : ℝ) (_hbL : (0 : ℝ) < bL)
    (ho : (1 : ℕ) ≤ o.1) (ho' : (1 : ℕ) ≤ o'.1) (hm : o.1 < pr.m) (hm' : o'.1 < pr'.m)
    (hgrp : ∀ (J : Cls), (pr.grp J).Nonempty) (hgrp' : ∀ (J : Cls), (pr'.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp Cls.A, ∀ w ∈ pr.grp Cls.B, y < w)
    (hsp' : ∀ y ∈ pr'.grp Cls.A, ∀ w ∈ pr'.grp Cls.B, y < w)
    (hcell : ∀ z ∈ siteCell d o.2, |(↑z : ℝ)| ≤ (↑n : ℝ) ^ (3 : ℕ))
    (hcell' : ∀ z ∈ siteCell d o'.2, |(↑z : ℝ)| ≤ (↑n : ℝ) ^ (3 : ℕ))
    (hbot : ∀ (J : Cls), levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (hbot' : ∀ (J : Cls), levelMin μ t L pr' J (primaryField ω') ≠ ⊥) (a : Cls → ℝ)
    (_hM : ∀ (J : Cls), levelMin μ t L pr' J (primaryField ω') = levelMin μ t L pr J (primaryField
        ω) + (↑(a J) : EReal))
    (_hOpt : ∀ (J : Cls) (κ : OptionKind), OptionKind.IsAdmissible (siteCell d o.2) κ → ∀ (y w :
        ℤ), optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w < levelMin μ t L pr J
        (primaryField ω) + (↑((4 : ℝ) * bL) : EReal) ∨ optionMin μ t L d pr' J (primaryField ω')
        (auxField ω') o'.1 (OptionKind.shift ((o'.2 - o.2) * (↑d : ℤ)) κ) (y + (o'.2 - o.2) * (↑d
        : ℤ)) (w + (o'.2 - o.2) * (↑d : ℤ)) < levelMin μ t L pr' J (primaryField ω') + (↑((4 : ℝ)
        * bL) : EReal) → optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1
        (OptionKind.shift ((o'.2 - o.2) * (↑d : ℤ)) κ) (y + (o'.2 - o.2) * (↑d : ℤ)) (w + (o'.2 -
        o.2) * (↑d : ℤ)) = optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (↑(a
        J) : EReal)) (v : ℝ) (_hv : |v| ≤ bL)
    (hstrict : ∀ (y : ℤ), ∀ c ∈ [o.1, o.1 + (1 : ℕ)], arrival μ t L pr Cls.A (primaryField ω) c y
        ≠ arrival μ t L pr Cls.B (primaryField ω) c y + (↑(levelGap μ t L pr (primaryField ω) + v)
        : EReal))
    (hstrict' : ∀ (y : ℤ), ∀ c ∈ [o'.1, o'.1 + (1 : ℕ)], arrival μ t L pr' Cls.A (primaryField ω')
        c y ≠ arrival μ t L pr' Cls.B (primaryField ω') c y + (↑(levelGap μ t L pr' (primaryField
        ω') + v) : EReal)) :
    let M : Cls → EReal := fun (J : Cls) ↦ levelMin μ t L pr J (primaryField ω)
    let M' : Cls → EReal := fun (J : Cls) ↦ levelMin μ t L pr' J (primaryField ω')
    let s : ℤ := (o'.2 - o.2) * (↑d : ℤ)
    let b : ℝ := levelGap μ t L pr (primaryField ω) + v
    let b' : ℝ := b + a Cls.A - a Cls.B
    ∀ (_hMreal : ∀ (J : Cls), (↑(M J).toReal : EReal) = M J)
      (_hM'real : ∀ (J : Cls), M' J = (↑((M J).toReal + a J) : EReal))
      (_hb' : levelGap μ t L pr' (primaryField ω') + v = b'),
    let V : EReal := lagMin μ t L pr (primaryField ω) b
    let V' : EReal := lagMin μ t L pr' (primaryField ω') b'
    ∀ (_hV : V' = V + (↑(a Cls.A) : EReal)),
    let r : ℝ := min (M Cls.A).toReal ((M Cls.B).toReal + b)
    ∀ (_hr : V = (↑r : EReal)) (_hr' : V' = (↑(r + a Cls.A) : EReal)),
    let T : EReal := V + (↑((4 : ℝ) * bL) : EReal)
    ∀ (_hTb : V + (↑bL : EReal) < V + (↑((4 : ℝ) * bL) : EReal))
      (_hT2 : V + (↑((2 : ℝ) * bL) : EReal) < V + (↑((4 : ℝ) * bL) : EReal)),
    let C : Cls → ℝ := fun (J : Cls) ↦ equalClassCharge b J
    let C' : Cls → ℝ := fun (J : Cls) ↦ equalClassCharge b' J - a Cls.A
    let F : Cls → OptionKind → ℤ → ℤ → EReal := fun (J : Cls) (κ : OptionKind) (y w : ℤ) ↦
        optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (↑(C J) : EReal)
    let G : Cls → OptionKind → ℤ → ℤ → EReal := fun (J : Cls) (κ : OptionKind) (y w : ℤ) ↦
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (OptionKind.shift s κ) (y +
        s) (w + s) + (↑(C' J) : EReal)
    ∀
      (_hF : ∀ (J : Cls) (κ : OptionKind), OptionKind.IsAdmissible (siteCell d o.2) κ → ∀ (y w :
          ℤ), F J κ y w < T ∨ G J κ y w < T → F J κ y w = G J κ y w)
      (_hbound : ∀ (J : Cls), M J + (↑(C J) : EReal) + (↑bL : EReal) ≤ V + (↑((2 : ℝ) * bL) :
          EReal))
      (_hbound' : ∀ (J : Cls), M' J + (↑(C' J) : EReal) + (↑bL : EReal) = M J + (↑(C J) : EReal) +
          (↑bL : EReal)),
    let _K : OptionKind := { cut := none, dispCut := false, dispNext := false : OptionKind }
    let D : Cls → ℤ → EReal := fun (J : Cls) (y : ℤ) ↦ arrival μ t L pr J (primaryField ω) o.1 y +
        continuation μ t L pr (primaryField ω) o.1 y
    let D' : Cls → ℤ → EReal := fun (J : Cls) (y : ℤ) ↦ arrival μ t L pr' J (primaryField ω') o'.1
        (y + s) + continuation μ t L pr' (primaryField ω') o'.1 (y + s)
    let A : Cls → ℤ → EReal := fun (J : Cls) (y : ℤ) ↦ D J y + (↑(C J) : EReal)
    let A' : Cls → ℤ → EReal := fun (J : Cls) (y : ℤ) ↦ D' J y + (↑(C' J) : EReal)
    ∀ (_hA : ∀ (J : Cls) (y : ℤ), A J y < T ∨ A' J y < T → A J y = A' J y)
      (_hNear : ∀ (J : Cls) (y : ℤ), D J y ≤ M J + (↑bL : EReal) ↔ D' J y ≤ M' J + (↑bL : EReal)),
    siteR μ t L d n pr' bL ω' o' v = siteR μ t L d n pr bL ω o v := by
  intro M M' s b b' hMreal hM'real hb' V V' hV r hr hr' T hTb hT2 C C' F G hF hbound hbound' K D
    D' A A' hA hNear
  have hlabel (J : Cls) (y : ℤ) (hn : D J y ≤ M J + (bL : EReal) ∨
      D' J y ≤ M' J + (bL : EReal)) :
      equalLabelBit μ t L pr ω o.1 b y = true ↔
        equalLabelBit μ t L pr' ω' o'.1 b' (y + s) = true := by
    have hn' := hn.elim id (hNear J y).mpr
    have hbnd : A J y < T := by
      change D J y + (C J : EReal) < T
      refine (add_le_add_left hn' (C J : EReal)).trans_lt ?_
      rw [add_right_comm]
      exact (hbound J).trans_lt hT2
    have hmin : min (A .A y) (A .B y) < T := by
      cases J
      · exact (min_le_left _ _).trans_lt hbnd
      · exact (min_le_right _ _).trans_lt hbnd
    have he := (equal_min_and_label (hA .A y) (hA .B y) (Or.inl hmin)).2
    rw [equal_labelBit_iff μ t L pr ω ho, equal_labelBit_iff μ t L pr' ω' ho']
    have hsrc : A .A y < A .B y ↔
        arrival μ t L pr .A (primaryField ω) o.1 y <
          arrival μ t L pr .B (primaryField ω) o.1 y + (b : EReal) := by
      simpa only [A, D, C, equalClassCharge, sub_zero] using
        equal_add_charge_lt_add_charge_iff
          (equal_continuation_ne_top μ t hL pr (primaryField ω) hm.le y)
          (continuation_ne_bot_of_levelMin_ne_bot μ t L pr .A (primaryField ω) (hbot .A) _ _) b 0
    exact hsrc.symm.trans (he.trans (equal_add_charge_lt_add_charge_iff
        (equal_continuation_ne_top μ t hL pr' (primaryField ω') hm'.le (y + s))
        (continuation_ne_bot_of_levelMin_ne_bot μ t L pr' .A (primaryField ω') (hbot' .A) _ _) b'
          (a .A)))
  have hcut (z : ℤ) (h₁ : D .A z ≤ M .A + (bL : EReal))
      (h₂ : D .B (z + 1) ≤ M .B + (bL : EReal)) :
      cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal) ↔
        cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal) := by
    rw [equal_cutoff_iff_adjacent μ t hL pr hgrp hsp ω ho,
      equal_cutoff_iff_adjacent μ t hL pr' hgrp' hsp' ω' ho', ne_eq, ne_eq,
      hlabel .A z (Or.inl h₁), hlabel .B (z + 1) (Or.inl h₂), add_right_comm z 1 s]
  let P := vPlus μ t L d pr ω o.1 b
  let P' := vPlus μ t L d pr' ω' o'.1 b' + ((-a .A : ℝ) : EReal)
  let Q := vMinus μ t L d n pr ω o.1 b
  let Q' := vMinus μ t L d n pr' ω' o'.1 b' + ((-a .A : ℝ) : EReal)
  have hplus (hh : P < T ∨ P' < T) : P = P' := by
    let f (J : Cls) (w : ℤ) (e : Bool) := ⨅ y, F J ⟨none, false, e⟩ y w
    let g (J : Cls) (w : ℤ) (e : Bool) := ⨅ y, G J ⟨none, false, e⟩ y w
    let l w := equalLabelBit μ t L pr ω (o.1 + 1) b w
    let l' (w : ℤ) := equalLabelBit μ t L pr' ω' (o'.1 + 1) b' (w + s)
    have hp : P = ⨅ w, min (f .A w (l w)) (f .B w (l w)) := by
      simpa only [P, f, F, C, l, sub_zero, neg_zero, EReal.coe_zero, add_zero] using
        equal_vPlus_chargedInf μ t hL d pr ω hm b 0 hbot
    have hp' : P' = ⨅ w, min (g .A w (l' w)) (g .B w (l' w)) := by
      rw [show P' = _ from equal_vPlus_chargedInf μ t hL d pr' ω' hm' b' (a .A) hbot']
      symm
      conv_rhs => rw [← equal_iInf_translate_int _ s]
      refine iInf_congr fun w => ?_
      let T' (J : Cls) (y : ℤ) := optionMin μ t L d pr' J (primaryField ω') (auxField ω')
        o'.1 ⟨none, false, l' w⟩ y (w + s) + (C' J : EReal)
      exact congrArg₂ min (equal_iInf_translate_int (T' .A) s) (equal_iInf_translate_int (T' .B) s)
    rw [hp, hp'] at hh ⊢
    apply equal_chargedInf_of_lt _ _ hh
    · intro J w e h
      exact equal_iInf_of_lt (fun y => hF J ⟨none, false, e⟩ (Or.inl ⟨rfl, rfl⟩) y w) h
    · intro w e
      refine ⟨?_, ?_⟩
      · simpa only [l, f, F, C, sub_zero] using
          equal_labelBit_plus_iff μ t hL d pr ω hm b 0 hbot w e
      · have ha (J : Cls) : g J w e = ⨅ y,
            optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 ⟨none, false, e⟩ y (w + s)
              +
              (C' J : EReal) := by
          exact equal_iInf_translate_int (fun y =>
            optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 ⟨none, false, e⟩ y
              (w + s) + (C' J : EReal)) s
        rw [ha, ha]
        exact equal_labelBit_plus_iff μ t hL d pr' ω' hm' b' (a .A) hbot' (w + s) e
  have hminus (z : ℤ) (hz : z ∈ siteCell d o.2)
      (hc : cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal))
      (hc' : cutoff μ t L pr' (primaryField ω') o'.1 b' = (((z + s : ℤ) : ℝ) : EReal))
      (hh : Q < T ∨ Q' < T) : Q = Q' := by
    let kind (e : Bool) : OptionKind := ⟨some ((z : ℝ) : EReal), e, false⟩
    let f (J : Cls) (yw : ℤ × ℤ) (e : Bool) := F J (kind e) yw.1 yw.2
    let g (J : Cls) (yw : ℤ × ℤ) (e : Bool) := G J (kind e) yw.1 yw.2
    let l (yw : ℤ × ℤ) := equalLabelBit μ t L pr ω o.1 b yw.1
    let l' (yw : ℤ × ℤ) := equalLabelBit μ t L pr' ω' o'.1 b' (yw.1 + s)
    have he (e : Bool) : (kind e).shift s = ⟨some (((z + s : ℤ) : ℝ) : EReal), e, false⟩ := by
      simp only [kind, OptionKind.shift, Option.map_some, Int.cast_add, EReal.coe_add]
    have htr : truncCut n (cutoff μ t L pr (primaryField ω) o.1 b) = ((z : ℝ) : EReal) :=
      by rw [hc, equal_truncCut_eq n (hcell z hz)]
    have hz' : z + s ∈ siteCell d o'.2 := (equal_siteCell_add_iff d o.2 o'.2 z).mpr hz
    have htr' : truncCut n (cutoff μ t L pr' (primaryField ω') o'.1 b') =
        (((z + s : ℤ) : ℝ) : EReal) := by
      rw [hc', equal_truncCut_eq n (hcell' (z + s) hz')]
    have hq : Q = ⨅ yw, min (f .A yw (l yw)) (f .B yw (l yw)) := by
      simpa only [Q, f, F, C, l, kind, sub_zero, neg_zero, EReal.coe_zero, add_zero] using
        equal_vMinus_chargedInf μ t L d n pr ω o.1 b 0 htr
    have hq' : Q' = ⨅ yw, min (g .A yw (l' yw)) (g .B yw (l' yw)) := by
      rw [show Q' = _ from equal_vMinus_chargedInf μ t L d n pr' ω' o'.1 b' (a .A) htr',
        iInf_prod, iInf_prod]
      symm
      conv_rhs => rw [← equal_iInf_translate_int _ s]
      refine iInf_congr fun y => ?_
      conv_rhs => rw [← equal_iInf_translate_int _ s]
      exact iInf_congr fun w => by simp only [g, G, l', he]; rfl
    rw [hq, hq'] at hh ⊢
    apply equal_chargedInf_of_lt _ _ hh
    · intro J yw e h
      exact hF J (kind e) (Or.inr ⟨z, hz, rfl, rfl⟩) yw.1 yw.2 h
    · intro yw e
      refine ⟨?_, ?_⟩
      · simpa only [l, f, F, C, kind, sub_zero] using
          equal_labelBit_minus_iff μ t hL d pr ω ho hm b 0 (hbot .A) z yw.1 yw.2 e
      · simpa only [l', g, G, he] using equal_labelBit_minus_iff μ t hL d pr' ω' ho' hm' b'
          (a .A) (hbot' .A) (z + s) (yw.1 + s) (yw.2 + s) e
  exact equal_siteR_of_nearby_values μ t L d n pr pr' ω ω' o o' bL v b b' r (a .A) T
    rfl hb' hr hr' hTb hstrict hstrict' hNear hcut hplus hminus

theorem equal_siteR_at_lag (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L) (d n : ℕ)
    (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (bL : ℝ) (hbL : 0 < bL)
    (ho : 1 ≤ o.1) (ho' : 1 ≤ o'.1) (hm : o.1 < pr.m) (hm' : o'.1 < pr'.m)
    (hgrp : ∀ J, (pr.grp J).Nonempty) (hgrp' : ∀ J, (pr'.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w)
    (hsp' : ∀ y ∈ pr'.grp .A, ∀ w ∈ pr'.grp .B, y < w)
    (hcell : ∀ z ∈ siteCell d o.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (hcell' : ∀ z ∈ siteCell d o'.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (hbot : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (hbot' : ∀ J, levelMin μ t L pr' J (primaryField ω') ≠ ⊥)
    (a : Cls → ℝ)
    (hM : ∀ J, levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + (a J : EReal))
    (hOpt : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) → ∀ y w : ℤ,
      (optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w <
          levelMin μ t L pr J (primaryField ω) + ((4 * bL : ℝ) : EReal) ∨
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
            (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) <
          levelMin μ t L pr' J (primaryField ω') + ((4 * bL : ℝ) : EReal)) →
      optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
          (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) =
        optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (a J : EReal))
    (v : ℝ) (hv : |v| ≤ bL)
    (hstrict : ∀ y : ℤ, ∀ c ∈ [o.1, o.1 + 1],
      arrival μ t L pr .A (primaryField ω) c y ≠ arrival μ t L pr .B (primaryField ω) c y +
        ((levelGap μ t L pr (primaryField ω) + v : ℝ) : EReal))
    (hstrict' : ∀ y : ℤ, ∀ c ∈ [o'.1, o'.1 + 1],
      arrival μ t L pr' .A (primaryField ω') c y ≠ arrival μ t L pr' .B (primaryField ω') c y +
        ((levelGap μ t L pr' (primaryField ω') + v : ℝ) : EReal)) :
    siteR μ t L d n pr' bL ω' o' v = siteR μ t L d n pr bL ω o v := by
  classical
  let M (J : Cls) := levelMin μ t L pr J (primaryField ω)
  let M' (J : Cls) := levelMin μ t L pr' J (primaryField ω')
  let s : ℤ := (o'.2 - o.2) * d
  let b := levelGap μ t L pr (primaryField ω) + v
  let b' := b + a .A - a .B
  have hMreal (J : Cls) : ((M J).toReal : EReal) = M J := EReal.coe_toReal
    (equal_levelMin_ne_top μ t L pr J (primaryField ω) (hgrp J) (hbot J)) (hbot J)
  have hM'real (J : Cls) : M' J = (((M J).toReal + a J : ℝ) : EReal) := by
    rw [EReal.coe_add, hMreal]
    exact hM J
  have hb' : levelGap μ t L pr' (primaryField ω') + v = b' := by
    change (M' .A).toReal - (M' .B).toReal + v = _
    simp only [hM'real, EReal.toReal_coe, b', b, levelGap, M]
    ring
  let V := lagMin μ t L pr (primaryField ω) b
  let V' := lagMin μ t L pr' (primaryField ω') b'
  have hV : V' = V + (a .A : EReal) := equal_lagMin_shift _ _ b (hM .A) (hM .B)
  let r : ℝ := min (M .A).toReal ((M .B).toReal + b)
  have hr : V = (r : EReal) := by
    change min (M .A) (M .B + (b : EReal)) = _
    rw [← hMreal .A, ← hMreal .B, ← EReal.coe_add]
    exact (Monotone.map_min (f := fun x : ℝ => (x : EReal))
      (fun _ _ h => EReal.coe_le_coe_iff.mpr h)).symm
  have hr' : V' = ((r + a .A : ℝ) : EReal) := by rw [hV, hr, ← EReal.coe_add]
  let T := V + ((4 * bL : ℝ) : EReal)
  have hTb := equal_lag_window_lt hr (show bL < 4 * bL by linarith)
  have hT2 := equal_lag_window_lt hr (show 2 * bL < 4 * bL by linarith)
  let C (J : Cls) := equalClassCharge b J
  let C' (J : Cls) := equalClassCharge b' J - a .A
  let F (J : Cls) (κ : OptionKind) (y w : ℤ) :=
    optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (C J : EReal)
  let G (J : Cls) (κ : OptionKind) (y w : ℤ) :=
    optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift s) (y + s) (w + s) +
      (C' J : EReal)
  have hF (J κ) (hκ : κ.IsAdmissible (siteCell d o.2)) (y w : ℤ)
      (h : F J κ y w < T ∨ G J κ y w < T) : F J κ y w = G J κ y w :=
    equal_charge_transfer (hM J) (equal_lagMin_add_charge μ t L pr (primaryField ω) b J)
      (hOpt J κ hκ y w) h
  have hbound (J : Cls) : M J + (C J : EReal) + (bL : EReal) ≤ V + ((2 * bL : ℝ) : EReal) := by
    rw [hr, ← hMreal J, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact equal_real_charge_bound (fun J => (M J).toReal) hbL hv J
  have hbound' (J : Cls) :
      M' J + (C' J : EReal) + (bL : EReal) = M J + (C J : EReal) + (bL : EReal) := by
    have he := equal_charge_add a b J
    change a J + equalClassCharge b' J - a .A = C J at he
    have hmj : M' J = M J + (a J : EReal) := hM J
    have hc : a J + C' J = C J := (add_sub_assoc ..).symm.trans he
    rw [hmj, add_assoc (M J), ← EReal.coe_add, hc]
  let K : OptionKind := ⟨none, false, false⟩
  let D (J : Cls) (y : ℤ) := arrival μ t L pr J (primaryField ω) o.1 y +
    continuation μ t L pr (primaryField ω) o.1 y
  let D' (J : Cls) (y : ℤ) := arrival μ t L pr' J (primaryField ω') o'.1 (y + s) +
    continuation μ t L pr' (primaryField ω') o'.1 (y + s)
  let A (J : Cls) (y : ℤ) := D J y + (C J : EReal)
  let A' (J : Cls) (y : ℤ) := D' J y + (C' J : EReal)
  have hA (J : Cls) (y : ℤ) (h : A J y < T ∨ A' J y < T) : A J y = A' J y := by
    have hf : A J y = ⨅ w, F J K y w := by
      change D J y + (C J : EReal) = _
      dsimp only [D]
      rw [← equal_option_inf_next μ t hL d pr J ω ho hm (hgrp J) y, options_iInf_add_coe]
    have hg : A' J y = ⨅ w, G J K y w := by
      change D' J y + (C' J : EReal) = _
      dsimp only [D']
      rw [← equal_option_inf_next μ t hL d pr' J ω' ho' hm' (hgrp' J) (y + s),
        options_iInf_add_coe]
      symm
      exact equal_iInf_translate_int (fun w =>
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 ⟨none, false, false⟩
          (y + s) w + (C' J : EReal)) s
    rw [hf, hg] at h ⊢
    exact equal_iInf_of_lt (fun w => hF J K (Or.inl ⟨rfl, rfl⟩) y w) h
  have hNear (J : Cls) (y : ℤ) : D J y ≤ M J + (bL : EReal) ↔ D' J y ≤ M' J + (bL : EReal) := by
    let B := M J + (C J : EReal) + (bL : EReal)
    have hB : B < T := (hbound J).trans_lt hT2
    have h₁ : D J y ≤ M J + (bL : EReal) ↔ A J y ≤ B := by
      change _ ↔ D J y + (C J : EReal) ≤ _
      rw [show B = (M J + (bL : EReal)) + (C J : EReal) by dsimp only [B]; ac_rfl,
        (EReal.addLECancellable_coe (C J)).add_le_add_iff_right]
    have h₂ : D' J y ≤ M' J + (bL : EReal) ↔ A' J y ≤ B := by
      change _ ↔ D' J y + (C' J : EReal) ≤ _
      rw [show B = (M' J + (bL : EReal)) + (C' J : EReal) by rw [add_right_comm, hbound'],
        (EReal.addLECancellable_coe (C' J)).add_le_add_iff_right]
    rw [h₁, h₂]
    exact ⟨fun h => hA J y (Or.inl (h.trans_lt hB)) ▸ h,
      fun h => (hA J y (Or.inr (h.trans_lt hB))).symm ▸ h⟩
  exact equal_siteR_at_lag_part1 μ t hL d n pr pr' ω ω' o o' bL hbL ho ho' hm hm' hgrp hgrp' hsp
    hsp' hcell hcell' hbot hbot' a hM hOpt v hv hstrict hstrict' hMreal hM'real hb' hV hr hr' hTb
    hT2 hF hbound hbound' hA hNear

theorem equal_siteX_and_abs (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L) (d n : ℕ)
    (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (bL : ℝ) (hbL : 0 < bL)
    (ho : 1 ≤ o.1) (ho' : 1 ≤ o'.1) (hm : o.1 < pr.m) (hm' : o'.1 < pr'.m)
    (hgrp : ∀ J, (pr.grp J).Nonempty) (hgrp' : ∀ J, (pr'.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, y < w)
    (hsp' : ∀ y ∈ pr'.grp .A, ∀ w ∈ pr'.grp .B, y < w)
    (hcell : ∀ z ∈ siteCell d o.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (hcell' : ∀ z ∈ siteCell d o'.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (hbot : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (hbot' : ∀ J, levelMin μ t L pr' J (primaryField ω') ≠ ⊥)
    (a : Cls → ℝ)
    (hM : ∀ J, levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + (a J : EReal))
    (hOpt : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) → ∀ y w : ℤ,
      (optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w <
          levelMin μ t L pr J (primaryField ω) + ((4 * bL : ℝ) : EReal) ∨
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
            (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) <
          levelMin μ t L pr' J (primaryField ω') + ((4 * bL : ℝ) : EReal)) →
      optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
          (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) =
        optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (a J : EReal))
    : siteX μ t L d n pr' bL ω' o' = siteX μ t L d n pr bL ω o ∧
      siteXabs μ t L d n pr' bL ω' o' = siteXabs μ t L d n pr bL ω o := by
  have strictly (pr : LayerProblem) (ω : RSample) (o : Site) (ho : 1 ≤ o.1)
      (hg : ∀ J, (pr.grp J).Nonempty) :
      ∀ᵐ v : ℝ ∂volume, ∀ y : ℤ, ∀ c ∈ [o.1, o.1 + 1],
        arrival μ t L pr .A (primaryField ω) c y ≠ arrival μ t L pr .B (primaryField ω) c y +
          ((levelGap μ t L pr (primaryField ω) + v : ℝ) : EReal) := by
    refine ae_all_iff.mpr fun y => ae_all_iff.mpr fun c => ?_
    by_cases hc : c ∈ [o.1, o.1 + 1]
    · have hpos : 1 ≤ c := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega
      let A := arrival μ t L pr .A (primaryField ω) c y
      let B := arrival μ t L pr .B (primaryField ω) c y
      have ha : (A.toReal : EReal) = A := EReal.coe_toReal
        (equal_arrival_ne_top μ t hL pr .A (primaryField ω) (hg .A) hpos y)
        (options_arrival_ne_bot μ t L pr .A (primaryField ω) c y)
      have hb : (B.toReal : EReal) = B := EReal.coe_toReal
        (equal_arrival_ne_top μ t hL pr .B (primaryField ω) (hg .B) hpos y)
        (options_arrival_ne_bot μ t L pr .B (primaryField ω) c y)
      let r := A.toReal - B.toReal - levelGap μ t L pr (primaryField ω)
      have havoid : ∀ᵐ v : ℝ ∂volume, v ≠ r := by
        rw [ae_iff]
        simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [havoid] with v hv _
      change A ≠ B + _
      rw [← ha, ← hb, ← EReal.coe_add, ne_eq, EReal.coe_eq_coe_iff]
      intro he
      apply hv
      dsimp only [r]
      linarith only [he]
    · exact ae_of_all _ fun _ h => (hc h).elim
  have he : ∀ᵐ v : ℝ ∂volume, v ∈ Ι (-bL) bL →
      siteR μ t L d n pr' bL ω' o' v = siteR μ t L d n pr bL ω o v := by
    filter_upwards [strictly pr ω o ho hgrp, strictly pr' ω' o' ho' hgrp'] with v h h' hv
    have hu : -bL ≤ bL := by linarith only [hbL]
    rw [uIoc_of_le hu, mem_Ioc] at hv
    exact equal_siteR_at_lag μ t hL d n pr pr' ω ω' o o' bL hbL ho ho' hm hm'
      hgrp hgrp' hsp hsp' hcell hcell' hbot hbot' a hM hOpt v (abs_le.mpr ⟨hv.1.le, hv.2⟩) h h'
  constructor
  · unfold siteX
    rw [intervalIntegral.integral_congr_ae he]
  · unfold siteXabs
    rw [intervalIntegral.integral_congr_ae (he.mono fun _ h hv => congrArg abs (h hv))]

end FPPCurvature
