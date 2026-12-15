/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.NearOptimal

/-! # Free passage time composition across a vertical line -/

public section

open IsotropicVariance IsotropicVariance.Paper Set
open IsotropicVariance.Paper.Proofs.SlabComparison
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Arr

universe u

/-- The first hit exists by continuity and compactness of the level set in the parameter interval.
-/
private theorem exists_first_lon_hit {a b : Pt 1} {t : ℝ} (ha : Pt.lon a ≤ t) (hb : t ≤ Pt.lon b)
    {γ : RectifiableCurve (Pt 1)} (hγ₀ : γ.toFun 0 = a) (hγ₁ : γ.toFun 1 = b) :
    ∃ s, IsLeast {r ∈ Icc (0 : ℝ) 1 | Pt.lon (γ.toFun r) = t} s := by
  let f : ℝ → ℝ := fun s => Pt.lon (γ.toFun s)
  have hf : ContinuousOn f (Icc 0 1) := Pt.continuous_lon.comp_continuousOn γ.continuousOn
  have ht : t ∈ Icc (f 0) (f 1) := by
    simpa only [f, hγ₀, hγ₁, mem_Icc] using And.intro ha hb
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hf ht
  have hclosed : IsClosed (Icc 0 1 ∩ f ⁻¹' {t}) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact (Icc 0 1 ∩ f ⁻¹' {t}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  exact ⟨sInf _, hcompact.isLeast_sInf ⟨s, hs, hst⟩⟩

private theorem passTime_add_le_curve_cost (X : Setting.{u} 1) (ω : X.Ω)
    (γ : RectifiableCurve (Pt 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    X.passTime ω (γ.toFun 0) (γ.toFun s) + X.passTime ω (γ.toFun s) (γ.toFun 1) ≤
      (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal := by
  calc
    _ ≤ pieceCost X ω γ 0 s le_rfl hs.1 hs.2 + pieceCost X ω γ s 1 hs.1 hs.2 le_rfl :=
      add_le_add (passTime_le_pieceCost X ω γ le_rfl hs.1 hs.2)
        (passTime_le_pieceCost X ω γ hs.1 hs.2 le_rfl)
    _ = _ := (pieceCost_add X ω γ le_rfl hs.1 hs.2 le_rfl).trans (pieceCost_full X ω γ)

/-- The free passage time splits at every vertical line between the endpoints (l.284: "Composition
before taking the limit is exact by the triangle inequality and cutting free paths"). -/
theorem passTime_eq_iInf_line (X : Setting.{u} 1) (ω : X.Ω) {a b : Pt 1} {t : ℝ}
    (ha : Pt.lon a ≤ t) (hb : t ≤ Pt.lon b) :
    X.passTime ω a b = ⨅ y : ℝ, (X.passTime ω a (pt t y) + X.passTime ω (pt t y) b) := by
  let F : ℝ → ℝ := fun y => X.passTime ω a (pt t y) + X.passTime ω (pt t y) b
  have hlower (y : ℝ) : X.passTime ω a b ≤ F y :=
    Infra.TimeConstant.setting_passTime_triangle X ω a (pt t y) b
  have hF : BddBelow (range F) := ⟨X.passTime ω a b, forall_mem_range.mpr hlower⟩
  apply le_antisymm (le_ciInf hlower)
  let ρ := fun x => ENNReal.ofReal (X.ρ ω x)
  have hpass : X.passTime ω a b = (Infra.Measurability.passageTime ρ a b).toReal := rfl
  have hlb : 0 ≤ iInf F := ENNReal.toReal_nonneg.trans (le_ciInf hlower)
  have hbound : ENNReal.ofReal (iInf F) ≤ Infra.Measurability.passageTime ρ a b := by
    change ENNReal.ofReal (iInf F) ≤
      ⨅ (γ : RectifiableCurve (Pt 1)) (_ : γ.toFun 0 = a) (_ : γ.toFun 1 = b), γ.cost ρ
    refine le_iInf fun γ => le_iInf fun hγ₀ => le_iInf fun hγ₁ => ?_
    obtain ⟨s, ⟨hs, hst⟩, _⟩ := exists_first_lon_hit ha hb hγ₀ hγ₁
    have hpt : pt t (trv (γ.toFun s)) = γ.toFun s :=
      hst ▸ tube_pt_eta (γ.toFun s)
    have hcut := passTime_add_le_curve_cost X ω γ hs
    rw [hγ₀, hγ₁, ← hpt] at hcut
    exact (ENNReal.ofReal_le_ofReal ((ciInf_le hF (trv (γ.toFun s))).trans hcut)).trans
      ENNReal.ofReal_toReal_le
  rw [hpass]
  have hfinite : Infra.Measurability.passageTime ρ a b ≠ ⊤ := by
    obtain ⟨m, M, hm, hρ⟩ := X.bounds
    have hM : 0 ≤ M := hm.le.trans ((hρ ω a).1.trans (hρ ω a).2)
    let B : NNReal := ⟨M, hM⟩
    apply Infra.Measurability.passageTime_ne_top (b := B)
    intro x
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hρ ω x).2
  simpa only [ENNReal.toReal_ofReal hlb] using ENNReal.toReal_mono hfinite hbound

/-- A 1-optimal curve crosses every vertical line between its endpoints at a point which splits its
cost up to the tolerance one (feeds `tube` into the truncation of the crossing). -/
theorem exists_cross_of_isOneOptimal (X : Setting.{u} 1) (ω : X.Ω) {a b : Pt 1} {t : ℝ}
    (ha : Pt.lon a ≤ t) (hb : t ≤ Pt.lon b) {γ : RectifiableCurve (Pt 1)}
    (hγ : IsOneOptimal (X.ρ ω) Set.univ a b γ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, Pt.lon (γ.toFun s) = t ∧
      X.passTime ω a (γ.toFun s) + X.passTime ω (γ.toFun s) b ≤ X.passTime ω a b + 1 := by
  obtain ⟨s, ⟨hs, hst⟩, _⟩ := exists_first_lon_hit ha hb hγ.1 hγ.2.1
  refine ⟨s, hs, hst, ?_⟩
  simpa only [hγ.1, hγ.2.1] using ordered_passTime_defect X ω γ hγ le_rfl hs.1 hs.2 le_rfl

/-- Rescaling the crossing by the positive width preserves the free passage time composition. -/
theorem prelimReal_comp (X : Setting.{u} 1) {L A : ℝ} (hL : 0 < L) (hA : 0 < A) (ω : X.Ω)
    {u w v : ℝ} (huw : u ≤ w) (hwv : w ≤ v) (x y : ℝ) :
    prelimReal X L A ω u v (x, y) =
      ⨅ z : ℝ, (prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z, y)) := by
  let a := pt (u * L) (x * arrW L A)
  let b := pt (v * L) (y * arrW L A)
  let F : ℝ → ℝ := fun r => X.passTime ω a (pt (w * L) r) + X.passTime ω (pt (w * L) r) b
  let G : ℝ → ℝ := fun z => prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z, y)
  have hsplit : X.passTime ω a b = iInf F :=
    passTime_eq_iInf_line X ω (mul_le_mul_of_nonneg_right huw hL.le)
      (mul_le_mul_of_nonneg_right hwv hL.le)
  have hG (z : ℝ) : G z = (F (z * arrW L A) - (v - u) * L) / A := by
    simp only [G, F, a, b, prelimReal, ← add_div]
    congr 1
    ring
  have hlower (r : ℝ) : X.passTime ω a b ≤ F r :=
    Infra.TimeConstant.setting_passTime_triangle X ω a (pt (w * L) r) b
  have hG_lower (z : ℝ) : prelimReal X L A ω u v (x, y) ≤ G z := by
    rw [hG]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hlower _) _) hA.le
  have hbdd : BddBelow (range G) := ⟨_, forall_mem_range.mpr hG_lower⟩
  apply le_antisymm (le_ciInf hG_lower)
  have hW : 0 < arrW L A := Real.sqrt_pos.2 (mul_pos hL hA)
  change iInf G ≤ (X.passTime ω a b - (v - u) * L) / A
  rw [hsplit, le_div_iff₀ hA, le_sub_iff_add_le]
  apply le_ciInf
  intro r
  have hr := ciInf_le hbdd (r / arrW L A)
  rw [hG, div_mul_cancel₀ _ hW.ne'] at hr
  exact le_sub_iff_add_le.mp ((le_div_iff₀ hA).mp hr)

end FPPFluctuations.Arr
