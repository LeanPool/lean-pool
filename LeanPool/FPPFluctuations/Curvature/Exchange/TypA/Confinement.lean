/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Shell
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.WindowConfined
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Applying m:window at an exchange radius on the ordinary sample. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At a passing shell, a good sample's m:window bound implies confinement, with the time
margins and the whole error (including the modified layer) checked at that radius. -/
theorem typA_confined_on_shell
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ c₁ uStar ε Cε lam Z h b D CZ B' g : ℝ)
    (pr : LayerProblem) (o : Site) (ω : RSample) (r : ℕ)
    (hk : 0 < k) (hh₀ : 0 ≤ h₀) (hZ : 0 ≤ Z) (_hh : 0 < h) (hh' : h ≤ 1) (hbD : b < D / 2)
    (hg : 0 ≤ g) (ho : o.1 ≤ pr.m) (hr : r ∈ markRadii h₀ k) :
    let L := k ^ 19
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let N := 4 * n ^ (101 / 100 : ℝ)
    let β := lagWindow μ t B₀ (k ^ 20) L
    let a := n ^ (-(h₀ / 2)) + CZ * (2 * h + (L : ℝ) / r) ^ (1 / 20 : ℝ)
    let err := Real.log n ^ B' * scaleW μ L t / scaleW μ r t
    ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o ω →
    (g * ((r : ℝ) / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t) →
    (n ^ (1 / 20 - h₀ / 4) ≤ (r : ℝ) / L → 0 ≤ scaleW μ L t →
      g ^ 2 * ((r : ℝ) / L) ^ (1 / 5 : ℝ) * scaleW μ L t ≤ scaleW μ r t →
      0 < scaleW μ r t → 1 ≤ ⌊h * r / L⌋₊ ∧ a + err ≤ b) →
    (shellZ μ t ((((o.2 * (d : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
      L N c₁ uStar ε Cε lam o.1 r (primaryField ω) ≤ ENNReal.ofReal Z →
      3 * r * n ^ (h₀ / 32) ≤ ((o.1 * L : ℕ) : ℝ) ∧
      3 * r * n ^ (h₀ / 32) ≤ (((pr.m - o.1) * L : ℕ) : ℝ) ∧
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
        ∀ W : OptionWalk L d pr.m o.1 κ, IsShortOption μ t L d pr β J (primaryField ω) (auxField ω)
        W →
        (∀ v ∈ W.pre.support ++ W.post.support,
          |scaledU (siteVertex L d o) r v| ≤ h → |scaledY μ t (siteVertex L d o) r v| ≤ a) ∧
        ∀ v ∈ W.mid.support,
          |scaledU (siteVertex L d o) r v| ≤ h → |scaledY μ t (siteVertex L d o) r v| ≤ a + err) →
    ShortConfined μ t L d pr β o (o.1 - ⌊h * r / L⌋₊) (o.1 + ⌊h * r / L⌋₊)
      (windowHeights t L d o r h b (scaleW μ r t) (-1))
      (windowHeights t L d o r h b (scaleW μ r t) 1)
      {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * scaleW μ r t} ω := by
  dsimp only
  intro hShell hGrowth hError hWindow
  let L := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let N := 4 * n ^ (101 / 100 : ℝ)
  have hk₁ : 1 ≤ k := hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hL : 0 < L := pow_pos hk _
  have hLR : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hN : (L : ℝ) ≤ N := by
    calc
      _ ≤ n := by simpa only [L, n, Nat.cast_pow] using pow_le_pow_right₀ hkR (by decide : 19 ≤ 20)
      _ ≤ n ^ (101 / 100 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one n]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hratio : n ^ (1 / 20 - h₀ / 4) ≤ (r : ℝ) / L := by
    simpa only [L, Nat.cast_pow] using typA_radius_ratio hk hr
  have hrR : 0 < (r : ℝ) := (div_pos_iff_of_pos_right hLR).mp
    ((Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _).trans_le hratio)
  have hShellZ := typA_shellZ_of_shellTestOn μ t L d N c₁ uStar ε Cε lam Z _ o ω hL hN hrR hZ hShell
  obtain ⟨hl, hu, hbnd⟩ := hWindow hShellZ
  obtain ⟨hcut, hsmall⟩ := hError hratio (scaleW_pos μ hLR t).le
    (typA_scaleW_lower hg hLR hrR.le hGrowth) (scaleW_pos μ hrR t)
  have he : 0 ≤ Real.log n ^ B' * scaleW μ L t / scaleW μ r t :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _) (scaleW_pos μ hLR t).le)
      (scaleW_pos μ hrR t).le
  have hmargin : (r : ℝ) ≤ 3 * r * n ^ (h₀ / 32) := by
    have H := Real.one_le_rpow hn (div_nonneg hh₀ (by norm_num : (0 : ℝ) ≤ 32))
    exact (by linarith only [hrR] : (r : ℝ) ≤ 3 * r).trans
      (le_mul_of_one_le_right (by positivity) H)
  exact typA_window_from_marks μ t h b D L d r pr _ o ω _ _ hL hrR hh' hbD ho
    (by simpa only [Nat.cast_mul] using hmargin.trans hl)
    (by simpa only [Nat.cast_mul] using hmargin.trans hu) hcut he hsmall hbnd

end FPPCurvature
