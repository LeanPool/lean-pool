/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PerronOrbitCharacterization
public import Mathlib.Tactic.Linarith

/-!
# Local stable graphs from bounded Perron orbits

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267;
G09A2F2, steps 2–4. This is the dynamical part, independent of parameter smoothness.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Hilbert16

/-- A family of exponentially bounded Perron fixed paths gives extended stable
orbits, classifies confined forward orbits, and is invariant under every local
integral curve through its initial graph.

Source: §2.4, lines 265–267, expanded in G09A2F2, steps 2–4.
Proof: the Perron characterization gives the ODE, bounded uniqueness and an
extension across zero. Its positive tail has norm at most (8/7)|b|<r/2.
Continuity shortens the negative extension into the plateau ball, where R=N.
Exponential decay gives convergence. Any confined original orbit is a bounded
cutoff orbit and uniqueness identifies its value at zero. Positive shifts of
the extension are bounded orbits; negative shifts are bounded by combining a
compact initial segment and the bounded positive tail. Apply the two shift
clauses of the characterization, then bounded uniqueness, to put all nearby
points on the graph. The cutoff field is globally Lipschitz as the sum of a
linear map and R. A local original orbit stays in the plateau near zero;
local ODE uniqueness identifies it with the constructed extension. Continuity
keeps its first coordinate in the open graph interval.
-/
theorem stablePerronGraphDynamics
    (m r mu lam : ℝ) (hm : 0 < m) (hr : 0 < r)
    (hmu : m ≤ mu) (hlam : m ≤ lam)
    (N R : (ℝ × ℝ) → ℝ × ℝ)
    (hRzero : R 0 = 0) (hRlip : LipschitzWith (Real.toNNReal (m / 16)) R)
    (hagree : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R z = N z)
    (w : ℝ → ℝ → ℝ × ℝ)
    (hwcont : ∀ b, Continuous (w b))
    (hwnorm : ∀ b t, 0 ≤ t → ‖w b t‖ ≤ (8 / 7 : ℝ) * |b| * Real.exp (-(m / 2) * t))
    (hwinitial : ∀ b, (w b 0).1 = b)
    (hwfixed : ∀ b t, 0 ≤ t → w b t =
      (Real.exp (-mu * t) * b +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w b s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w b s)).2))) :
    let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + N z
    let g : ℝ → ℝ := fun b ↦ (w b 0).2
    let J := Ioo (-(r / 4)) (r / 4)
    let B := Metric.ball (0 : ℝ × ℝ) r
    (∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < ε ∧ γ 0 = (b, g b) ∧
      (∀ t ∈ Ioi (-ε), γ t ∈ B ∧ HasDerivAt γ (Y (γ t)) t) ∧
      (∀ t, 0 ≤ t → ‖γ t‖ ≤ 2 * |b| * Real.exp (-(m / 2) * t)) ∧
      Tendsto γ atTop (𝓝 0)) ∧
    (∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ Y) (Ici 0) →
      (∀ t, 0 ≤ t → γ t ∈ B) → (γ 0).1 ∈ J → (γ 0).2 = g (γ 0).1) ∧
    (∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
      γ 0 = (b, g b) → IsIntegralCurveAt γ (fun _ ↦ Y) 0 →
      ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).1 ∈ J ∧ (γ t).2 = g (γ t).1) := by
  dsimp only
  let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
  let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + N z
  let g : ℝ → ℝ := fun b ↦ (w b 0).2
  let J := Ioo (-(r / 4)) (r / 4)
  let B := Metric.ball (0 : ℝ × ℝ) r
  have hp : 0 < mu := hm.trans_le hmu
  have hl : 0 < lam := hm.trans_le hlam
  have hq : max ((Real.toNNReal (m / 16) : ℝ) / mu)
      ((Real.toNNReal (m / 16) : ℝ) / lam) < 1 := by
    rw [Real.coe_toNNReal _ (by positivity), max_lt_iff]
    constructor <;> rw [div_lt_one (by positivity)] <;> linarith
  obtain ⟨_, hequiv, huniq, hext, _, hshift, hback⟩ :=
    perronOrbitCharacterization mu lam hp hl (Real.toNNReal (m / 16)) R
      hRlip.continuous hRzero hRlip hq
  have hbound : ∀ b, ContinuousOn (w b) (Ici 0) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w b t‖ ≤ M := by
    intro b
    refine ⟨(hwcont b).continuousOn, (8 / 7 : ℝ) * |b|, by positivity, ?_⟩
    intro t ht
    exact (hwnorm b t ht).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t from ht])))
  have horbit : ∀ b, (w b 0).1 = b ∧ ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (w b) (F (w b t)) t :=
    fun b ↦ (hequiv b (w b) (hbound b)).mpr (hwfixed b)
  have hsmall : ∀ b ∈ J, ∀ t, 0 ≤ t → w b t ∈ B := by
    intro b hb t ht
    have hab : |b| < r / 4 := abs_lt.mpr hb
    have hn' : ‖w b t‖ ≤ (8 / 7 : ℝ) * |b| :=
      (hwnorm b t ht).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith)))
    change dist (w b t) 0 < r
    rw [dist_zero_right]
    linarith
  have hextended : ∀ b ∈ J, ∃ (ε : ℝ) (z : ℝ → ℝ × ℝ),
      0 < ε ∧ EqOn z (w b) (Ici 0) ∧
      (∀ t ∈ Ioi (-ε), z t ∈ B ∧ HasDerivAt z (F (z t)) t) := by
    intro b hb
    obtain ⟨_, ε, z, hε, hz, hd⟩ := hext b (w b) (hbound b) (hwfixed b)
    have hz0 : z 0 ∈ B := by rw [hz (show (0 : ℝ) ∈ Ici 0 by simp)]; exact hsmall b hb 0 le_rfl
    have hc : ContinuousAt z 0 := (hd 0 (by change -ε < 0; linarith)).continuousAt
    obtain ⟨δ, hδ, hδz⟩ := Metric.eventually_nhds_iff.mp
      (hc.eventually (Metric.isOpen_ball.mem_nhds hz0))
    refine ⟨min ε δ, z, lt_min hε hδ, hz, ?_⟩
    intro t ht
    change -min ε δ < t at ht
    have hte : -ε < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht
    refine ⟨?_, hd t hte⟩
    by_cases ht0 : 0 ≤ t
    · rw [hz ht0]; exact hsmall b hb t ht0
    · apply hδz
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge ht0)]
      have := min_le_right ε δ
      linarith
  have hclass : ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ Y) (Ici 0) →
      (∀ t, 0 ≤ t → γ t ∈ B) → (γ 0).1 ∈ J → (γ 0).2 = g (γ 0).1 := by
    intro γ hγ hB _
    have hb : ContinuousOn γ (Ici 0) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖γ t‖ ≤ M := by
      refine ⟨hγ.continuousOn, r, hr.le, ?_⟩
      intro t ht
      exact (by simpa only [B, Metric.mem_ball, dist_zero_right] using hB t ht : ‖γ t‖ < r).le
    have ho : (γ 0).1 = (γ 0).1 ∧ ∀ t ∈ Ioi (0 : ℝ), HasDerivAt γ (F (γ t)) t := by
      refine ⟨rfl, ?_⟩
      intro t ht
      change 0 < t at ht
      have h := (hγ t (by exact le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
      simpa only [F, Y, hagree _ (hB t (le_of_lt ht))] using h
    exact congrArg Prod.snd (huniq (γ 0).1 γ (w (γ 0).1) hb (hbound _) ho (horbit _)
      (show (0 : ℝ) ∈ Ici 0 by simp))
  refine ⟨?_, hclass, ?_⟩
  · intro b hb
    obtain ⟨ε, z, hε, hz, hd⟩ := hextended b hb
    refine ⟨ε, z, hε, ?_, ?_, ?_, ?_⟩
    · rw [hz (show (0 : ℝ) ∈ Ici 0 by simp)]
      exact Prod.ext (hwinitial b) rfl
    · intro t ht
      exact ⟨(hd t ht).1, by simpa only [F, hagree _ (hd t ht).1] using (hd t ht).2⟩
    · intro t ht
      rw [hz ht]
      exact (hwnorm b t ht).trans (mul_le_mul_of_nonneg_right
        (by nlinarith [abs_nonneg b]) (Real.exp_pos _).le)
    · apply squeeze_zero_norm'
        (show ∀ᶠ t in atTop, ‖z t‖ ≤ (8 / 7 : ℝ) * |b| * Real.exp (-(m / 2) * t) from
          (eventually_ge_atTop 0).mono (fun t ht ↦ by rw [hz ht]; exact hwnorm b t ht))
      have hlim := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (show -(m / 2) < 0 by linarith)).mpr tendsto_id)
      simpa using hlim.const_mul ((8 / 7 : ℝ) * |b|)
  · intro b hb γ hγ0 hγ
    obtain ⟨ε, z, hε, hz, hd⟩ := hextended b hb
    have hz0 : z 0 = (b, g b) := by
      rw [hz (show (0 : ℝ) ∈ Ici 0 by simp)]
      exact Prod.ext (hwinitial b) rfl
    have hcz : ContinuousAt z 0 := (hd 0 (by change -ε < 0; linarith)).2.continuousAt
    have hzgraph : ∀ t, -(ε / 2) < t → (z t).2 = g (z t).1 := by
      intro t ht
      by_cases ht0 : 0 ≤ t
      · rw [hz ht0]
        obtain ⟨hv, ho, _⟩ := hshift b (w b) (hbound b) (horbit b) t ht0
        have he := huniq (w b t).1 (fun s ↦ w b (t + s)) (w (w b t).1)
          hv (hbound _) ho (horbit _) (show (0 : ℝ) ∈ Ici 0 by simp)
        simpa only [add_zero] using congrArg Prod.snd he
      · have hc : ContinuousOn z (Ici (-(ε / 2))) := by
          intro s hs
          have hs' : s ∈ Ioi (-ε) := by
            change -ε < s
            change -(ε / 2) ≤ s at hs
            linarith
          exact (hd s hs').2.continuousAt.continuousWithinAt
        obtain ⟨hv, ho, _⟩ := hback b (w b) (hbound b) (horbit b) (ε / 2)
          (by positivity) z hc hz
          (fun s hs ↦ (hd s (by change -ε < s; change -(ε / 2) < s at hs; linarith)).2)
          t ⟨ht.le, le_of_not_ge ht0⟩
        have he := huniq (z t).1 (fun s ↦ z (t + s)) (w (z t).1)
          hv (hbound _) ho (horbit _) (show (0 : ℝ) ∈ Ici 0 by simp)
        simpa only [add_zero] using congrArg Prod.snd he
    have hzB : ∀ᶠ t in 𝓝 0, z t ∈ B :=
      hcz.eventually (Metric.isOpen_ball.mem_nhds (hd 0 (by change -ε < 0; linarith)).1)
    have hzJ : ∀ᶠ t in 𝓝 0, (z t).1 ∈ J :=
      hcz.fst.eventually (isOpen_Ioo.mem_nhds (by simpa only [hz0] using hb))
    have hγB : ∀ᶠ t in 𝓝 0, γ t ∈ B :=
      hγ.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by
        rw [hγ0, ← hz0]; exact (hd 0 (by change -ε < 0; linarith)).1))
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((-mu) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (lam • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hF : LipschitzWith (‖A‖₊ + Real.toNNReal (m / 16)) F :=
      A.lipschitzWith.add hRlip
    have heq : γ =ᶠ[𝓝 0] z := ODE_solution_unique_of_eventually
      (v := fun _ ↦ F) (s := fun _ ↦ univ)
      (Eventually.of_forall (fun _ ↦ hF.lipschitzOnWith))
      (by
        filter_upwards [hγ, hγB] with t ht hBt
        exact ⟨by simpa only [F, Y, hagree _ hBt] using ht, mem_univ _⟩)
      (by
        filter_upwards [Ioi_mem_nhds (show -ε < 0 by linarith)] with t ht
        exact ⟨(hd t ht).2, mem_univ _⟩)
      (hγ0.trans hz0.symm)
    filter_upwards [heq, hzB, hzJ, Ioi_mem_nhds (show -(ε / 2) < 0 by linarith)] with t ht
      hBt hJt hgt
    rw [ht]
    exact ⟨hBt, hJt, hzgraph t hgt⟩

end Hilbert16
