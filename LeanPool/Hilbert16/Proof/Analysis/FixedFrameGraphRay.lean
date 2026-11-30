/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph

/-!
# A convergent reference orbit fills one ray of a fixed-frame graph

Source: §2.3, lines 232–249, expanding the reference-tail step of the
stable-manifold argument. Confinement and the intermediate value theorem suffice;
no monotonicity of the radial coordinate is needed.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A nonstationary reference orbit converging to the graph origin eventually lies
on one signed graph ray. Any function vanishing on the orbit vanishes on a whole
punctured interval of that ray.

Source: §2.3, lines 232–249; the reference-tail step in G06A. Translate each late
time to zero and use confinement. The radial coordinate cannot vanish, since the
graph passes through the origin and the orbit avoids it. Its continuous image on
the connected tail therefore has one sign. Its limit is zero, so the intermediate
value theorem fills the interval between zero and any fixed late radial value. -/
theorem FixedFrameStableGraphData.reference_ray
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (γ : ℝ → E) (hγ : IsIntegralCurve γ (fun _ ↦ X 0))
    (hlim : Tendsto γ atTop (𝓝 p)) (hne : ∀ t, γ t ≠ p)
    (F : E → ℝ) (hF : ∀ t, F (γ t) = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ x : ℝ,
        0 < σ * x → |x| < b → F (p + L (x, g 0 x)) = 0) ∧
      ∀ᶠ t in atTop,
        γ t = p + L ((L.symm (γ t - p)).1, g 0 (L.symm (γ t - p)).1) ∧
        0 ≤ σ * (L.symm (γ t - p)).1 := by
  let z : ℝ → ℝ × ℝ := fun t ↦ L.symm (γ t - p)
  have hzlim : Tendsto z atTop (𝓝 0) := by
    simpa [z, Function.comp_def] using L.symm.continuous.continuousAt.tendsto.comp
      (hlim.sub (tendsto_const_nhds (x := p)))
  have hzder (t : ℝ) : HasDerivAt z (L.symm (X 0 (γ t))) t :=
    L.symm.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const p)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr
    (fun t ↦ (hzder t).continuousAt)
  have hzsmall : ∀ᶠ t in atTop,
      z t ∈ Metric.ball 0 r ∧ (z t).1 ∈ Ioo (-a) a := by
    apply hzlim.eventually (p := fun w ↦ w ∈ Metric.ball 0 r ∧ w.1 ∈ Ioo (-a) a)
    have hfst : ContinuousAt (fun w : ℝ × ℝ ↦ w.1) 0 := continuous_fst.continuousAt
    have hinterval : Ioo (-a) a ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr G.radius_pos) G.radius_pos
    exact inter_mem (Metric.ball_mem_nhds _ G.ball_pos)
      (hfst.preimage_mem_nhds hinterval)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hzsmall
  have hzgraph (t : ℝ) (ht : t₀ ≤ t) : (z t).2 = g 0 (z t).1 := by
    have hcurve : IsIntegralCurveOn (fun s ↦ z (s + t))
        (fun _ w ↦ L.symm (X 0 (p + L w))) (Ici 0) := by
      intro s hs
      have hd := (hzder (s + t)).scomp s ((hasDerivAt_id s).add_const t)
      have heq : p + L (z (s + t)) = γ (s + t) := by simp [z]
      change HasDerivWithinAt (fun s ↦ z (s + t))
        (L.symm (X 0 (p + L (z (s + t))))) (Ici 0) s
      rw [heq]
      simpa only [Function.comp_def, id_eq, one_smul] using hd.hasDerivWithinAt (s := Ici 0)
    have hh := G.confined 0 G.parameter_zero (fun s ↦ z (s + t)) hcurve
      (fun s hs ↦ (ht₀ (s + t) (by linarith)).1) (by simpa using (ht₀ t ht).2)
    simpa using hh
  have hzrep (t : ℝ) (ht : t₀ ≤ t) :
      γ t = p + L ((z t).1, g 0 (z t).1) := by
    rw [← hzgraph t ht, Prod.mk.eta]
    simp [z]
  have hznz (t : ℝ) (ht : t₀ ≤ t) : (z t).1 ≠ 0 := by
    intro hz
    have hh := hzrep t ht
    rw [hz, G.zero 0 G.parameter_zero] at hh
    exact hne t (by simpa only [← Prod.zero_eq_mk, map_zero, add_zero] using hh)
  have hrad : ContinuousOn (fun t ↦ (z t).1) (Ici t₀) := hzc.fst.continuousOn
  have hradlim : Tendsto (fun t ↦ (z t).1) atTop (𝓝 (0 : ℝ)) :=
    (continuous_fst.tendsto 0).comp hzlim
  have htail : atTop ≤ 𝓟 (Ici t₀) := le_principal_iff.mpr (eventually_ge_atTop t₀)
  rcases lt_or_gt_of_ne (hznz t₀ le_rfl) with hneg | hpos
  · have hsign (t : ℝ) (ht : t₀ ≤ t) : (z t).1 < 0 := by
      by_contra hn
      obtain ⟨u, hu, heq⟩ := isPreconnected_Ici.intermediate_value
        (show t₀ ∈ Ici t₀ from self_mem_Ici) ht hrad ⟨hneg.le, le_of_not_gt hn⟩
      exact hznz u hu heq
    refine ⟨-1, Or.inr rfl, ⟨-(z t₀).1, by linarith, ?_⟩, ?_⟩
    · intro x hx hxb
      obtain ⟨t, ht, htx⟩ := isPreconnected_Ici.intermediate_value_Ico
        (show t₀ ∈ Ici t₀ from self_mem_Ici) htail hrad hradlim
        (show x ∈ Ico (z t₀).1 0 by
          have := (abs_lt.mp hxb).1
          constructor <;> linarith)
      rw [← htx, ← hzrep t ht]
      exact hF t
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact ⟨hzrep t ht, by have := hsign t ht; dsimp [z] at *; linarith⟩
  · have hsign (t : ℝ) (ht : t₀ ≤ t) : 0 < (z t).1 := by
      by_contra hn
      obtain ⟨u, hu, heq⟩ := isPreconnected_Ici.intermediate_value ht
        (show t₀ ∈ Ici t₀ from self_mem_Ici) hrad ⟨le_of_not_gt hn, hpos.le⟩
      exact hznz u hu heq
    refine ⟨1, Or.inl rfl, ⟨(z t₀).1, hpos, ?_⟩, ?_⟩
    · intro x hx hxb
      obtain ⟨t, ht, htx⟩ := isPreconnected_Ici.intermediate_value_Ioc
        (show t₀ ∈ Ici t₀ from self_mem_Ici) htail hrad hradlim
        (show x ∈ Ioc 0 (z t₀).1 by
          have := (abs_lt.mp hxb).2
          constructor <;> linarith)
      rw [← htx, ← hzrep t ht]
      exact hF t
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact ⟨hzrep t ht, by simpa [z] using (hsign t ht).le⟩

end Hilbert16
