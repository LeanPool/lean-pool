/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LogVersions

/-! # Slice-wise limits with no joint measurability assumptions on Γ -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {u : ℝ → X → ℝ} {a b c d : ℝ} {o : X} {r R : ℝ}

theorem Weak.log_subsequence (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet) (hΓ : ∀ a : F, Measurable (G.Γ (D.j a)))
    (hu : Measurable (fun z : ℝ × X => u z.1 z.2))
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x)
    (ha : a < c) (hcd : c ≤ d) (hb : d < b) (hr : 0 < r) (hrR : r < R) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc c d), ∀ᵐ x ∂G.μ.restrict (ball o r),
        Tendsto (fun n => logDensity G (moll (kernel (p n)) u) (t,x)) atTop
          (𝓝 (logDensity G u (t,x))) := by
  obtain ⟨g,w,mg,mw,hg,hw',_,ht⟩ := hw.log_versions hc hd hΓ hu hcu hp ha hcd hb hr hrR
  let m := ((volume : Measure ℝ).restrict (Icc c d)).prod (G.μ.restrict (ball o r))
  have hl : Tendsto (fun n => eLpNorm (w n - g) 1 m) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [m]
    rw [Measure.prod_restrict,eLpNorm_one_eq_lintegral_eNorm (f := w n - g)
      ((mw n).sub mg).aestronglyMeasurable]
    rfl
  obtain ⟨p,hp',hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp'.tendsto_atTop.eventually hw')
  have hv := ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (fun hn : N ≤ n => hN n hn))
  refine ⟨p,hp',?_⟩
  filter_upwards [hg,hv,Measure.ae_ae_of_ae_prod hlim] with t ht ht' h
  filter_upwards [ht,ae_all_iff.mpr (fun n => ae_all_iff.mpr (ht' n)),h] with x hx hx' htx
  rw [← hx]
  exact htx.congr' ((eventually_ge_atTop N).mono fun n hn => hx' n hn)

end LiYau.FormData
