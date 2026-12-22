/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaExtension

/-! # The energy density on the full form domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

/-- A nonnegative version of the global density. -/
def formGamma (u : F) (x : X) : ℝ := (h.formSlope d u x)^2

theorem formGamma_nonneg (u : F) (x : X) : 0 ≤ h.formGamma d u x := sq_nonneg _

theorem formGamma_integrable (u : F) : Integrable (h.formGamma d u) μ :=
  (sq_L2 (h.formSlope d u) EventuallyEq.rfl).1

theorem formGamma_mass (u : F) : (∫ x, h.formGamma d u x ∂μ) = D.energy u u :=
  (sq_L2 (h.formSlope d u) EventuallyEq.rfl).2.trans (h.formSlope_norm d u)

theorem formGamma_core (f : D.coreSpace) :
    h.formGamma d (h.coreLift f) =ᵐ[μ] h.gammaCore f := by
  unfold formGamma
  rw [h.formSlope_core]
  filter_upwards [h.slopeCore_ae f] with x hx
  exact (congrArg (fun z : ℝ => z^2) hx).trans (Real.sq_sqrt (h.gammaCore_nonneg _ _))

theorem formGamma_subseq {u : F} {v : ℕ → F} (l : Tendsto v atTop (𝓝 u)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => h.formGamma d (v (p n)) x) atTop (𝓝 (h.formGamma d u x)) := by
  obtain ⟨p,hp,e⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((h.formSlope_lipschitz d).continuous.tendsto u).comp l)).exists_seq_tendsto_ae
  exact ⟨p,hp,e.mono fun _ hx => hx.pow 2⟩

theorem formGamma_quad (u v : F) (r : ℝ) :
    ∀ᵐ x ∂μ, h.formGamma d (u + r • v) x = (1-r) * h.formGamma d u x +
      r * h.formGamma d (u+v) x + (r^2-r) * h.formGamma d v x := by
  obtain ⟨f,a⟩ := h.coreLift_seq u
  obtain ⟨g,b⟩ := h.coreLift_seq v
  obtain ⟨p,hp,A⟩ := h.formGamma_subseq d a
  obtain ⟨q,hq,B⟩ := h.formGamma_subseq d (b.comp hp.tendsto_atTop)
  have l := hp.tendsto_atTop.comp hq.tendsto_atTop
  obtain ⟨s,hs,C⟩ := h.formGamma_subseq d ((a.add b).comp l)
  have m := l.comp hs.tendsto_atTop
  obtain ⟨t,ht,E⟩ := h.formGamma_subseq d ((a.add (b.const_smul r)).comp m)
  have e (n : ℕ) : ∀ᵐ x ∂μ,
      h.formGamma d (h.coreLift (f n) + r • h.coreLift (g n)) x =
        (1-r) * h.formGamma d (h.coreLift (f n)) x +
        r * h.formGamma d (h.coreLift (f n) + h.coreLift (g n)) x +
        (r^2-r) * h.formGamma d (h.coreLift (g n)) x := by
    rw [← map_smul,← map_add,← map_add]
    filter_upwards [h.formGamma_core d (f n + r • g n),h.formGamma_core d (f n + g n),
      h.formGamma_core d (f n),h.formGamma_core d (g n),h.gammaCore_quad d (f n) (g n) r]
      with x ha hb hc he hj
    rw [ha,hb,hc,he,hj]
  filter_upwards [A,B,C,E,ae_all_iff.mpr e] with x ha hb hc he hj
  have i := hs.tendsto_atTop.comp ht.tendsto_atTop
  exact tendsto_nhds_unique_of_eventuallyEq he
    ((((ha.comp (hq.tendsto_atTop.comp i)).const_mul (1-r)).add
      ((hc.comp ht.tendsto_atTop).const_mul r)).add ((hb.comp i).const_mul (r^2-r)))
    (Eventually.of_forall fun n => hj (p (q (s (t n)))))

theorem formGamma_zero : h.formGamma d 0 =ᵐ[μ] 0 := by
  apply (integral_eq_zero_iff_of_nonneg (h.formGamma_nonneg d _) (h.formGamma_integrable d _)).mp
  rw [h.formGamma_mass,map_zero]

theorem formGamma_smul (v : F) (r : ℝ) :
    ∀ᵐ x ∂μ, h.formGamma d (r • v) x = r^2 * h.formGamma d v x := by
  filter_upwards [h.formGamma_quad d 0 v r,h.formGamma_zero d] with x e p
  simp only [zero_add,p,Pi.zero_apply] at e
  rw [e]
  ring

theorem formGamma_add (u v : F) :
    ∀ᵐ x ∂μ, Real.sqrt (h.formGamma d (u+v) x) ≤
      Real.sqrt (h.formGamma d u x) + Real.sqrt (h.formGamma d v x) := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [ae_all_iff.mpr (fun n => h.formGamma_quad d u v (s n))] with x hx
  refine (sqrt_quad_bounds (h.formGamma_nonneg d u x) (h.formGamma_nonneg d v x)
    (h.formGamma_nonneg d (u+v) x) ?_).1
  let a := h.formGamma d u x
  let b := h.formGamma d v x
  let c := h.formGamma d (u+v) x
  have e : IsClosed {t : ℝ | 0 ≤ b*(t*t) + (c-a-b)*t + a} :=
    isClosed_le continuous_const (by fun_prop)
  intro t
  refine closure_minimal ?_ e (TopologicalSpace.denseRange_denseSeq ℝ t)
  rintro _ ⟨n,rfl⟩
  have p := h.formGamma_nonneg d (u+s n • v) x
  rw [hx] at p
  change 0 ≤ b * (s n * s n) + (c-a-b) * s n + a
  dsimp [a,b,c]
  linarith

end
end LiYau.FormData.IsDirichlet
