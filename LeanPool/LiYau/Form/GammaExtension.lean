/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaTriangle
public import LeanPool.LiYau.Form.Product

/-! # Extension of the square root of the energy density into L² -/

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

omit [SigmaFinite μ] in
theorem slopeCore_mem (f : D.coreSpace) :
    MemLp (fun x => Real.sqrt (h.gammaCore f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable (h.gammaCore_integrable f).1)).mpr
  simpa only [Function.comp_apply,Real.sq_sqrt (h.gammaCore_nonneg _ _)] using
    (show Integrable (fun x => (Real.sqrt (h.gammaCore f x))^2) μ by
      simp only [Real.sq_sqrt (h.gammaCore_nonneg _ _)]
      exact h.gammaCore_integrable f)

/-- The L² square root of the core energy density. -/
def slopeCore (f : D.coreSpace) : Lp ℝ 2 μ := (h.slopeCore_mem f).toLp _

omit [SigmaFinite μ] in
theorem slopeCore_ae (f : D.coreSpace) :
    ⇑(h.slopeCore f) =ᵐ[μ] fun x => Real.sqrt (h.gammaCore f x) :=
  (h.slopeCore_mem f).coeFn_toLp

omit [SigmaFinite μ] [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] in
theorem coreLift_dense : DenseRange h.coreLift := by
  intro u
  apply closure_mono _ (h.core u)
  rintro a ⟨g,c,k,e⟩
  let f : D.coreSpace := ⟨⟨⟨g,c⟩,k⟩,a,e⟩
  exact ⟨f,h.rep_unique (h.coreLift_ae f) e⟩

omit [SigmaFinite μ] [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] in
theorem coreLift_seq (u : F) : ∃ f : ℕ → D.coreSpace,
    Tendsto (fun n => h.coreLift (f n)) atTop (𝓝 u) := by
  obtain ⟨v,m,l⟩ := mem_closure_iff_seq_limit.mp (h.coreLift_dense u)
  choose f hf using m
  exact ⟨f,by simpa only [hf] using l⟩

include d in
theorem slopeCore_dist (f g : D.coreSpace) :
    dist (h.slopeCore f) (h.slopeCore g) ≤ dist (h.coreLift f) (h.coreLift g) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e : ⇑(h.slopeCore f - h.slopeCore g) =ᵐ[μ]
      fun x => Real.sqrt (h.gammaCore f x) - Real.sqrt (h.gammaCore g x) :=
    (Lp.coeFn_sub _ _).trans ((h.slopeCore_ae f).sub (h.slopeCore_ae g))
  obtain ⟨i,j⟩ := sq_L2 _ e
  rw [← j,h.graph]
  apply (integral_mono_ae i (h.gammaCore_integrable (f-g)) (h.gammaCore_diff d f g)).trans
  rw [h.gammaCore_mass d]
  exact le_add_of_nonneg_left (sq_nonneg _)

include d in
theorem exists_formSlope (u : F) : ∃ w : Lp ℝ 2 μ, ∀ f : D.coreSpace,
    dist w (h.slopeCore f) ≤ dist u (h.coreLift f) := by
  obtain ⟨f,l⟩ := h.coreLift_seq u
  have c : CauchySeq (fun n => h.slopeCore (f n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,p⟩ := Metric.cauchySeq_iff.mp l.cauchySeq ε he
    exact ⟨N,fun m hm n hn => (h.slopeCore_dist d _ _).trans_lt (p m hm n hn)⟩
  obtain ⟨w,p⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨w,fun g => le_of_tendsto_of_tendsto (p.dist tendsto_const_nhds)
    (l.dist tendsto_const_nhds) (Eventually.of_forall fun n => h.slopeCore_dist d (f n) g)⟩

/-- Extend the L² energy slope by continuity to the whole form domain. -/
def formSlope (d : h.EnergyDominant) (u : F) : Lp ℝ 2 μ := (h.exists_formSlope d u).choose

theorem formSlope_core (f : D.coreSpace) : h.formSlope d (h.coreLift f) = h.slopeCore f :=
  dist_le_zero.mp ((h.exists_formSlope d (h.coreLift f)).choose_spec f |>.trans (dist_self _).le)

theorem formSlope_lipschitz : LipschitzWith 1 (h.formSlope d) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul]
  obtain ⟨f,l⟩ := h.coreLift_seq v
  have p : Tendsto (fun n => h.slopeCore (f n)) atTop (𝓝 (h.formSlope d v)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp l ε he] with n hn
    rw [dist_comm]
    exact ((h.exists_formSlope d v).choose_spec (f n)).trans_lt (by rwa [dist_comm])
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist p) (tendsto_const_nhds.dist l)
    (Eventually.of_forall fun n => (h.exists_formSlope d u).choose_spec (f n))

theorem formSlope_norm (u : F) : ‖h.formSlope d u‖^2 = D.energy u u := by
  refine h.coreLift_dense.induction_on (p := fun v => ‖h.formSlope d v‖^2 = D.energy v v)
    u (isClosed_eq (((h.formSlope_lipschitz d).continuous.norm).pow 2) (by fun_prop)) ?_
  intro f
  rw [h.formSlope_core,← (sq_L2 _ (h.slopeCore_ae f)).2]
  simp only [Real.sq_sqrt (h.gammaCore_nonneg _ _)]
  exact h.gammaCore_mass d f

end
end LiYau.FormData.IsDirichlet
