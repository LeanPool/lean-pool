/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.HitLimDef
public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
import LeanPool.KPZDirectedLandscape.Brownian.Window.Independence
import LeanPool.KPZDirectedLandscape.Brownian.Window.Coordinates
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp

/-!
# The Brownian hitting functional satisfies the same recursion

`klFirst t x u L p` is the payoff `S_{−t,x−a}(p(a) − u)` at the first site `(a, b)` of `L` with
`p(a) ≥ −b`. For Brownian motion (diffusion coefficient `2`) started from `v` at the time of the
first site its expectation is `klHitLim` (`integral_klFirst_eq`): Markov property at the
second site.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.LimitKernel

/-- The payoff at the first site of `L` at which the path `p` lies above the barrier. -/
@[expose] noncomputable def klFirst (t : Ioi (0 : ℝ)) (x u : ℝ) :
    List (ℝ × ℝ) → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | q :: L, p => if -q.2 ≤ p q.1 then nqrAiryProfile t (x - q.1) (p q.1 - u)
      else klFirst t x u L p

theorem klFirst_congr (t : Ioi (0 : ℝ)) (x u : ℝ) {p p' : ℝ → ℝ} :
    ∀ L : List (ℝ × ℝ), (∀ q ∈ L, p q.1 = p' q.1) → klFirst t x u L p = klFirst t x u L p'
  | [], _ => rfl
  | q :: L, h => by
    simp only [klFirst, h q List.mem_cons_self,
      klFirst_congr t x u L fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem measurable_klFirst {Ω : Type*} [MeasurableSpace Ω] (t : Ioi (0 : ℝ)) (x u : ℝ)
    {P : Ω → ℝ → ℝ} (hP : ∀ y, Measurable fun ω => P ω y) :
    ∀ L : List (ℝ × ℝ), Measurable fun ω => klFirst t x u L (P ω)
  | [] => measurable_const
  | q :: L => by
    simp only [klFirst]
    exact Measurable.ite (measurableSet_le measurable_const (hP q.1))
      ((continuous_nqrAiryProfile t _).measurable.comp ((hP q.1).sub_const u))
      (measurable_klFirst t x u hP L)

theorem exists_abs_klFirst_le (t : Ioi (0 : ℝ)) (x u : ℝ) :
    ∀ L : List (ℝ × ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |klFirst t x u L p| ≤ B
  | [] => ⟨0, le_rfl, fun p => by simp [klFirst]⟩
  | q :: L => by
    obtain ⟨B, hB, ih⟩ := exists_abs_klFirst_le t x u L
    obtain ⟨C, hC, hb⟩ := exists_klProfile_hit_le t (x - q.1) u q.2 (lam := 0) le_rfl
    refine ⟨C + B, by positivity, fun p => ?_⟩
    simp only [klFirst]
    split_ifs with h
    · have := hb _ h
      have h1 := mul_le_mul_of_nonneg_left (klWeight_le_one 0 (p q.1)) hC
      linarith
    · linarith [ih p]

/-- Convolution with the Gaussian law of variance `2r` is the heat flow. -/
theorem integral_gaussian_eq_klHeat {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (v : ℝ) :
    ∫ s, g (v + s) ∂gaussianReal 0 (Real.toNNReal (2 * r)) = ∫ y, klHeat r (v - y) * g y := by
  have hv : Real.toNNReal (2 * r) ≠ 0 := (Real.toNNReal_pos.mpr (by linarith)).ne'
  rw [integral_gaussianReal_eq_integral_smul hv,
    ← integral_add_left_eq_self (fun y => klHeat r (v - y) * g y) v]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, klHeat, Real.coe_toNNReal _ (show 0 ≤ 2 * r by linarith),
    sub_zero]
  rw [show v - (v + s) = -s by ring, neg_sq, show 2 * Real.pi * (2 * r) = 4 * Real.pi * r by ring,
    show 2 * (2 * r) = 4 * r by ring]
  ring

/-- The Markov property of Brownian motion at the time `a' > a`, for the hitting payoff. -/
theorem integral_klFirst_markov (t : Ioi (0 : ℝ)) (x u : ℝ) {a a' : ℝ} (haa : a < a')
    (L : List (ℝ × ℝ)) (hL : ∀ q ∈ L, a' ≤ q.1) (v : ℝ) :
    ∫ f, klFirst t x u L (fun y => v + f (y - a)) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) =
      ∫ y, klHeat (a' - a) (v - y) *
        ∫ f, klFirst t x u L (fun y' => y + f (y' - a'))
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  set W : Measure C(ℝ, ℝ) := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) with hWdef
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have hd : 0 < a' - a := sub_pos.mpr haa
  obtain ⟨R, hR⟩ := (L.map Prod.fst).toFinset.exists_le
  set T : ℝ≥0 := Real.toNNReal (R - a') with hT
  have hTq (q : ℝ × ℝ) (hq : q ∈ L) : q.1 - a' ∈ Icc (0 : ℝ) (T : ℝ) := by
    have h1 := hR q.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hq))
    exact ⟨sub_nonneg.mpr (hL q hq), (sub_le_sub_right h1 a').trans (Real.le_coe_toNNReal _)⟩
  let Ψ : ℝ × C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ := fun p =>
    klFirst t x u L (fun y => v + p.1 + p.2 (projIcc 0 (T : ℝ) T.coe_nonneg (y - a')))
  have hΨm : Measurable Ψ := measurable_klFirst t x u (fun y =>
    (measurable_fst.const_add v).add ((ContinuousMap.measurable_eval _).comp measurable_snd)) L
  obtain ⟨B, hB, hΨb⟩ := exists_abs_klFirst_le t x u L
  have hwin (s : ℝ) (f : C(ℝ, ℝ)) : Ψ (s, Brownian.window (a' - a) T f) =
      klFirst t x u L (fun y => v + s + Brownian.reanchor (a' - a) f (y - a')) := by
    refine klFirst_congr t x u L fun q hq => ?_
    simp only [Brownian.window, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      projIcc_of_mem _ (hTq q hq)]
  have hsplit (f : C(ℝ, ℝ)) : klFirst t x u L (fun y => v + f (y - a)) =
      Ψ (f (a' - a), Brownian.window (a' - a) T f) := by
    rw [hwin]
    refine klFirst_congr t x u L fun q _ => ?_
    simp only [Brownian.reanchor, ContinuousMap.coe_mk]
    rw [show a' - a + (q.1 - a') = q.1 - a by ring]
    ring
  have he : Measurable fun f : C(ℝ, ℝ) => f (a' - a) := ContinuousMap.measurable_eval _
  have hw := Brownian.measurable_window (a' - a) T
  have hind : W.map (fun f : C(ℝ, ℝ) => (f (a' - a), Brownian.window (a' - a) T f)) =
      (W.map fun f : C(ℝ, ℝ) => f (a' - a)).prod (W.map (Brownian.window (a' - a) T)) :=
    (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hw.aemeasurable).mp
      (Brownian.indepFun_eval_window hW hd.le T)
  have hlaw : W.map (fun f : C(ℝ, ℝ) => f (a' - a)) =
      gaussianReal 0 (Real.toNNReal (2 * (a' - a))) := by
    have h := (Brownian.hasLaw_increment hW 0 (a' - a)).map_eq
    rw [sub_zero, zero_mul, abs_of_pos hd] at h
    rw [Real.toNNReal_mul (by norm_num), Real.toNNReal_ofNat, ← h]
    refine Measure.map_congr ?_
    filter_upwards [hW.1] with f hf
    rw [hf, sub_zero]
  have : IsProbabilityMeasure (W.map fun f : C(ℝ, ℝ) => f (a' - a)) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (W.map (Brownian.window (a' - a) T)) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  simp_rw [hsplit]
  rw [← integral_map (φ := fun f : C(ℝ, ℝ) => (f (a' - a), Brownian.window (a' - a) T f))
    (he.prodMk hw).aemeasurable hΨm.aestronglyMeasurable, hind, integral_prod _
    (Integrable.of_bound hΨm.aestronglyMeasurable B (Eventually.of_forall fun p => hΨb _))]
  have hin (s : ℝ) : ∫ g, Ψ (s, g) ∂W.map (Brownian.window (a' - a) T) =
      ∫ f, klFirst t x u L (fun y' => v + s + f (y' - a')) ∂W := by
    have hsm : Measurable fun g => Ψ (s, g) := hΨm.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hw.aemeasurable hsm.aestronglyMeasurable]
    simp_rw [hwin]
    have hm : Measurable fun f : C(ℝ, ℝ) => klFirst t x u L (fun y' => v + s + f (y' - a')) :=
      measurable_klFirst t x u (fun y => (ContinuousMap.measurable_eval _).const_add _) L
    have hmap := Brownian.map_reanchor hW (a' - a)
    conv_rhs => rw [hWdef, ← hmap]
    rw [integral_map (Brownian.measurable_reanchor _).aemeasurable hm.aestronglyMeasurable]
  simp_rw [hin]
  rw [hlaw]
  exact integral_gaussian_eq_klHeat hd
    (fun y => ∫ f, klFirst t x u L (fun y' => y + f (y' - a')) ∂W) v

/-- Brownian motion started from `v` at the time of the first site. -/
theorem integral_klFirst_eq (t : Ioi (0 : ℝ)) (x u : ℝ) :
    ∀ (p : ℝ × ℝ) (L : List (ℝ × ℝ)), (p :: L).Pairwise (fun p q => p.1 < q.1) → ∀ v : ℝ,
      ∫ f, klFirst t x u (p :: L) (fun y => v + f (y - p.1))
        ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) = klHitLim t x u (p :: L) v := by
  intro p L
  induction L generalizing p with
  | nil =>
    intro _ v
    have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
    rw [integral_congr_ae (g := fun _ => klHitLim t x u [p] v), integral_const, probReal_univ,
      one_smul]
    filter_upwards [hW.1] with f hf
    simp only [klFirst, klHitLim, sub_self, hf, add_zero]
  | cons q L ih =>
    intro hL v
    have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
    obtain ⟨hp, hL'⟩ := List.pairwise_cons.mp hL
    have hq := (List.pairwise_cons.mp hL').1
    have hpq := hp q List.mem_cons_self
    have h0 : (fun f : C(ℝ, ℝ) => klFirst t x u (p :: q :: L) (fun y => v + f (y - p.1))) =ᵐ[
        (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))] fun f =>
        if -p.2 ≤ v then nqrAiryProfile t (x - p.1) (v - u)
        else klFirst t x u (q :: L) (fun y => v + f (y - p.1)) := by
      filter_upwards [hW.1] with f hf
      rw [klFirst]
      simp only [sub_self, hf, add_zero]
    rw [integral_congr_ae h0]
    by_cases h : -p.2 ≤ v
    · simp only [h, ite_true, klHitLim, integral_const, probReal_univ, one_smul]
    · simp only [h, ite_false, klHitLim]
      rw [integral_klFirst_markov t x u hpq (q :: L) (fun r hr => ?_) v]
      · simp_rw [ih q hL']
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact le_rfl
        · exact (hq r hr).le

end KPZIdentification.RBM.KernelLimit

end
