/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorFourierReset

/-! # Native Selector Character Martingale -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

theorem of_sets {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℂ} (ad : ∀ t, Measurable[U t] (M t))
    (it : ∀ t, Integrable (M t) μ)
    (e :
      ∀ s t, s ≤ t → ∀ A, MeasurableSet[U s] A → (∫ x in A, M s x ∂μ) = ∫ x in A, M t x ∂μ) :
    Martingale M U μ := by
  refine ⟨fun t => (ad t).stronglyMeasurable, fun s t h => ?_⟩
  exact
    Filter.EventuallyEq.symm
      (ae_eq_condExp_of_forall_setIntegral_eq (U.le s) (it t)
        (fun _ _ _ => (it s).integrableOn) (fun a ha _ => e s t h a ha)
        (ad s).aestronglyMeasurable)

theorem char_mg (h : IsProbabilityMeasure R.ν) : Martingale (char R θ l) (history R) R.ν := by
  have it (t) : Integrable (char R θ l t) R.ν := char_integrable R θ l _ id measurable_id t
  apply of_sets (char_ad R θ l) it
  intro s t st A hA
  obtain ⟨u, rfl⟩ := exists_add_of_le st
  let Y (x : World ι) := (A.indicator (char R θ l s) x, origin (op R s x))
  have co : Measurable (origin (ι := ι) ∘ op R s) := by
    have md : Measurable (displacement R s) :=
      ((disp_cont R).comp (continuous_const.prodMk continuous_id)).measurable
    have a := (origin_law (ι := ι)).measurable
    have b := projectPt_law.measurable.comp md
    exact
      ((a.fst.fst.add b.fst.fst).prodMk (a.fst.snd.add b.fst.snd)).prodMk (a.snd.add b.snd)
  have hco : Measurable[history R s] (origin (ι := ι) ∘ op R s) := by
    have a : Measurable[history R s] (past R s) := Measurable.of_comap_le le_rfl
    have e : (origin (ι := ι) ∘ op R s) = (origin ∘ op R s) ∘ past R s :=
      funext fun x => (op_past R le_rfl x).symm
    rw [e]
    exact co.comp a
  have hY : Measurable[history R s] Y := ((char_ad R θ l s).indicator hA).prodMk hco
  have mY := hY.mono ((history R).le _) le_rfl
  have H : MeasurePreserving (fun x => (Y x, tail R s x)) R.ν ((R.ν.map Y).prod (fresh ι)) := by
    have a := fixed_split R s
    have v : R.ν.map (tail R s) = fresh ι := (measurePreserving_snd.comp a).map_eq
    have i : IndepFun (past R s) (tail R s) R.ν := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (pm R s).aemeasurable (tm R s).aemeasurable,
        v]
      exact a.map_eq
    have j : IndepFun Y (tail R s) R.ν := fun _ _ b c => i _ _ (hY.comap_le _ b) c
    exact
      ⟨mY.prodMk (tm R s),
        (j.map_prod_eq_prod_map_map mY.aemeasurable (tm R s).aemeasurable).trans (by rw [v])⟩
  let f (z : (ℂ × Pt) × Tail ι) := z.1.1 * char R θ l u (pack (z.1.2, z.2))
  have mf : Measurable f :=
    (measurable_fst.comp measurable_fst).mul
      (((char_ad R θ l u).mono ((history R).le _) le_rfl).comp
        (pack_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have mA := (history R).le s _ hA
  have e : A.indicator (char R θ l (s + u)) = f ∘ (fun x => (Y x, tail R s x)) := by
    funext x
    change A.indicator _ x = A.indicator (char R θ l s) x * char R θ l u (op R s x)
    by_cases hx : x ∈ A <;> simp [hx, char_add]
  have hfi :=
    (integrable_map_measure mf.aestronglyMeasurable H.aemeasurable).2
      (e ▸ ((it (s + u)).indicator mA) : Integrable (f ∘ (fun x => (Y x, tail R s x))) R.ν)
  rw [H.map_eq] at hfi
  rw [← integral_indicator mA, ← integral_indicator mA, e]
  simp only [Function.comp_def]
  rw [← integral_map H.aemeasurable mf.aestronglyMeasurable, H.map_eq, integral_prod f hfi]
  have a (z : ℂ × Pt) : (∫ b, f (z, b) ∂fresh ι) = z.1 := by
    simp only [f, integral_const_mul, char_mean, mul_one]
  simp_rw [a]
  exact (integral_map mY.aemeasurable measurable_fst.aestronglyMeasurable).symm
end Restart
end C201.AppendixB.Selector.Common
