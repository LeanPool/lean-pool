/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Change
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Density
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import Mathlib.Tactic.Linarith

/-! Counting successful local tests and summing their effects on a threshold. -/

public section

namespace FPPCurvature

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

private theorem compare_cylinder
    (K : Set (Edge 1)) {E : Set (Config 1)} (hm : MeasurableSet E)
    (hE : IsDeterminedOutside Kᶜ E) :
    ∃ B : Set (K → ℝ≥0), MeasurableSet B ∧
      E = (fun (ω : Config 1) (e : K) => ω e) ⁻¹' B := by
  classical
  let extend (f : K → ℝ≥0) (e : Edge 1) := if he : e ∈ K then f ⟨e, he⟩ else 0
  have he : Measurable extend := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases h : e ∈ K
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (⟨e, h⟩ : K)
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))
  refine ⟨extend ⁻¹' E, he hm, ?_⟩
  ext ω
  exact hE _ _ (fun e h => by simp only [extend, dite_eq_left (not_not.mp h)])

theorem compare_indep_of_locality (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {K K' : Set (Edge 1)} {E E' : Set (Config 1)} (hd : Disjoint K K')
    (hm : MeasurableSet E) (hm' : MeasurableSet E')
    (hE : IsDeterminedOutside Kᶜ E) (hE' : IsDeterminedOutside K'ᶜ E') :
    IndepSet E E' (Measure.infinitePi fun _ : Edge 1 => F) := by
  obtain ⟨B, hB, heq⟩ := compare_cylinder K hm hE
  obtain ⟨B', hB', heq'⟩ := compare_cylinder K' hm' hE'
  have hind := Infra.EfronStein.indepFun_restrict_infinitePi (fun _ : Edge 1 => F) K K' hd
  rw [heq, heq']
  exact ((IndepFun_iff_Indep _ _ _).mp hind).indepSet_of_measurableSet
    ⟨B, hB, rfl⟩ ⟨B', hB', rfl⟩

theorem compare_condOutside_eq_of_local (F : Measure ℝ≥0)
    (S : Set (Edge 1)) (A : Set (Config 1))
    (hA : ∀ ξ ζ : Config 1, (∀ e ∈ S, ξ e = ζ e) → (ξ ∈ A ↔ ζ ∈ A))
    (x : Config 1) :
    condOutside (fun _ : Edge 1 => F) S A x = (Measure.infinitePi fun _ : Edge 1 => F) A := by
  unfold condOutside
  congr 1
  ext ξ
  exact hA _ _ (fun e he => refill_apply_of_mem _ _ he)

private theorem compare_measureReal_mul_le_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsProbabilityMeasure M] (I : Finset ι) (A : Set Ω)
    (B : ι → Set Ω) (hA : MeasurableSet A) (hB : ∀ i ∈ I, MeasurableSet (B i)) (d : ℝ)
    (hcount : open scoped Classical in ∀ x ∈ A, d ≤ ((I.filter (fun i => x ∈ B i)).card : ℝ)) :
    d * M.real A ≤ ∑ i ∈ I, M.real (B i) := by
  classical
  have hint (E : Set Ω) (hE : MeasurableSet E) (c : ℝ) :
      Integrable (E.indicator (fun _ => c)) M := (integrable_const c).indicator hE
  rw [← show (∫ x, A.indicator (fun _ => d) x ∂M) = d * M.real A by
    rw [integral_indicator_const d hA, smul_eq_mul, mul_comm]]
  rw [← show (∫ x, ∑ i ∈ I, (B i).indicator (fun _ : Ω => (1 : ℝ)) x ∂M) =
      ∑ i ∈ I, M.real (B i) by
        rw [integral_finsetSum _ (fun i hi => hint _ (hB i hi) 1)]
        exact Finset.sum_congr rfl fun i hi => integral_indicator_one (hB i hi)]
  apply integral_mono (hint A hA d) (integrable_finsetSum _ fun i hi => hint _ (hB i hi) 1)
  intro x
  have heq : ∑ i ∈ I, (B i).indicator (fun _ : Ω => (1 : ℝ)) x =
      ((I.filter (fun i => x ∈ B i)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ B i <;> simp [hx]
  change A.indicator (fun _ => d) x ≤ ∑ i ∈ I, (B i).indicator (fun _ => (1 : ℝ)) x
  rw [heq]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact hcount x hx
  · rw [indicator_of_notMem hx]
    positivity

/-- On a fixed exterior fibre, sum the change in the threshold probability
over single-box conditionings. Each color consists of disjoint edge sets. -/
theorem compare_condOutside_mul_le_count
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {ι κ : Type*}
    (I : Finset ι) (colors : Finset κ) (color : ι → κ) (hcolor : ∀ i ∈ I, color i ∈ colors)
    (S : Set (Edge 1)) (K : ι → Finset (Edge 1))
    (hKS : ∀ i ∈ I, (↑(K i) : Set (Edge 1)) ⊆ S)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → color i = color j →
      Disjoint (↑(K i) : Set (Edge 1)) (↑(K j) : Set (Edge 1)))
    (E A : ι → Set (Config 1)) (G H : Set (Config 1))
    (hE : ∀ i ∈ I, MeasurableSet (E i)) (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hloc : ∀ i ∈ I, IsDeterminedOutside (↑(K i) : Set (Edge 1))ᶜ (E i))
    (hlower : ∀ i ∈ I, IsLowerSet (E i)) (hsep : ∀ i ∈ I, Disjoint (A i) H)
    (J : Config 1 → Prop) (x : Config 1)
    (hJ : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : Edge 1 => F), J (refill S x ξ))
    (hdown : ∀ i ∈ I, ∀ ξ ζ : Config 1, (∀ e ∉ S, ξ e = ζ e) → ζ ≤ ξ →
      J ξ → J ζ → ξ ∈ H ∨ (ξ ∈ A i ∧ ζ ∈ E i) → ζ ∈ H)
    {p : ℝ} (hp : 0 < p)
    (hmin : ∀ i ∈ I, ENNReal.ofReal p ≤ (Measure.infinitePi fun _ : Edge 1 => F) (E i))
    (d : ℝ) (hcount : open scoped Classical in
      ∀ ω ∈ G, d ≤ ((I.filter (fun i => ω ∈ A i)).card : ℝ)) :
    d * (condOutside (fun _ : Edge 1 => F) S G x).toReal ≤
      colors.card * Real.sqrt ((I.card : ℝ) / p) := by
  classical
  let M := Measure.infinitePi fun _ : Edge 1 => F
  have : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let r := refill S x
  have hr : Measurable r := (measurable_refill S).comp measurable_prodMk_left
  let Q (i : ι) := M.real (E i ∩ r ⁻¹' H) / M.real (E i) - M.real (r ⁻¹' H)
  have hc : d * (condOutside (fun _ : Edge 1 => F) S G x).toReal ≤
      ∑ i ∈ I, (condOutside (fun _ : Edge 1 => F) S (A i) x).toReal :=
    compare_measureReal_mul_le_sum M I (r ⁻¹' G) (fun i => r ⁻¹' A i) (hr hG)
      (fun i hi => hr (hA i hi)) d (fun ξ hξ => hcount (r ξ) hξ)
  have hin (i) (hi : i ∈ I) : (condOutside (fun _ : Edge 1 => F) S (A i) x).toReal ≤ Q i :=
    compare_test_measure_le S (K i) (hKS i hi) x (E i) H (A i) (hE i hi) hH (hA i hi)
      (hloc i hi) (hlower i hi) (hsep i hi) J hJ (hdown i hi)
      ((ENNReal.ofReal_pos.mpr hp).trans_le (hmin i hi))
  refine hc.trans ((Finset.sum_le_sum hin).trans ?_)
  rw [← Finset.sum_fiberwise_of_maps_to hcolor Q]
  calc
    _ ≤ ∑ _c ∈ colors, Real.sqrt ((I.card : ℝ) / p) := by
      refine Finset.sum_le_sum fun c _ => ?_
      let I' := I.filter fun i => color i = c
      have hI : I' ⊆ I := Finset.filter_subset _ _
      have htv := compare_abs_sum_cond_sub_le M I' E hp
        (fun i hi => hE i (hI hi))
        (fun i hi => by
          simpa only [measureReal_def, ENNReal.toReal_ofReal hp.le] using
            ENNReal.toReal_mono (measure_ne_top M _) (hmin i (hI hi)))
        (fun i hi j hj hij => compare_indep_of_locality F
          (hdis i (hI hi) j (hI hj) hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp
          hj).2.symm))
          (hE i (hI hi)) (hE j (hI hj)) (hloc i (hI hi)) (hloc j (hI hj)))
        (hr hH)
      exact (le_abs_self _).trans (htv.trans (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hI) hp.le)))
    _ = _ := by simp

end FPPCurvature
