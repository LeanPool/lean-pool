/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentLaw
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.Nondegenerate
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.SymmetricIidWalkOscillation
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic

/-!
# Unbounded adjacent-axis difference sums

Differences of neighboring independent weight sequences have arbitrarily large positive partial
sums. Both axis orientations and all lattice starts share one event, giving the random-walk
input in Lemma 5.1 of arXiv:1510.00860v1.
-/

@[expose] public section
open MeasureTheory LPPDifferentiability ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LPP.Busemann

private def rowSites (x : Lattice) (a : ℕ × Fin 2) : Lattice :=
  if a.2 = 0 then x + (((a.1 : ℤ) + 1), (0 : ℤ))
  else x + ((a.1 : ℤ), (1 : ℤ))

private def columnSites (x : Lattice) (a : ℕ × Fin 2) : Lattice :=
  if a.2 = 0 then x + ((0 : ℤ), ((a.1 : ℤ) + 1))
  else x + ((1 : ℤ), (a.1 : ℤ))

-- Independence is within each orientation; the two families can share sites.
private theorem row_sites_injective (x : Lattice) : Function.Injective (rowSites x) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  fin_cases i <;> fin_cases l
  · have hx : x.1 + ((j : ℤ) + 1) = x.1 + ((k : ℤ) + 1) := by
      simpa [rowSites] using congrArg Prod.fst h
    have hjk : j = k := by omega
    subst k
    rfl
  · have hy : x.2 = x.2 + 1 := by
      simpa [rowSites] using congrArg Prod.snd h
    omega
  · have hy : x.2 + 1 = x.2 := by
      simpa [rowSites] using congrArg Prod.snd h
    omega
  · have hx : x.1 + (j : ℤ) = x.1 + (k : ℤ) := by
      simpa [rowSites] using congrArg Prod.fst h
    have hjk : j = k := by omega
    subst k
    rfl

private theorem column_sites_injective (x : Lattice) :
    Function.Injective (columnSites x) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  fin_cases i <;> fin_cases l
  · have hy : x.2 + ((j : ℤ) + 1) = x.2 + ((k : ℤ) + 1) := by
      simpa [columnSites] using congrArg Prod.snd h
    have hjk : j = k := by omega
    subst k
    rfl
  · have hx : x.1 = x.1 + 1 := by
      simpa [columnSites] using congrArg Prod.fst h
    omega
  · have hx : x.1 + 1 = x.1 := by
      simpa [columnSites] using congrArg Prod.fst h
    omega
  · have hy : x.2 + (j : ℤ) = x.2 + (k : ℤ) := by
      simpa [columnSites] using congrArg Prod.snd h
    have hjk : j = k := by omega
    subst k
    rfl

private theorem measurable_row_sum (x : Lattice) (n : ℕ) :
    Measurable (fun ω : LPPDifferentiability.Environment =>
      ∑ j ∈ Finset.range n,
        (ω (x + (((j : ℤ) + 1), (0 : ℤ))) - ω (x + ((j : ℤ), (1 : ℤ))))) := by
  exact (Finset.range n).measurable_fun_sum fun j _ =>
    (measurable_environment_eval (x + (((j : ℤ) + 1), (0 : ℤ)))).sub
      (measurable_environment_eval (x + ((j : ℤ), (1 : ℤ))))

private theorem measurable_column_sum (x : Lattice) (n : ℕ) :
    Measurable (fun ω : LPPDifferentiability.Environment =>
      ∑ j ∈ Finset.range n,
        (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) - ω (x + ((1 : ℤ), (j : ℤ))))) := by
  exact (Finset.range n).measurable_fun_sum fun j _ =>
    (measurable_environment_eval (x + ((0 : ℤ), ((j : ℤ) + 1)))).sub
      (measurable_environment_eval (x + ((1 : ℤ), (j : ℤ))))

private theorem measurableSet_all_nat_thresholds :
    MeasurableSet {ω : LPPDifferentiability.Environment |
      ∀ x : Lattice, ∀ M : ℕ,
        (∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
          (ω (x + (((j : ℤ) + 1), (0 : ℤ))) - ω (x + ((j : ℤ), (1 : ℤ))))) ∧
        (∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
          (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) - ω (x + ((1 : ℤ), (j : ℤ)))))} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro x
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro M
  have hRow : MeasurableSet {ω : LPPDifferentiability.Environment |
      ∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
        (ω (x + (((j : ℤ) + 1), (0 : ℤ))) - ω (x + ((j : ℤ), (1 : ℤ))))} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_row_sum x n)
  have hColumn : MeasurableSet {ω : LPPDifferentiability.Environment |
      ∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
        (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) - ω (x + ((1 : ℤ), (j : ℤ))))} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_column_sum x n)
  exact hRow.inter hColumn

private theorem real_thresholds_of_nat (S : ℕ → ℝ)
    (h : ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < S n) :
    ∀ K : ℝ, ∃ n : ℕ, K < S n := by
  intro K
  obtain ⟨M, hM⟩ := exists_nat_gt K
  obtain ⟨n, hn⟩ := h M
  exact ⟨n, lt_trans hM hn⟩

-- A common proof for either orientation. The injective site map guarantees
-- independence within that orientation, without a claim across orientations.
private theorem ae_unbounded_site_pair_differences
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (site : ℕ × Fin 2 → Lattice) (hsite : Function.Injective site) :
    ∀ᵐ ω ∂environmentLaw μ, ∀ K : ℝ, ∃ n : ℕ,
      K < ∑ j ∈ Finset.range n, (ω (site (j, 0)) - ω (site (j, 1))) := by
  let P := environmentLaw μ
  let Q : Measure (Fin 2 → ℝ) := Measure.infinitePi (fun _ : Fin 2 => μ)
  let D (v : Fin 2 → ℝ) : ℝ := v 0 - v 1
  let ν : Measure ℝ := Q.map D
  let F (ω : LPPDifferentiability.Environment) (n : ℕ) (i : Fin 2) := ω (site (n, i))
  let X (n : ℕ) (ω : LPPDifferentiability.Environment) := D (F ω n)
  have hD : Measurable D := (measurable_pi_apply 0).sub (measurable_pi_apply 1)
  have hF : Measurable F := by
    exact measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun i =>
      measurable_environment_eval (site (n, i))
  have hX (n : ℕ) : Measurable (X n) := by
    exact hD.comp ((measurable_pi_apply n).comp hF)
  have hPath : Measurable (fun ω n => X n ω) := measurable_pi_iff.mpr hX
  -- Reindex the independent site field, then group consecutive pairs by curry.
  have hPairLaw : P.map F = Measure.infinitePi (fun _ : ℕ => Q) := by
    let A (ω : LPPDifferentiability.Environment) (p : ℕ × Fin 2) := ω (site p)
    have hA : Measurable A := measurable_pi_iff.mpr fun p =>
      measurable_environment_eval (site p)
    have hALaw : P.map A = Measure.infinitePi (fun _ : ℕ × Fin 2 => μ) :=
      Measure.map_infinitePi_infinitePi_of_inj hsite
    calc
      P.map F = (P.map A).map (MeasurableEquiv.curry ℕ (Fin 2) ℝ) :=
        (Measure.map_map (MeasurableEquiv.curry ℕ (Fin 2) ℝ).measurable hA).symm
      _ = Measure.infinitePi (fun _ : ℕ => Q) := by
        rw [hALaw]
        exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 2) => μ)
  have hLaw : P.map (fun ω n => X n ω) = Measure.infinitePi (fun _ : ℕ => ν) := by
    have hApplyD : Measurable (fun f : ℕ → Fin 2 → ℝ => fun n => D (f n)) :=
      measurable_pi_iff.mpr fun n => hD.comp (measurable_pi_apply n)
    calc
      P.map (fun ω n => X n ω) =
          (P.map F).map (fun f n => D (f n)) :=
        (Measure.map_map hApplyD hF).symm
      _ = Measure.infinitePi (fun _ : ℕ => ν) := by
        rw [hPairLaw]
        exact Measure.infinitePi_map_pi _ (fun _ => hD)
  have hMarginal (n : ℕ) : P.map (X n) = ν := by
    calc
      P.map (X n) = (P.map (fun ω n => X n ω)).map (fun f => f n) :=
        (Measure.map_map (measurable_pi_apply n) hPath).symm
      _ = ν := by rw [hLaw, Measure.infinitePi_map_eval]
  have hIndep : iIndepFun X P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr
    rw [hLaw]
    congr 1
    funext n
    exact (hMarginal n).symm
  have hIdent (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
    ⟨(hX n).aemeasurable, (hX 0).aemeasurable,
      (hMarginal n).trans (hMarginal 0).symm⟩
  have hToD : IdentDistrib (X 0) D P Q :=
    ⟨(hX 0).aemeasurable, hD.aemeasurable, hMarginal 0⟩
  -- Swapping the two iid coordinates reflects the difference law.
  let swap (v : Fin 2 → ℝ) (i : Fin 2) := v (Equiv.swap (0 : Fin 2) 1 i)
  have hSwapMeas : Measurable swap := by fun_prop
  have hSwapLaw : Q.map swap = Q :=
    Measure.map_infinitePi_infinitePi_of_inj (Equiv.swap (0 : Fin 2) 1).injective
  have hSwapIdent : IdentDistrib (fun v : Fin 2 → ℝ => v) swap Q Q :=
    ⟨measurable_id.aemeasurable, hSwapMeas.aemeasurable, by
      change Q.map id = Q.map swap
      rw [Measure.map_id, hSwapLaw]⟩
  have hDSymm : IdentDistrib D (fun v => -(D v)) Q Q := by
    have h := hSwapIdent.comp hD
    have heq : D ∘ swap = fun v => -(D v) := by
      funext v
      simp only [Function.comp_apply, D, swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    rw [heq] at h
    exact h
  have hSymm : IdentDistrib (X 0) (fun ω => -(X 0 ω)) P P :=
    hToD.trans (hDSymm.trans (hToD.comp measurable_neg).symm)
  -- Agreement almost surely would put the product law on the diagonal.
  have hNonzero : ¬ ∀ᵐ ω ∂P, X 0 ω = 0 := by
    intro hzero
    have hMapped : ∀ᵐ t ∂(P.map (X 0)), t = 0 :=
      (ae_map_iff (hX 0).aemeasurable (measurableSet_singleton (0 : ℝ))).2 hzero
    rw [hToD.map_eq] at hMapped
    have hZeroD : ∀ᵐ v ∂Q, D v = 0 := ae_of_ae_map hD.aemeasurable hMapped
    have hCoordIndep : IndepFun (fun v : Fin 2 → ℝ => v 0)
        (fun v : Fin 2 → ℝ => v 1) Q :=
      (iIndepFun_infinitePi (P := fun _ : Fin 2 => μ)
        (X := fun _ (t : ℝ) => t) (fun _ => measurable_id)).indepFun (by decide)
    have hCoordLaw : Q.map (fun v : Fin 2 → ℝ => (v 0, v 1)) = μ.prod μ := by
      rw [hCoordIndep.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
        (measurable_pi_apply 1).aemeasurable]
      dsimp only [Q]
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hPairMeas : Measurable (fun v : Fin 2 → ℝ => (v 0, v 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hDiagonal : ∀ᵐ p ∂μ.prod μ, p.2 = p.1 := by
      rw [← hCoordLaw]
      exact (ae_map_iff hPairMeas.aemeasurable
        (measurableSet_eq_fun measurable_snd measurable_fst)).2
        (hZeroD.mono fun v hv => (sub_eq_zero.mp hv).symm)
    obtain ⟨c, hc⟩ := (Measure.ae_ae_of_ae_prod hDiagonal).exists
    exact (hμ c).ne ((measure_singleton_eq_one_iff_ae_eq μ c).2 hc)
  exact ProbabilityBasics.ae_unbounded_above_sum_of_symmetric_iid P X hX
    hIndep hIdent hSymm hNonzero

/-- On one common environment event, both adjacent-axis difference walks have
arbitrarily large positive partial sums from every signed site. This is the
isolated symmetric iid walk input of arXiv:1510.00860v1, Lemma 5.1. The
law need only be nondegenerate. -/
theorem exists_full_event_unbounded_adjacent_axis_difference_sums_of_nonpoint_mass
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ) :
    ∃ E : Set Environment,
      MeasurableSet E ∧ environmentLaw μ E = 1 ∧
      ∀ ω ∈ E, ∀ x : Lattice, ∀ K : ℝ,
        (∃ n : ℕ, K < ∑ j ∈ Finset.range n,
          (ω (x + (((j : ℤ) + 1), (0 : ℤ))) -
            ω (x + ((j : ℤ), (1 : ℤ))))) ∧
        (∃ n : ℕ, K < ∑ j ∈ Finset.range n,
          (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) -
            ω (x + ((1 : ℤ), (j : ℤ))))) := by
  have hRow (x : Lattice) : ∀ᵐ ω ∂environmentLaw μ, ∀ K : ℝ, ∃ n : ℕ,
      K < ∑ j ∈ Finset.range n,
        (ω (x + (((j : ℤ) + 1), (0 : ℤ))) - ω (x + ((j : ℤ), (1 : ℤ)))) := by
    simpa [rowSites] using
      ae_unbounded_site_pair_differences μ hμ (rowSites x) (row_sites_injective x)
  have hColumn (x : Lattice) : ∀ᵐ ω ∂environmentLaw μ, ∀ K : ℝ, ∃ n : ℕ,
      K < ∑ j ∈ Finset.range n,
        (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) - ω (x + ((1 : ℤ), (j : ℤ)))) := by
    simpa [columnSites] using
      ae_unbounded_site_pair_differences μ hμ (columnSites x) (column_sites_injective x)
  let E : Set LPPDifferentiability.Environment := {ω | ∀ x : Lattice, ∀ M : ℕ,
    (∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
      (ω (x + (((j : ℤ) + 1), (0 : ℤ))) - ω (x + ((j : ℤ), (1 : ℤ))))) ∧
    (∃ n : ℕ, (M : ℝ) < ∑ j ∈ Finset.range n,
      (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) - ω (x + ((1 : ℤ), (j : ℤ)))))}
  have hMeas : MeasurableSet E := measurableSet_all_nat_thresholds
  have hAE : ∀ᵐ ω ∂environmentLaw μ, ω ∈ E := by
    apply ae_all_iff.mpr
    intro x
    filter_upwards [hRow x, hColumn x] with ω hR hC
    exact fun M => ⟨hR M, hC M⟩
  refine ⟨E, hMeas, (mem_ae_iff_prob_eq_one hMeas).mp hAE, ?_⟩
  intro ω hω x K
  exact ⟨real_thresholds_of_nat _ (fun M => (hω x M).1) K,
    real_thresholds_of_nat _ (fun M => (hω x M).2) K⟩


/-- Under the absolute-moment assumptions, both adjacent-axis difference walks
have arbitrarily large positive partial sums on one event of full measure.
This is the random-walk input to Lemma 5.1 of arXiv:1510.00860v1. -/
theorem exists_full_event_unbounded_adjacent_axis_difference_sums
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (_hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞) :
    ∃ E : Set Environment,
      MeasurableSet E ∧ environmentLaw μ E = 1 ∧
      ∀ ω ∈ E, ∀ x : Lattice, ∀ K : ℝ,
        (∃ n : ℕ, K < ∑ j ∈ Finset.range n,
          (ω (x + (((j : ℤ) + 1), (0 : ℤ))) -
            ω (x + ((j : ℤ), (1 : ℤ))))) ∧
        (∃ n : ℕ, K < ∑ j ∈ Finset.range n,
          (ω (x + ((0 : ℤ), ((j : ℤ) + 1))) -
            ω (x + ((1 : ℤ), (j : ℤ))))) := by
  exact exists_full_event_unbounded_adjacent_axis_difference_sums_of_nonpoint_mass μ hμ

end LPP.Busemann
