/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw

/-!
# Ordering independent real time coordinates

The equal-time diagonals have measure zero. For a symmetric measurable
nonnegative integrand the finite cube integral is the number of
permutations times the single strict chamber integral.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

/-- Pairwise equality of two distinct coordinates is a null event. -/
theorem ae_timeCoordinate_ne (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ t : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ), t i ≠ t j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
    have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ≠ p.2 k} := by
      have hk : Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      exact (measurableSet_eq_fun measurable_fst hk).compl
    have ha : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂μ.prod ν, p.1 ≠ p.2 k := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      exact Eventually.of_forall fun x =>
        (Measure.ae_eval_ne (fun _ : Fin n => μ) k x).mono fun _ h => h.symm
    exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ)
      i).quasiMeasurePreserving.ae ha)

/-- Off a null set, no two of the finitely many time coordinates agree. -/
theorem ae_injective_timeCoordinates (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) :
    ∀ᵐ t : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => μ), Function.Injective t := by
  apply ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  · exact (ae_timeCoordinate_ne μ i j hij).mono fun _ h heq => (h heq).elim

/-- The chamber of tuples made strictly increasing by permutation `σ`. -/
def timeChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {t | StrictMono (t ∘ σ)}

/-- The chamber of strictly increasing time coordinates. -/
def strictTimeSimplex (n : ℕ) : Set (Fin n → ℝ) := {t | StrictMono t}

theorem measurableSet_timeChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (timeChamber σ) := by
  have h : timeChamber σ = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j,
      {t : Fin n → ℝ | t (σ i) < t (σ j)} := by
    ext t
    simp [timeChamber, StrictMono]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

theorem measurableSet_strictTimeSimplex (n : ℕ) :
    MeasurableSet (strictTimeSimplex n) := by
  exact measurableSet_timeChamber (Equiv.refl (Fin n))

private theorem injective_of_mem_timeChamber {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {t : Fin n → ℝ} (ht : t ∈ timeChamber σ) : Injective t := by
  intro i j hij
  have h : (t ∘ σ) (σ.symm i) = (t ∘ σ) (σ.symm j) := by simpa using hij
  have hEq := (show StrictMono (t ∘ σ) from ht).injective h
  simpa using congrArg σ hEq

theorem pairwiseDisjoint_timeChamber (n : ℕ) :
    Pairwise (Disjoint on (timeChamber (n := n))) := by
  intro σ τ hne
  refine Set.disjoint_left.2 fun t hσ hτ => hne ?_
  apply Equiv.ext
  intro j
  apply injective_of_mem_timeChamber hσ
  exact congrFun (Tuple.unique_monotone
    (show StrictMono (t ∘ σ) from hσ).monotone
    (show StrictMono (t ∘ τ) from hτ).monotone) j

theorem iUnion_timeChamber (n : ℕ) :
    (⋃ σ : Equiv.Perm (Fin n), timeChamber σ) = {t | Function.Injective t} := by
  ext t
  constructor
  · intro ht
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 ht
    exact injective_of_mem_timeChamber hσ
  · intro ht
    exact Set.mem_iUnion.2 ⟨Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective
      ((show Injective t from ht).comp (Tuple.sort t).injective)⟩

private theorem measurePreserving_timePermutation (μ : Measure ℝ) [IsFiniteMeasure μ]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun t : Fin n → ℝ => t ∘ σ)
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) := by
  have hr := measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
    (fun _ : Fin n => μ) σ.symm
  have he : (fun t : Fin n → ℝ => t ∘ σ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm) := by
    funext t j
    symm
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin n => ℝ) t (σ j))
  rw [he]
  exact hr

private theorem lintegral_timeChamber_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsymm : ∀ t, F (t ∘ σ) = F t) :
    (∫⁻ t in timeChamber σ, F t ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫⁻ t in strictTimeSimplex n, F t ∂Measure.pi (fun _ : Fin n => μ) := by
  classical
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  let G := (strictTimeSimplex n).indicator F
  have hm : Measurable G := hF.indicator (measurableSet_strictTimeSimplex n)
  have hG (t : Fin n → ℝ) : (timeChamber σ).indicator F t = G (t ∘ σ) := by
    by_cases ht : t ∈ timeChamber σ
    · have hp : t ∘ σ ∈ strictTimeSimplex n := ht
      simp only [G, indicator_of_mem ht, indicator_of_mem hp, hsymm t]
    · have hp : t ∘ σ ∉ strictTimeSimplex n := ht
      simp only [G, indicator_of_notMem ht, indicator_of_notMem hp]
  calc
    _ = ∫⁻ t, (timeChamber σ).indicator F t ∂ν :=
      (lintegral_indicator (measurableSet_timeChamber σ) F).symm
    _ = ∫⁻ t, G (t ∘ σ) ∂ν := lintegral_congr hG
    _ = ∫⁻ t, G t ∂ν :=
      (measurePreserving_timePermutation μ σ).hasLaw.lintegral_comp hm.aemeasurable
    _ = _ := lintegral_indicator (measurableSet_strictTimeSimplex n) F

/-- A symmetric nonnegative measurable integrand on an independent time
cube contributes `n!` copies of the unique strictly increasing chamber. -/
theorem lintegral_timeProduct_eq_factorial_simplex
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) t, F (t ∘ σ) = F t) :
    (∫⁻ t, F t ∂Measure.pi (fun _ : Fin n => μ)) =
      (n.factorial : ℝ≥0∞) *
        (∫⁻ t in strictTimeSimplex n, F t ∂Measure.pi (fun _ : Fin n => μ)) := by
  classical
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  let chambers := ⋃ σ : Equiv.Perm (Fin n), timeChamber σ
  let c := ∫⁻ t in strictTimeSimplex n, F t ∂ν
  have hcover : (univ : Set (Fin n → ℝ)) =ᵐ[ν] chambers := by
    filter_upwards [ae_injective_timeCoordinates μ n] with t ht
    simp [chambers, iUnion_timeChamber, ht]
  calc
    _ = ∫⁻ t in chambers, F t ∂ν := by
      simpa only [Measure.restrict_univ] using (setLIntegral_congr (f := F) hcover)
    _ = ∑' σ : Equiv.Perm (Fin n), ∫⁻ t in timeChamber σ, F t ∂ν :=
      lintegral_iUnion measurableSet_timeChamber (pairwiseDisjoint_timeChamber n) F
    _ = ∑' _ : Equiv.Perm (Fin n), c :=
      tsum_congr fun σ => lintegral_timeChamber_eq μ σ F hF (hsymm σ)
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_perm, Fintype.card_fin]

/-- The requested closed-interval time cube, with Lebesgue time measure in each coordinate. -/
theorem lintegral_Icc_timeCube_eq_factorial_simplex (T : ℝ)
    {n : ℕ} (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) t, F (t ∘ σ) = F t) :
    (∫⁻ t, F t ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))) =
      (n.factorial : ℝ≥0∞) *
        (∫⁻ t in strictTimeSimplex n, F t ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0
            T))) :=
  lintegral_timeProduct_eq_factorial_simplex _ F hF hsymm

end C187.PassB
