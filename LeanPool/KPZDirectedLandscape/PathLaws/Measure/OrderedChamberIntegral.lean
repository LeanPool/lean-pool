/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

/-! Integration of symmetric functions over the ordered chamber. -/

@[expose] public section

open MeasureTheory Set Function

namespace PathLaws

private theorem ae_injective_coordinates (n : ℕ) :
    ∀ᵐ w : Fin n → ℝ ∂volume, Injective w := by
  cases n with
  | zero => exact Filter.Eventually.of_forall Function.injective_of_subsingleton
  | succ n =>
    have hne (i j : Fin (n + 1)) (hij : i ≠ j) :
        ∀ᵐ w : Fin (n + 1) → ℝ ∂volume, w i ≠ w j := by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      -- Fubini removes a tie by integrating a singleton in one coordinate.
      have hp : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume, p.1 ≠ p.2 k := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
          ((measurable_pi_apply k).comp measurable_snd)).compl).2
        exact Filter.Eventually.of_forall fun r =>
          (Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) k r).mono
            (fun _ h => h.symm)
      exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
        i).quasiMeasurePreserving.ae hp
    filter_upwards [Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j =>
        Filter.eventually_all.2 fun hij : i ≠ j => hne i j hij] with w hw
    exact fun i j h => by_contra fun hij => hw i j hij h

private theorem measurableSet_permuted_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {w : Fin n → ℝ | StrictMono (w ∘ σ)} := by
  simp only [StrictMono, comp_apply, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private theorem pairwise_disjoint_permuted_chambers (n : ℕ) :
    Pairwise (Disjoint on (fun σ : Equiv.Perm (Fin n) =>
      {w : Fin n → ℝ | StrictMono (w ∘ σ)})) := by
  intro σ τ hστ
  apply Set.disjoint_left.2
  intro w hσ hτ
  have hw : Injective w := hσ.injective.of_comp_right σ.surjective
  have heq := Tuple.unique_monotone hσ.monotone hτ.monotone
  apply hστ
  apply Equiv.ext
  intro i
  exact hw (congrFun heq i)

/-- A permutation-invariant integrable function has one factorial of its total integral
on the strictly ordered chamber, as used in the proof of `prop:KMG`(iii). -/
theorem integral_strictMono_eq_integral_div_factorial {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (volume : Measure (Fin n → ℝ)))
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) w, f (fun i => w (σ i)) = f w) :
    IntegrableOn f {w : Fin n → ℝ | StrictMono w} volume ∧
      (∫ w in {w : Fin n → ℝ | StrictMono w}, f w ∂volume) =
        (∫ w, f w ∂volume) / (n.factorial : ℝ) := by
  classical
  refine ⟨hf.integrableOn, ?_⟩
  let W := fun σ : Equiv.Perm (Fin n) => {w : Fin n → ℝ | StrictMono (w ∘ σ)}
  -- Sorting partitions the configurations whose coordinates have no ties.
  have hcover : ∀ᵐ w : Fin n → ℝ ∂volume, w ∈ ⋃ σ, W σ := by
    filter_upwards [ae_injective_coordinates n] with w hw
    exact Set.mem_iUnion.2 ⟨Tuple.sort w,
      (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)⟩
  -- Every chamber has the same integral by invariance of product volume.
  have hequal (σ : Equiv.Perm (Fin n)) :
      (∫ w in W σ, f w ∂volume) =
        ∫ w in {w : Fin n → ℝ | StrictMono w}, f w ∂volume := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have he : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have he_apply (w : Fin n → ℝ) : e w = fun i => w (σ i) := by
      funext i
      simpa only [Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ)
          σ.symm w (σ i))
    simpa only [he_apply, hperm, W, Set.preimage_ofPred_eq, Function.comp_def] using
      he.setIntegral_preimage_emb e.measurableEmbedding f
      {w : Fin n → ℝ | StrictMono w}
  -- Summing the disjoint chambers gives the factorial multiple.
  have hsum : (∫ w, f w ∂volume) =
      (n.factorial : ℝ) * ∫ w in {w : Fin n → ℝ | StrictMono w}, f w ∂volume := by
    calc
      _ = ∫ w in ⋃ σ, W σ, f w ∂volume := integral_eq_setIntegral hcover f
      _ = ∑ σ, ∫ w in W σ, f w ∂volume := integral_iUnion_fintype
        measurableSet_permuted_chamber (pairwise_disjoint_permuted_chambers n)
        (fun _ => hf.integrableOn)
      _ = _ := by simp only [hequal, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact (eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))).2 (by
    rw [hsum, mul_comm])

end PathLaws
