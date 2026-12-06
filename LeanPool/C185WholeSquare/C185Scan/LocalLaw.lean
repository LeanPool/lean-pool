/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Words

/-! Actual iid factorization for two physically disjoint vertex stencils,
and the material's true active-edge bound. -/

@[expose] public section

noncomputable section
open MeasureTheory C185Square Set
namespace C185Scan

theorem sampled_pair_mass {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : J ↪ I) (g : K ↪ I)
    (hd : ∀ j k, f j ≠ g k) {E : Set (J → ℝ)} {F : Set (K → ℝ)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (Measure.pi fun _ : I => μ).real {x | (fun j => x (f j)) ∈ E ∧ (fun k => x (g k)) ∈ F} =
      (Measure.pi fun _ : J => μ).real E * (Measure.pi fun _ : K => μ).real F := by
  let u : J ⊕ K → I := Sum.elim f g
  have hu : Function.Injective u := by
    rintro (j|k) (j'|k') h
    · exact congrArg Sum.inl (f.injective h)
    · exact False.elim (hd _ _ h)
    · exact False.elim (hd _ _ h.symm)
    · exact congrArg Sum.inr (g.injective h)
  let ψ : (I → ℝ) → (J → ℝ) × (K → ℝ) := fun x =>
    ((fun j => x (f j)),(fun k => x (g k)))
  have hp : MeasurePreserving ψ (Measure.pi fun _ : I => μ)
      ((Measure.pi fun _ : J => μ).prod (Measure.pi fun _ : K => μ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ K => μ)).comp (sampled_pi μ u hu)
  change _ = _
  have he : {x : I → ℝ | (fun j => x (f j)) ∈ E ∧ (fun k => x (g k)) ∈ F}
      = ψ ⁻¹' (E ×ˢ F) := rfl
  rw [he,hp.measureReal_preimage (hE.prod hF).nullMeasurableSet,measureReal_prod_prod]

/-- Two-site heights whose threshold comparison yields a nonblank letter. -/
def active (s : ℝ) : Set (Fin 2 → ℝ) := {x | cell 1 s x 0 ≠ 0}

theorem measurable_active (s : ℝ) : MeasurableSet (active s) := by
  have h := (measurable_pi_apply (0 : Fin 1)).comp (measurable_cell 1 s)
  exact h (measurableSet_singleton (0 : Fin 3)).compl

theorem actual_active_low {a b s : ℝ} (hs : 0 ≤ s) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : C185Square.code s a b ≠ 0) : a<s ∨ b<s := by
  unfold C185Square.code at h
  split at h
  · rename_i ht
    exact Or.inl (ht.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hb hs]))
  · split at h
    · rename_i ht
      exact Or.inr (ht.trans_le (by nlinarith [mul_le_mul_of_nonneg_left ha hs]))
    · exact False.elim (h rfl)

theorem active_mass_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r) :
    (oneBlock 1 μ).real (active s) ≤ 2*(c*s) := by
  let A (i : Fin 2) : Set (Fin 2 → ℝ) := {x | x i < s}
  have bound : ∀ᵐ x ∂(oneBlock 1 μ), ∀ i, x i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin 2 => μ)
      i).quasiMeasurePreserving.ae H.supported
  have he : (oneBlock 1 μ).real (active s) ≤ (oneBlock 1 μ).real (A 0 ∪ A 1) := by
    rw [measureReal_def,measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [bound] with x hx hx'
    change C185Square.code s (x 0) (x 1) ≠ 0 at hx'
    exact actual_active_low hs (hx 0).2 (hx 1).2 hx'
  have mv (i : Fin 2) : (oneBlock 1 μ).real (A i) = c*s := by
    change (oneBlock 1 μ).real ((fun x => x i) ⁻¹' Iio s) = _
    rw [(measurePreserving_eval (fun _ : Fin 2 => μ) i).measureReal_preimage
      measurableSet_Iio.nullMeasurableSet]
    exact C185Physical.strict_cdf H hs hr
  have hh := he.trans (measureReal_union_le (A 0) (A 1))
  rw [mv,mv] at hh
  linarith

end C185Scan
