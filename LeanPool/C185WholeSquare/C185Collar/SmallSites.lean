/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Marks

/-!
# Small-site events

Compute the mass of configurations with specified low sites.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter C185Square
namespace C185Collar

variable {I : Type*} [Fintype I] {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ}

/-- Product measure with the same real-valued marginal at each site. -/
abbrev iid (μ : Measure ℝ) (I : Type*) [Fintype I] := Measure.pi fun _ : I => μ

theorem low_sites_mass (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r)
    {k : ℕ} (f : Fin k ↪ I) :
    (iid μ I).real {x | ∀ i, x (f i) < s} = (c*s)^k := by
  let S := univ.pi (fun _ : Fin k => Iio s)
  have he : {x : I → ℝ | ∀ i, x (f i) < s} = (fun x i => x (f i)) ⁻¹' S := by
    ext; simp [S]
  rw [he,(sampled_pi μ f f.injective).measureReal_preimage (MeasurableSet.univ_pi
    fun _ => measurableSet_Iio).nullMeasurableSet]
  simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ _ : Fin k, μ.real (Iio s)) = _
  simp [C185Physical.strict_cdf H hs hr]

/-- Extend a four-site embedding by prepending a site outside its range. -/
def fifth (f : Fin 4 ↪ I) (v : I) (hv : v ∉ range f) : Fin 5 ↪ I :=
  ⟨Fin.cons v f, by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro h
      rw [Fin.cons_zero, Fin.cons_succ] at h
      exact False.elim (hv ⟨b, h.symm⟩)
    · intro h
      rw [Fin.cons_succ, Fin.cons_zero] at h
      exact False.elim (hv ⟨a, h⟩)
    · simp [Fin.cons]⟩

theorem low_with_extra (H : C185Physical.LinearTail μ c r) (hs : 0 ≤ s) (hr : s ≤ r)
    (f : Fin 4 ↪ I) (v : I) (hv : v ∉ range f) :
    (iid μ I).real {x | (∀ i, x (f i) < s) ∧ x v < s} = (c*s)^5 := by
  rw [← low_sites_mass H hs hr (fifth f v hv)]
  congr 1
  ext x
  change ((∀ i, x (f i) < s) ∧ x v < s) ↔ ∀ j, x (Fin.cons (α := fun _ => I) v (fun i => f i) j) < s
  constructor
  · rintro ⟨ha, hb⟩
    exact Fin.cases (motive := fun j => x (Fin.cons (α := fun _ => I) v (fun i => f i) j) < s)
      hb (fun j => ha j)
  · intro h; exact ⟨fun i => h i.succ,h 0⟩

end C185Collar
