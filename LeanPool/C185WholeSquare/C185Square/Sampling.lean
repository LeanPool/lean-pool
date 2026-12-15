/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Packing
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Square sampling

Independent square-grid draws and their restrictions to disjoint blocks.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
namespace C185Square

/-- Product of the site measure over all sites of the square. -/
abbrev grid (N : ℕ) (μ : Measure ℝ) := Measure.pi fun _ : Site N => μ

/-- Product of the site measure over the `m + 1` sites of a single block. -/
abbrev oneBlock (m : ℕ) (μ : Measure ℝ) := Measure.pi fun _ : Fin (m + 1) => μ

/-- Read the raw heights at all sites of every packed block. -/
def extract (N m : ℕ) (x : Site N → ℝ) (b : Fin (blocks N m)) (k : Fin (m + 1)) :=
  x (siteAt N m (b,k))

theorem sampled_pi {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : J → I) (hg : Function.Injective g) :
    MeasurePreserving (fun (x : I → ℝ) j => x (g j)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have h := iIndepFun_pi (μ := fun _ : I => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h' := h.precomp hg
  have hh := h'.map_fun_eq_pi_map (fun j => (measurable_pi_apply (g j)).aemeasurable)
  change (Measure.pi fun _ : I => μ).map (fun x j => x (g j)) =
    Measure.pi (fun j => (Measure.pi fun _ : I => μ).map (Function.eval (g j))) at hh
  simp only [(measurePreserving_eval (fun _ : I => μ) _).map_eq] at hh
  exact ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),hh⟩

/-- Measurably read all retained raw heights on the same (N+1)-square.
Disjointness and the product law yield exact independence for every N,m. -/
theorem extract_preserves (N m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (extract N m) (grid N μ)
      (Measure.pi fun _ : Fin (blocks N m) => oneBlock m μ) := by
  let e := MeasurableEquiv.curry (Fin (blocks N m)) (Fin (m + 1)) ℝ
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (Measure.pi fun _ => oneBlock m μ) := by
    refine ⟨e.measurable,?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : Fin (blocks N m)) (_ : Fin (m + 1)) => μ)
  exact he.comp (sampled_pi μ _ (siteAt_injective N m))

end C185Square
