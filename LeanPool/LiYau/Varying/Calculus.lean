/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Family

/-! # Stable calculus of parameter-dependent coefficients -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : ℝ → E → F}

theorem Family.add (c : Family f) (d : Family g) : Family (fun r x => f r x + g r x) :=
  (c.pair d).post (u:=fun z => z.1 + z.2) (by fun_prop)

theorem Family.sub (c : Family f) (d : Family g) : Family (fun r x => f r x - g r x) :=
  (c.pair d).post (u:=fun z => z.1 - z.2) (by fun_prop)

theorem Family.apply {h : ℝ → E → (F →L[ℝ] G)} (c : Family h) (d : Family f) :
    Family (fun r x => h r x (f r x)) :=
  (c.pair d).post (u:=fun z => z.1 z.2) (by fun_prop)

theorem Family.sum [Fintype ι] {h : ι → ℝ → E → F} (c : ∀ i, Family (h i)) :
    Family (fun r x => ∑ i, h i r x) := by
  classical
  suffices ∀ s : Finset ι, Family (fun r x => ∑ i ∈ s, h i r x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Family.const contDiff_const
  | insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (c i).add ih

/-- A regular parameterized family of smooth vector fields. -/
abbrev Fields (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {u : ℝ → VF E // Family (fun r => (u r).val)}
/-- A regular parameterized family of smooth scalar coefficients. -/
abbrev Coefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {u : ℝ → Coeff E // Family (fun r => (u r).val)}

/-- Regard a fixed vector field as a constant parameterized family. -/
def fixed (X : VF E) : Fields E := ⟨fun _ => X,Family.const X.property⟩

/-- The parameterwise bracket of two regular vector-field families. -/
def commutator (X Y : Fields E) : Fields E :=
  ⟨fun r => bracket (X.val r) (Y.val r),
    (Y.property.deriv.apply X.property).sub (X.property.deriv.apply Y.property)⟩

variable [FiniteDimensional ℝ E]

/-- The divergence of a regular vector-field family as a regular coefficient family. -/
def div (X : Fields E) : Coefficients E := by
  refine ⟨fun r => divergence (X.val r),?_⟩
  let B := Module.finBasis ℝ E
  let J := Fin (Module.finrank ℝ E)
  exact Family.sum (h:=fun i : J => fun r z =>
    fderiv ℝ (VectorForm.coeff (X.val r).val i) z (B i)) fun i =>
    (X.property.post ((B.coord i).toContinuousLinearMap.contDiff)).deriv.apply
      (Family.const contDiff_const)

end
end LiYau.Varying
