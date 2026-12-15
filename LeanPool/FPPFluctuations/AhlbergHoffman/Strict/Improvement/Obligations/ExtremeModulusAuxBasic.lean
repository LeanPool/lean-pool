/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convex geometry in the plane for `extreme_modulus`

Basic facts used for the uniform modulus at an extreme point (Lemma 8.1, `links:extreme`):

* the convex hull of a compact subset of the plane is compact (Carathéodory's theorem);
* the integral of the identity over a set of a finite measure lies in the corresponding multiple of
a
  closed convex set that contains the values;
* a convex combination of an extreme point of a convex set with a point of the set that is not the
  extreme point is not the extreme point.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise

namespace AhlbergHoffman.Strict.Improvement.ExtremeModulusAux

/-- The weights of a convex combination of `n` points. -/
def weights (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi univ (fun _ => Icc (0 : ℝ) 1) ∩ {w | ∑ i, w i = 1}

theorem isCompact_weights (n : ℕ) : IsCompact (weights n) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The convex combination of `n` points with given weights. -/
noncomputable def combo (n : ℕ) (p : (Fin n → ℝ) × (Fin n → Plane)) : Plane :=
  ∑ i, p.1 i • p.2 i

theorem continuous_combo (n : ℕ) : Continuous (combo n) := by
  unfold combo
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-- The set of convex combinations of `n` points of `F`. -/
noncomputable def comboSet (F : Set Plane) (n : ℕ) : Set Plane :=
  combo n '' (weights n ×ˢ Set.pi univ (fun _ => F))

theorem isCompact_comboSet {F : Set Plane} (hF : IsCompact F) (n : ℕ) : IsCompact (comboSet F n) :=
  ((isCompact_weights n).prod (isCompact_univ_pi fun _ => hF)).image (continuous_combo n)

theorem comboSet_subset_convexHull (F : Set Plane) (n : ℕ) : comboSet F n ⊆ convexHull ℝ F := by
  rintro _ ⟨⟨w, x⟩, ⟨hw, hx⟩, rfl⟩
  exact (convex_convexHull ℝ F).sum_mem (fun i _ => (hw.1 i (mem_univ i)).1) hw.2
    (fun i _ => subset_convexHull ℝ F (hx i (mem_univ i)))

theorem convexHull_subset_biUnion_comboSet (F : Set Plane) :
    convexHull ℝ F ⊆ ⋃ n ∈ Finset.range 4, comboSet F n := by
  intro x hx
  obtain ⟨ι, _, z, w, hz, hai, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := AffineIndependent.card_le_finrank_succ hai
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ Plane :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    omega
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨Fintype.card ι, by omega, ⟨fun i => w (e.symm i), fun i => z (e.symm i)⟩, ⟨⟨?_, ?_⟩, ?_⟩,
    ?_⟩
  · intro i _
    refine ⟨(hw _).le, ?_⟩
    have := Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ (e.symm i))
    linarith
  · simp only [mem_ofPred_eq]
    rw [Equiv.sum_comp e.symm w]
    exact hsum
  · intro i _
    exact hz ⟨_, rfl⟩
  · simp only [combo]
    rw [Equiv.sum_comp e.symm (fun i => w i • z i)]
    exact hx

/-- The convex hull of a compact subset of the plane is compact (Carathéodory). -/
theorem isCompact_convexHull {F : Set Plane} (hF : IsCompact F) : IsCompact (convexHull ℝ F) := by
  have : convexHull ℝ F = ⋃ n ∈ Finset.range 4, comboSet F n :=
    Subset.antisymm (convexHull_subset_biUnion_comboSet F)
      (iUnion₂_subset fun n _ => comboSet_subset_convexHull F n)
  rw [this]
  exact Finset.isCompact_biUnion _ fun n _ => isCompact_comboSet hF n

/-- The integral over `T` of a function with values in a closed convex set `K` lies in the multiple
of
`K` by the mass of `T`. -/
theorem setIntegral_mem_smul {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : Set α}
    {f : α → Plane} {K : Set Plane} (hK : Convex ℝ K) (hKc : IsClosed K) (hne : K.Nonempty)
    (hT : ν T ≠ ∞) (hf : ∀ᵐ x ∂ν.restrict T, f x ∈ K) (hi : IntegrableOn f T ν) :
    ∫ x in T, f x ∂ν ∈ ν.real T • K := by
  by_cases h0 : ν T = 0
  · obtain ⟨k, hk⟩ := hne
    refine ⟨k, hk, ?_⟩
    rw [setIntegral_measure_zero f h0]
    simp [measureReal_def, h0]
  · have h1 := hK.set_average_mem hKc h0 hT hf hi
    rw [setAverage_eq] at h1
    have h2 : ν.real T ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos h0 hT).ne'
    refine ⟨_, h1, ?_⟩
    change ν.real T • (ν.real T)⁻¹ • _ = _
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- A proper convex combination of a point of `K` other than the extreme point `a` with any point of
`K` is not `a`. -/
theorem convex_combination_ne {K : Set Plane} (hK : Convex ℝ K) {a : Plane}
    (ha : a ∈ Set.extremePoints ℝ K) {c k : Plane} (hc : c ∈ K) (hca : c ≠ a) (hk : k ∈ K)
    {e : ℝ} (he0 : 0 < e) (he1 : e < 1) : e • c + (1 - e) • k ≠ a := by
  have hKa : Convex ℝ (K \ {a}) := (hK.mem_extremePoints_iff_convex_sdiff.1 ha).2
  have hc' : c ∈ K \ {a} := ⟨hc, hca⟩
  by_cases hka : k = a
  · subst hka
    intro h
    apply hca
    have h2 : e • c = e • k := by
      have : e • c + (1 - e) • k = e • k + (1 - e) • k := by
        rw [h, ← add_smul]; simp
      exact add_right_cancel this
    exact smul_right_injective Plane he0.ne' h2
  · have hk' : k ∈ K \ {a} := ⟨hk, hka⟩
    intro h
    have h3 : e • c + (1 - e) • k ∈ K \ {a} :=
      hKa hc' hk' he0.le (sub_nonneg.2 he1.le) (add_sub_cancel e 1)
    rw [h] at h3
    exact h3.2 rfl

end AhlbergHoffman.Strict.Improvement.ExtremeModulusAux
