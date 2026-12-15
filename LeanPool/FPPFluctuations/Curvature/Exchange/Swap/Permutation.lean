/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import Mathlib.Data.Set.SymmDiff
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws

/-!
Coordinate swaps in the translated pair of samples (pl:4629, pl:4935).
Each pair of aligned coordinates is either transposed or fixed.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace FPPCurvature

open CurvatureVariance

/-- The coordinates of both samples lying in a region `S` of sample `false` and in its translate by
`a = ō − o` in sample `true` (the identification of pl:4629). -/
def pairRegion (S : Set RCoord) (a : Vertex 1) : Set (Bool × RCoord) :=
  {c | (c.1 = false ∧ c.2 ∈ S) ∨ (c.1 = true ∧ (coordShift a).symm c.2 ∈ S)}

/-- The coordinate map of the swap: `(false, c) ↔ (true, c + a)` for `c ∈ S`, identity elsewhere. -/
noncomputable def regionSwapFun (S : Set RCoord) (a : Vertex 1) (c : Bool × RCoord) :
    Bool × RCoord := by
  classical
  exact if c.1 = false ∧ c.2 ∈ S then (true, coordShift a c.2)
    else if c.1 = true ∧ (coordShift a).symm c.2 ∈ S then (false, (coordShift a).symm c.2)
    else c

open scoped Classical in
private theorem regionSwapFun_false (S : Set RCoord) (a : Vertex 1) (c : RCoord) :
    regionSwapFun S a (false, c) = if c ∈ S then (true, coordShift a c) else (false, c) := by
  classical
  simp [regionSwapFun]

open scoped Classical in
private theorem regionSwapFun_true_shift (S : Set RCoord) (a : Vertex 1) (c : RCoord) :
    regionSwapFun S a (true, coordShift a c) =
      if c ∈ S then (false, c) else (true, coordShift a c) := by
  classical
  simp [regionSwapFun]

theorem regionSwapFun_involutive (S : Set RCoord) (a : Vertex 1) :
    Function.Involutive (regionSwapFun S a) := by
  rintro ⟨b, c⟩
  cases b with
  | false =>
    by_cases hc : c ∈ S <;> simp [regionSwapFun_false, regionSwapFun_true_shift, hc]
  | true =>
    obtain ⟨d, rfl⟩ := (coordShift a).surjective c
    by_cases hd : d ∈ S <;> simp [regionSwapFun_false, regionSwapFun_true_shift, hd]

/-- The swap permutation of coordinates (pl:4935). -/
noncomputable def regionSwapPerm (S : Set RCoord) (a : Vertex 1) : Equiv.Perm (Bool × RCoord) :=
  (regionSwapFun_involutive S a).toPerm

/-- The swap `σ`: interchange all data (primary, secondary, auxiliary) of `S` in sample `false`
with the data of its translate in sample `true` (pl:4935, `σ_r` for `S = 𝒞_r`). -/
noncomputable def regionSwap (S : Set RCoord) (a : Vertex 1) (x : PairSample) : PairSample :=
  fun c => x (regionSwapPerm S a c)

theorem regionSwap_regionSwap (S : Set RCoord) (a : Vertex 1) (x : PairSample) :
    regionSwap S a (regionSwap S a x) = x := by
  funext c
  exact congrArg x (regionSwapFun_involutive S a c)

private theorem regionSwapFun_regionSwapFun_eq_symmDiff (S S' : Set RCoord) (a : Vertex 1)
    (c : Bool × RCoord) :
    regionSwapFun S' a (regionSwapFun S a c) = regionSwapFun (symmDiff S S') a c := by
  obtain ⟨b, c⟩ := c
  cases b with
  | false =>
    by_cases hs : c ∈ S <;> by_cases ht : c ∈ S' <;>
      simp [regionSwapFun_false, regionSwapFun_true_shift, Set.mem_symmDiff, hs, ht]
  | true =>
    obtain ⟨d, rfl⟩ := (coordShift a).surjective c
    by_cases hs : d ∈ S <;> by_cases ht : d ∈ S' <;>
      simp [regionSwapFun_false, regionSwapFun_true_shift, Set.mem_symmDiff, hs, ht]

theorem regionSwap_regionSwap_eq_symmDiff (S S' : Set RCoord) (a : Vertex 1) (x : PairSample) :
    regionSwap S a (regionSwap S' a x) = regionSwap (symmDiff S S') a x := by
  funext c
  exact congrArg x (regionSwapFun_regionSwapFun_eq_symmDiff S S' a c)

theorem regionSwap_comm (S S' : Set RCoord) (a : Vertex 1) (x : PairSample) :
    regionSwap S a (regionSwap S' a x) = regionSwap S' a (regionSwap S a x) := by
  rw [regionSwap_regionSwap_eq_symmDiff, regionSwap_regionSwap_eq_symmDiff, symmDiff_comm]

theorem regionSwap_apply_of_notMem {S : Set RCoord} {a : Vertex 1} (x : PairSample)
    {c : Bool × RCoord} (hc : c ∉ pairRegion S a) : regionSwap S a x c = x c := by
  change x (regionSwapFun S a c) = x c
  have hf : ¬(c.1 = false ∧ c.2 ∈ S) := fun h => hc (Or.inl h)
  have ht : ¬(c.1 = true ∧ (coordShift a).symm c.2 ∈ S) := fun h => hc (Or.inr h)
  simp only [regionSwapFun, ite_eq_right hf, ite_eq_right ht]

theorem measurable_regionSwap (S : Set RCoord) (a : Vertex 1) : Measurable (regionSwap S a) :=
  Measurable.of_eval fun c => measurable_pi_apply (regionSwapPerm S a c)

private theorem regionSwapFun_kind (S : Set RCoord) (a : Vertex 1) (c : Bool × RCoord) :
    (regionSwapFun S a c).2.1 = c.2.1 := by
  unfold regionSwapFun
  split
  · rfl
  · split <;> rfl

theorem measurePreserving_regionSwap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S : Set RCoord) (a : Vertex 1) :
    MeasurePreserving (regionSwap S a) (pairLaw F) (pairLaw F) :=
  measurePreserving_pair_comp_perm F (regionSwapPerm S a) (regionSwapFun_kind S a)

/-- The assignment `(e, f)` (pl:4643): sample `e` with the weights of its region taken from sample
`f`, through the identification. -/
noncomputable def assignment (S : Set RCoord) (a : Vertex 1) (e f : Bool) (x : PairSample) :
    RSample :=
  sampleOf e (if e = f then x else regionSwap S a x)

/-- The swap permutes the assignments by interchanging the second index (pl:4936). -/
theorem assignment_regionSwap (S : Set RCoord) (a : Vertex 1) (e f : Bool) (x : PairSample) :
    assignment S a e f (regionSwap S a x) = assignment S a e (!f) x := by
  cases e <;> cases f <;> simp [assignment, regionSwap_regionSwap]

theorem assignment_self (S : Set RCoord) (a : Vertex 1) (e : Bool) (x : PairSample) :
    assignment S a e e x = sampleOf e x := by
  simp [assignment]

/-- A completion (pl:4644): the hole coordinates `pairRegion H a` of both samples replaced by `ξ`.
-/
noncomputable def completion (H : Set RCoord) (a : Vertex 1) (x ξ : PairSample) : PairSample :=
  refill (pairRegion H a) x ξ

private theorem pairRegion_mono {H S : Set RCoord} (hHS : H ⊆ S) (a : Vertex 1) :
    pairRegion H a ⊆ pairRegion S a := by
  rintro c (⟨hf, hc⟩ | ⟨ht, hc⟩)
  · exact Or.inl ⟨hf, hHS hc⟩
  · exact Or.inr ⟨ht, hHS hc⟩

private theorem regionSwapFun_mem_pairRegion_iff {H S : Set RCoord} (hHS : H ⊆ S)
    (a : Vertex 1) (c : Bool × RCoord) :
    regionSwapFun S a c ∈ pairRegion H a ↔ c ∈ pairRegion H a := by
  have hmap (z : Bool × RCoord) (hz : z ∈ pairRegion H a) :
      regionSwapFun S a z ∈ pairRegion H a := by
    obtain ⟨b, d⟩ := z
    cases b with
    | false =>
      have hd : d ∈ H := by simpa [pairRegion] using hz
      rw [regionSwapFun_false, ite_eq_left (hHS hd)]
      simpa [pairRegion] using hd
    | true =>
      obtain ⟨d, rfl⟩ := (coordShift a).surjective d
      have hd : d ∈ H := by simpa [pairRegion] using hz
      rw [regionSwapFun_true_shift, ite_eq_left (hHS hd)]
      simpa [pairRegion] using hd
  refine ⟨fun hc => ?_, hmap c⟩
  simpa only [regionSwapFun_involutive S a c] using hmap (regionSwapFun S a c) hc

theorem regionSwap_completion {H S : Set RCoord} (hHS : H ⊆ S) (a : Vertex 1) (x ξ : PairSample) :
    regionSwap S a (completion H a x ξ) =
      completion H a (regionSwap S a x) (regionSwap S a ξ) := by
  funext c
  change refill (pairRegion H a) x ξ (regionSwapFun S a c) =
    refill (pairRegion H a) (regionSwap S a x) (regionSwap S a ξ) c
  have hmem := regionSwapFun_mem_pairRegion_iff hHS a c
  by_cases hc : c ∈ pairRegion H a
  · rw [refill_apply_of_mem _ _ (hmem.mpr hc), refill_apply_of_mem _ _ hc]
    rfl
  · rw [refill_apply_of_notMem _ _ (fun h => hc (hmem.mp h)), refill_apply_of_notMem _ _ hc]
    rfl

/-- Swaps of regions `S ⊆` (exterior of `H`) or `S ⊇ H` map the exterior of the hole to itself;
a smaller swap inside the hole leaves the exterior unchanged (pl:4993). -/
theorem regionSwap_apply_of_subset_hole {S H : Set RCoord} (hSH : S ⊆ H) (a : Vertex 1)
    (x : PairSample) {c : Bool × RCoord} (hc : c ∉ pairRegion H a) :
    regionSwap S a x c = x c :=
  regionSwap_apply_of_notMem x (fun h => hc (pairRegion_mono hSH a h))

end FPPCurvature
