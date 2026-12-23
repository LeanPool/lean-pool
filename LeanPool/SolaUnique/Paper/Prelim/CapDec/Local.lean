/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Cap Dec: Local -/

public section

open MeasureTheory Set TopologicalSpace

namespace PLaplace.Paper

private theorem isPolar_image_sUnion {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Q : Opens (Fin n → ℝ)} {D : Set (Set Q)} (hD : D.Countable)
    (hpolar : ∀ E ∈ D, IsPolar p (Subtype.val '' E)) :
    IsPolar p (Subtype.val '' (⋃₀ D)) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simpa only [sUnion_empty, image_empty] using (isPolar_empty (n := n) hp)
  obtain ⟨E, hE⟩ := (Set.countable_iff_exists_surjective hne).mp hD
  rw [sUnion_eq_iUnion, ← hE.iUnion_comp (fun A : D => (A : Set Q)), image_iUnion]
  exact isPolar_iUnion hp fun j => hpolar (E j) (E j).property

/-- `cap-dec#local`: the Riesz measure on an arbitrary open set
splits into a diffuse part and a part carried by a polar Borel set. -/
theorem cap_dec.local {n : ℕ} (p : ℝ) (hp : 2 < p) (_hpn : p < (n : ℝ))
    (Q : Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (μ : Measure Q) (hμ : Positive.IsRieszMeasure Q b u μ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ μd μc : Measure Q,
      μ = μd + μc ∧
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) ∧
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0 := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  let : IsLocallyFiniteMeasure μ := hμ.2.2.1
  let C : Set (Set Q) := {E | MeasurableSet E ∧ IsPolar p (Subtype.val '' E)}
  -- Local finiteness gives σ-finiteness, so countably many polar Borel sets capture
  -- every polar Borel set up to a μ-null remainder.
  obtain ⟨D, hDC, hD, hcover⟩ :=
    μ.exists_ae_subset_biUnion_countable (C := C) fun E hE => hE.1
  let N := ⋃₀ D
  have hN : MeasurableSet N := MeasurableSet.sUnion hD fun E hE => (hDC hE).1
  have hNpolar : IsPolar p (Subtype.val '' N) :=
    isPolar_image_sUnion (by linarith) hD fun E hE => (hDC hE).2
  refine ⟨μ.restrict Nᶜ, μ.restrict N, (μ.restrict_compl_add_restrict hN).symm, ?_,
    N, hN, hNpolar, ?_⟩
  · intro E hE hEpolar
    rw [Measure.restrict_apply hE]
    exact ae_subset.mp (hcover E ⟨hE, hEpolar⟩)
  · rw [Measure.restrict_apply hN.compl, compl_inter_self, measure_empty]

end PLaplace.Paper

end
