/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofThreeActualBodies
public import LeanPool.FermiWindowDepletion.C181Broader.CanonicalConvexHardHoleRate
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofWeakBM
import all LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Uncentered Fermi Weak BM -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace C181Broader

private theorem shift_add_image {d : ℕ} (a b : PhysicalSpace d) (F G : Set (PhysicalSpace d)) :
    physicalTranslate (a + b) (F + G) = physicalTranslate a F + physicalTranslate b G := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨a + x, ⟨x, hx, rfl⟩, b + y, ⟨y, hy, rfl⟩, by ac_rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, add_mem_add hx hy, by change (a + b) + (x + y)=(a + x) + (b + y); ac_rfl⟩

/-- The weak hard Brunn–Minkowski shape part for arbitrary compact convex
occupied bodies with interior. Each J is defined by the actual angular hard
Fredholm coefficient sequence BEFORE a random process is chosen, so the
statement does not rely on a hypothetical random configuration's existence. -/
theorem uncentered_Fermi_hard_weak_BM {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ha : IsCompact A) (ca : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (hf : ∀ i, IsCompact (F i)) (cf : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (hs : F 2 = F 0 + F 1) :
    ∃ J : Fin 3 → ℝ, (∀ i, 0 < J i ∧ IsCanonicalHardHoleRate A (F i) (J i)) ∧
      (J 0)^((d : ℝ) + 1)⁻¹ + (J 1)^((d : ℝ) + 1)⁻¹ ≤ (J 2)^((d : ℝ) + 1)⁻¹ := by
  classical
  obtain ⟨a, haI⟩ := ai
  obtain ⟨p, hp⟩ := fi 0
  obtain ⟨q, hq⟩ := fi 1
  let b : Fin 3 → PhysicalSpace d := ![p, q, p + q]
  have hb : ∀ i, b i ∈ interior (F i) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · change p + q ∈ interior (F 2)
      rw [hs]
      exact subset_interior_add (add_mem_add hp hq)
  let D := physicalTranslate (-a) A
  let P (i : Fin 3) := physicalTranslate (-(b i)) (F i)
  obtain ⟨hc, cv, oz⟩ := centered_body ha ca haI
  have good (i : Fin 3) : IsCompact (P i) ∧ Convex ℝ (P i) ∧ (0 : PhysicalSpace d) ∈ interior (P i)
    :=
    centered_body (hf i) (cf i) (hb i)
  have add : P 2 = P 0 + P 1 := by
    change physicalTranslate (-(p + q)) (F 2) = physicalTranslate (-p) (F 0) + physicalTranslate
      (-q)
      (F 1)
    rw [hs, neg_add, shift_add_image]
  obtain ⟨J, act, K, main, plus⟩ := hardRoof_three_actual_bodies hd D hc cv oz P (fun i => (good
    i).1)
    (fun i => (good i).2.1) (fun i => (good i).2.2) add
  have rate (i : Fin 3) : IsCanonicalHardHoleRate A (F i) (J i) :=
    (canonical_rate_translate (-a) (-(b i)) A (F i) (J i)).mp
      (plane_action_rate_canonical hd D (P i) hc (good i).1 (main i).2.1 (main i).2.2.1)
  refine ⟨J, fun i => ⟨(main i).1, rate i⟩, ?_⟩
  exact physical_roof_weak_BM K (fun i => (main i).2.2.2.1) (fun i => (main i).2.2.2.2.1)
    plus J (fun i => (main i).1) (fun i => (main i).2.2.2.2.2.2.2)

end C181Broader
