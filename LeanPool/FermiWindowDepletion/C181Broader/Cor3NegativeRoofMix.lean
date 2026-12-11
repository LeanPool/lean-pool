/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeDirectionalRoof
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualClosedRoofGeometry
import all LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedExactLatticeDCT
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # The same-degree mixed-field inclusion for the actual C181 negative roofs -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- The common directional characterization used by the actual fixed-cell
torus theorem. The unweighted exterior is held fixed between all bodies. -/
def Cor3HasDirectionalRoof {d : ℕ} (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    (s u : ℝ) (g : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
    (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
    Tendsto (fun n ↦ fun i ↦ ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) →
    Tendsto (fun n ↦ -cor3NegativeMonicLog F E s u n (k n) / (n : ℝ)) atTop (𝓝 (g x))

/-- Coordinate rounding supplies an eventually legal mode sequence at
every interior point and at every integer grade. -/
theorem cor3_interior_grade_rounding {d : ℕ} {F : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ interior F) :
    ∃ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) ∧
      Tendsto (fun n ↦ fun i ↦ ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  refine ⟨(fun n i ↦ ⌊(n : ℝ) * x i⌋), ?_, eq50_dct_floor_slope_tendsto x⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (eq50_dct_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hx)] with n hn h
  exact (eq50_fixed_cell_weighted_ray_slope_mem_iff hn _).mp (interior_subset h)

/-- Actual directional roofs obey the same-degree mixed-field addition law.
The output is evaluated on the Minkowski sum and the two fields physically
add, exactly as printed in Appendix A.4. -/
theorem cor3_negative_directional_roof_add {d : ℕ} {F G : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {s u v : ℝ} {f g h : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s u f)
    (hg : Cor3HasDirectionalRoof G E s v g)
    (hh : Cor3HasDirectionalRoof (F + G) E s (u + v) h)
    {x y : Fin d → ℝ} (hx : x ∈ interior F) (hy : y ∈ interior G) :
    f x + g y ≤ h (x + y) := by
  have hxy : x + y ∈ interior (F + G) :=
    subset_interior_add_left (add_mem_add hx (interior_subset hy))
  obtain ⟨k, hk, lk⟩ := cor3_interior_grade_rounding hx
  obtain ⟨j, hj, lj⟩ := cor3_interior_grade_rounding hy
  have hab : ∀ᶠ n : ℕ in atTop, k n + j n ∈ fixedCellLaurentGrade (F + G) n := by
    filter_upwards [hk, hj] with n h₁ h₂
    change (fun i ↦ ((k n + j n) i : ℝ)) ∈ (n : ℝ) • (F + G)
    rw [smul_add]
    change (fun i ↦ (k n i : ℝ)) ∈ (n : ℝ) • F at h₁
    change (fun i ↦ (j n i : ℝ)) ∈ (n : ℝ) • G at h₂
    have he : (fun i ↦ ((k n + j n) i : ℝ)) =
        (fun i ↦ (k n i : ℝ)) + (fun i ↦ (j n i : ℝ)) := by
      funext i
      simp only [Pi.add_apply, Int.cast_add]
    rw [he]
    exact add_mem_add h₁ h₂
  have lab : Tendsto (fun n ↦ fun i ↦ ((k n + j n) i : ℝ) / (n : ℝ)) atTop (𝓝 (x + y)) := by
    apply (lk.add lj).congr
    intro n
    funext i
    simp only [Pi.add_apply, Int.cast_add, add_div]
  apply le_of_tendsto_of_tendsto ((hf x hx k hk lk).add (hg y hy j hj lj))
    (hh (x + y) hxy (fun n ↦ k n + j n) hab lab)
  filter_upwards [hk, hj] with n h₁ h₂
  have p := cor3_negative_monic_log_add E s u v h₁ h₂
  rw [← add_div, ← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg p) (Nat.cast_nonneg n)

/-- Inclusion of the actual closed, nonnegative filled hypographs, not
just of their interior graph points. Closure preserves addition by
continuity on the product. -/
theorem cor3_negative_actual_closed_roof_add {d : ℕ} {F G : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {s u v : ℝ} {f g h : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s u f)
    (hg : Cor3HasDirectionalRoof G E s v g)
    (hh : Cor3HasDirectionalRoof (F + G) E s (u + v) h) :
    eq21ActualClosedRoof F f + eq21ActualClosedRoof G g ⊆ eq21ActualClosedRoof (F + G) h := by
  let U := {q : (Fin d → ℝ) × ℝ | q.1 ∈ interior F ∧ 0 ≤ q.2 ∧ q.2 ≤ f q.1}
  let V := {q : (Fin d → ℝ) × ℝ | q.1 ∈ interior G ∧ 0 ≤ q.2 ∧ q.2 ≤ g q.1}
  let W := {q : (Fin d → ℝ) × ℝ | q.1 ∈ interior (F + G) ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1}
  change closure U + closure V ⊆ closure W
  have raw : (fun p : ((Fin d → ℝ) × ℝ) × ((Fin d → ℝ) × ℝ) ↦ p.1 + p.2) '' (U ×ˢ V) ⊆ W := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨subset_interior_add_left (add_mem_add ha.1 (interior_subset hb.1)),
      add_nonneg ha.2.1 hb.2.1,
      (add_le_add ha.2.2 hb.2.2).trans (cor3_negative_directional_roof_add hf hg hh ha.1 hb.1)⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  apply closure_mono raw
  apply image_closure_subset_closure_image (continuous_fst.add continuous_snd)
  exact ⟨(a, b), by rw [closure_prod_eq]; exact ⟨ha, hb⟩, rfl⟩

end C181Broader
