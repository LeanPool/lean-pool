/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.ConeGraph
public import LeanPool.OpaqueSets.PlanarCompletion
public import LeanPool.OpaqueSets.Reduction

/-! Finite area and rectifiability of compact convex boundaries. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

private theorem unitCone_frontier_faces {k : ℕ} {x : Space k} {z : ℝ}
    (hp : (x, z) ∈ frontier (unitSolidCone (Space k))) :
    ‖x‖ ≤ 1 ∧ (z = 0 ∨ z = 1-‖x‖) := by
  have hmem := (compact_unitSolidCone k).isClosed.frontier_subset hp
  change 0 ≤ z ∧ ‖x‖ + z ≤ 1 at hmem
  refine ⟨by linarith [hmem.1, hmem.2], ?_⟩
  by_contra! hn
  let U := {p : Space k × ℝ | 0 < p.2 ∧ ‖p.1‖ + p.2 < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.norm.add continuous_snd) continuous_const)
  have hi : U ⊆ interior (unitSolidCone (Space k)) :=
    interior_maximal (fun _ h => ⟨h.1.le, h.2.le⟩) ho
  exact hp.2 (hi (show (x, z) ∈ U from ⟨lt_of_le_of_ne hmem.1 (Ne.symm hn.1),
    lt_of_le_of_ne hmem.2 (fun he => hn.2 (by linarith))⟩))

/-- Nearest-point projection from an enclosing cone gives two Lipschitz
charts covering the boundary of any nonempty compact convex set. -/
theorem compact_convex_frontier_measure {m : ℕ} {K : Set (Space (m + 2))}
    (hK : IsCompact K) (hN : K.Nonempty) (hC : Convex ℝ K) :
    Rectifiable (m + 1) (frontier K) ∧ hmeasure (m + 1) (frontier K) ≠ ∞ := by
  classical
  let T := stretchedConeMap (fun _ : Fin (m + 1) => (1 : ℝ)) (fun _ => zero_lt_one) 1 zero_lt_one
  let M := T '' unitSolidCone (Space (m + 1))
  obtain ⟨c, r, _, hr, _, hin, _⟩ := fullBody_ball_radii (full_stretchedCone T)
  obtain ⟨R, hR, hout⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let s := R / r
  have hs : 0 < s := div_pos hR hr
  let F : Space (m + 2) → Space (m + 2) := fun x => s • (x + -c)
  have hshift : Isometry (fun x : Space (m + 2) => x + -c) :=
    Isometry.of_dist_eq fun x y => by simp
  have hF : LipschitzWith (‖s‖₊ * 1) F := (lipschitzWith_smul s).comp hshift.lipschitzWith
  have hhome : IsHomeomorph F :=
    (isHomeomorph_smul₀ hs.ne').comp (Homeomorph.addRight (-c)).isHomeomorph
  have hsub : K ⊆ F '' M := by
    intro x hx
    refine ⟨s⁻¹ • x + c, hin ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      have hnorm : ‖x‖ ≤ R := by simpa using hout hx
      calc
        s⁻¹ * ‖x‖ ≤ s⁻¹ * R := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hs.le)
        _ = r := by
          dsimp only [s]
          field_simp [hR.ne', hr.ne']
    · simp [F, smul_inv_smul₀ hs.ne']
  obtain ⟨P, hP, hcover⟩ := frontier_contraction hK hN hC
    ((full_stretchedCone T).1.image hF.continuous) hsub
  let G := P ∘ F ∘ T
  have hG := hP.comp (hF.comp T.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith)
  let f : Space (m + 1) → Space (m + 2) := fun x => G (x, 0)
  let g : Space (m + 1) → Space (m + 2) := fun x => G (x, 1-‖x‖)
  have hroof : LipschitzWith 1 (fun x : Space (m + 1) => (x, 1-‖x‖)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change max (dist x y) (dist (1-‖x‖) (1-‖y‖)) ≤ (1 : ℝ) * dist x y
    rw [one_mul, max_le_iff, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact ⟨le_rfl, by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y⟩
  have hf := hG.comp (LipschitzWith.prodMk_right (α := Space (m + 1)) (0 : ℝ))
  have hg := hG.comp hroof
  let D := closedBall (0 : Space (m + 1)) 1
  have hfaces : frontier K ⊆ f '' D ∪ g '' D := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hcover hy
    rw [← hhome.image_frontier] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    change u ∈ frontier (T.toContinuousLinearEquiv.toHomeomorph '' unitSolidCone (Space
      (m + 1))) at hu
    rw [← T.toContinuousLinearEquiv.toHomeomorph.image_frontier] at hu
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := hu
    obtain ⟨hx, hz | hz⟩ := unitCone_frontier_faces hp
    · exact Or.inl ⟨x, by simpa [D] using hx, by subst z; rfl⟩
    · exact Or.inr ⟨x, by simpa [D] using hx, by subst z; rfl⟩
  constructor
  · let charts : ℕ → Space (m + 1) → Space (m + 2) := fun i => if i = 0 then f else g
    refine ⟨isClosed_frontier.measurableSet.nullMeasurableSet, fun _ => D, charts, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · exact ⟨_, by simpa [charts, hi, f, G, Function.comp_def] using hf.lipschitzOnWith (s := D)⟩
      · exact ⟨_, by simpa [charts, hi, g, G, Function.comp_def] using hg.lipschitzOnWith (s := D)⟩
    · have hcov : frontier K ⊆ ⋃ i, charts i '' D := by
        intro y hy
        rcases hfaces hy with hf' | hg'
        · exact Set.mem_iUnion.mpr ⟨0, by simpa [charts] using hf'⟩
        · exact Set.mem_iUnion.mpr ⟨1, by simpa [charts] using hg'⟩
      rw [Set.sdiff_eq_empty.mpr hcov, measure_empty]
  · have hD : volume D ≠ ∞ := (isCompact_closedBall (0 : Space (m + 1)) 1).measure_ne_top
    have finite_image {b : NNReal} {q : Space (m + 1) → Space (m + 2)} (hq : LipschitzWith b q) :
        hmeasure (m + 1) (q '' D) ≠ ∞ :=
      ne_top_of_le_ne_top (by finiteness) (graph_measure_le hq D)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨finite_image (q := f) hf,
      finite_image (q := g) hg⟩) ((measure_mono hfaces).trans (measure_union_le _ _))

theorem fullBody_surface_finite {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K) :
    hmeasure (m + 1) (frontier K) ≠ ∞ :=
  (compact_convex_frontier_measure hK.1 (hK.2.2.mono interior_subset) hK.2.1).2

/-- Finite surface measure follows from compact convexity. The remaining inputs
are the planar estimate and the stated slicing data for finite competitors. -/
theorem sharpLower_of_planar_and_sections (Ω : ℕ → Type*) [∀ m, MeasurableSpace (Ω m)]
    (μ : ∀ m, Measure (Ω m)) (hplane : PlanarWidthEstimate (1 / 10 ^ 700))
    (hsections : ∀ (m : ℕ) (K B : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ),
      FullBody K → JohnAxes K a → Rectifiable (m + 1) B → BlocksLines K B →
      hmeasure (m + 1) B ≠ ∞ → Nonempty (SliceData (Ω m) (μ m) K B a)) : SharpLowerClaim := by
  exact sharpLower_of_planar_and_slices Ω μ hplane (fun _ _ => fullBody_surface_finite) hsections

/-- Pointwise strict planar gaps and averaged slicing imply the fixed-body gap. -/
theorem fixedBodyGap_of_strict_planar_slices {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set (Space (m + 2))}
    (hK : FullBody K)
    (hstrict : ∀ L : Set (Space 2), FullBody L → 0 < planarJonesGap L)
    (hcharts : ∀ c : Space (m + 2), ∃ chart : Ω → Space m → PlaneChart m,
      (∀ ω y, dist (chart ω y 0) c ≤ ‖y‖) ∧
      ∀ B : Set (Space (m + 2)), Rectifiable (m + 1) B → BlocksLines K B →
        hmeasure (m + 1) B ≠ ⊤ → Nonempty (FixedBodyCoarea μ chart K B)) :
    ∃ g : ℝ, 0 < g ∧
      hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  exact fullBody_exists_gap_of_planar_strict_and_coarea μ hK (fullBody_surface_finite hK) hstrict
    hcharts

end OpaqueSets
