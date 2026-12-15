/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualSpatialPressureBM
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualOrthogonalPressure
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualSymmetralPressure
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # True finite weighted Minkowski rotation averages at a spherical sea -/
@[expose] public section
noncomputable section
open Set
open scoped Pointwise
namespace C181Broader

/-- A finite weighted Minkowski sum of the actual orthogonal images of A.
The empty sum is the additive identity {0}; normalized positive lists
supply the physical finite averages with no replaced width. -/
def cor3WeightedRotationSum {d : ℕ} (A : Set (PhysicalSpace d))
    (L : List (ℝ × (PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d))) : Set (PhysicalSpace d) :=
  L.foldr (fun q B ↦ q.1 • (q.2 '' A) + B) 0

/-- Positive dilation of an orthogonal image preserves the exact compact
convex body with nonempty interior. -/
theorem cor3_actual_weighted_rotation_geometry {d : ℕ}
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A) (iA : (interior A).Nonempty)
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) {w : ℝ} (hw : 0 < w) :
    IsCompact (w • (Q '' A)) ∧ Convex ℝ (w • (Q '' A)) ∧
      (interior (w • (Q '' A))).Nonempty := by
  have iQ : (interior (Q '' A)).Nonempty := by
    change (interior (Q.toHomeomorph '' A)).Nonempty
    rw [← Q.toHomeomorph.image_interior]
    exact iA.image _
  refine ⟨(hA.image Q.continuous).smul _, (cA.linear_image Q.toLinearEquiv.toLinearMap).smul _, ?_⟩
  rw [interior_smul₀ hw.ne']
  exact iQ.image _

/-- Both summands have full interior, hence so does the actual
Minkowski sum. No replacement by the convex hull occurs. -/
theorem cor3_actual_minkowski_interior {d : ℕ} {A B : Set (PhysicalSpace d)}
    (iA : (interior A).Nonempty) (iB : (interior B).Nonempty) :
    (interior (A + B)).Nonempty := by
  obtain ⟨a, ha⟩ := iA
  obtain ⟨b, hb⟩ := iB
  exact ⟨a + b, subset_interior_add_left (add_mem_add ha (interior_subset hb))⟩

/-- The dimensional pressure root exactly converts its scaling to a
linear weight, at the manuscript's exponent 1/(d+1). -/
theorem cor3_actual_pressure_root_scale (d : ℕ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (b^(d + 1) * x)^(((d : ℝ) + 1)⁻¹) = b * x^(((d : ℝ) + 1)⁻¹) := by
  let e := ((d : ℝ) + 1)⁻¹
  change (b^(d + 1) * x)^e = b * x^e
  rw [Real.mul_rpow (pow_nonneg hb.le _) hx, ← Real.rpow_natCast_mul hb.le]
  have h : (↑(d + 1 : ℕ) : ℝ) * e = 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  rw [h, Real.rpow_one]

/-- A prescribed nonhomothetic first pair gives a fixed strict pressure
gain before taking any small-error orbit average. The positive field is
held fixed after halving both the body and the combined field. -/
theorem cor3_actual_strict_first_rotation_pressure {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A) (iA : (interior A).Nonempty)
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hn : ¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ Q '' A = (fun x => b • x + t) '' A) :
    cor3ActualPressure A (Metric.closedBall 0 r) u <
      cor3ActualPressure ((1 / 2 : ℝ) • (A + Q '' A)) (Metric.closedBall 0 r) u := by
  let F : Set (PhysicalSpace d) := Metric.closedBall 0 r
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr)⟩
  obtain ⟨Qc, Qv, Qi⟩ := cor3_actual_weighted_rotation_geometry A hA cA iA Q (w:=1) one_pos
  rw [one_smul] at Qc Qv Qi
  have hs := (eq21_actual_native_spatial_pressure_bm hd A (Q '' A) F hA cA iA
    Qc Qv Qi Fc Fv Fi hu hu).2 hn
  have hQ : cor3ActualPressure (Q '' A) F u = cor3ActualPressure A F u :=
    cor3_actual_spherical_sea_pressure_orthogonal Q A r u
  rw [hQ] at hs
  have hScale := (eq22_actual_canonical_pressure_scale hd (A + Q '' A) F (hA.add Qc)
    (cA.add Qv) (cor3_actual_minkowski_interior iA Qi) Fc Fv Fi (b:=(1 / 2 : ℝ))
    (by norm_num) (add_nonneg hu.le hu.le)).2
  rw [show (1 / 2 : ℝ) * (u + u)=u by ring] at hScale
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd (A + Q '' A) F (hA.add Qc) Fc (cA.add Qv) Fv
      (cor3_actual_minkowski_interior iA Qi) Fi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hApos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA Fc cA Fv iA Fi
  have W := cor3_actual_pressure_root_scale d (b:=(1 / 2 : ℝ)) (by norm_num) (hPos (u + u)
    (add_pos hu
    hu)).le
  have root : (cor3ActualPressure A F u)^(((d : ℝ) + 1)⁻¹) <
      (cor3ActualPressure ((1 / 2 : ℝ) • (A + Q '' A)) F u)^(((d : ℝ) + 1)⁻¹) := by
    rw [hScale, W]
    linarith only [hs]
  by_contra! hn'
  exact (not_le_of_gt root) (Real.rpow_le_rpow
    (by rw [hScale]; exact mul_nonneg (pow_nonneg (by norm_num) _) (hPos (u + u) (add_pos hu
      hu)).le) hn' (by positivity))

/-- Every nonempty positive finite weighted rotation sum at a spherical
sea has at least the actual mass-scaled pressure root, with the field
scaled by that same total mass. -/
theorem cor3_actual_weighted_rotations_pressure {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A) (iA : (interior A).Nonempty)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (L : List (ℝ × (PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)))
    (hp : ∀ q ∈ L, 0 < q.1) (hL : L ≠ []) :
    let F := Metric.closedBall (0 : PhysicalSpace d) r
    let C := cor3WeightedRotationSum A L
    let m := (L.map Prod.fst).sum
    let e := ((d : ℝ) + 1)⁻¹
    0 < m ∧ IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      m * (cor3ActualPressure A F u)^e ≤ (cor3ActualPressure C F (m * u))^e := by
  let F : Set (PhysicalSpace d) := Metric.closedBall 0 r
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      hr)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA Fc cA Fv iA Fi
  induction L with
  | nil => contradiction
  | cons p L ih =>
    obtain ⟨w, Q⟩ := p
    have hw : 0<w := hp _ List.mem_cons_self
    obtain ⟨Wc, Wv, Wi⟩ := cor3_actual_weighted_rotation_geometry A hA cA iA Q hw
    obtain ⟨Qc, Qv, Qi⟩ := cor3_actual_weighted_rotation_geometry A hA cA iA Q (w:=1) one_pos
    rw [one_smul] at Qc Qv Qi
    have hQ : cor3ActualPressure (Q '' A) F u = cor3ActualPressure A F u :=
      cor3_actual_spherical_sea_pressure_orthogonal Q A r u
    have hW := (eq22_actual_canonical_pressure_scale hd (Q '' A) F Qc Qv Qi Fc Fv Fi hw hu.le).2
    rw [hQ] at hW
    have hW' : (cor3ActualPressure (w • (Q '' A)) F (w * u))^(((d : ℝ) + 1)⁻¹) =
        w * (cor3ActualPressure A F u)^(((d : ℝ) + 1)⁻¹) := by
      rw [hW, cor3_actual_pressure_root_scale d hw (hPos u hu).le]
    cases L with
    | nil =>
      simp only [cor3WeightedRotationSum, List.foldr_cons, List.foldr_nil, add_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      exact ⟨hw, Wc, Wv, Wi, hW'.ge⟩
    | cons q L =>
      have hp' (q' : ℝ × (PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)) (hq : q' ∈ q::L) :
          0 < q'.1 := hp _ (List.mem_cons_of_mem _ hq)
      obtain ⟨hm, Tc, Tv, Ti, Tp⟩ := ih hp' (List.cons_ne_nil _ _)
      let T := cor3WeightedRotationSum A (q::L)
      let m := ((q::L).map Prod.fst).sum
      change 0 < w + m ∧ IsCompact (w • (Q '' A) + T) ∧ Convex ℝ (w • (Q '' A) + T) ∧
        (interior (w • (Q '' A) + T)).Nonempty ∧
        (w + m) * (cor3ActualPressure A F u)^(((d : ℝ) + 1)⁻¹) ≤
          (cor3ActualPressure (w • (Q '' A) + T) F ((w + m) * u))^(((d : ℝ) + 1)⁻¹)
      refine ⟨add_pos hw hm, Wc.add Tc, Wv.add Tv, cor3_actual_minkowski_interior Wi Ti, ?_⟩
      have hsum := (eq21_actual_native_spatial_pressure_bm hd (w • (Q '' A)) T F
        Wc Wv Wi Tc Tv Ti Fc Fv Fi (mul_pos hw hu) (mul_pos hm hu)).1
      rw [hW', ← add_mul] at hsum
      rw [add_mul]
      exact (add_le_add le_rfl Tp).trans hsum

end C181Broader
