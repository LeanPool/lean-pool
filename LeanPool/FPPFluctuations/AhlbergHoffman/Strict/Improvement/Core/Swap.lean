/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Interchanging the two road directions

Source: Part V, Section 9 ("Interchanging the two directions gives the construction for a `B`-road")
and Part V, Section 9.5.

The geometry `g` has frame `[v w]⁻¹ : Plane ≃L (Fin 2 → ℝ)`. Composing it with the coordinate swap
of `Fin 2 → ℝ`
exchanges `v` and `w`, hence `A = v + s w` and `B = w + s v`, and keeps the oblique norm (the sup
norm is swap
invariant). So an admissible `B`-road of `g` is an admissible `A`-road of `geometrySwap g` and vice
versa, and
the pair `π` of `g` gives the pair `π.swap` of `geometrySwap g`, with the same private field and the
same value `β`.

All declarations are in `AhlbergHoffman.Strict.Improvement`; the swap of a geometry is the function
`geometrySwap`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The coordinate swap `v ↦ v ∘ (0 1)` of `Fin 2 → ℝ`, as a continuous linear equivalence. -/
noncomputable def coordSwap : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv

theorem coordSwap_apply (v : Fin 2 → ℝ) : coordSwap v = v ∘ Equiv.swap (0 : Fin 2) 1 := rfl

/-- The coordinate swap is an involution. -/
theorem coordSwap_coordSwap (v : Fin 2 → ℝ) : coordSwap (coordSwap v) = v := by
  ext i; fin_cases i <;> simp [coordSwap_apply]

/-- The inverse of the coordinate swap is the coordinate swap. -/
theorem coordSwap_symm_apply (v : Fin 2 → ℝ) : coordSwap.symm v = coordSwap v := by
  rw [ContinuousLinearEquiv.symm_apply_eq]; exact (coordSwap_coordSwap v).symm

/-- The coordinate swap exchanges the two standard basis vectors. -/
theorem coordSwap_single (i : Fin 2) :
    coordSwap (Pi.single i (1 : ℝ)) = Pi.single (Equiv.swap (0 : Fin 2) 1 i) 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [coordSwap_apply]

/-- The sup norm is invariant under the coordinate swap. -/
theorem norm_coordSwap (v : Fin 2 → ℝ) : ‖coordSwap v‖ = ‖v‖ := by
  have key : ∀ w : Fin 2 → ℝ, ‖coordSwap w‖ ≤ ‖w‖ := fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w _
  refine le_antisymm (key v) ?_
  have := key (coordSwap v)
  rwa [coordSwap_coordSwap] at this

/-- The standard basis vectors seen through the swapped frame: `(e ⬝ swap)⁻¹ eᵢ = e⁻¹ e_{(0 1) i}`.
-/
theorem swapFrame_symm_single (e : Plane ≃L[ℝ] (Fin 2 → ℝ)) (i : Fin 2) :
    (e.trans coordSwap).symm (Pi.single i 1) = e.symm (Pi.single (Equiv.swap (0 : Fin 2) 1 i) 1) :=
      by
  change e.symm (coordSwap.symm (Pi.single i 1)) = _
  rw [coordSwap_symm_apply, coordSwap_single]

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The geometry with the two frame vectors interchanged (Part V, Section 9): the frame is composed
with the
coordinate swap, so `v` and `w` change places; the parameter `s` is unchanged. -/
noncomputable def geometrySwap (g : RoadGeometry f) : RoadGeometry f where
  frame := g.frame.trans coordSwap
  rational_basis i j := by
    obtain ⟨q, hq⟩ := g.rational_basis (Equiv.swap (0 : Fin 2) 1 i) j
    exact ⟨q, by rw [swapFrame_symm_single]; exact hq⟩
  in_cone i := by
    obtain ⟨α, β, hα, hβ, h⟩ := g.in_cone (Equiv.swap (0 : Fin 2) 1 i)
    exact ⟨α, β, hα, hβ, by rw [swapFrame_symm_single]; exact h⟩
  s := g.s
  s_pos := g.s_pos
  s_lt := g.s_lt

/-- Swapping twice is the identity. -/
theorem geometrySwap_geometrySwap (g : RoadGeometry f) : geometrySwap (geometrySwap g) = g := by
  cases g with
  | mk frame rb ic s sp sl =>
    have h : (frame.trans coordSwap).trans coordSwap = frame := by
      exact DFunLike.ext _ _ fun x => coordSwap_coordSwap (frame x)
    simp only [geometrySwap, h]

/-- The frame of the swapped geometry is the frame followed by the coordinate swap. -/
theorem geometrySwap_frame (g : RoadGeometry f) (x : Plane) :
    (geometrySwap g).frame x = coordSwap (g.frame x) := rfl

/-- The oblique norm of the swapped geometry equals that of `g` (the sup norm is swap invariant;
Part V, Section 9). -/
theorem norm_swap_frame (g : RoadGeometry f) (x : Plane) :
    ‖(geometrySwap g).frame x‖ = ‖g.frame x‖ :=
  norm_coordSwap _

/-- An admissible road whose frame is replaced by another frame with the same oblique norm
(`‖frame' x‖ = ‖frame x‖` for all `x`): the rule, the locality and the tracking, which read the
  frame only through
its norm, are unchanged. -/
noncomputable def admissibleRoadOfFrameNorm {n : ℕ+} {frame frame' : Plane ≃L[ℝ] (Fin 2 → ℝ)}
    {d : Plane} {r : ℝ} {U : PrivateField} (R : AdmissibleRoad P n frame d r U)
    (h : ∀ x, ‖frame' x‖ = ‖frame x‖) : AdmissibleRoad P n frame' d r U where
  period_lattice := R.period_lattice
  rule := R.rule
  measurable_rule := R.measurable_rule
  tracking := by simpa only [h] using R.tracking
  locality := by
    intro a b hab
    have htube : {x : Plane | ∃ t ∈ Set.Icc a b, ‖frame' (x - t • d)‖ ≤ 10} =
        {x : Plane | ∃ t ∈ Set.Icc a b, ‖frame (x - t • d)‖ ≤ 10} := by
      ext x; simp only [Set.mem_ofPred_eq, h]
    dsimp only
    rw [htube]
    exact R.locality a b hab
  covariance := R.covariance
  finite_period_mean := R.finite_period_mean

/-- An admissible road for the direction `d` is an admissible road for an equal direction `d'`. -/
def admissibleRoadOfDirectionEq {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d d' : Plane} {r : ℝ}
    {U : PrivateField} (R : AdmissibleRoad P n frame d r U) (h : d = d') :
    AdmissibleRoad P n frame d' r U :=
  h ▸ R

/-- Transport along `d = d'` does not change the rule. -/
theorem rule_admissibleRoadOfDirectionEq {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d d' : Plane}
    {r : ℝ} {U : PrivateField} (R : AdmissibleRoad P n frame d r U) (h : d = d') :
    (admissibleRoadOfDirectionEq R h).rule = R.rule := by
  subst h; rfl

/-- The first frame vector of the swapped geometry is the second one of `g`. -/
theorem frameV_swap (g : RoadGeometry f) : frameV (geometrySwap g) = frameW g := by
  unfold frameV frameW
  exact swapFrame_symm_single g.frame 0 |>.trans (by simp)

/-- The second frame vector of the swapped geometry is the first one of `g`. -/
theorem frameW_swap (g : RoadGeometry f) : frameW (geometrySwap g) = frameV g := by
  unfold frameV frameW
  exact swapFrame_symm_single g.frame 1 |>.trans (by simp)

/-- The geometry `g` lies in the `δ`-neighborhood of the endpoints of the face, in one of the two
orientations: its
frame vectors `v, w` are within `δ` of `(a, b)` or of `(b, a)` in the plane norm. These are the
  initial direction
neighborhoods ("choose rational `v, w` in the cone of the face, close to its two endpoints",
  Part V, Section 3.2;
"restrict the neighborhoods of its endpoints once", Part V, Section 3.2), in which the structural
  constants are uniform (Part V, Proposition 3.4 and Sections 7.1, 8.1 and 8.3), and the final
  direction tolerances (Part V, Section 9.5) are smaller such neighborhoods. -/
def NearFaceEndpoints (δ : ℝ) (g : RoadGeometry f) : Prop :=
  (‖frameV g - f.a‖ ≤ δ ∧ ‖frameW g - f.b‖ ≤ δ) ∨ (‖frameV g - f.b‖ ≤ δ ∧ ‖frameW g - f.a‖ ≤ δ)

/-- The neighborhoods of the face endpoints increase with the radius. -/
theorem NearFaceEndpoints.mono {δ δ' : ℝ} {g : RoadGeometry f} (h : NearFaceEndpoints δ g) (hδ : δ ≤
δ') :
    NearFaceEndpoints δ' g := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁.trans hδ, h₂.trans hδ⟩
  · exact Or.inr ⟨h₁.trans hδ, h₂.trans hδ⟩

/-- The neighborhood of the face endpoints is invariant under interchanging the two directions. -/
theorem nearFaceEndpoints_swap (δ : ℝ) (g : RoadGeometry f) :
    NearFaceEndpoints δ (geometrySwap g) ↔ NearFaceEndpoints δ g := by
  unfold NearFaceEndpoints
  rw [frameV_swap, frameW_swap]
  constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩

/-- The `A`-direction of the swapped geometry is the `B`-direction of `g`. -/
theorem directionA_swap (g : RoadGeometry f) : directionA (geometrySwap g) = directionB g := by
  unfold directionA directionB
  rw [frameV_swap, frameW_swap]
  rfl

/-- The `B`-direction of the swapped geometry is the `A`-direction of `g`. -/
theorem directionB_swap (g : RoadGeometry f) : directionB (geometrySwap g) = directionA g := by
  unfold directionA directionB
  rw [frameV_swap, frameW_swap]
  rfl

/-- The pair `π.swap` of the swapped geometry (Part V, Section 9): the same private field, its
`A`-road is the
`B`-road of `π` and its `B`-road is the `A`-road of `π`, each read through the swapped frame (the
  tracking radius
`s/1000` is the same). -/
noncomputable def RoadPair.swap {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) :
    RoadPair P (geometrySwap g) n where
  U := π.U
  roadA := admissibleRoadOfDirectionEq
    (admissibleRoadOfFrameNorm π.roadB (frame' := (geometrySwap g).frame) (norm_swap_frame g))
    (directionA_swap g).symm
  roadB := admissibleRoadOfDirectionEq
    (admissibleRoadOfFrameNorm π.roadA (frame' := (geometrySwap g).frame) (norm_swap_frame g))
    (directionB_swap g).symm

/-- The period mean does not see the replacement of the frame by one with the same norm. -/
theorem periodMean_admissibleRoadOfFrameNorm (h : Plane →L[ℝ] ℝ) {n : ℕ+}
    {frame frame' : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) (hf : ∀ x, ‖frame' x‖ = ‖frame x‖) :
    periodMean h (admissibleRoadOfFrameNorm R hf) = periodMean h R := rfl

/-- The period mean does not see the transport along `d = d'`. -/
theorem periodMean_admissibleRoadOfDirectionEq (h : Plane →L[ℝ] ℝ) {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d d' : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) (hd : d = d') :
    periodMean h (admissibleRoadOfDirectionEq R hd) = periodMean h R := by
  subst hd; rfl

/-- The value of the swapped pair is the value of the pair: the two period means are exchanged
(Part V, Section 3.2, `max_comm`). -/
theorem RoadPair.value_swap {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) :
    π.swap.value = π.value := by
  have hA : periodMean f.h π.swap.roadA = periodMean f.h π.roadB :=
    periodMean_admissibleRoadOfDirectionEq f.h _ _
  have hB : periodMean f.h π.swap.roadB = periodMean f.h π.roadA :=
    periodMean_admissibleRoadOfDirectionEq f.h _ _
  unfold RoadPair.value
  rw [hA, hB, max_comm]

/-- The `A`-road of the swapped pair runs the rule of the `B`-road of `π`. -/
theorem RoadPair.swap_roadA_rule {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) :
    π.swap.roadA.rule = π.roadB.rule :=
  rule_admissibleRoadOfDirectionEq _ _

/-- The `B`-road of the swapped pair runs the rule of the `A`-road of `π`. -/
theorem RoadPair.swap_roadB_rule {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) :
    π.swap.roadB.rule = π.roadA.rule :=
  rule_admissibleRoadOfDirectionEq _ _

end AhlbergHoffman.Strict.Improvement
