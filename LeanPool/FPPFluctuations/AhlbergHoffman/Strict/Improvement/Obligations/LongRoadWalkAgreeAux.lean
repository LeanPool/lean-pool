/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux

/-!
# Helpers for `longRoad_walk_agree`: the walk of `G` near the ends in the two completions

Source: Part V, Section 9.3. The longitudinal road `G = longRoad g n` has its nominal line through
the origin, shift `0`,
and reads the label `(false, 0)`, which both the primary and every alternative completion send to
the master label
`(primary, some (false, 0))` (`completionLabel_offer_long`). Hence the private array and the private
weight copy of `G`
are the same coordinates in the two completions, and the rule inputs of `G` in the two completions
differ only on the
edges of its strip that are retained in one completion and not in the other.

* `abs_abCoord_sub_le`: the `(A, B)` coordinates of a point within `ρ` of the line `{t A}` in the
oblique norm.
* `mem_retained_primary_of_mem_strip`: for `n` large the strip of `G` lies in the band `|ξ₂| ≤ 3s/5`
retained by the
  primary completion.
* `mem_retained_offer_of_mem_tube`: for `L ≥ 17` the radius-eleven tube of the window `[e - 2, e +
2]` of `G` lies in
  the end window `|ξ₁ - e| ≤ L` retained by the alternative completion.
* `copyWalk_record_eq_of_agree`: the record of a copy walk over a window depends only on the inputs
read on the
  radius-eleven tube of the window.
* `walkPoint_eq_of_le`: the positions agree up to the right end of a `WindowAgree` window.
* `walk_agree`: the conclusion of `longRoad_walk_agree` for one world and one end.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.LongRoadWalkAgreeAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The frame coordinates of the multiple `t A` of the road direction `A = v + s w`. -/
theorem frame_smul_directionA (g : RoadGeometry f) (t : ℝ) :
    g.frame (t • directionA g) 0 = t ∧ g.frame (t • directionA g) 1 = t * (g.s : ℝ) := by
  simp [directionA, frameV, frameW]

/-- A point within `ρ` of the line `{t A}` in the oblique norm has `(A, B)` coordinates within
`4ρ/3` of `(t, 0)`.
-/
theorem abs_abCoord_sub_le (g : RoadGeometry f) (y : Plane) (t ρ : ℝ)
    (h : ‖g.frame (y - t • directionA g)‖ ≤ ρ) :
    |abCoord g y 0 - t| ≤ 4 / 3 * ρ ∧ |abCoord g y 1| ≤ 4 / 3 * ρ := by
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
    simpa using this
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h
  obtain ⟨h0, h1⟩ := frame_smul_directionA g t
  have hw0 : |g.frame y 0 - t| ≤ ρ := by
    have e : (g.frame (y - t • directionA g)) 0 = g.frame y 0 - t := by
      rw [map_sub, Pi.sub_apply, h0]
    have := (norm_le_pi_norm (g.frame (y - t • directionA g)) 0).trans h
    rwa [e, Real.norm_eq_abs] at this
  have hw1 : |g.frame y 1 - t * (g.s : ℝ)| ≤ ρ := by
    have e : (g.frame (y - t • directionA g)) 1 = g.frame y 1 - t * (g.s : ℝ) := by
      rw [map_sub, Pi.sub_apply, h1]
    have := (norm_le_pi_norm (g.frame (y - t • directionA g)) 1).trans h
    rwa [e, Real.norm_eq_abs] at this
  have hpos : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have hkey : (4 / 3 * ρ) * (1 - (g.s : ℝ) ^ 2) ≥ (1 + (g.s : ℝ)) * ρ := by
    have := mul_nonneg hρ (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (g.s : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - 4 * (g.s : ℝ)))
    nlinarith
  constructor
  · have e : abCoord g y 0 - t = ((g.frame y 0 - t) - (g.s : ℝ) * (g.frame y 1 - t * (g.s : ℝ))) /
        (1 - (g.s : ℝ) ^ 2) := by
      simp only [abCoord, Matrix.cons_val_zero]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h2 : |(g.frame y 0 - t) - (g.s : ℝ) * (g.frame y 1 - t * (g.s : ℝ))| ≤
        |g.frame y 0 - t| + (g.s : ℝ) * |g.frame y 1 - t * (g.s : ℝ)| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hs0]
    nlinarith
  · have e : abCoord g y 1 = ((g.frame y 1 - t * (g.s : ℝ)) - (g.s : ℝ) * (g.frame y 0 - t)) /
        (1 - (g.s : ℝ) ^ 2) := by
      simp only [abCoord, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h2 : |(g.frame y 1 - t * (g.s : ℝ)) - (g.s : ℝ) * (g.frame y 0 - t)| ≤
        |g.frame y 1 - t * (g.s : ℝ)| + (g.s : ℝ) * |g.frame y 0 - t| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hs0]
    nlinarith


/-! ### The longitudinal road -/

theorem longRoad_isB (g : RoadGeometry f) (n : ℕ+) : (longRoad g n).isB = false := by
  simp [longRoad, gridRoad]

theorem longRoad_label (g : RoadGeometry f) (n : ℕ+) : (longRoad g n).label = (false, 0) := by
  simp [longRoad, gridRoad]

theorem longRoad_shift (g : RoadGeometry f) (n : ℕ+) : (longRoad g n).shift = 0 := by
  simp [longRoad, gridRoad, latticeFloor]

theorem toPlane_zero' : toPlane (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem copyDirection_longRoad (g : RoadGeometry f) (n : ℕ+) :
    copyDirection g (longRoad g n) = directionA g := by
  simp [copyDirection, longRoad_isB]

theorem copyNominal_longRoad (g : RoadGeometry f) (n : ℕ+) (t : ℝ) :
    copyNominal g n (longRoad g n) t = t • directionA g := by
  simp [copyNominal, longRoad_shift, copyDirection_longRoad, toPlane_zero']

theorem mixConfig_of_mem {E : Set Edge} {ω ω' : Config} {e : Edge} (h : e ∈ E) :
    mixConfig E ω ω' e = ω e := by
  simp [mixConfig, h]

theorem mixConfig_of_notMem {E : Set Edge} {ω ω' : Config} {e : Edge} (h : e ∉ E) :
    mixConfig E ω ω' e = ω' e := by
  simp [mixConfig, h]

/-- For `n` large the strip of `G` lies in the band `|ξ₂| ≤ 3s/5` retained by the primary
completion.
-/
theorem mem_retained_primary_of_mem_strip (g : RoadGeometry f) (n : ℕ+) (L : ℕ)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) {e : Edge}
    (he : e ∈ stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift) :
    e ∈ retainedEdges g n L .primary := by
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  obtain ⟨t, ht⟩ := he
  rw [longRoad_shift, copyDirection_longRoad, toPlane_zero', smul_zero, zero_add] at ht
  have hK : latticeConstant g / n ≤ (g.s : ℝ) / 4 := by
    rw [div_le_iff₀ hnpos]; linarith
  have h2 := (abs_abCoord_sub_le g _ t _ ht).2
  change |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1| ≤ 3 * (g.s : ℝ) / 5
  have hK' : latticeConstant g / (n : ℝ) = latticeConstant g / n := rfl
  linarith

/-- For `L ≥ 17` the radius-eleven tube of the window `[e - 2, e + 2]` of `G` lies in the end window
`|ξ₁ - e| ≤ L`
retained by the alternative completion. -/
theorem mem_retained_offer_of_mem_tube (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (hL : 17 ≤ L) (m : ℤ)
    (c : Fin 4) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {e' : Edge}
    (h : edgeMidpoint e' ∈ copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 2)) :
    e' ∈ retainedEdges g n L (.offer m c) := by
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := h
  rw [copyNominal_longRoad] at ht
  have h1 := (abs_abCoord_sub_le g _ t _ ht).1
  have hL' : (17 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - (e : ℝ)| ≤ L := by
    have h4 : |t - (e : ℝ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    calc _ = |(abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - t) + (t - (e : ℝ))| := by ring_nf
      _ ≤ |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e') 0 - t| + |t - (e : ℝ)| := abs_add_le _ _
      _ ≤ L := by linarith
  change _ ∨ _ ∨ _
  rcases he with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)


/-! ### Records of copy walks that read equal inputs on the tube -/

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- The record of a copy walk over a window depends only on the rule inputs on the radius-eleven
tube of the copy
over the window: two worlds that give the copy the same private array and the same
  physical-or-private weights at
every edge whose midpoint lies in the tube have the same record. -/
theorem copyWalk_record_eq_of_agree {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) {A B : ℝ} (hAB : A ≤ B) (x y : World π.U Λ)
    (hu : (x.2 c.label).1 = (y.2 c.label).1)
    (hω : ∀ e : Edge, edgeMidpoint e ∈ copyTube g n c A B →
      mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 e =
        mixConfig (stripEdges g n (copyDirection g c) c.shift) y.1 (y.2 c.label).2 e) :
    roadRecord (copyWalk π c x) A B hAB = roadRecord (copyWalk π c y) A B hAB := by
  have hex : ∃ R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U,
      R.rule = cond c.isB π.roadB.rule π.roadA.rule := by
    rcases c with ⟨isB, shift, label⟩
    cases isB
    · exact ⟨π.roadA, rfl⟩
    · exact ⟨π.roadB, rfl⟩
  obtain ⟨R, hR⟩ := hex
  have hρ := roadRecord_eq_of_inputs R hAB
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 ∘
        Bridge.edgeShift c.shift, (x.2 c.label).1 ∘ π.U.shift c.shift)
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) y.1 (y.2 c.label).2 ∘
        Bridge.edgeShift c.shift, (y.2 c.label).1 ∘ π.U.shift c.shift)
    (fun e he => hω _ (edgeMidpoint_edgeShift_mem g n hn c A B he))
    (fun i _ => by simp only [Function.comp_apply, hu])
  simp only [copyWalk, ← hR]
  change roadRecord (translateRoad _ c.shift) A B hAB = roadRecord (translateRoad _ c.shift) A B hAB
  rw [roadRecord_translate, roadRecord_translate, hρ]

/-! ### Positions of a `WindowAgree` up to the right end -/

theorem walkPoint_eq_of_le {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) {u : ℝ}
    (hu1 : cutParameter p A ≤ u) (hu2 : u ≤ lastParameter p B) :
    walkPoint q (u + κ) = walkPoint p u := by
  rcases hu2.lt_or_eq with hlt | heq
  · exact h.walkPoint_eq hu1 hlt
  · have hf1 : ⌊cutParameter p A⌋ ≤ ⌊u⌋ := Int.floor_mono hu1
    have hf0 : ⌊u⌋ ≤ ⌈lastParameter p B⌉ := by
      have : (⌊u⌋ : ℝ) ≤ ⌈lastParameter p B⌉ :=
        (Int.floor_le u).trans (heq ▸ Int.le_ceil _)
      exact_mod_cast this
    have hv0 := h.vertex ⌊u⌋ (Finset.mem_Icc.mpr ⟨hf1, hf0⟩)
    have hf : u + (κ : ℝ) - ((⌊u⌋ + κ : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by push_cast; ring
    by_cases hint : u - (⌊u⌋ : ℝ) = 0
    · simp only [walkPoint, Int.floor_add_intCast, hf, hint, sub_zero, one_smul, zero_smul,
    add_zero]
      rw [hv0]
    · have hlt' : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (fun hh => hint (by linarith))
      have hf2 : ⌊u⌋ + 1 ≤ ⌈lastParameter p B⌉ := by
        have : (⌊u⌋ : ℝ) < ⌈lastParameter p B⌉ := lt_of_lt_of_le hlt' (heq ▸ Int.le_ceil _)
        have := Int.cast_lt.mp this
        omega
      have hv1 := h.vertex (⌊u⌋ + 1) (Finset.mem_Icc.mpr ⟨by omega, hf2⟩)
      simp only [walkPoint, Int.floor_add_intCast, hf]
      rw [show ⌊u⌋ + κ + 1 = (⌊u⌋ + 1) + κ by omega, hv0, hv1]


/-! ### The walk of `G` near an end -/

/-- Near the cut `e` the inputs of `G` coincide in the primary and in an alternative completion: its
private array
and private weight copy are the same coordinates, and every edge of its strip meeting the
  radius-eleven tube of the
window `[e - 2, e + 2]` is retained in both completions. -/
theorem long_inputs_agree {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel)
    {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) :
    ((completionWorld π L .primary x).2 (longRoad g n).label).1 =
        ((completionWorld π L (.offer m c) x).2 (longRoad g n).label).1 ∧
      ∀ e' : Edge, edgeMidpoint e' ∈ copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 2) →
        mixConfig (stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift)
            (completionWorld π L .primary x).1 ((completionWorld π L .primary x).2 (longRoad g
            n).label).2 e' =
          mixConfig (stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift)
            (completionWorld π L (.offer m c) x).1
            ((completionWorld π L (.offer m c) x).2 (longRoad g n).label).2 e' := by
  have hP : (completionWorld π L .primary x).2 (longRoad g n).label = x.2 (.primary, some (false,
  0)) := by
    rw [longRoad_label]; rfl
  have hO : (completionWorld π L (.offer m c) x).2 (longRoad g n).label = x.2 (.primary, some
  (false, 0)) := by
    rw [longRoad_label]
    change x.2 (completionLabel (.offer m c) (false, 0)) = _
    rw [completionLabel_offer_long]
  refine ⟨by rw [hP, hO], fun e' he' => ?_⟩
  by_cases hs : e' ∈ stripEdges g n (copyDirection g (longRoad g n)) (longRoad g n).shift
  · rw [mixConfig_of_mem hs, mixConfig_of_mem hs]
    have h1 : e' ∈ retainedEdges g n L .primary := mem_retained_primary_of_mem_strip g n L hKs hs
    have h2 : e' ∈ retainedEdges g n L (.offer m c) :=
      mem_retained_offer_of_mem_tube g n L hL m c he he'
    change mixConfig (retainedEdges g n L .primary) x.1 (x.2 (.primary, none)).2 e' =
      mixConfig (retainedEdges g n L (.offer m c)) x.1 (x.2 (.offer m c, none)).2 e'
    rw [mixConfig_of_mem h1, mixConfig_of_mem h2]
  · rw [mixConfig_of_notMem hs, mixConfig_of_notMem hs, hP, hO]


/-- The nominal clock and position of the walk of `G` near the end `e` agree, up to the shift
`longShift`, in the
primary and an alternative completion. -/
theorem walk_agree {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L)
    (hK : latticeConstant g ≤ n) (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) {e : ℤ} (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) (u :
    ℝ)
    (hu1 : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u)
    (hu2 : (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2) :
    (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        (u + longShift π L (.offer m c) e x) =
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ∧
    walkPoint (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (u + longShift π L (.offer m c) e x) =
      walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u := by
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  obtain ⟨hu, hω⟩ := long_inputs_agree π L hL hKs m c x he
  have hrec := copyWalk_record_eq_of_agree hK π (longRoad g n) hAB.le
    (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) hu hω
  obtain ⟨κ, hκ⟩ := windowAgree_of_record_eq (ω := 0) (ω' := 0) hAB hrec (fun _ _ => rfl)
  have hshift : longShift π L (.offer m c) e x = κ := by
    have h := hκ.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩
    unfold longShift copyCut
    rw [h]; ring
  rw [hshift]
  have hl : cutParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ) - 2)
  ≤ u :=
    (cutParameter_le_iff _ _ _).mpr hu1
  have hr : u ≤ lastParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ)
  + 2) :=
    (le_lastParameter_iff _ _ _).mpr hu2
  exact ⟨hκ.clock u ⟨hl, hr⟩, walkPoint_eq_of_le hκ hl hr⟩

end AhlbergHoffman.Strict.Improvement.LongRoadWalkAgreeAux
