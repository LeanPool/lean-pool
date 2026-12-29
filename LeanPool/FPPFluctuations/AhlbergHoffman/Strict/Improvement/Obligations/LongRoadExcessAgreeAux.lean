/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgreeAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLaw

/-!
# Helpers for `longRoad_excess_agree`: the forward excess of `G` near the ends

Source: Part V, Section 9.3. The forward excess of `G` between two occurrences within two nominal
units of an
end `e` is read in the primary completion and, after the index shift `longShift`, in an alternative
completion. The
two walks of `G` are reindexings of each other on the window `[e - 2, e + 2]` of nominal levels
(`LongRoadWalkAgreeAux.walk_agree`, through `WindowAgree`), so it remains to show that the two
completions pay the same
weight on the edges of the primary walk over the window.

* `cost_eq_of_le`, `forwardExcess_eq_of_le`: transport of the fractional occurrence cost and of the
forward excess
  through a `WindowAgree`, up to and including the right end `lastParameter p B` of the window.
* `copyWalk_tracking_ae`: the walk of a prepared copy tracks its nominal line almost surely in every
completion of
  the master world (the clause of `AdmissibleRoad.tracking`, transported by `prepare_law` and
  `completion_law`).
* `mem_retained_primary_of_tracking`: an edge of a walk of `G` tracking its nominal line lies in the
band `|ξ₂| ≤ 3s/5`
  retained by the primary completion.
* `long_weights_agree`: every edge of the primary walk of `G` over the window `[e - 2, e + 2]` is
retained in both
  completions, hence carries the same physical weight in both.
* `excess_agree`: the conclusion of `longRoad_excess_agree` for one world and one end.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.LongRoadWalkAgreeAux
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.LongRoadExcessAgreeAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Transport of the forward excess through a `WindowAgree` up to the right end -/

/-- The fractional occurrence cost between `a ≤ b ≤ lastParameter p B` is transported by a
`WindowAgree`.
-/
theorem cost_eq_of_le {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) {a b : ℝ}
    (ha : cutParameter p A ≤ a) (hb : b ≤ lastParameter p B) :
    fractionalOccurrenceCost ω' q (a + κ) (b + κ) = fractionalOccurrenceCost ω p a b := by
  unfold fractionalOccurrenceCost
  rw [Int.floor_add_intCast, Int.ceil_add_intCast, ← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [addRightEmbedding_apply]
  rw [occurrenceOverlap_add]
  by_cases hkb : (k : ℝ) < b
  · have hk1 : ⌊cutParameter p A⌋ ≤ k := le_trans (Int.floor_mono ha) (Finset.mem_Icc.mp hk).1
    have hk2 : k + 1 ≤ ⌈lastParameter p B⌉ := by
      have h1 : (k : ℝ) < ⌈lastParameter p B⌉ :=
        lt_of_lt_of_le (lt_of_lt_of_le hkb hb) (Int.le_ceil _)
      have := Int.cast_lt.mp h1
      omega
    have hv0 := h.vertex k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hv1 := h.vertex (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
    have he : (⟨s(q.val.1 (k + κ), q.val.1 (k + κ + 1)), q.property.1 (k + κ)⟩ : Edge) =
        ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ := by
      apply Subtype.ext
      change s(_, _) = s(_, _)
      rw [hv0, show k + κ + 1 = (k + 1) + κ by omega, hv1]
    rw [he, h.weight k (Finset.mem_Ico.mpr ⟨hk1, by omega⟩)]
  · rw [occurrenceOverlap_eq_zero (not_lt.mp hkb), zero_mul, zero_mul]

/-- The forward excess between `a ≤ b` inside the window `[cutParameter p A, lastParameter p B]` is
transported by a
`WindowAgree`, including at the right end of the window. -/
theorem forwardExcess_eq_of_le {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+) {a b : ℝ}
    (ha : cutParameter p A ≤ a) (hab : a ≤ b) (hb : b ≤ lastParameter p B) :
    forwardExcess hh n ω' q (a + κ) (b + κ) = forwardExcess hh n ω p a b := by
  unfold forwardExcess
  rw [cost_eq_of_le h ha hb, walkPoint_eq_of_le h ha (hab.trans hb),
    walkPoint_eq_of_le h (ha.trans hab) hb]

/-! ### Tracking of the walk of a prepared copy in a completion -/

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- The walk of a prepared copy tracks its nominal line almost surely in every completion of the
master world: the
tracking clause of the road, transported along the law of the prepared input (`prepare_law`),
  the lattice translation
and the law of the completion (`completion_law`). -/
theorem copyWalk_tracking_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (L : ℕ) (κ :
    Completion)
    (c : RoadCopy (Bool × ℤ)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c (completionWorld π L κ x)) u -
        (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c (completionWorld π L κ x)).val.2 u •
          copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let := π.U.sampleMeasurable
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hshift := measurePreserving_shiftInput hPF π.U c.shift
  have hcomp := hshift.comp hlaw
  have htrack : ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint ((cond c.isB π.roadB.rule π.roadA.rule) q) u -
        ((cond c.isB π.roadB.rule π.roadA.rule) q).val.2 u • copyDirection g c)‖ ≤
            (g.s : ℝ) / 1000 :=
        by
    cases hb : c.isB
    · simpa [copyDirection, hb] using π.roadA.tracking
    · simpa [copyDirection, hb] using π.roadB.tracking
  have hgrid : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ u : ℝ,
      ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift -
        (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000 := by
    filter_upwards [hcomp.quasiMeasurePreserving.ae htrack] with x hx u
    have hu := hx u
    rw [← tracking_translateWalk n (copyDirection g c) _ c.shift u] at hu
    exact hu
  exact (CompletionWorldLawAux.completion_law hPF π L κ).quasiMeasurePreserving.ae hgrid

/-! ### The weights on the edges of `G` over the window -/

/-- An edge of a walk tracking the nominal line `{t A}` lies in the band `|ξ₂| ≤ 3s/5` retained by
the primary
completion. -/
theorem mem_retained_primary_of_tracking (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (w :
ParametrizedWalk)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint w u - (1 / (n : ℝ)) • toPlane (0 : ℤ × ℤ)
    -
      w.val.2 u • directionA g)‖ ≤ (g.s : ℝ) / 1000) (j : ℤ) :
    (⟨s(w.val.1 j, w.val.1 (j + 1)), w.property.1 j⟩ : Edge) ∈ retainedEdges g n L .primary := by
  have h := htrack ((j : ℝ) + 1 / 2)
  rw [walkPoint_intCast_add_half, toPlane_zero', smul_zero, sub_zero] at h
  have hmid : edgeMidpoint (⟨s(w.val.1 j, w.val.1 (j + 1)), w.property.1 j⟩ : Edge) =
      midpoint ℝ (toPlane (w.val.1 j)) (toPlane (w.val.1 (j + 1))) := edgeMidpoint_eq rfl
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  have h2 := (abs_abCoord_sub_le g _ _ _ h).2
  let e : Edge := ⟨s(w.val.1 j, w.val.1 (j + 1)), w.property.1 j⟩
  change |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1| ≤ 3 * (g.s : ℝ) / 5
  dsimp only [e]
  rw [hmid]
  linarith

/-- Over the window `[e - 2, e + 2]` of nominal levels, the primary walk of `G` traverses only edges
retained in both
completions, so the two completions pay the same weight on them. -/
theorem long_weights_agree {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L)
    (hK : latticeConstant g ≤ n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
      walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u -
        (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
        (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u •
          copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000) {j : ℤ}
    (hj : j ∈ Finset.Ico
      ⌊cutParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ) - 2)⌋
      ⌈lastParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ) + 2)⌉) :
    (completionWorld π L (.offer m c) x).1
        ⟨s((copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 j,
            (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 (j + 1)),
          (copyWalk π (longRoad g n) (completionWorld π L .primary x)).property.1 j⟩ =
      (completionWorld π L .primary x).1
        ⟨s((copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 j,
            (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 (j + 1)),
          (copyWalk π (longRoad g n) (completionWorld π L .primary x)).property.1 j⟩ := by
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  set w := copyWalk π (longRoad g n) (completionWorld π L .primary x) with hw
  have hmid := walk_midpoint_mem g n hK (longRoad g n) w hAB.le htrack hj
  have hem : edgeMidpoint (⟨s(w.val.1 j, w.val.1 (j + 1)), w.property.1 j⟩ : Edge) ∈
      copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 2) := by
    rw [edgeMidpoint_eq (rfl : (⟨s(w.val.1 j, w.val.1 (j + 1)), w.property.1 j⟩ : Edge).val = _)]
    exact hmid
  have h1 : (⟨s(w.val.1 j, w.val.1 (j + 1)),
      w.property.1 j⟩ : Edge) ∈ retainedEdges g n L .primary := by
    refine mem_retained_primary_of_tracking g n L w ?_ j
    intro u
    have := htrack u
    rwa [longRoad_shift, copyDirection_longRoad] at this
  have h2 : (⟨s(w.val.1 j, w.val.1 (j + 1)),
      w.property.1 j⟩ : Edge) ∈ retainedEdges g n L (.offer m c) :=
    mem_retained_offer_of_mem_tube g n L hL m c he hem
  change mixConfig (retainedEdges g n L (.offer m c)) x.1 (x.2 (.offer m c, none)).2 _ =
    mixConfig (retainedEdges g n L .primary) x.1 (x.2 (.primary, none)).2 _
  rw [mixConfig_of_mem h2, mixConfig_of_mem h1]

/-! ### The forward excess of `G` near an end -/

/-- The forward excess of `G` between two occurrences within two nominal units of the end `e`
agrees, up to the shift
`longShift`, in the primary and an alternative completion, for a world whose primary walk of `G`
  tracks its line. -/
theorem excess_agree {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (L : ℕ) (hL : 17 ≤ L)
    (hK : latticeConstant g ≤ n) (m : ℤ) (c : Fin 4) (x : World π.U BlockLabel) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
      walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u -
        (1 / (n : ℝ)) • toPlane (longRoad g n).shift -
        (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u •
          copyDirection g (longRoad g n))‖ ≤ (g.s : ℝ) / 1000)
    (hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n) (u : ℝ)
    (hu1 : (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u)
    (u' : ℝ) (huu' : u ≤ u')
    (hu'2 : (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u' ≤ (e : ℝ) + 2) :
    forwardExcess f.h n (completionWorld π L (.offer m c) x).1
        (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (u + longShift π L (.offer m c) e x) (u' + longShift π L (.offer m c) e x) =
      forwardExcess f.h n (completionWorld π L .primary x).1
        (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u u' := by
  have hAB : (e : ℝ) - 2 < (e : ℝ) + 2 := by linarith
  obtain ⟨hu, hω⟩ := long_inputs_agree π L hL hKs m c x he
  have hrec := copyWalk_record_eq_of_agree hK π (longRoad g n) hAB.le
    (completionWorld π L .primary x) (completionWorld π L (.offer m c) x) hu hω
  obtain ⟨κ, hκ⟩ := windowAgree_of_record_eq hAB hrec (fun j hj => long_weights_agree π L hL hK m c
  x he htrack hj)
  have hshift : longShift π L (.offer m c) e x = κ := by
    have h := hκ.cutParameter_eq (t := (e : ℝ) - 1) ⟨by linarith, by linarith⟩
    unfold longShift copyCut
    rw [h]; ring
  rw [hshift]
  have hl : cutParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ) - 2)
  ≤ u :=
    (cutParameter_le_iff _ _ _).mpr hu1
  have hr : u' ≤ lastParameter (copyWalk π (longRoad g n) (completionWorld π L .primary x)) ((e : ℝ)
  + 2) :=
    (le_lastParameter_iff _ _ _).mpr hu'2
  exact forwardExcess_eq_of_le hκ f.h n hl huu' hr

end AhlbergHoffman.Strict.Improvement.LongRoadExcessAgreeAux
