/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLawAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Deterministic helpers for `copyPeriodDefect_mean`

Everything here is an identity for every world or every walk.

* `copyInput`: the input actually read by the rule of a prepared copy, so that `copyWalk` is the
translate of the rule
  applied to it (`copyWalk_eq`).
* `copyInput_worldShift`: translating a world by a lattice vector along the nominal line translates
the input of the rule.
* `forwardExcess_reindex`, `occurrencePotential_reindex`: reindexing a walk by an integer occurrence
shift together with a
  lattice translation moves the excess, resp. the potential at an occurrence coordinate, to the
  translated environment.
* `forwardExcess_congr_weights`: the excess of a walk only reads the weights of the edges it
traverses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Translating the base point of a line by a lattice vector along it does not change its strip. -/
theorem stripEdges_add_eq (g : RoadGeometry f) (n : ℕ+) (d : Plane) (s z : ℤ × ℤ) (j : ℤ)
    (hz : toPlane z = (n : ℝ) • ((j : ℝ) • d)) :
    stripEdges g n d (s + z) = stripEdges g n d s := by
  ext e
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have hzd : (1 / (n : ℝ)) • toPlane z = (j : ℝ) • d := by
    rw [hz, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
  simp only [stripEdges, Set.mem_ofPred_eq, toPlane_add_lattice, smul_add, hzd]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t + j, ?_⟩
    convert ht using 3
    module
  · rintro ⟨t, ht⟩
    refine ⟨t - j, ?_⟩
    convert ht using 3
    module

/-- An edge shift along the nominal line preserves membership in the strip. -/
theorem edgeShift_mem_strip_iff (g : RoadGeometry f) (n : ℕ+) (d : Plane) (s z : ℤ × ℤ) (j : ℤ)
    (hz : toPlane z = (n : ℝ) • ((j : ℝ) • d)) (e : Edge) :
    Bridge.edgeShift z e ∈ stripEdges g n d s ↔ e ∈ stripEdges g n d s := by
  have := edgeShift_mem_stripEdges_iff g n d s z e
  rwa [stripEdges_add_eq g n d s z j hz] at this

/-- The input read by the rule of the prepared copy `c` in the world `x`: the mixed configuration
and the label's
private array, both translated by the copy's shift. -/
noncomputable def copyInput (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Config × (π.U.Index → π.U.Sample) :=
  (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 ∘ Bridge.edgeShift
  c.shift,
    (x.2 c.label).1 ∘ π.U.shift c.shift)

/-- The walk of a copy is the translate of the rule applied to its input. -/
theorem copyWalk_eq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    copyWalk π c x =
      translateWalk ((cond c.isB π.roadB.rule π.roadA.rule) (copyInput π c x)) c.shift := rfl

/-- Translating a world by a lattice vector along the nominal line of a copy translates the input of
its rule.
-/
theorem copyInput_worldShift (π : RoadPair P g n) (c : RoadCopy Λ) (z : ℤ × ℤ) (j : ℤ)
    (hz : toPlane z = (n : ℝ) • ((j : ℝ) • copyDirection g c)) (x : World π.U Λ) :
    copyInput π c (worldShift π.U z x) =
      ((copyInput π c x).1 ∘ Bridge.edgeShift z, (copyInput π c x).2 ∘ π.U.shift z) := by
  refine Prod.ext ?_ ?_
  · funext e
    have hcomm : Bridge.edgeShift z (Bridge.edgeShift c.shift e) =
        Bridge.edgeShift c.shift (Bridge.edgeShift z e) := by
      rw [edgeShift_edgeShift, edgeShift_edgeShift, add_comm]
    have hmem := edgeShift_mem_strip_iff g n (copyDirection g c) c.shift z j hz
      (Bridge.edgeShift c.shift e)
    simp only [copyInput, Function.comp_apply, mixConfig, worldShift]
    rw [← hcomm]
    by_cases hm : Bridge.edgeShift c.shift e ∈ stripEdges g n (copyDirection g c) c.shift
    · simp only [hm, hmem.2 hm, ↓reduceIte]
    · have hm' : Bridge.edgeShift z (Bridge.edgeShift c.shift e) ∉
          stripEdges g n (copyDirection g c) c.shift := fun h => hm (hmem.1 h)
      simp only [hm, hm', ↓reduceIte]
  · funext i
    change (x.2 c.label).1 (π.U.shift z (π.U.shift c.shift i)) =
      (x.2 c.label).1 (π.U.shift c.shift (π.U.shift z i))
    rw [← π.U.shift_add, ← π.U.shift_add, add_comm]

/-- The weights of the edges traversed by a walk are all that its excess reads. -/
theorem forwardExcess_congr_weights (h : Plane →L[ℝ] ℝ) (n : ℕ+) {ω ω' : Config}
    (p : ParametrizedWalk)
    (hω : ∀ k : ℤ, ω ⟨s(p.val.1 k, p.val.1 (k + 1)),
        p.property.1 k⟩ = ω' ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩)
    (a b : ℝ) :
    forwardExcess h n ω p a b = forwardExcess h n ω' p a b := by
  unfold forwardExcess fractionalOccurrenceCost
  simp only [hω]

/-- The walk point of a reindexed and translated walk. -/
theorem walkPoint_reindex {p q : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ m : ℤ, p.val.1 (m + k) = q.val.1 m + z) (u : ℝ) :
    walkPoint p (u + k) = walkPoint q u + toPlane z := by
  have hf : u + (k : ℝ) - ((⌊u⌋ + k : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by
    push_cast
    ring
  simp only [walkPoint, Int.floor_add_intCast, hf]
  rw [show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, hv, hv, toPlane_add_lattice, toPlane_add_lattice]
  module

/-- Reindexing a walk by an occurrence shift `k` and a translation `z` moves its excess to the
translated environment.
-/
theorem forwardExcess_reindex (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {p q : ParametrizedWalk}
    (k : ℤ) (z : ℤ × ℤ) (hv : ∀ m : ℤ, p.val.1 (m + k) = q.val.1 m + z) (a b : ℝ) :
    forwardExcess h n ω p (a + k) (b + k) = forwardExcess h n (ω ∘ ⇑(Bridge.edgeShift z)) q a b :=
    by
  have hw : walkPoint p (b + k) - walkPoint p (a + k) = walkPoint q b - walkPoint q a := by
    rw [walkPoint_reindex k z hv, walkPoint_reindex k z hv]
    abel
  unfold forwardExcess fractionalOccurrenceCost
  rw [hw, Int.floor_add_intCast, Int.ceil_add_intCast]
  congr 1
  have himg : Finset.Icc (⌊a⌋ + k) (⌈b⌉ + k) =
      (Finset.Icc ⌊a⌋ ⌈b⌉).map (addRightEmbedding k) := by
    rw [Finset.map_add_right_Icc]
  rw [himg, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hov : Roads.occurrenceOverlap (a + k) (b + k) (addRightEmbedding k m) =
      Roads.occurrenceOverlap a b m := by
    simp only [Roads.occurrenceOverlap, addRightEmbedding_apply, Int.cast_add]
    have e1 : min (b + k) ((m : ℝ) + k + 1) = min b ((m : ℝ) + 1) + k := by
      rw [← min_add_add_right]
      congr 1
      ring
    have e2 : max (a + k) ((m : ℝ) + k) = max a (m : ℝ) + k := by
      rw [← max_add_add_right]
    rw [e1, e2, show min b ((m : ℝ) + 1) + k - (max a (m : ℝ) + k) =
      min b ((m : ℝ) + 1) - max a (m : ℝ) by ring]
  rw [hov]
  congr 1
  have h1 := hv m
  have h2 : p.val.1 (m + k + 1) = q.val.1 (m + 1) + z := by
    rw [show m + k + 1 = (m + 1) + k by omega, hv]
  have hedge : (⟨s(p.val.1 (addRightEmbedding k m), p.val.1 (addRightEmbedding k m + 1)),
      p.property.1 _⟩ :
  Edge) =
      Bridge.edgeShift z ⟨s(q.val.1 m, q.val.1 (m + 1)), q.property.1 m⟩ := by
    refine Subtype.ext ?_
    rw [Bridge.coe_edgeShift]
    simp only [addRightEmbedding_apply, h1, h2, Sym2.map_mk]
  simp only [hedge, Function.comp_apply]

/-- Reindexing a walk by an occurrence shift `k` and a translation `z` moves its potential at an
occurrence coordinate to
the translated environment. -/
theorem occurrencePotential_reindex (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {p q :
ParametrizedWalk}
    (k : ℤ) (z : ℤ × ℤ) (hv : ∀ m : ℤ, p.val.1 (m + k) = q.val.1 m + z) (u : ℝ) :
    occurrencePotential h n ω p (u + k) =
      occurrencePotential h n (ω ∘ ⇑(Bridge.edgeShift z)) q u := by
  have hf : u + (k : ℝ) - ((⌊u⌋ + k : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by
    push_cast
    ring
  unfold occurrencePotential
  rw [Int.floor_add_intCast, hf, show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, hv, hv,
    PotentialIntegrableAux.potential_shift, PotentialIntegrableAux.potential_shift]

/-- The defect of a reindexed walk is the defect in the translated environment. -/
theorem occurrenceDefect_reindex (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {p q : ParametrizedWalk}
    (k : ℤ) (z : ℤ × ℤ) (hv : ∀ m : ℤ, p.val.1 (m + k) = q.val.1 m + z) (a b : ℝ) :
    occurrenceDefect h n ω p (a + k) (b + k) =
      occurrenceDefect h n (ω ∘ ⇑(Bridge.edgeShift z)) q a b := by
  unfold occurrenceDefect
  rw [forwardExcess_reindex h n ω k z hv, occurrencePotential_reindex h n ω k z hv,
    occurrencePotential_reindex h n ω k z hv]

end AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux
