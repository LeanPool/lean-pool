/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTrackingAux

/-!
# Pointwise translation covariance of the copy quantities (helpers for `markedGauge_translate`)

Translating every input of a world by the lattice vector `z` (`worldShift`) moves the walk of a copy
to the walk of the
copy whose lattice shift is increased by `z`; the forward excess is therefore unchanged
(`copyForward_worldShift`), and the conditioning window moves along
(`mem_gaugeWindow_translate_iff`). All of these
are identities for every world.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Lattice translation of every input of a world by `z`: the physical weights and each label's
private weights are
composed with `edgeShift z`, each private array with `U.shift z`. -/
def worldShift (U : PrivateField) {Λ : Type} (z : ℤ × ℤ) (x : World U Λ) : World U Λ :=
  (x.1 ∘ ⇑(Bridge.edgeShift z),
    fun ℓ => ((x.2 ℓ).1 ∘ ⇑(U.shift z), (x.2 ℓ).2 ∘ ⇑(Bridge.edgeShift z)))

/-- The copy with the lattice shift increased by `z`. -/
def RoadCopy.translate (c : RoadCopy Λ) (z : ℤ × ℤ) : RoadCopy Λ :=
  ⟨c.isB, c.shift + z, c.label⟩

theorem edgeShift_edgeShift (s z : ℤ × ℤ) (e : Edge) :
    Bridge.edgeShift z (Bridge.edgeShift s e) = Bridge.edgeShift (s + z) e := by
  rw [add_comm, Bridge.edgeShift_add]
  rfl

theorem worldShift_comp (U : PrivateField) (z w : ℤ × ℤ) (x : World U Λ) :
    worldShift U w (worldShift U z x) = worldShift U (z + w) x := by
  refine Prod.ext ?_ ?_
  · funext e
    change x.1 (Bridge.edgeShift z (Bridge.edgeShift w e)) = x.1 (Bridge.edgeShift (z + w) e)
    rw [Bridge.edgeShift_add]
    rfl
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      change (x.2 ℓ).1 (U.shift z (U.shift w i)) = (x.2 ℓ).1 (U.shift (z + w) i)
      rw [U.shift_add]
    · funext e
      change (x.2 ℓ).2 (Bridge.edgeShift z (Bridge.edgeShift w e)) =
        (x.2 ℓ).2 (Bridge.edgeShift (z + w) e)
      rw [Bridge.edgeShift_add]
      rfl

theorem worldShift_zero (U : PrivateField) (x : World U Λ) : worldShift U 0 x = x := by
  refine Prod.ext ?_ ?_
  · funext e
    change x.1 (Bridge.edgeShift 0 e) = x.1 e
    rw [Bridge.edgeShift_zero]
    rfl
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      change (x.2 ℓ).1 (U.shift 0 i) = (x.2 ℓ).1 i
      rw [U.shift_zero]
      rfl
    · funext e
      change (x.2 ℓ).2 (Bridge.edgeShift 0 e) = (x.2 ℓ).2 e
      rw [Bridge.edgeShift_zero]
      rfl

theorem edgeMidpoint_edgeShift (z : ℤ × ℤ) (e : Edge) :
    edgeMidpoint (Bridge.edgeShift z e) = edgeMidpoint e + toPlane z := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ a b =>
    change midpoint ℝ (toPlane (a + z)) (toPlane (b + z)) = midpoint ℝ (toPlane a) (toPlane b) +
    toPlane z
    rw [toPlane_add_lattice, toPlane_add_lattice]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module

theorem edgeShift_mem_stripEdges_iff (g : RoadGeometry f) (n : ℕ+) (d : Plane) (s z : ℤ × ℤ) (e :
Edge) :
    Bridge.edgeShift z e ∈ stripEdges g n d (s + z) ↔ e ∈ stripEdges g n d s := by
  have key : ∀ t : ℝ, (1 / (n : ℝ)) • (edgeMidpoint e + toPlane z) -
      ((1 / (n : ℝ)) • (toPlane s + toPlane z) + t • d) =
      (1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane s + t • d) := fun t => by module
  simp only [stripEdges, Set.mem_ofPred_eq, edgeMidpoint_edgeShift, toPlane_add_lattice, key]

theorem forwardExcess_translateWalk (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (s z : ℤ × ℤ) (a b : ℝ) :
    forwardExcess h n (ω ∘ ⇑(Bridge.edgeShift z)) (translateWalk p s) a b =
      forwardExcess h n ω (translateWalk p (s + z)) a b := by
  have hw : ∀ s : ℤ × ℤ, walkPoint (translateWalk p s) b - walkPoint (translateWalk p s) a =
      walkPoint p b - walkPoint p a := fun s => by
    rw [walkPoint_translateWalk, walkPoint_translateWalk]
    abel
  unfold forwardExcess fractionalOccurrenceCost
  rw [hw, hw]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  refine congrArg ω (Subtype.ext ?_)
  change Sym2.map (· + z) s(p.val.1 k + s, p.val.1 (k + 1) + s) =
    s(p.val.1 k + (s + z), p.val.1 (k + 1) + (s + z))
  simp [add_assoc]

/-- The walk of a copy in a translated world is the translate of the walk of the shifted copy in the
original world;
both are translates of one and the same rule output. -/
theorem copyWalk_worldShift (π : RoadPair P g n) (c : RoadCopy Λ) (z : ℤ × ℤ) (x : World π.U Λ) :
    ∃ R : ParametrizedWalk, copyWalk π c (worldShift π.U z x) = translateWalk R c.shift ∧
      copyWalk π (c.translate z) x = translateWalk R (c.shift + z) := by
  refine ⟨(cond c.isB π.roadB.rule π.roadA.rule)
    (mixConfig (stripEdges g n (copyDirection g c) (c.shift + z)) x.1 (x.2 c.label).2 ∘
        ⇑(Bridge.edgeShift (c.shift + z)),
      (x.2 c.label).1 ∘ ⇑(π.U.shift (c.shift + z))), ?_, rfl⟩
  have hA1 : (mixConfig (stripEdges g n (copyDirection g c) c.shift)
        (worldShift π.U z x).1 ((worldShift π.U z x).2 c.label).2) ∘ ⇑(Bridge.edgeShift c.shift) =
      mixConfig (stripEdges g n (copyDirection g c) (c.shift + z)) x.1 (x.2 c.label).2 ∘
        ⇑(Bridge.edgeShift (c.shift + z)) := by
    funext e
    have hs := edgeShift_mem_stripEdges_iff g n (copyDirection g c) c.shift z (Bridge.edgeShift
    c.shift e)
    have he := edgeShift_edgeShift c.shift z e
    simp only [Function.comp_apply, mixConfig, worldShift]
    rw [← he]
    by_cases hm : Bridge.edgeShift c.shift e ∈ stripEdges g n (copyDirection g c) c.shift
    · simp [hm, hs.2 hm]
    · have hm' : Bridge.edgeShift z (Bridge.edgeShift c.shift e) ∉
          stripEdges g n (copyDirection g c) (c.shift + z) := fun h' => hm (hs.1 h')
      simp [hm, hm']
  have hA2 : ((worldShift π.U z x).2 c.label).1 ∘ ⇑(π.U.shift c.shift) =
      (x.2 c.label).1 ∘ ⇑(π.U.shift (c.shift + z)) := by
    funext i
    change (x.2 c.label).1 (π.U.shift z (π.U.shift c.shift i)) =
      (x.2 c.label).1 (π.U.shift (c.shift + z) i)
    rw [add_comm c.shift z, π.U.shift_add]
  unfold copyWalk
  simp only []
  rw [hA1, hA2]

/-- The forward excess of a copy in a translated world is that of the shifted copy in the original
world.
-/
theorem copyForward_worldShift (π : RoadPair P g n) (c : RoadCopy Λ) (z : ℤ × ℤ) (x : World π.U Λ)
    (i : ℤ) (j : ℕ) :
    copyForward π c (worldShift π.U z x) i j = copyForward π (c.translate z) x i j := by
  obtain ⟨R, h1, h2⟩ := copyWalk_worldShift π c z x
  unfold copyForward copyCut
  rw [h1, h2]
  exact forwardExcess_translateWalk f.h n x.1 R c.shift z _ _

/-- The conditioning window of the shifted copy is the translate by `toPlane z` of the window of the
copy.
-/
theorem mem_gaugeWindow_translate_iff (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (z : ℤ × ℤ) (i
: ℤ)
    (p : Plane) :
    p ∈ gaugeWindow g n (c.translate z) i ↔ p - toPlane z ∈ gaugeWindow g n c i := by
  have key : (1 / (n : ℝ)) • p - copyNominal g n (c.translate z) i =
      (1 / (n : ℝ)) • (p - toPlane z) - copyNominal g n c i := by
    simp only [copyNominal, RoadCopy.translate, copyDirection, toPlane_add_lattice]
    module
  simp only [gaugeWindow, Set.mem_ofPred_eq, key]

end AhlbergHoffman.Strict.Improvement
