/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Tracking

/-!
# Pointwise lemmas for `anchorMeans`

The potential at the marked cut of level `t` of a copy is `cutPotential π c t x`. Its behaviour
under the moves used in
the proof is deterministic:

* a lattice translation of the world moves the copy (`cutPotential_worldShift`), using the shift
identity of the
  stationary potential;
* the translate of the copy by a whole number `i` of road periods reads the input of the copy
translated by the period
  vector; by covariance of the road the cut of level `i` of the copy is the cut of level `0` of that
  translate
  (`cutPotential_period_of_cov`);
* the walk of a copy reads only the physical weights and the inputs of its label
(`cutPotential_restrict`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.AnchorMeansAux

open AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The potential at the marked cut of nominal level `t` of a copy. -/
noncomputable def cutPotential (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) (x : World π.U Λ) : ℝ
  :=
  (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x t)).toReal

theorem toPlane_zsmul_lattice (i : ℤ) (z : ℤ × ℤ) : toPlane (i • z) = (i : ℝ) • toPlane z := by
  ext j
  fin_cases j <;> simp [toPlane]

theorem translateWalk_vertex (R : ParametrizedWalk) (s : ℤ × ℤ) (k : ℤ) :
    (translateWalk R s).val.1 k = R.val.1 k + s := rfl

theorem cutParameter_translateWalk (R : ParametrizedWalk) (s : ℤ × ℤ) (t : ℝ) :
    cutParameter (translateWalk R s) t = cutParameter R t := rfl

theorem occurrencePotential_translateWalk (h : Plane →L[ℝ] ℝ) (n : ℕ+)
    (hshift : ∀ (ω : Config) (v x : ℤ × ℤ),
      potential h n (ω ∘ ⇑(Bridge.edgeShift v)) x = potential h n ω (x + v))
    (ω : Config) (R : ParametrizedWalk) (s z : ℤ × ℤ) (u : ℝ) :
    occurrencePotential h n (ω ∘ ⇑(Bridge.edgeShift z)) (translateWalk R s) u =
      occurrencePotential h n ω (translateWalk R (s + z)) u := by
  unfold occurrencePotential
  simp only [translateWalk_vertex, hshift, add_assoc]

/-- The potential at a marked cut of a translated world is the potential at the cut of the
translated copy.
-/
theorem cutPotential_worldShift
    (hshift : ∀ (ω : Config) (v x : ℤ × ℤ),
      potential f.h n (ω ∘ ⇑(Bridge.edgeShift v)) x = potential f.h n ω (x + v))
    (π : RoadPair P g n) (c : RoadCopy Λ) (z : ℤ × ℤ) (t : ℝ) (x : World π.U Λ) :
    cutPotential π c t (worldShift π.U z x) = cutPotential π (c.translate z) t x := by
  obtain ⟨R, h1, h2⟩ := copyWalk_worldShift π c z x
  unfold cutPotential copyCut
  rw [h1, h2]
  change (occurrencePotential f.h n (x.1 ∘ ⇑(Bridge.edgeShift z)) _ _).toReal = _
  rw [occurrencePotential_translateWalk f.h n hshift]
  rfl

/-- Restriction of a world to the inputs of one label. -/
def restrictWorld (U : PrivateField) {Λ : Type} (ℓ : Λ) (x : World U Λ) : World U Unit :=
  (x.1, fun _ => x.2 ℓ)

/-- The potential at the marked cut only depends on the physical weights and the inputs of the
label.
-/
theorem cutPotential_restrict (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) (x : World π.U Λ) :
    cutPotential π ⟨c.isB, c.shift, ()⟩ t (restrictWorld π.U c.label x) = cutPotential π c t x :=
      rfl

theorem exists_periodLattice (π : RoadPair P g n) (c : RoadCopy Λ) :
    ∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • copyDirection g c := by
  cases hb : c.isB
  · simpa [copyDirection, hb] using π.roadA.period_lattice
  · simpa [copyDirection, hb] using π.roadB.period_lattice

/-- Almost sure covariance of the rule of a copy under whole numbers of periods. -/
theorem ae_covariance_copyRule (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := π.U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)),
      ∀ (i : ℤ) (z : ℤ × ℤ), toPlane z = (n : ℝ) • ((i : ℝ) • copyDirection g c) →
        ∃ k : ℤ,
          (∀ j : ℤ, (copyRule π c q).val.1 (j + k) =
            (copyRule π c (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ ⇑(π.U.shift z))).val.1 j + z) ∧
          ∀ t : ℝ, (copyRule π c q).val.2 (t + k) =
            (copyRule π c (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘ ⇑(π.U.shift z))).val.2 t + i := by
  let := π.U.sampleMeasurable
  unfold copyRule
  cases hb : c.isB
  · simpa [copyDirection, hb] using π.roadA.covariance
  · simpa [copyDirection, hb] using π.roadB.covariance

/-- A lattice vector `w` along the nominal line does not change the strip of the line translated by
`s`.
-/
theorem stripEdges_add_period (g : RoadGeometry f) (n : ℕ+) (d : Plane) (s w : ℤ × ℤ) (i : ℤ)
    (hw : toPlane w = (n : ℝ) • ((i : ℝ) • d)) :
    stripEdges g n d (s + w) = stripEdges g n d s := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have key : (1 / (n : ℝ)) • toPlane (s + w) = (1 / (n : ℝ)) • toPlane s + (i : ℝ) • d := by
    rw [toPlane_add_lattice, hw, smul_add, smul_smul, smul_smul]
    congr 2
    field_simp
  ext e
  have hv : ∀ t : ℝ, (1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane (s + w) + t • d) =
      (1 / (n : ℝ)) • edgeMidpoint e - ((1 / (n : ℝ)) • toPlane s + (t + i) • d) := fun t => by
    rw [key]
    module
  simp only [stripEdges, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t + i, by rwa [hv] at ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t - i, ?_⟩
    rw [hv, sub_add_cancel]
    exact ht

/-- The input read by the translate of a copy by a period vector is the translate of the input of
the copy.
-/
theorem preparedInput_translate_period (π : RoadPair P g n) (c : RoadCopy Λ) (w : ℤ × ℤ) (i : ℤ)
    (hw : toPlane w = (n : ℝ) • ((i : ℝ) • copyDirection g c)) (x : World π.U Λ) :
    preparedInput π (c.translate w) x =
      ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w), (preparedInput π c x).2 ∘ ⇑(π.U.shift w))
        := by
  unfold preparedInput
  refine Prod.ext ?_ ?_
  · funext e
    change mixConfig (stripEdges g n (copyDirection g c) (c.shift + w)) x.1 (x.2 c.label).2
        (Bridge.edgeShift (c.shift + w) e) =
      mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2
        (Bridge.edgeShift c.shift (Bridge.edgeShift w e))
    rw [stripEdges_add_period g n _ c.shift w i hw, Bridge.edgeShift_add]
    rfl
  · funext j
    change (x.2 c.label).1 (π.U.shift (c.shift + w) j) =
      (x.2 c.label).1 (π.U.shift c.shift (π.U.shift w j))
    rw [π.U.shift_add]

theorem copyWalk_translate_period (π : RoadPair P g n) (c : RoadCopy Λ) (w : ℤ × ℤ) (i : ℤ)
    (hw : toPlane w = (n : ℝ) • ((i : ℝ) • copyDirection g c)) (x : World π.U Λ) :
    copyWalk π (c.translate w) x =
      translateWalk (copyRule π c ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w),
        (preparedInput π c x).2 ∘ ⇑(π.U.shift w))) (c.shift + w) := by
  rw [copyWalk_eq, preparedInput_translate_period π c w i hw x]
  rfl

/-- Covariance of the rule of a copy turns the cut of level `i` into the cut of level `0` of the
copy translated by the
period vector. -/
theorem cutPotential_period_of_cov
    (π : RoadPair P g n) (c : RoadCopy Λ) (w : ℤ × ℤ) (i : ℤ)
    (hw : toPlane w = (n : ℝ) • ((i : ℝ) • copyDirection g c)) (x : World π.U Λ)
    (hcov : ∃ k : ℤ,
      (∀ j : ℤ, (copyRule π c (preparedInput π c x)).val.1 (j + k) =
        (copyRule π c ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w),
          (preparedInput π c x).2 ∘ ⇑(π.U.shift w))).val.1 j + w) ∧
      ∀ t : ℝ, (copyRule π c (preparedInput π c x)).val.2 (t + k) =
        (copyRule π c ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w),
          (preparedInput π c x).2 ∘ ⇑(π.U.shift w))).val.2 t + i) :
    cutPotential π c (i : ℝ) x = cutPotential π (c.translate w) 0 x := by
  obtain ⟨k, hv, hc⟩ := hcov
  have hW1 := copyWalk_eq π c x
  have hW2 := copyWalk_translate_period π c w i hw x
  generalize copyRule π c (preparedInput π c x) = R at hv hc hW1
  generalize copyRule π c ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w),
    (preparedInput π c x).2 ∘ ⇑(π.U.shift w)) = R' at hv hc hW2
  have hcut : cutParameter R (i : ℝ) = cutParameter R' 0 + k := by
    have := Roads.cutParameter_translate (p := R) (q := R') (k : ℝ) (i : ℝ) hc 0
    rwa [zero_add] at this
  unfold cutPotential copyCut
  rw [hW1, hW2]
  change (occurrencePotential f.h n x.1 (translateWalk R c.shift) (cutParameter R (i : ℝ))).toReal =
    (occurrencePotential f.h n x.1 (translateWalk R' (c.shift + w)) (cutParameter R' 0)).toReal
  rw [hcut]
  congr 1
  generalize cutParameter R' 0 = u0
  have hfl : ⌊u0 + (k : ℝ)⌋ = ⌊u0⌋ + k := Int.floor_add_intCast u0 k
  have e1 : u0 + (k : ℝ) - ((⌊u0⌋ + k : ℤ) : ℝ) = u0 - ⌊u0⌋ := by push_cast; ring
  have e2 : R.val.1 (⌊u0⌋ + k) = R'.val.1 ⌊u0⌋ + w := hv ⌊u0⌋
  have e3 : R.val.1 (⌊u0⌋ + k + 1) = R'.val.1 (⌊u0⌋ + 1) + w := by
    rw [add_right_comm]
    exact hv (⌊u0⌋ + 1)
  have e4 : ∀ v : ℤ × ℤ, v + w + c.shift = v + (c.shift + w) := fun v => by
    rw [add_assoc, add_comm w]
  unfold occurrencePotential
  simp only [translateWalk_vertex, hfl, e1, e2, e3, e4]

end AhlbergHoffman.Strict.Improvement.AnchorMeansAux
