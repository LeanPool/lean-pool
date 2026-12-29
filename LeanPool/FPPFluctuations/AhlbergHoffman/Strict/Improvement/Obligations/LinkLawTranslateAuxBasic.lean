/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAuxBasic

/-!
# Pointwise correspondences of walks, gauges and corrected costs (helpers for `link_law_translate`)

Two parametrized walks `p` and `q` *correspond* by an occurrence shift `k`, a clock shift `i` and a
lattice translation
`z` (`Corr p q k i z`) if `p` at the occurrence `m + k` is `q` at the occurrence `m` translated by
`z`, and the clock
of `p` at `t + k` is the clock of `q` at `t` plus `i`. Under such a correspondence, and when the
weights of `q`'s world
are those of `p`'s world translated by `z`, every quantity of the link (excess, cuts, interpolated
gauge, corrected
cost) at the shifted argument is the quantity at the original one. All statements are identities,
for every pair of
worlds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

open AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ Λ' : Type}

/-- `p` corresponds to `q` by the occurrence shift `k`, the clock shift `i` and the translation `z`.
-/
def Corr (p q : ParametrizedWalk) (k i : ℤ) (z : ℤ × ℤ) : Prop :=
  (∀ m : ℤ, p.val.1 (m + k) = q.val.1 m + z) ∧ ∀ t : ℝ, p.val.2 (t + (k : ℝ)) = q.val.2 t + (i : ℝ)

theorem Corr.comp {p q r : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} {k' i' : ℤ} {z' : ℤ × ℤ}
    (h1 : Corr p q k i z) (h2 : Corr q r k' i' z') : Corr p r (k + k') (i + i') (z + z') := by
  refine ⟨fun m => ?_, fun t => ?_⟩
  · rw [show m + (k + k') = (m + k') + k by ring, h1.1, h2.1]
    abel
  · have := h1.2 (t + (k' : ℝ))
    rw [show t + ((k + k' : ℤ) : ℝ) = t + (k' : ℝ) + (k : ℝ) by push_cast; ring, h1.2, h2.2]
    push_cast
    ring

theorem Corr.forwardExcess_eq {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (hc : Corr p q k i z)
    (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (a b : ℝ) :
    forwardExcess h n ω p (a + k) (b + k) = forwardExcess h n (ω ∘ ⇑(Bridge.edgeShift z)) q a b :=
  forwardExcess_reindex h n ω k z hc.1 a b

theorem Corr.signedExcess_eq {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (hc : Corr p q k i z)
    (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (a b : ℝ) :
    signedExcess h n ω p (a + k) (b + k) = signedExcess h n (ω ∘ ⇑(Bridge.edgeShift z)) q a b := by
  unfold signedExcess
  by_cases hab : a ≤ b
  · have h' : a + (k : ℝ) ≤ b + (k : ℝ) := by linarith
    simp only [h', hab, ↓reduceIte, hc.forwardExcess_eq]
  · have h' : ¬ a + (k : ℝ) ≤ b + (k : ℝ) := fun h' => hab (by linarith)
    simp only [h', hab, ↓reduceIte, hc.forwardExcess_eq]

theorem Corr.cut {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (hc : Corr p q k i z) (t : ℝ) :
    cutParameter p (t + i) = cutParameter q t + k :=
  Roads.cutParameter_translate (p := p) (q := q) (k : ℝ) (i : ℝ) hc.2 t

theorem Corr.cut_int {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (hc : Corr p q k i z) (m : ℤ) :
    cutParameter p ((m + i : ℤ) : ℝ) = cutParameter q (m : ℝ) + k := by
  have := hc.cut (m : ℝ)
  push_cast
  exact this

theorem Corr.floor {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (hc : Corr p q k i z) (u : ℝ) :
    ⌊p.val.2 (u + (k : ℝ))⌋ = ⌊q.val.2 u⌋ + i := by
  rw [hc.2 u, Int.floor_add_intCast]

/-! ### The forward excess, gauge and corrected cost of a copy -/

section Gauge

variable (π : RoadPair P g n)

/-- The walk of a copy `cx` in the world `x` corresponds to that of a copy `cy` in the world `y`,
whose weights are the
translate of those of `x`. -/
structure WalkCorr (cx : RoadCopy Λ) (cy : RoadCopy Λ') (x : World π.U Λ) (y : World π.U Λ')
    (k i : ℤ) (W : ℤ × ℤ) : Prop where
  walk : Corr (copyWalk π cx x) (copyWalk π cy y) k i W
  weights : y.1 = x.1 ∘ ⇑(Bridge.edgeShift W)

/-- A walk correspondence along which the marked gauges also correspond. -/
structure CopyCorr (cx : RoadCopy Λ) (cy : RoadCopy Λ') (x : World π.U Λ) (y : World π.U Λ')
    (k i : ℤ) (W : ℤ × ℤ) : Prop extends WalkCorr π cx cy x y k i W where
  gauge : ∀ m : ℤ, markedGauge π cx x (m + i) = markedGauge π cy y m

variable {π}

theorem copyCut_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : WalkCorr π cx cy x y k i W) (t : ℝ) :
    copyCut π cx x (t + i) = copyCut π cy y t + k :=
  h.walk.cut t

theorem copyCut_int_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : WalkCorr π cx cy x y k i W) (m : ℤ) :
    copyCut π cx x ((m + i : ℤ) : ℝ) = copyCut π cy y (m : ℝ) + k :=
  h.walk.cut_int m

theorem forwardExcess_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : WalkCorr π cx cy x y k i W) (a b : ℝ) :
    forwardExcess f.h n x.1 (copyWalk π cx x) (a + k) (b + k) =
      forwardExcess f.h n y.1 (copyWalk π cy y) a b := by
  rw [h.walk.forwardExcess_eq, h.weights]

theorem copyForward_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : WalkCorr π cx cy x y k i W) (m : ℤ) (j : ℕ) :
    copyForward π cx x (m + i) j = copyForward π cy y m j := by
  unfold copyForward
  have h1 := copyCut_corr h (m : ℝ)
  have h2 := copyCut_corr h ((m : ℝ) + (j : ℝ))
  have e1 : (((m + i : ℤ) : ℝ) + (j : ℝ)) = ((m : ℝ) + (j : ℝ)) + (i : ℝ) := by push_cast; ring
  have e2 : (((m + i : ℤ) : ℝ)) = (m : ℝ) + (i : ℝ) := by push_cast; ring
  rw [e1, e2, h1, h2]
  exact forwardExcess_corr h _ _

theorem periodSlope_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : CopyCorr π cx cy x y k i W) (m : ℤ) :
    periodSlope π cx x (m + i) = periodSlope π cy y m := by
  unfold periodSlope
  rw [copyForward_corr h.toWalkCorr m 1, show m + i + 1 = (m + 1) + i by ring, h.gauge (m + 1),
  h.gauge m]

theorem gaugeAt_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : CopyCorr π cx cy x y k i W) (u : ℝ) :
    gaugeAt π cx x (u + k) = gaugeAt π cy y u := by
  have hfl := h.walk.floor u
  have hclock := h.walk.2 u
  unfold gaugeAt
  simp only []
  rw [hfl, h.gauge, periodSlope_corr h]
  have e1 : (copyWalk π cx x).val.2 (u + (k : ℝ)) - ((⌊(copyWalk π cy y).val.2 u⌋ + i : ℤ) : ℝ) =
      (copyWalk π cy y).val.2 u - ((⌊(copyWalk π cy y).val.2 u⌋ : ℤ) : ℝ) := by
    rw [hclock]
    push_cast
    ring
  rw [e1, copyCut_int_corr h.toWalkCorr, forwardExcess_corr h.toWalkCorr]

theorem correctedCost_corr {cx : RoadCopy Λ} {cy : RoadCopy Λ'} {x : World π.U Λ} {y : World π.U Λ'}
    {k i : ℤ} {W : ℤ × ℤ} (h : CopyCorr π cx cy x y k i W) (u v : ℝ) :
    correctedCost π cx x (u + k) (v + k) = correctedCost π cy y u v := by
  unfold correctedCost
  rw [h.walk.signedExcess_eq, h.weights, gaugeAt_corr h, gaugeAt_corr h]

end Gauge

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
