/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! The two switch routes as near-optimal walks with a shared terminal suffix. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The terminal allowance of a route also applies to the optimization with its start fixed. -/
theorem powPatch_nearTerminal_of_le_famMin {n : ℕ} {ω : Config 1} {I : Finset ℤ}
    {g f : ℤ → ℝ} {a y : ℤ} {p : (latticeGraph 1).Walk (vtx 0 a) (vtx n y)} {h : ℝ}
    (ha : a ∈ I) (hp : IsStripWalk 0 n p)
    (hcost : ((g a + (walkCost ω p : ℝ) + f y : ℝ) : EReal) ≤ famMin n ω I g f + (h : EReal)) :
    PowNearTerminal n ω f a y p h := by
  refine ⟨hp, ?_⟩
  have hmin : famMin n ω I g f ≤ (g a : EReal) + termCost n ω f (vtx 0 a) := by
    rw [add_comm]
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp
    apply le_iInf
    intro b
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mpr
    have h := (iInf₂_le a ha : famMin n ω I g f ≤
      ⨅ b : ℤ, (g a : EReal) + (stripTime 0 n ω (vtx 0 a) (vtx n b) : EReal) + (f b : EReal)).trans
      (iInf_le _ b)
    rwa [add_assoc, add_comm (g a : EReal)] at h
  have ht := hcost.trans (add_le_add_left hmin (h : EReal))
  rw [add_assoc (g a) (walkCost ω p : ℝ) (f y), EReal.coe_add] at ht
  exact (EReal.addLECancellable_coe (g a)).add_le_add_iff_left.mp (by
    rwa [add_assoc] at ht)

/-- Matching the indexed vertices and length of a suffix determines the suffix as a walk. -/
theorem powPatch_suffix_eq_drop {u v : Vertex 1} (q : (latticeGraph 1).Walk u v) (r : ℕ)
    (p : (latticeGraph 1).Walk (q.getVert r) v)
    (hvert : ∀ i ≤ p.length, p.getVert i = q.getVert (r + i))
    (hlen : p.length = q.length - r) : p = q.drop r := by
  refine Walk.ext_getVert_le_length (hlen.trans (Walk.drop_length q r).symm) ?_
  intro i hi
  rw [Walk.drop_getVert]
  exact hvert i hi

/-- A replacement from a vertex of a near-minimizing route obeys the same terminal allowance. -/
theorem powPatch_suffix_cost_le_competitor {n : ℕ} {ω : Config 1} {f : ℤ → ℝ} {a y : ℤ}
    {q : (latticeGraph 1).Walk (vtx 0 a) (vtx n y)} {h : ℝ}
    (hnear : PowNearTerminal n ω f a y q h) (r : ℕ) {b : ℤ}
    (p : (latticeGraph 1).Walk (q.getVert r) (vtx n b)) (hp : IsStripWalk 0 n p) :
    (walkCost ω (q.drop r) : ℝ) + f y ≤ (walkCost ω p : ℝ) + f b + h := by
  have hpre : IsStripWalk 0 n (q.take r) := by
    intro d hd
    apply hnear.1 d
    rw [← q.append_take_drop_eq r, Walk.darts_append]
    exact List.mem_append_left _ hd
  have hcost : (stripTime 0 n ω (vtx 0 a) (vtx n b) : EReal) ≤
      ((walkCost ω ((q.take r).append p) : ℝ) : EReal) := by
    rw [← ENNReal.coe_toReal, EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ (hpre.append hp))
  have hterm : termCost n ω f (vtx 0 a) ≤
      ((walkCost ω ((q.take r).append p) : ℝ) : EReal) + (f b : EReal) :=
    (iInf_le _ b).trans (add_le_add_left hcost _)
  have hcomp := hnear.2.trans (add_le_add_left hterm (h : EReal))
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomp
  have hsplit := congrArg (walkCost ω) (q.append_take_drop_eq r)
  rw [← hsplit] at hcomp
  simp only [walkCost_append, NNReal.coe_add] at hcomp
  linarith only [hcomp]

/-- The suffix comparison also holds with the infimum strip cost of the replacement. -/
theorem powPatch_suffix_cost_le_stripTime {n : ℕ} {ω : Config 1} {f : ℤ → ℝ} {a y : ℤ}
    {q : (latticeGraph 1).Walk (vtx 0 a) (vtx n y)} {h : ℝ}
    (hnear : PowNearTerminal n ω f a y q h) (r : ℕ) {b : ℤ}
    (hfin : stripTime 0 n ω (q.getVert r) (vtx n b) ≠ ⊤) :
    (walkCost ω (q.drop r) : ℝ) + f y ≤ (stripTime 0 n ω (q.getVert r) (vtx n b)).toReal + f b + h
      := by
  let c := (walkCost ω (q.drop r) : ℝ) + f y - f b - h
  have h : ENNReal.ofReal c ≤ stripTime 0 n ω (q.getVert r) (vtx n b) := by
    refine le_iInf₂ fun p hp => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    have hc := powPatch_suffix_cost_le_competitor hnear r p hp
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    linarith only [hc]
  have hl := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal'] at hl
  have hc := (le_max_left c 0).trans hl
  dsimp [c] at hc
  linarith only [hc]

/-- Both parts of a minimizing strip walk still minimize strip passage time. -/
theorem powPatch_strip_split {n : ℕ} {ω : Config 1} {u v : Vertex 1}
    (q : (latticeGraph 1).Walk u v) (hq : IsStripWalk 0 n q)
    (hc : (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω u v) (k : ℕ) :
    IsStripWalk 0 n (q.take k) ∧ IsStripWalk 0 n (q.drop k) ∧
    (walkCost ω (q.take k) : ℝ≥0∞) = stripTime 0 n ω u (q.getVert k) ∧
    (walkCost ω (q.drop k) : ℝ≥0∞) = stripTime 0 n ω (q.getVert k) v := by
  have hpre : IsStripWalk 0 n (q.take k) := by
    intro d hd
    apply hq d
    rw [← q.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_left _ hd
  have hpost : IsStripWalk 0 n (q.drop k) := by
    intro d hd
    apply hq d
    rw [← q.append_take_drop_eq k, Walk.darts_append]
    exact List.mem_append_right _ hd
  have hp := stripTime_le_walkCost 0 n ω (q.take k) hpre
  have hs := stripTime_le_walkCost 0 n ω (q.drop k) hpost
  have hsplit : (walkCost ω q : ℝ≥0∞) = (walkCost ω (q.take k) : ℝ≥0∞) +
      (walkCost ω (q.drop k) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← walkCost_append, q.append_take_drop_eq]
  have htri := stripTime_triangle 0 n ω u (q.getVert k) v
  rw [← hc, hsplit] at htri
  have hfin := ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := walkCost ω q))
    (show stripTime 0 n ω u (q.getVert k) + stripTime 0 n ω (q.getVert k) v ≤
      (walkCost ω q : ℝ≥0∞) by rw [hsplit]; exact add_le_add hp hs)
  have htri' := ENNReal.toReal_mono hfin htri
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
    ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.coe_ne_top hp)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hs), ENNReal.coe_toReal, ENNReal.coe_toReal] at htri'
  have hp' := ENNReal.toReal_mono ENNReal.coe_ne_top hp
  have hs' := ENNReal.toReal_mono ENNReal.coe_ne_top hs
  rw [ENNReal.coe_toReal] at hp' hs'
  refine ⟨hpre, hpost, ?_, ?_⟩
  · apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hp)).mp
    rw [ENNReal.coe_toReal]
    linarith only [htri', hp', hs']
  · apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hs)).mp
    rw [ENNReal.coe_toReal]
    linarith only [htri', hp', hs']

end FPPLattice
