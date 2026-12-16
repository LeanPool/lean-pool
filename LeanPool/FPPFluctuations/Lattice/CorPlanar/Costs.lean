/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-! Real passage times and arrival estimates on the walks used in the corridor obstruction. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Real-valued strip passage time between two contact points. -/
noncomputable def corContactDist (k N : ℤ) (ω : Config 1) (x y : Vertex 1) : ℝ :=
  (corTime k 0 N ω x y).toReal

theorem corContactDist_coe {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {x y : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
    (corContactDist k N ω x y : EReal) = (corTime k 0 N ω x y : EReal) :=
  EReal.coe_ennreal_toReal (corTime_lt_top hk (by simpa only [zero_add] using hN) ω hx hy).ne

theorem corContactDist_symm (k N : ℤ) (ω : Config 1) (x y : Vertex 1) :
    corContactDist k N ω x y = corContactDist k N ω y x :=
  congrArg ENNReal.toReal (corTimeIn_symm _ _ _ _)

theorem corContactDist_triangle {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
    {x y z : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y)
    (hz : corInStrip k 0 N z) :
    corContactDist k N ω x z ≤ corContactDist k N ω x y + corContactDist k N ω y z := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, corContactDist_coe hk hN ω hx hz,
    corContactDist_coe hk hN ω hx hy, corContactDist_coe hk hN ω hy hz, ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_triangle _ _ _ _ _)

theorem corContact_support_inStrip {k N : ℤ} {u v : Vertex 1}
    (w : (latticeGraph 1).Walk u v) (hw : corWalkIn (corStripEdges k 0 N) w)
    (hu : corInStrip k 0 N u) {y : Vertex 1} (hy : y ∈ w.support) :
    corInStrip k 0 N y := by
  induction w with
  | nil => simpa only [Walk.mem_support_nil_iff.mp hy] using hu
  | @cons u t v e w ih =>
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hu
    · have he := hw ⟨(u,t), e⟩ (by simp [Walk.darts_cons])
      exact ih (fun d hd => hw d (by simp [Walk.darts_cons, hd]))
        (he.1 t (by simp [Dart.edge])) hy

theorem corContactDist_add_of_mem_support {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {u v : Vertex 1} (hu : corInStrip k 0 N u) (hv : corInStrip k 0 N v)
    (w : (latticeGraph 1).Walk u v) (hw : corWalkIn (corStripEdges k 0 N) w)
    (hcost : (walkCost ω w : ℝ≥0∞) = corTime k 0 N ω u v)
    {y : Vertex 1} (hy : y ∈ w.support) :
    corContactDist k N ω u y + corContactDist k N ω y v = corContactDist k N ω u v := by
  classical
  have hys := corContact_support_inStrip w hw hu hy
  refine le_antisymm ?_ (corContactDist_triangle hk hN ω hu hys hv)
  let pre := w.takeUntil y hy
  let post := w.dropUntil y hy
  have hpre : corWalkIn (corStripEdges k 0 N) pre := fun d hd =>
    hw d (w.darts_takeUntil_subset_darts hy hd)
  have hpost : corWalkIn (corStripEdges k 0 N) post := fun d hd =>
    hw d (w.darts_dropUntil_subset_darts hy hd)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, corContactDist_coe hk hN ω hu hys,
    corContactDist_coe hk hN ω hys hv, corContactDist_coe hk hN ω hu hv, ← EReal.coe_ennreal_add]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  calc
    corTime k 0 N ω u y + corTime k 0 N ω y v ≤
        (walkCost ω pre : ℝ≥0∞) + (walkCost ω post : ℝ≥0∞) :=
      add_le_add (corTimeIn_le_walkCost ω hpre) (corTimeIn_le_walkCost ω hpost)
    _ = _ := by
      rw [← ENNReal.coe_add, ← walkCost_append, ← hcost]
      exact congrArg (fun w => (walkCost ω w : ℝ≥0∞)) (w.take_spec hy)

variable {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1)
  {S T : Finset ℤ} {G H : ℤ → ℝ} {c : ℝ}
include hk hN

theorem corContact_arrivalMin_coe (hS : S.Nonempty) (hT : T.Nonempty)
    {x : Vertex 1} (hx : corInStrip k 0 N x) :
    ((corArrivalMin k N (↑S) (↑T) G H c ω x).toReal : EReal) =
      corArrivalMin k N (↑S) (↑T) G H c ω x := by
  have finite {I : Finset ℤ} (hI : I.Nonempty) (g : ℤ → ℝ) (lag : ℝ) :
      ∃ a : ℝ, corArrival k N (↑I) g lag ω x = (a : EReal) := by
    obtain ⟨i, _, hi⟩ := exists_corArrival_eq_offer k N ω hI g lag x
    have hs := cor_contact_inStrip_left (k := k) (N := N) (by omega) i
    refine ⟨g i + lag + corContactDist k N ω (corVtx k 0 i) x, ?_⟩
    rw [hi, EReal.coe_add (g i + lag), corContactDist_coe hk hN ω hs hx]
  obtain ⟨a, ha⟩ := finite hS G 0
  obtain ⟨b, hb⟩ := finite hT H c
  rw [corArrivalMin, ha, hb]
  rcases le_total a b with hab | hba
  · rw [min_eq_left (EReal.coe_le_coe_iff.mpr hab), EReal.toReal_coe]
  · rw [min_eq_right (EReal.coe_le_coe_iff.mpr hba), EReal.toReal_coe]

theorem corContact_arrivalMin_toReal_le_add (hS : S.Nonempty) (hT : T.Nonempty)
    {x y : Vertex 1} (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
    (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal ≤
      (corArrivalMin k N (↑S) (↑T) G H c ω x).toReal + corContactDist k N ω x y := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, corContact_arrivalMin_coe hk hN ω hS hT hx,
    corContact_arrivalMin_coe hk hN ω hS hT hy, corContactDist_coe hk hN ω hx hy]
  exact corArrivalMin_le_add k N S T G H c ω x y

theorem corContact_prefix_bound (hS : S.Nonempty) (hT : T.Nonempty) {h g : ℝ}
    {s p x : Vertex 1} (hs : corInStrip k 0 N s) (hp : corInStrip k 0 N p)
    (hx : corInStrip k 0 N x) (hd : corContactDist k N ω p x ≤ h)
    (w : (latticeGraph 1).Walk s x) (hw : corWalkIn (corStripEdges k 0 N) w)
    (hcost : (walkCost ω w : ℝ≥0∞) = corTime k 0 N ω s x)
    (hmin : corArrivalMin k N (↑S) (↑T) G H c ω x =
      (g : EReal) + (corTime k 0 N ω s x : EReal))
    (hoffer : ∀ y, corArrivalMin k N (↑S) (↑T) G H c ω y ≤
      (g : EReal) + (corTime k 0 N ω s y : EReal))
    {y : Vertex 1} (hy : y ∈ w.support) :
    (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal ≤
      (corArrivalMin k N (↑S) (↑T) G H c ω p).toReal + 2 * h - corContactDist k N ω p y := by
  have hys := corContact_support_inStrip w hw hs hy
  have ha := corContactDist_add_of_mem_support hk hN ω hs hx w hw hcost hy
  have ht := corContactDist_triangle hk hN ω hp hx hys
  rw [corContactDist_symm _ _ _ x y] at ht
  have hD := corContact_arrivalMin_toReal_le_add (G := G) (H := H) (c := c) hk hN ω hS hT hp hx
  have hDy : (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal ≤ g + corContactDist k N ω s y := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, corContact_arrivalMin_coe hk hN ω hS hT hys,
      corContactDist_coe hk hN ω hs hys]
    exact hoffer y
  have hDx : (corArrivalMin k N (↑S) (↑T) G H c ω x).toReal = g + corContactDist k N ω s x := by
    apply EReal.coe_injective
    rw [EReal.coe_add, corContact_arrivalMin_coe hk hN ω hS hT hx, corContactDist_coe hk hN ω hs
      hx, hmin]
  linarith only [ha, ht, hD, hDy, hDx, hd]

theorem corContact_tail_bound (hS : S.Nonempty) (hT : T.Nonempty)
    {f : ℤ → ℝ} {h : ℝ} {p : Vertex 1} (hc : corContact k N S T G H f h c ω p)
    {j : ℤ} (hv : corExit k N f ω p = (corTime k 0 N ω p (corVtx k N j) : EReal) + (f j : EReal))
    (w : (latticeGraph 1).Walk p (corVtx k N j)) (hw : corWalkIn (corStripEdges k 0 N) w)
    (hcost : (walkCost ω w : ℝ≥0∞) = corTime k 0 N ω p (corVtx k N j))
    {y : Vertex 1} (hy : y ∈ w.support) :
    (corArrivalMin k N (↑S) (↑T) G H c ω p).toReal + corContactDist k N ω p y - h ≤
      (corArrivalMin k N (↑S) (↑T) G H c ω y).toReal := by
  have hp := hc.1
  have hj := cor_contact_inStrip_right (k := k) (N := N) (by omega) j
  have hys := corContact_support_inStrip w hw hp hy
  have ha := corContactDist_add_of_mem_support hk hN ω hp hj w hw hcost hy
  have hvy : corExit k N f ω y ≤ (corTime k 0 N ω y (corVtx k N j) : EReal) + (f j : EReal) :=
    iInf_le _ j
  have hbest : corBest k N (↑S) (↑T) G H f c ω ≤
      corArrivalMin k N (↑S) (↑T) G H c ω y + corExit k N f ω y :=
    iInf_le (fun z : {z : Vertex 1 // corInStrip k 0 N z} =>
      corArrivalMin k N (↑S) (↑T) G H c ω z + corExit k N f ω z) ⟨y, hys⟩
  let D (z : Vertex 1) := (corArrivalMin k N (↑S) (↑T) G H c ω z).toReal
  let d := corContactDist k N ω
  let e := corVtx k N j
  have hpD : (D p : EReal) = corArrivalMin k N (↑S) (↑T) G H c ω p :=
    corContact_arrivalMin_coe hk hN ω hS hT hp
  have hyD : (D y : EReal) = corArrivalMin k N (↑S) (↑T) G H c ω y :=
    corContact_arrivalMin_coe hk hN ω hS hT hys
  have hpCost : corExit k N f ω p = ((d p e + f j : ℝ) : EReal) := by
    rw [hv, EReal.coe_add, corContactDist_coe hk hN ω hp hj]
  have hyCost : corExit k N f ω y ≤ ((d y e + f j : ℝ) : EReal) := by
    rwa [EReal.coe_add, corContactDist_coe hk hN ω hys hj]
  have hcomp : ((D p + (d p e + f j) : ℝ) : EReal) ≤
      ((D y + (d y e + f j) + h : ℝ) : EReal) := by
    simp only [EReal.coe_add, hpD, hyD, ← hpCost]
    exact hc.2.1.trans (add_le_add_left (hbest.trans (add_le_add_right hyCost _)) _)
  rw [EReal.coe_le_coe_iff] at hcomp
  change d p y + d y e = d p e at ha
  change D p + d p y - h ≤ D y
  linarith only [ha, hcomp]

end FPPLattice
