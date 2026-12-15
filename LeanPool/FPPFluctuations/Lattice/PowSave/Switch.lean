/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Route
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Charge
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The two near-optimal routes at a switch and the contact charge at the last
strict second-type vertex, from power.tex, lines 421–429. -/

public section

open SimpleGraph
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The second route in `PowSwitch` is within three of the joint minimum. -/
theorem powSave_second_near {n : ℕ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {lag : ℝ}
    {ω : Config 1} {j y : ℤ} (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
    (h₁ : famMin n ω I g₁ f + 1 < famMin n ω J g₂ f + (lag : EReal))
    (h₂ : famMin n ω J g₂ f + (lag : EReal) < famMin n ω I g₁ f + 2)
    (hc : ((g₂ j + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤ famMin n ω J g₂ f + 1) :
    ((g₂ j + lag + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3 := by
  have hU : (powCompetition n I J g₁ g₂ f).U ω lag = famMin n ω I g₁ f := by
    change min (famMin n ω I g₁ f) (famMin n ω J (fun i => g₂ i + lag) f) = _
    rw [famMin_add_lag, min_eq_left ((le_add_of_nonneg_right (by norm_num : (0 : EReal) ≤
      1)).trans h₁.le)]
  rw [hU]
  calc
    _ = ((g₂ j + (walkCost ω q : ℝ) + f y : ℝ) : EReal) + (lag : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    _ ≤ (famMin n ω J g₂ f + 1) + (lag : EReal) := add_le_add_left hc _
    _ = famMin n ω J g₂ f + (lag : EReal) + 1 := by ac_rfl
    _ ≤ famMin n ω I g₁ f + 2 + 1 := add_le_add_left h₂.le _
    _ = _ := by
      rw [add_assoc]
      congr 1
      change ((2 : ℝ) : EReal) + ((1 : ℝ) : EReal) = ((3 : ℝ) : EReal)
      rw [← EReal.coe_add]
      norm_num

/-- Replacing the prefix by a first-family minimizer retains the three-unit bound. -/
theorem powSave_splice {n r : ℕ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {lag : ℝ}
    {ω : Config 1} {i j y : ℤ} (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
    (hr : r < q.length) (hj : j ∈ J) (hq : IsStripWalk 0 n q) (hqpath : q.IsPath)
    (hqcost : (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω (vtx 0 j) (vtx n y))
    (hafter : ∀ l, r < l → l ≤ q.length → PowStrictFirst n I J g₁ g₂ lag ω (q.getVert l))
    (p : (latticeGraph 1).Walk (vtx 0 i) (q.getVert (r + 1)))
    (hi : i ∈ I) (hp : IsStripWalk 0 n p) (hppath : p.IsPath)
    (hpcost : (walkCost ω p : ℝ≥0∞) = stripTime 0 n ω (vtx 0 i) (q.getVert (r + 1)))
    (hpmin : famArrival n ω I g₁ (q.getVert (r + 1)) =
      (stripTime 0 n ω (vtx 0 i) (q.getVert (r + 1)) : EReal) + (g₁ i : EReal))
    (hnear : ((g₂ j + lag + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3) :
    let P := p.append (q.drop (r + 1))
    IsStripWalk 0 n P ∧
    (∀ x, P.support.count x ≤ 2) ∧
    (∀ x ∈ P.support, PowStrictFirst n I J g₁ g₂ lag ω x) ∧
    famArrival n ω I g₁ (vtx 0 i) = (g₁ i : EReal) ∧
    ((g₁ i + (walkCost ω P : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3 := by
  classical
  dsimp only
  let C := powCompetition n I J g₁ g₂ f
  let z' := q.getVert (r + 1)
  let tail := q.drop (r + 1)
  have hlag (v : Vertex 1) : C.A₂ ω lag v = famArrival n ω J g₂ v + (lag : EReal) :=
    powPatch_famArrival_add_lag n ω J g₂ lag v
  have hsv : C.A₁ ω z' < C.A₂ ω lag z' := by
    rw [hlag]
    exact hafter _ (by omega) (by omega)
  have hval : (g₁ i : EReal) + ((walkCost ω p : ℝ≥0∞) : EReal) = C.A₁ ω z' := by
    rw [hpcost, add_comm]
    exact hpmin.symm
  have hsₚ (v : Vertex 1) (hv : v ∈ p.support) : PowStrictFirst n I J g₁ g₂ lag ω v := by
    have hs := C.A₁_lt_A₂_of_mem_support ω lag hi p hp hval hsv hv
    rw [hlag] at hs
    exact hs
  have hsₜ (v : Vertex 1) (hv : v ∈ tail.support) : PowStrictFirst n I J g₁ g₂ lag ω v := by
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [Walk.drop_getVert]
    rw [Walk.drop_length] at hk
    exact hafter _ (by omega) (by omega)
  obtain ⟨_, htail, hpreCost, _⟩ := powPatch_strip_split q hq hqcost (r + 1)
  have hcount (x : Vertex 1) : (p.append tail).support.count x ≤ 2 := by
    rw [Walk.support_append_eq_support_dropLast_append, List.count_append]
    have hp₁ := List.nodup_iff_count_le_one.mp (hppath.support_nodup.sublist (List.dropLast_sublist
      _)) x
    have htailND : tail.support.Nodup := by
      rw [Walk.drop_support_eq_support_drop_min]
      exact hqpath.support_nodup.drop
    have ht₁ := List.nodup_iff_count_le_one.mp htailND x
    omega
  have hactive : famArrival n ω I g₁ (vtx 0 i) = (g₁ i : EReal) := by
    refine le_antisymm ?_ ?_
    · have h := famArrival_le_offer (n : ℤ) ω g₁ hi (vtx 0 i)
      simpa only [stripTime_self, EReal.coe_ennreal_zero, add_zero] using h
    · have h := famArrival_le_add (n : ℤ) ω I g₁ (vtx 0 i) z'
      change C.A₁ ω z' ≤ _ at h
      rw [← hval, ← hpcost, EReal.coe_nnreal_eq_coe_real] at h
      exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h
  have hle : g₁ i + (walkCost ω p : ℝ) ≤ g₂ j + lag + (walkCost ω (q.take (r + 1)) : ℝ) := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, EReal.coe_add, ← EReal.coe_nnreal_eq_coe_real, hval,
      ← EReal.coe_nnreal_eq_coe_real, hpreCost]
    exact hsv.le.trans (famArrival_le_offer (n : ℤ) ω (fun k => g₂ k + lag) hj z')
  refine ⟨hp.append htail, hcount, fun v hv => ((Walk.mem_support_append_iff _ _).mp hv).elim
    (hsₚ v) (hsₜ v), hactive, ?_⟩
  refine le_trans ?_ hnear
  apply EReal.coe_le_coe_iff.mpr
  have hcost : (walkCost ω q : ℝ) = (walkCost ω (q.take (r + 1)) : ℝ) + (walkCost ω tail : ℝ) := by
    rw [← NNReal.coe_add, ← walkCost_append, q.append_take_drop_eq]
  rw [walkCost_append, NNReal.coe_add, hcost]
  linarith only [hle]

/-- The last strict second-type vertex is a contact charged by a one-step movement rectangle. -/
theorem powSave_switch_contact {n r : ℕ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {lag : ℝ}
    {ω : Config 1} {j y : ℤ} (hn : 2 ≤ n) (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
    (hr : r < q.length) (hj : j ∈ J) (hq : IsStripWalk 0 n q)
    (hbefore : PowStrictSecond n I J g₁ g₂ lag ω (q.getVert r))
    (hafter : PowStrictFirst n I J g₁ g₂ lag ω (q.getVert (r + 1)))
    (hnear : ((g₂ j + lag + (walkCost ω q : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3) :
    let z := q.getVert r
    (powCompetition n I J g₁ g₂ f).IsContact ω lag (powMoveCharge n 1 z ω) z := by
  dsimp only
  let C := powCompetition n I J g₁ g₂ f
  let z := q.getVert r
  let z' := q.getVert (r + 1)
  let h := powMoveCharge n 1 z ω
  have hten : 10 ≤ h := powTransfer_ten_le_charge n 1 z ω
  have h₀ : (3 : EReal) ≤ (h : EReal) := EReal.coe_le_coe_iff.mpr (show (3 : ℝ) ≤ h by linarith
    only [hten])
  have hlag (v : Vertex 1) : C.A₂ ω lag v = famArrival n ω J g₂ v + (lag : EReal) :=
    powPatch_famArrival_add_lag n ω J g₂ lag v
  have hD := (powTransfer_competition_le_route (I := I) (g₁ := g₁) ω lag false hj q hq
    (Walk.getVert_mem_support q r)).trans hnear
  have hstart : InStrip 0 n (vtx 0 j) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hsz : InStrip 0 n z := contact_support_inStrip q hq hstart (Walk.getVert_mem_support q r)
  have hsz' : InStrip 0 n z' := contact_support_inStrip q hq hstart (Walk.getVert_mem_support q (r
    + 1))
  have hadj := q.adj_getVert_succ hr
  rw [latticeGraph_adj_iff] at hadj
  change |z.1 - z'.1| + |z.2 0 - z'.2 0| = 1 at hadj
  have hx : |z'.1 - z.1| ≤ 1 := by
    rw [abs_sub_comm]
    have hb := abs_nonneg (z.2 0 - z'.2 0)
    omega
  have hy : |z'.2 0 - z.2 0| ≤ (↑(1 : ℕ) : ℤ) + 1 := by
    rw [abs_sub_comm]
    have hb := abs_nonneg (z.1 - z'.1)
    omega
  have hs := powTransfer_stripTime_le_charge (m := 1) hn ω hsz hsz' hx hy
  have hself : stripTime 0 n ω z z ≤ ENNReal.ofReal h := by rw [stripTime_self]; exact bot_le
  refine ⟨hD.trans (add_le_add le_rfl h₀), ⟨z', hs, ?_⟩, ⟨z, hself, ?_⟩⟩
  · change C.A₁ ω z' < C.A₂ ω lag z'
    rw [hlag]
    exact hafter
  · change C.A₂ ω lag z < C.A₁ ω z
    rw [hlag]
    exact hbefore

end FPPLattice
