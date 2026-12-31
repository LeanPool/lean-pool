/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The free-terminal problem as a cylinder of infinite width, and the interior cuts of m:long. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem long_edge_layer {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {e : Edge 1} (he : (e : Sym2 (Vertex 1)) ∈ p.edges) :
    ¬ IsJoiningVertical L e ∧ i ≤ layerOf L e ∧ layerOf L e < j := by
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  simpa only [he'] using hp.1 d hd

/-- All visits of a layered crossing lie in its infinite-width cylinder. -/
theorem long_mem_cylinder (μ : PtNorm 1) (t : ℝ) {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    {κ a b : ℤ} {π : (latticeGraph 1).Walk (cutSite L κ a) (cutSite L (κ + m) b)}
    (hπ : IsLayeredWalk L κ (κ + m) π) {w : Vertex 1} (hw : w ∈ π.support) :
    w ∈ cylinderRegion μ t L m κ 0 ⊤ := by
  have hl : (0 : ℤ) < L := by omega
  have hmr : (0 : ℤ) < m := by omega
  have hml := mul_pos hmr hl
  have hne : ¬π.Nil := by
    intro hn
    have hc := congrArg Prod.fst hn.eq
    change κ * (L : ℤ) = (κ + (m : ℤ)) * L at hc
    rw [add_mul] at hc
    omega
  obtain ⟨e, he, hv⟩ := (π.mem_support_iff_exists_mem_edges_of_not_nil hne).mp hw
  have hed := long_edge_layer hπ (e := ⟨e, π.edges_subset_edgeSet he⟩) he
  have hb := ((inLayer_iff_mem_stripEdgeSet hL _ _).mp ⟨hed.1, rfl⟩).1 w hv
  have hmr' : (0 : ℝ) < (m : ℝ) * L := by exact_mod_cast hml
  change κ * (L : ℤ) ≤ w.1 ∧ w.1 ≤ (κ + (m : ℤ)) * L ∧ _
  rw [EReal.top_mul_coe_of_pos (scaleW_pos μ hmr' t)]
  exact ⟨(mul_le_mul_of_nonneg_right hed.2.1 hl.le).trans hb.1, hb.2.trans
    (mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hed.2.2) hl.le), le_top⟩

/-- The infinite-width cylinder value agrees with the free-terminal layered value. -/
theorem long_cylinderValue_eq (μ : PtNorm 1) (t : ℝ) {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (κ : ℤ) (f : ℤ → EReal) (ω : Config 1) :
    cylinderValue μ t L m κ 0 ⊤ (fun a _ => f a) ω =
      layeredValue μ t L κ (κ + m) f (fun _ => 0) ω := by
  simp only [cylinderValue, layeredValue, pricedCost, add_zero]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext π
  apply le_antisymm
  · refine le_iInf fun hp => iInf_le _ ⟨hp, fun _ hw => long_mem_cylinder μ t hL hm hp hw⟩
  · exact le_iInf fun hp => iInf_le _ hp.1

/-- A near-minimum of the priced problem with finite value competes against every walk from its
own start, with the same slack. -/
theorem long_near_minimum_fixed_start (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (f : ℤ → EReal)
    (ω : Config 1) {a b : ℤ} (π : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m b))
    (hπ : IsLayeredWalk L 0 m π) (s : ℝ)
    (hfin : layeredValue μ t L 0 m f (fun _ => 0) ω ≠ ⊤ ∧
      layeredValue μ t L 0 m f (fun _ => 0) ω ≠ ⊥)
    (hle : pricedCost μ t L 0 m f (fun _ => 0) ω π ≤
      layeredValue μ t L 0 m f (fun _ => 0) ω + (s : EReal)) :
    (f a ≠ ⊤ ∧ f a ≠ ⊥) ∧
      ∀ w : ℤ, ∀ q : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L m w),
        IsLayeredWalk L 0 m q →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω q + s := by
  have hf := pricedCost_finite_of_le_layeredValue_add μ t L 0 m f (fun _ => 0) ω π hπ s hfin hle
  simp only [pricedCost, add_zero] at hf
  have htop : f a ≠ ⊤ := fun ht =>
    hf.1 (by rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  have hbot : f a ≠ ⊥ := fun hb => hf.2 (by rw [hb, EReal.bot_add])
  refine ⟨⟨htop, hbot⟩, fun w q hq => ?_⟩
  have hqv : layeredValue μ t L 0 m f (fun _ => 0) ω ≤ pricedCost μ t L 0 m f (fun _ => 0) ω q :=
    iInf_le_of_le a (iInf_le_of_le w (iInf_le_of_le q (iInf_le _ hq)))
  have h := hle.trans (add_le_add_left hqv (s : EReal))
  simp only [pricedCost, add_zero] at h
  rw [← EReal.coe_toReal htop hbot] at h
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith only [h]

/-- At the two endpoints, the segment cost is the reduced cost of the whole walk. -/
theorem long_segmentReduced_full (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :
    segmentReduced μ t ω π 0 π.length = reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  simp only [segmentReduced, segmentCost, Walk.getVert_zero, Walk.getVert_length, List.drop_zero,
    Nat.sub_zero, reducedCost, walkCost, NNReal.coe_list_sum, List.map_map]
  rw [← π.length_darts, List.take_length]
  rfl

/-- The interval of whole layers between the quarter and third of a long strip is eligible
for the common-edge clause of cylinder tightness. -/
theorem long_cylinder_interior {L m : ℕ} (hL : 1 ≤ L) (hm : 48 ≤ m) {H : ℝ} (hH : 48 ≤ H) :
    ∃ a b : ℤ, (m * L : ℝ) / H ≤ ((a * L : ℤ) : ℝ) ∧
      ((b * L : ℤ) : ℝ) ≤ (m * L : ℝ) - (m * L : ℝ) / H ∧
      (m * L : ℝ) / H ≤ (((b - a) * L : ℤ) : ℝ) ∧
      ∀ e : Edge 1, ¬ IsJoiningVertical L e → a ≤ layerOf L e → layerOf L e < b →
        (m * L : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧ (edgeMidpoint e).1 ≤ (m * L : ℝ) / 3 := by
  let a := ⌈(m : ℝ) / 4⌉
  let b := ⌊(m : ℝ) / 3⌋
  have ha : (m : ℝ) / 4 ≤ a := Int.le_ceil _
  have ha' : (a : ℝ) < (m : ℝ) / 4 + 1 := Int.ceil_lt_add_one _
  have hb : (b : ℝ) ≤ (m : ℝ) / 3 := Int.floor_le _
  have hb' : (m : ℝ) / 3 - 1 < b := Int.sub_one_lt_floor _
  have hmr : (48 : ℝ) ≤ m := by exact_mod_cast hm
  have hlr : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hsmall : (m : ℝ) / H ≤ (m : ℝ) / 48 := by
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hH
  have hsa : (m : ℝ) / H ≤ a := by linarith only [hsmall, ha, hmr]
  have hsb : (b : ℝ) ≤ m - m / H := by linarith only [hsmall, hb, hmr]
  have hlen : (m : ℝ) / H ≤ (b : ℝ) - a := by linarith only [hsmall, ha', hb', hmr]
  refine ⟨a, b, ?_, ?_, ?_, fun e hn hlo hhi => ?_⟩
  · push_cast
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hsa hlr
  · push_cast
    rw [mul_div_right_comm, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hsb hlr
  · push_cast
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hlen hlr
  · have hs := (inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hn, rfl⟩
    have hloR : (a : ℝ) ≤ (layerOf L e : ℝ) := by exact_mod_cast hlo
    have hhiR : (layerOf L e : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_iff.mpr hhi
    have hlow := mul_le_mul_of_nonneg_right (ha.trans hloR) hlr
    have hhigh := mul_le_mul_of_nonneg_right (hhiR.trans hb) hlr
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | mk u v =>
      have hu := hs.1 u (Sym2.mem_mk_left _ _)
      have hv := hs.1 v (Sym2.mem_mk_right _ _)
      have hu₁ : ((layerOf L ⟨s(u, v), he⟩ : ℤ) : ℝ) * L ≤ (u.1 : ℝ) := by exact_mod_cast hu.1
      have hv₁ : ((layerOf L ⟨s(u, v), he⟩ : ℤ) : ℝ) * L ≤ (v.1 : ℝ) := by exact_mod_cast hv.1
      have hu₂ : (u.1 : ℝ) ≤ ((layerOf L ⟨s(u, v), he⟩ : ℤ) + 1 : ℝ) * L := by exact_mod_cast hu.2
      have hv₂ : (v.1 : ℝ) ≤ ((layerOf L ⟨s(u, v), he⟩ : ℤ) + 1 : ℝ) * L := by exact_mod_cast hv.2
      change _ ≤ (((u.1 + v.1 : ℤ) : ℝ) / 2) ∧ (((u.1 + v.1 : ℤ) : ℝ) / 2) ≤ _
      push_cast
      rw [mul_div_right_comm _ _ 4, mul_div_right_comm _ _ 3]
      exact ⟨by linarith only [hlow, hu₁, hv₁], by linarith only [hhigh, hu₂, hv₂]⟩

/-- A shared edge of a layered walk is ordinary within its layer. -/
theorem long_common_edge_ordinary {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {e : Edge 1} (he : e ∈ walkEdgeSet p) : ¬ IsJoiningVertical L e :=
  (long_edge_layer hp he).1

end FPPCurvature
