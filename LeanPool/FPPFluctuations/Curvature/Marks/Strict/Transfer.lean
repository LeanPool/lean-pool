/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact transport of a layer walk on either side of the modification line (pl:4284–4294). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem strict_shift_midpoint (s : ℤ) (e : Edge 1) :
    edgeMidpoint (edgeShift (vtx 0 s) e) = ((edgeMidpoint e).1, (edgeMidpoint e).2 + s) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    change (((u.1 + 0 + (v.1 + 0) : ℤ) : ℝ) / 2,
      ((u.2 0 + s + (v.2 0 + s) : ℤ) : ℝ) / 2) =
      (((u.1 + v.1 : ℤ) : ℝ) / 2, ((u.2 0 + v.2 0 : ℤ) : ℝ) / 2 + s)
    apply Prod.ext
    · simp only [add_zero]
    · push_cast
      ring

private theorem strict_below_unshifted_of_shifted {L d : ℕ} {t : ℝ} {i : ℤ} {z : EReal}
    {e : Edge 1} (h : BelowCutoff L t i z (edgeShift (vtx 0 d) e)) :
    BelowCutoff L t i z e := by
  unfold BelowCutoff at *
  rw [strict_shift_midpoint] at h
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h
  dsimp only
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) d]

private theorem strict_inLayer_shift (L : ℕ) (i s : ℤ) (e : Edge 1) :
    InLayer L i (edgeShift (vtx 0 s) e) ↔ InLayer L i e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    change (¬ ((u.1 + 0 = v.1 + 0) ∧ (L : ℤ) ∣ min (u.1 + 0) (v.1 + 0)) ∧
      min (u.1 + 0) (v.1 + 0) / (L : ℤ) = i) ↔
      (¬ (u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1) ∧ min u.1 v.1 / (L : ℤ) = i)
    simp only [add_zero]

private theorem strict_unshift_edge (s : ℤ) (e : Edge 1) :
    edgeShift (vtx 0 s) (edgeShift (vtx 0 (-s)) e) = e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    apply Subtype.ext
    change s((u + vtx 0 (-s)) + vtx 0 s, (v + vtx 0 (-s)) + vtx 0 s) = s(u, v)
    have hzero : vtx 0 (-s) + vtx 0 s = 0 := by
      apply Prod.ext
      · rfl
      · funext j
        exact neg_add_cancel s
    simp only [add_assoc, hzero, add_zero]

private theorem strict_kernelCost_congr_on_darts {μ : PtNorm 1} {t : ℝ} {ω ω' : Config 1}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (h : ∀ a ∈ p.darts, ω ⟨a.edge, a.edge_mem⟩ = ω' ⟨a.edge, a.edge_mem⟩) :
    kernelCost μ t ω p = kernelCost μ t ω' p := by
  simp only [kernelCost]
  congr 2
  apply walkCost_congr
  intro e he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp he
  have he' : (⟨a.edge, a.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  rw [← he']
  exact h a ha

/-- An edge's cutoff coordinate is the average of its endpoints' offsets from the entrance,
plus the entrance height. -/
theorem strict_midpoint_offset (L : ℕ) (i y : ℤ) (t : ℝ) (a : (latticeGraph 1).Dart) :
    (edgeMidpoint ⟨a.edge, a.edge_mem⟩).2 -
      t * ((edgeMidpoint ⟨a.edge, a.edge_mem⟩).1 - (i : ℝ) * L) =
    (y : ℝ) + (lineOffset t 0 (a.fst - cutSite L i y) +
      lineOffset t 0 (a.snd - cutSite L i y)) / 2 := by
  rcases a with ⟨⟨u, v⟩, h⟩
  change (((u.2 0 + v.2 0 : ℤ) : ℝ) / 2) - t * ((((u.1 + v.1 : ℤ) : ℝ) / 2) - i * L) =
    (y : ℝ) + (lineOffset t 0 (u - cutSite L i y) + lineOffset t 0 (v - cutSite L i y)) / 2
  simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  push_cast
  ring

/-- The layer motion bound passes from every vertex of a walk to every edge midpoint. -/
theorem strict_midpoint_near {L : ℕ} {i y : ℤ} {t R : ℝ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v}
    (hmotion : ∀ x ∈ p.support, |lineOffset t 0 (x - cutSite L i y)| ≤ R)
    {a : (latticeGraph 1).Dart} (ha : a ∈ p.darts) :
    |(edgeMidpoint ⟨a.edge, a.edge_mem⟩).2 -
      t * ((edgeMidpoint ⟨a.edge, a.edge_mem⟩).1 - (i : ℝ) * L) - y| ≤ R := by
  have hfst := hmotion a.fst (approach_dart_endpoints_in_support ha (Sym2.mem_mk_left _ _))
  have hsnd := hmotion a.snd (approach_dart_endpoints_in_support ha (Sym2.mem_mk_right _ _))
  rw [strict_midpoint_offset L i y t a]
  obtain ⟨hl, hh⟩ := abs_le.mp hfst
  obtain ⟨hl', hh'⟩ := abs_le.mp hsnd
  exact abs_le.mpr ⟨by linarith only [hl, hl'], by linarith only [hh, hh']⟩

/-- The upward preimage of a modified edge has the same motion relative to the upward
preimage of the entrance height. -/
theorem strict_shifted_midpoint_near {L : ℕ} {i y s : ℤ} {t R : ℝ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v}
    (hmotion : ∀ x ∈ p.support, |lineOffset t 0 (x - cutSite L i y)| ≤ R)
    {a : (latticeGraph 1).Dart} (ha : a ∈ p.darts) :
    let e := edgeShift (vtx 0 s) ⟨a.edge, a.edge_mem⟩
    |(edgeMidpoint e).2 - t * ((edgeMidpoint e).1 - (i : ℝ) * L) - ((y + s : ℤ) : ℝ)| ≤ R := by
  dsimp only
  rw [strict_shift_midpoint]
  have h := strict_midpoint_near hmotion ha
  have he : (edgeMidpoint ⟨a.edge, a.edge_mem⟩).2 + (s : ℝ) -
        t * ((edgeMidpoint ⟨a.edge, a.edge_mem⟩).1 - (i : ℝ) * L) - ((y + s : ℤ) : ℝ) =
      (edgeMidpoint ⟨a.edge, a.edge_mem⟩).2 -
        t * ((edgeMidpoint ⟨a.edge, a.edge_mem⟩).1 - (i : ℝ) * L) - y := by
    push_cast
    ring
  rw [he]
  exact h

/-- Above the cutoff, the full layer piece has exactly the same cost in both fields. -/
theorem strict_kernelCost_above_cutoff {μ : PtNorm 1} {L d : ℕ} {i : ℤ} {t : ℝ} {z : EReal}
    {ω aux : Config 1} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (h : ∀ a ∈ p.darts, ¬ BelowCutoff L t i z ⟨a.edge, a.edge_mem⟩) :
    kernelCost μ t (modLayer L t d i z ω aux) p = kernelCost μ t ω p := by
  classical
  apply strict_kernelCost_congr_on_darts
  intro a ha
  have hn := h a ha
  have hn' := fun hs => hn (strict_below_unshifted_of_shifted (d := d) hs)
  simp only [modLayer, ite_eq_right hn, ite_eq_right hn', ite_self]

/-- A walk below the line translates down into the modified field with identical cost. -/
theorem strict_kernelCost_shift_down {μ : PtNorm 1} {L d : ℕ} {i y w : ℤ} {t : ℝ} {z : EReal}
    {ω aux : Config 1} (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p)
    (h : ∀ a ∈ p.darts, BelowCutoff L t i z ⟨a.edge, a.edge_mem⟩) :
    kernelCost μ t (modLayer L t d i z ω aux) (repairShiftWalk (-(d : ℤ)) p) =
      kernelCost μ t ω p := by
  classical
  rw [repair_kernelCost_shiftWalk]
  apply strict_kernelCost_congr_on_darts
  intro a ha
  have hab := hp.1 a ha
  have he : InLayer L i ⟨a.edge, a.edge_mem⟩ :=
    ⟨hab.1, le_antisymm (Int.lt_add_one_iff.mp hab.2.2) hab.2.1⟩
  rw [translate_apply]
  change modLayer L t d i z ω aux (edgeShift (vtx 0 (-(d : ℤ))) ⟨a.edge, a.edge_mem⟩) = _
  rw [modLayer, ite_eq_left ((strict_inLayer_shift ..).mpr he), strict_unshift_edge, ite_eq_left (h
  a ha)]

/-- A modified-field walk whose upward preimage is below the line translates back at equal cost. -/
theorem strict_kernelCost_shift_up {μ : PtNorm 1} {L d : ℕ} {i y w : ℤ} {t : ℝ} {z : EReal}
    {ω aux : Config 1} (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L (i + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p)
    (h : ∀ a ∈ p.darts, BelowCutoff L t i z (edgeShift (vtx 0 (d : ℤ)) ⟨a.edge, a.edge_mem⟩)) :
    kernelCost μ t ω (repairShiftWalk (d : ℤ) p) =
      kernelCost μ t (modLayer L t d i z ω aux) p := by
  classical
  rw [repair_kernelCost_shiftWalk]
  apply strict_kernelCost_congr_on_darts
  intro a ha
  have hab := hp.1 a ha
  have he : InLayer L i ⟨a.edge, a.edge_mem⟩ :=
    ⟨hab.1, le_antisymm (Int.lt_add_one_iff.mp hab.2.2) hab.2.1⟩
  rw [translate_apply, modLayer, ite_eq_left he, ite_eq_left (h a ha)]
  rfl

end FPPCurvature
