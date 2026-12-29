/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.PowSave.Cuts
import LeanPool.FPPFluctuations.Lattice.PowSave.Staircase
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Geometry and old-field cost estimates for the switch detour. -/

public section

open SimpleGraph Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powSave_support_distance {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {w : Vertex 1} (hw : w ∈ p.support) : ‖point w - point u‖ ≤ (p.length : ℝ) := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hw
    simp only [hw, sub_self, norm_zero, Walk.length_nil, Nat.cast_zero, le_rfl]
  | @cons u x v h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only [sub_self, norm_zero, Nat.cast_nonneg]
    · have hstep := norm_point_sub_point_of_adj h.symm
      calc
        _ ≤ ‖point w - point x‖ + ‖point x - point u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (q.length : ℝ) + 1 := add_le_add (ih hw) hstep.le
        _ = _ := by rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]

private theorem powSave_strip_of_band_margin {n : ℕ} {u w : Vertex 1}
    (p : (latticeGraph 1).Walk u w)
    (h : ∀ x ∈ p.support, ∀ y : Vertex 1, ‖point y - point x‖ ≤ 1 → InStrip 0 n y) :
    IsStripWalk 0 n p := by
  have hinterior (x : Vertex 1) (hx : x ∈ p.support) : 0 < x.1 ∧ x.1 < n := by
    let xl := vtx (x.1 - 1) (x.2 0)
    let xr := vtx (x.1 + 1) (x.2 0)
    have hl : (latticeGraph 1).Adj xl x := by
      rw [latticeGraph_adj_iff]
      change |x.1 - 1 - x.1| + |x.2 0 - x.2 0| = 1
      rw [show x.1 - 1 - x.1 = -1 by omega, sub_self]
      norm_num
    have hr : (latticeGraph 1).Adj xr x := by
      rw [latticeGraph_adj_iff]
      change |x.1 + 1 - x.1| + |x.2 0 - x.2 0| = 1
      rw [show x.1 + 1 - x.1 = 1 by omega, sub_self]
      norm_num
    have hh := (h x hx xl (norm_point_sub_point_of_adj hl).le).1
    have hh' := (h x hx xr (norm_point_sub_point_of_adj hr).le).2
    change 0 ≤ x.1 - 1 at hh
    change x.1 + 1 ≤ n at hh'
    omega
  intro d hd
  have h₁ := hinterior d.fst (p.dart_fst_mem_support_of_mem_darts hd)
  have h₂ := hinterior d.snd (p.dart_snd_mem_support_of_mem_darts hd)
  refine ⟨fun x hx => (Sym2.mem_iff.mp hx).elim (fun e => e ▸ ⟨h₁.1.le, h₁.2.le⟩)
    (fun e => e ▸ ⟨h₂.1.le, h₂.2.le⟩), ?_⟩
  rintro ⟨k, hk, hface⟩
  have he := hface _ (Sym2.mem_mk_left _ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  omega

private theorem powSave_local_test {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧ ∀ S ≥ S₀, ∃ r : ℕ, powDyadic r ∧ 5 * S ≤ r ∧
      0 ≤ powDelta a r ∧ powDelta a r * r ≤ ε * S := by
  have hlim : Tendsto (powDelta a) atTop (𝓝 0) := by
    unfold powDelta
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : 0 < a / 10)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show 0 < ε / 20 by positivity)))
  refine ⟨max 2 (N : ℝ), le_max_left _ _, ?_⟩
  intro S hS
  have hS₂ := (le_max_left 2 (N : ℝ)).trans hS
  obtain ⟨r, hr, h₁, h₂⟩ := pow_direct_exists_dyadic_ge (show 1 ≤ 5 * S by linarith only [hS₂])
  have hNr' : (N : ℝ) ≤ (r : ℝ) := (le_max_right 2 (N : ℝ)).trans (hS.trans (by linarith only [hS₂,
    h₁]))
  have hNr : N ≤ r := by exact_mod_cast hNr'
  have hδ : 0 ≤ powDelta a r := Real.rpow_nonneg (Real.log_nonneg (by linarith only [h₁, hS₂])) _
  refine ⟨r, hr, h₁, hδ, ?_⟩
  calc
    _ ≤ (ε / 20) * r := mul_le_mul_of_nonneg_right (hN r hNr).le (Nat.cast_nonneg r)
    _ ≤ (ε / 20) * (20 * S) := mul_le_mul_of_nonneg_left (by linarith only [h₂,
      hS₂]) (by positivity)
    _ = _ := by ring

/-- The two short connectors are bounded in length as well as in old-field cost. The segment
being removed has a lower bound from the free time comparison. -/
theorem powSave_local_detour (μ : PtNorm 1) (K : ℕ) (A a ε Λ : ℝ)
    (hK : 2 ≤ K) (hA : 0 < A) (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hAε : 4 * A * ε ≤ 1) (hΛ : 0 ≤ Λ) (hμ : ∀ v, μ.val v ≤ Λ * ‖v‖) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧ ∀ S ≥ S₀, ∀ {n s : ℕ} {i y : ℤ} {ω : Config 1}
      (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (_hq : IsStripWalk 0 n q) (_hs : s ≤ q.length)
      {z : Vertex 1} {v : Pt 1} (_hv : ‖v‖ = 1) (_hz : 20 * S < (z.1 : ℝ))
      (_hcut : ‖point (q.getVert s) - point z‖ ≤ 1)
      (_hline : PowHalfLineNear q s z v S ε)
      (_hreg : PowRegularFrom μ n z K A a (Real.sqrt S) ω)
      (_hband : ∀ x, PowPatchBand z v S ε x → InStrip 0 n x),
      ∃ k l : ℕ, k ≤ l ∧ l ≤ s ∧ ∃ x y : Vertex 1,
      ∃ (p₁ : (latticeGraph 1).Walk (q.getVert k) x) (p₂ : (latticeGraph 1).Walk x y)
        (p₃ : (latticeGraph 1).Walk y (q.getVert l)),
        IsStripWalk 0 n p₁ ∧ IsStripWalk 0 n p₂ ∧ IsStripWalk 0 n p₃ ∧
        (∀ w ∈ p₂.support, PowPatchBand z v S ε w) ∧
        (∀ w ∈ (p₁.append (p₂.append p₃)).support, ‖point w - point z‖ ≤ 5 * S) ∧
        (p₁.length : ℝ) + p₃.length ≤ 6 * A * ε * S ∧
        (walkCost ω p₁ : ℝ) + walkCost ω p₃ ≤ 6 * A * ε * S ∧
        (p₂.length : ℝ) ≤ S * (|v.fst| + |v.snd 0|) + 2 ∧
        S * μ.val v - (4 * Λ * ε ^ 2 * S + 4 * Λ + A * ε * S) ≤
          (passageTime ω (q.getVert k) (q.getVert l) : ℝ) := by
  obtain ⟨M, hM, hel⟩ := powSave_local_test ha hε
  let S₀ := max M (6 / ε)
  refine ⟨S₀, hM.trans (le_max_left _ _), ?_⟩
  intro S hS n s i y ω q hq hs z v hv hz hcut hline hreg hband
  have hS₂ : 2 ≤ S := hM.trans ((le_max_left _ _).trans hS)
  have hS₀ : 0 < S := by linarith only [hS₂]
  have heS : 6 ≤ ε * S := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hS)
    linarith only [hh]
  obtain ⟨r, hr, hR, hδ, hδr⟩ := hel S ((le_max_left _ _).trans hS)
  have hsr : Real.sqrt S ≤ r := by nlinarith only [Real.sq_sqrt hS₀.le, Real.sqrt_nonneg S, hR, hS₂]
  have htest := hreg r hr hsr
  obtain ⟨k, l, hk, hl, h₂, h₁⟩ := powSave_exists_prefix_cuts q hs hS₂ hv hz hcut hline
  obtain ⟨x, y, p₂, hx, hy, hlen, hps⟩ := powSave_exists_staircase z hv hS₀ heS
  have hb (w : Vertex 1) (hw : w ∈ p₂.support) : PowPatchBand z v S ε w := hps w hw w (by simp)
  have hbs (w : Vertex 1) (hw : w ∈ p₂.support) : ‖point w - point z‖ ≤ 3 * S :=
    (powPatch_band_margins hv (by nlinarith only [heS, mul_le_mul_of_nonneg_right hε' hS₀.le])
      hε hε' (hb w hw)).1
  have h2s : IsStripWalk 0 n p₂ := powSave_strip_of_band_margin p₂ (fun w hw a ha => hband a (hps w
  hw a ha))
  have hvp : ‖pt2 (-(v.snd 0)) v.fst‖ = 1 := powPatch_perp_unit v hv
  have hgap {u w : Vertex 1} {B : Pt 1}
      (hu : ‖point u - B‖ ≤ 2 * ε ^ 2 * S + 2)
      (hw : ‖point w - (B + (ε * S) • pt2 (-(v.snd 0)) v.fst)‖ ≤ 1) :
      ‖point u - point w‖ ≤ 2 * ε * S := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (point u) B (point w)
    have he := norm_sub_le_norm_sub_add_norm_sub B (B + (ε * S) • pt2 (-(v.snd 0)) v.fst) (point w)
    rw [norm_sub_rev B (point w)] at hh
    rw [norm_sub_rev B (B + _), add_sub_cancel_left, norm_smul, hvp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hε.le hS₀.le), norm_sub_rev (B + _) (point w)] at he
    rw [norm_sub_rev B (point w)] at he
    have hεmul := mul_le_mul_of_nonneg_right hε' (show 0 ≤ ε * S by positivity)
    nlinarith only [hh, he, hu, hw, hεmul, heS]
  have hxgap := hgap h₂ hx
  have hygap := hgap h₁ hy
  have hxR := hbs x p₂.start_mem_support
  have hyR := hbs y p₂.end_mem_support
  have hkR : ‖point (q.getVert k) - point z‖ ≤ 4 * S := by
    have h := norm_sub_le_norm_sub_add_norm_sub (point (q.getVert k)) (point x) (point z)
    nlinarith only [h, hxR, hxgap, mul_le_mul_of_nonneg_right hε' hS₀.le, hS₂]
  have hlR : ‖point (q.getVert l) - point z‖ ≤ 4 * S := by
    have h := norm_sub_le_norm_sub_add_norm_sub (point (q.getVert l)) (point y) (point z)
    nlinarith only [h, hyR, hygap, mul_le_mul_of_nonneg_right hε' hS₀.le, hS₂]
  have hsupp (u : Vertex 1) (hu : u ∈ q.support) : InStrip 0 n u :=
    contact_support_inStrip q hq ⟨le_rfl, Int.natCast_nonneg n⟩ hu
  have hbox (w : Vertex 1) (hw : ‖point w - point z‖ ≤ 4 * S) : w ∈ stripCompareBox z r :=
    stripCompare_mem_box (hw.trans (by linarith only [hR, hS₂]))
  have hkB := hbox _ hkR
  have hlB := hbox _ hlR
  have hxB := hbox _ (hxR.trans (by linarith only [hS₂]))
  have hyB := hbox _ (hyR.trans (by linarith only [hS₂]))
  obtain ⟨p₁, hp₁, _, hl₁, hc₁⟩ := (htest.2.2 _ hkB _ hxB
    (hsupp _ (q.getVert_mem_support k)) (hband _ (hb _ p₂.start_mem_support))).1
  obtain ⟨p₃, hp₃, _, hl₃, hc₃⟩ := (htest.2.2 _ hyB _ hlB
    (hband _ (hb _ p₂.end_mem_support)) (hsupp _ (q.getVert_mem_support l))).1
  have hxgap' : ‖point x - point (q.getVert k)‖ ≤ 2 * ε * S := by rwa [norm_sub_rev]
  have hlen₁ : (p₁.length : ℝ) ≤ 3 * A * ε * S := by
    nlinarith only [hl₁, mul_le_mul_of_nonneg_left hxgap' hA.le, heS,
      mul_le_mul_of_nonneg_left heS hA.le, hA]
  have hlen₃ : (p₃.length : ℝ) ≤ 3 * A * ε * S := by
    nlinarith only [hl₃, mul_le_mul_of_nonneg_left hygap hA.le,
      mul_le_mul_of_nonneg_left heS hA.le, hA]
  have hlenSmall : 3 * A * ε * S ≤ S := by
    nlinarith only [mul_le_mul_of_nonneg_right hAε hS₀.le, hA, hε, hS₀]
  have hp₁R (w : Vertex 1) (hw : w ∈ p₁.support) : ‖point w - point z‖ ≤ 5 * S :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      ((powSave_support_distance p₁ hw).trans (hlen₁.trans hlenSmall)) hkR |>.trans_eq (by ring))
  have hp₃R (w : Vertex 1) (hw : w ∈ p₃.support) : ‖point w - point z‖ ≤ 5 * S := by
    have h := norm_sub_le_norm_sub_add_norm_sub (point w) (point y) (point z)
    linarith only [h, (powSave_support_distance p₃ hw).trans (hlen₃.trans hlenSmall), hyR, hS₂]
  refine ⟨k, l, hk, hl, x, y, p₁, p₂, p₃, hp₁, h2s, hp₃, hb, ?_, ?_, ?_, hlen, ?_⟩
  · intro w hw
    rcases (Walk.mem_support_append_iff _ _).mp hw with h | h
    · exact hp₁R w h
    · exact ((Walk.mem_support_append_iff _ _).mp h).elim
        (fun h => (hbs w h).trans (by linarith only [hS₂])) (hp₃R w)
  · linarith only [hlen₁, hlen₃]
  · nlinarith only [hc₁, hc₃, mul_le_mul_of_nonneg_left hxgap' hA.le,
      mul_le_mul_of_nonneg_left hygap hA.le, mul_le_mul_of_nonneg_left hδr hA.le]
  · let d := point (q.getVert l) - point (q.getVert k)
    have he : d - S • v =
        (point (q.getVert l) - (point z - S • v)) - (point (q.getVert k) - (point z - (2 * S) • v))
        := by
      dsimp only [d]; module
    have hdn : ‖d - S • v‖ ≤ 4 * ε ^ 2 * S + 4 := by
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
    have hμd := (μ.val.norm_sub_map_le_sub (S • v) d).trans (hμ _)
    rw [norm_sub_rev (S • v) d, map_smul_eq_mul, Real.norm_of_nonneg hS₀.le] at hμd
    have hcost := (powLocalTest_passageTime_bounds (μ := μ) (by omega : 1 ≤ K) hA.le hδ htest hkB
    hlB).1
    have hc := (abs_le.mp hcost).1
    change -(A * powDelta a r * r) ≤ (passageTime ω (q.getVert k) (q.getVert l) : ℝ) - μ.val d at hc
    have hμd' := (le_abs_self (S * μ.val v - μ.val d)).trans hμd
    nlinarith only [hc, hμd', mul_le_mul_of_nonneg_left hdn hΛ,
      mul_le_mul_of_nonneg_left hδr hA.le]

end FPPLattice
