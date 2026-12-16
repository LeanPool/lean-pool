/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.PowSave.Staircase
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round

/-! A coordinate-monotone staircase along a translated segment (pl:1519–1520).
The rounding and chain construction adapt `Lattice/PowSave/Staircase.lean`. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

private noncomputable def detour_roundPoint (u : Pt 1) : Vertex 1 :=
  vtx ⌊u.fst + 1 / 2⌋ ⌊u.snd 0 + 1 / 2⌋

private theorem detour_floor_error (a : ℝ) : |(⌊a + 1 / 2⌋ : ℝ) - a| ≤ 1 / 2 := by
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (a + 1 / 2)],
    by linarith only [Int.floor_le (a + 1 / 2)]⟩

private theorem detour_roundPoint_error (u : Pt 1) : ‖point (detour_roundPoint u) - u‖ ≤ 1 := by
  refine (FPPLattice.powSave_norm_le_abs_coords _).trans ?_
  change |(⌊u.fst + 1 / 2⌋ : ℝ) - u.fst| + |(⌊u.snd 0 + 1 / 2⌋ : ℝ) - u.snd 0| ≤ 1
  linarith only [detour_floor_error u.fst, detour_floor_error (u.snd 0)]

private theorem detour_l1_planar (u v : Vertex 1) :
    (l1Dist u v : ℤ) = |u.1 - v.1| + |u.2 0 - v.2 0| := by
  simp only [l1Dist, Fin.sum_univ_one, Nat.cast_add, Int.natCast_natAbs]

private theorem detour_l1_add_of_between {u v w : Vertex 1}
    (hx : min u.1 w.1 ≤ v.1 ∧ v.1 ≤ max u.1 w.1)
    (hy : min (u.2 0) (w.2 0) ≤ v.2 0 ∧ v.2 0 ≤ max (u.2 0) (w.2 0)) :
    l1Dist u v + l1Dist v w = l1Dist u w := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, detour_l1_planar, detour_l1_planar, detour_l1_planar]
  have hadd (a b c : ℤ) (h : min a c ≤ b ∧ b ≤ max a c) : |a - b| + |b - c| = |a - c| := by
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, max_eq_right hac] at h
      rw [abs_of_nonpos (by omega : a - b ≤ 0), abs_of_nonpos (by omega : b - c ≤ 0),
        abs_of_nonpos (by omega : a - c ≤ 0)]
      omega
    · rw [min_eq_right hca, max_eq_left hca] at h
      rw [abs_of_nonneg (by omega : 0 ≤ a - b), abs_of_nonneg (by omega : 0 ≤ b - c),
        abs_of_nonneg (by omega : 0 ≤ a - c)]
      omega
  linarith only [hadd _ _ _ hx, hadd _ _ _ hy]

private theorem detour_between_of_shortest {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : p.length = l1Dist u v) {w : Vertex 1} (hw : w ∈ p.support) :
    (min u.1 v.1 ≤ w.1 ∧ w.1 ≤ max u.1 v.1) ∧
    (min (u.2 0) (v.2 0) ≤ w.2 0 ∧ w.2 0 ≤ max (u.2 0) (v.2 0)) := by
  have h := add_le_add (l1Dist_le_length (p.takeUntil w hw)) (l1Dist_le_length (p.dropUntil w hw))
  rw [← Walk.length_append, p.take_spec hw, hp] at h
  have h' : (l1Dist u w : ℤ) + l1Dist w v ≤ l1Dist u v := by exact_mod_cast h
  rw [detour_l1_planar, detour_l1_planar, detour_l1_planar] at h'
  have hx := abs_sub_le u.1 w.1 v.1
  have hy := abs_sub_le (u.2 0) (w.2 0) (v.2 0)
  have between (a b c : ℤ) (he : |a - b| + |b - c| ≤ |a - c|) :
      min a c ≤ b ∧ b ≤ max a c := by
    constructor
    · by_contra! h
      have ha := (lt_min_iff.mp h).1
      have hc := (lt_min_iff.mp h).2
      rw [abs_of_nonneg (sub_nonneg.mpr ha.le), abs_of_nonpos (sub_nonpos.mpr hc.le)] at he
      rcases le_total a c with hac | hca
      · rw [abs_of_nonpos (sub_nonpos.mpr hac)] at he
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr hca)] at he
        omega
    · by_contra! h
      have ha := (max_lt_iff.mp h).1
      have hc := (max_lt_iff.mp h).2
      rw [abs_of_nonpos (sub_nonpos.mpr ha.le), abs_of_nonneg (sub_nonneg.mpr hc.le)] at he
      rcases le_total a c with hac | hca
      · rw [abs_of_nonpos (sub_nonpos.mpr hac)] at he
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr hca)] at he
        omega
  exact ⟨between _ _ _ (by linarith only [h', hy]), between _ _ _ (by linarith only [h', hx])⟩

private theorem detour_segment_step {u v : Pt 1} (h : ‖v - u‖ ≤ 1 / 2) :
    ∃ p : (latticeGraph 1).Walk (detour_roundPoint u) (detour_roundPoint v),
      p.length = l1Dist (detour_roundPoint u) (detour_roundPoint v) ∧
      ∀ w ∈ p.support, ‖point w - u‖ ≤ 2 := by
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist (detour_roundPoint u) (detour_roundPoint v)
  refine ⟨p, hp, fun w hw => (FPPLattice.powSave_norm_le_abs_coords _).trans ?_⟩
  obtain ⟨hx, hy⟩ := detour_between_of_shortest p hp hw
  have coord (a b : ℝ) (k : ℤ) (hh : |b - a| ≤ 1 / 2)
      (hk : min ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ ≤ k ∧ k ≤ max ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋) :
      |(k : ℝ) - a| ≤ 1 := by
    have h₁ := abs_le.mp (detour_floor_error a)
    have h₂ := abs_le.mp (detour_floor_error b)
    have hh' := abs_le.mp hh
    have hmin : a - 1 ≤ ((min ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ : ℤ) : ℝ) := by
      rw [Int.cast_min]
      exact le_min (by linarith only [h₁.1]) (by linarith only [h₂.1, hh'.1])
    have hmax : ((max ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ : ℤ) : ℝ) ≤ a + 1 := by
      rw [Int.cast_max]
      exact max_le (by linarith only [h₁.2]) (by linarith only [h₂.2, hh'.2])
    have hkl := hmin.trans (show ((min ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ : ℤ) : ℝ) ≤ k by exact_mod_cast hk.1)
    have hku := (show (k : ℝ) ≤ ((max ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ : ℤ) : ℝ) by exact_mod_cast
      hk.2).trans hmax
    exact abs_le.mpr ⟨by linarith only [hkl], by linarith only [hku]⟩
  have h₁ : |v.fst - u.fst| ≤ 1 / 2 := (stripCompare_abs_fst_le_norm (v - u)).trans h
  have h₂ : |v.snd 0 - u.snd 0| ≤ 1 / 2 := (stripCompare_abs_snd_le_norm (v - u)).trans h
  change |(w.1 : ℝ) - u.fst| + |(w.2 0 : ℝ) - u.snd 0| ≤ 2
  linarith only [coord _ _ _ h₁ hx, coord _ _ _ h₂ hy]

private theorem detour_rounded_chain (x : ℕ → Pt 1) (N : ℕ)
    (hstep : ∀ i < N, ‖x (i + 1) - x i‖ ≤ 1 / 2)
    (hbet : ∀ i < N,
      (min (detour_roundPoint (x 0)).1 (detour_roundPoint (x (i + 1))).1 ≤ (detour_roundPoint (x
        i)).1 ∧
        (detour_roundPoint (x i)).1 ≤ max (detour_roundPoint (x 0)).1 (detour_roundPoint (x (i +
          1))).1) ∧
      (min ((detour_roundPoint (x 0)).2 0) ((detour_roundPoint (x (i + 1))).2 0) ≤
        (detour_roundPoint (x i)).2 0 ∧
        (detour_roundPoint (x i)).2 0 ≤ max ((detour_roundPoint (x 0)).2 0) ((detour_roundPoint (x
          (i + 1))).2 0))) :
    ∃ p : (latticeGraph 1).Walk (detour_roundPoint (x 0)) (detour_roundPoint (x N)),
      p.length = l1Dist (detour_roundPoint (x 0)) (detour_roundPoint (x N)) ∧
      ∀ w ∈ p.support, ∃ i ≤ N, ‖point w - x i‖ ≤ 2 := by
  induction N with
  | zero =>
    refine ⟨Walk.nil, by simp only [Walk.length_nil, l1Dist_self], ?_⟩
    intro w hw
    have he : w = detour_roundPoint (x 0) := by simpa only [Walk.support_nil, List.mem_singleton]
      using hw
    exact ⟨0, le_rfl, he ▸ (detour_roundPoint_error (x 0)).trans (by norm_num)⟩
  | succ N ih =>
    obtain ⟨p, hp, hsup⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hbet i (Nat.lt_succ_of_lt hi))
    obtain ⟨q, hq, hqs⟩ := detour_segment_step (hstep _ (Nat.lt_succ_self _))
    obtain ⟨hx, hy⟩ := hbet N (Nat.lt_succ_self N)
    refine ⟨p.append q, by rw [Walk.length_append, hp, hq, detour_l1_add_of_between hx hy], ?_⟩
    intro w hw
    rcases (Walk.mem_support_append_iff _ _).mp hw with h | h
    · obtain ⟨i, hi, hw⟩ := hsup w h
      exact ⟨i, hi.trans (Nat.le_succ _), hw⟩
    · exact ⟨N, Nat.le_succ _, hqs w h⟩

/-- The rounded endpoints and the whole staircase stay within bounded distance of the segment. -/
theorem detour_exists_staircase (b v : Pt 1) {S : ℝ} (hS : 0 < S) (hv : v ≠ 0) :
    ∃ u w : Vertex 1, ∃ p : (latticeGraph 1).Walk u w,
      p.IsPath ∧ ‖point u - (b - (2 * S) • v)‖ ≤ 1 ∧ ‖point w - (b - S • v)‖ ≤ 1 ∧
      (p.length : ℝ) ≤ S * (|v.fst| + |v.snd 0|) + 2 ∧
      ∀ x ∈ p.support, ∃ s : ℝ, 1 ≤ s ∧ s ≤ 2 ∧ ‖point x - (b - (s * S) • v)‖ ≤ 2 := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let N := ⌈2 * S * ‖v‖⌉₊
  have hN : 0 < (N : ℝ) := (by positivity : 0 < 2 * S * ‖v‖).trans_le (Nat.le_ceil (2 * S * ‖v‖))
  let τ (i : ℕ) := (i : ℝ) / N * S
  let x (i : ℕ) := b + (-2 * S + τ i) • v
  have hτ (i : ℕ) (hi : i ≤ N) : 0 ≤ τ i ∧ τ i ≤ S := by
    refine ⟨by dsimp only [τ]; positivity, ?_⟩
    have hh : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hi)
    simpa only [τ, one_mul] using mul_le_mul_of_nonneg_right hh hS.le
  have hx₀ : x 0 = b - (2 * S) • v := by
    simp only [x, τ, Nat.cast_zero, zero_div, zero_mul, add_zero, neg_mul, neg_smul, sub_eq_add_neg]
  have hxN : x N = b - S • v := by
    simp only [x, τ, div_self hN.ne', one_mul, sub_eq_add_neg]
    rw [show -2 * S + S = -S by ring, neg_smul]
  have hstep (i : ℕ) (_hi : i < N) : ‖x (i + 1) - x i‖ ≤ 1 / 2 := by
    have he : x (i + 1) - x i = (S / N) • v := by
      dsimp only [x, τ]
      rw [Nat.cast_add, Nat.cast_one]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    apply (div_le_iff₀ hN).mpr
    linarith only [Nat.le_ceil (2 * S * ‖v‖)]
  have hbetween (a b c : ℝ) (hb : b ≤ c) (hb₀ : 0 ≤ b) (d : ℝ) :
      min ⌊a + 1 / 2⌋ ⌊a + c * d + 1 / 2⌋ ≤ ⌊a + b * d + 1 / 2⌋ ∧
        ⌊a + b * d + 1 / 2⌋ ≤ max ⌊a + 1 / 2⌋ ⌊a + c * d + 1 / 2⌋ := by
    rcases le_total 0 d with hd | hd
    · exact ⟨(min_le_left _ _).trans (Int.floor_mono (by nlinarith only [mul_nonneg hb₀ hd])),
        (Int.floor_mono (by linarith only [mul_le_mul_of_nonneg_right hb hd])).trans (le_max_right
          _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Int.floor_mono
        (by linarith only [mul_le_mul_of_nonpos_right hb hd])),
        (Int.floor_mono (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb₀ hd])).trans
          (le_max_left _ _)⟩
  have hcoef (i : ℕ) : τ i ≤ τ (i + 1) := by dsimp only [τ]; gcongr; omega
  have hcoords (i : ℕ) : x i = x 0 + τ i • v := by
    dsimp only [x, τ]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, add_smul]
    abel
  obtain ⟨p, hlen, hsup⟩ := detour_rounded_chain x N hstep (fun i hi => by
    have hb := hcoef i
    have hbi := (hτ i hi.le).1
    have hf (k : ℕ) : (x k).fst = (x 0).fst + τ k * v.fst := by rw [hcoords k]; rfl
    have ht (k : ℕ) : (x k).snd 0 = (x 0).snd 0 + τ k * v.snd 0 := by rw [hcoords k]; rfl
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
    unfold detour_roundPoint
    dsimp only [vtx]
    rw [hf i, hf (i + 1), ht i, ht (i + 1)]
    exact ⟨hbetween (x 0).fst _ _ hb hbi v.fst,
      hbetween ((x 0).snd 0) _ _ hb hbi (v.snd 0)⟩)
  refine ⟨_, _, p.bypass, p.bypass_isPath, hx₀ ▸ detour_roundPoint_error (x 0),
    hxN ▸ detour_roundPoint_error (x N), ?_, ?_⟩
  · have hs : x N - x 0 = S • v := by rw [hxN, hx₀]; module
    have h₁ : (x N).fst - (x 0).fst = S * v.fst := congrArg (fun w : Pt 1 => w.fst) hs
    have h₂ : (x N).snd 0 - (x 0).snd 0 = S * v.snd 0 := congrArg (fun w : Pt 1 => w.snd 0) hs
    apply (show (p.bypass.length : ℝ) ≤ p.length by exact_mod_cast p.length_bypass_le_length).trans
    rw [hlen, ← Int.cast_natCast, detour_l1_planar, Int.cast_add, Int.cast_abs, Int.cast_abs,
      Int.cast_sub, Int.cast_sub]
    rw [abs_sub_comm ((detour_roundPoint (x 0)).1 : ℝ),
      abs_sub_comm ((detour_roundPoint (x 0)).2 0 : ℝ)]
    have coord (a b : ℝ) : |(⌊b + 1 / 2⌋ : ℝ) - (⌊a + 1 / 2⌋ : ℝ)| ≤ |b - a| + 1 := by
      have h := abs_add_le (b - a) (((⌊b + 1 / 2⌋ : ℝ) - b) - ((⌊a + 1 / 2⌋ : ℝ) - a))
      have hh := abs_sub_le ((⌊b + 1 / 2⌋ : ℝ) - b) 0 ((⌊a + 1 / 2⌋ : ℝ) - a)
      rw [sub_zero, zero_sub, abs_neg] at hh
      rw [show b - a + (((⌊b + 1 / 2⌋ : ℝ) - b) - ((⌊a + 1 / 2⌋ : ℝ) - a)) =
        (⌊b + 1 / 2⌋ : ℝ) - (⌊a + 1 / 2⌋ : ℝ) by ring] at h
      linarith only [h, hh, detour_floor_error a, detour_floor_error b]
    have h := add_le_add (coord (x 0).fst (x N).fst) (coord ((x 0).snd 0) ((x N).snd 0))
    rw [h₁, h₂, abs_mul, abs_mul, abs_of_nonneg hS.le] at h
    exact h.trans (by ring_nf; exact le_rfl)
  · intro y hy
    obtain ⟨i, hi, hdist⟩ := hsup y (p.support_bypass_subset_support hy)
    refine ⟨2 - τ i / S, ?_, ?_, ?_⟩
    · linarith only [(div_le_one hS).mpr (hτ i hi).2]
    · linarith only [div_nonneg (hτ i hi).1 hS.le]
    · have he : (2 - τ i / S) * S = 2 * S - τ i := by
        rw [sub_mul, div_mul_cancel₀ _ hS.ne']
      have hx : b - (2 * S - τ i) • v = x i := by
        rw [sub_eq_add_neg, ← neg_smul, show -(2 * S - τ i) = -2 * S + τ i by ring]
      rw [he, hx]
      exact hdist

end FPPCurvature
