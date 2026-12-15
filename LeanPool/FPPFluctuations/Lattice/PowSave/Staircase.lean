/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round

/-! A coordinate-monotone staircase in the band of the switch patch. -/

public section

open SimpleGraph

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powSave_planar_ext {u v : Pt 1} (h₁ : u.fst = v.fst)
    (h₂ : u.snd 0 = v.snd 0) : u = v := by
  apply WithLp.ofLp_injective
  apply Prod.ext h₁
  apply PiLp.ext
  intro i
  fin_cases i
  exact h₂

theorem powSave_norm_le_abs_coords (u : Pt 1) : ‖u‖ ≤ |u.fst| + |u.snd 0| := by
  have he : pt2 u.fst (u.snd 0) = u := powSave_planar_ext rfl rfl
  have hs : ‖u‖ ^ 2 = u.fst ^ 2 + u.snd 0 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, powPatch_inner_coords]
    ring
  nlinarith only [hs, sq_abs u.fst, sq_abs (u.snd 0), norm_nonneg u, abs_nonneg u.fst,
    abs_nonneg (u.snd 0), mul_nonneg (abs_nonneg u.fst) (abs_nonneg (u.snd 0))]

private noncomputable def powSave_roundPoint (u : Pt 1) : Vertex 1 :=
  vtx ⌊u.fst + 1 / 2⌋ ⌊u.snd 0 + 1 / 2⌋

private theorem powSave_floor_error (a : ℝ) : |(⌊a + 1 / 2⌋ : ℝ) - a| ≤ 1 / 2 := by
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (a + 1 / 2)],
    by linarith only [Int.floor_le (a + 1 / 2)]⟩

private theorem powSave_roundPoint_error (u : Pt 1) : ‖point (powSave_roundPoint u) - u‖ ≤ 1 := by
  refine (powSave_norm_le_abs_coords _).trans ?_
  change |(⌊u.fst + 1 / 2⌋ : ℝ) - u.fst| + |(⌊u.snd 0 + 1 / 2⌋ : ℝ) - u.snd 0| ≤ 1
  linarith only [powSave_floor_error u.fst, powSave_floor_error (u.snd 0)]

private theorem powSave_l1_planar (u v : Vertex 1) :
    (l1Dist u v : ℤ) = |u.1 - v.1| + |u.2 0 - v.2 0| := by
  simp only [l1Dist, Fin.sum_univ_one, Nat.cast_add, Int.natCast_natAbs]

private theorem powSave_l1_add_of_between {u v w : Vertex 1}
    (hx : min u.1 w.1 ≤ v.1 ∧ v.1 ≤ max u.1 w.1)
    (hy : min (u.2 0) (w.2 0) ≤ v.2 0 ∧ v.2 0 ≤ max (u.2 0) (w.2 0)) :
    l1Dist u v + l1Dist v w = l1Dist u w := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, powSave_l1_planar, powSave_l1_planar, powSave_l1_planar]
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

private theorem powSave_between_of_shortest {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : p.length = l1Dist u v) {w : Vertex 1} (hw : w ∈ p.support) :
    (min u.1 v.1 ≤ w.1 ∧ w.1 ≤ max u.1 v.1) ∧
    (min (u.2 0) (v.2 0) ≤ w.2 0 ∧ w.2 0 ≤ max (u.2 0) (v.2 0)) := by
  have h := add_le_add (l1Dist_le_length (p.takeUntil w hw)) (l1Dist_le_length (p.dropUntil w hw))
  rw [← Walk.length_append, p.take_spec hw, hp] at h
  have h' : (l1Dist u w : ℤ) + l1Dist w v ≤ l1Dist u v := by exact_mod_cast h
  rw [powSave_l1_planar, powSave_l1_planar, powSave_l1_planar] at h'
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

private theorem powSave_segment_step {u v : Pt 1} (h : ‖v - u‖ ≤ 1 / 2) :
    ∃ p : (latticeGraph 1).Walk (powSave_roundPoint u) (powSave_roundPoint v),
      p.length = l1Dist (powSave_roundPoint u) (powSave_roundPoint v) ∧
      ∀ w ∈ p.support, ‖point w - u‖ ≤ 2 := by
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist (powSave_roundPoint u) (powSave_roundPoint v)
  refine ⟨p, hp, fun w hw => (powSave_norm_le_abs_coords _).trans ?_⟩
  obtain ⟨hx, hy⟩ := powSave_between_of_shortest p hp hw
  have coord (a b : ℝ) (k : ℤ) (hh : |b - a| ≤ 1 / 2)
      (hk : min ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋ ≤ k ∧ k ≤ max ⌊a + 1 / 2⌋ ⌊b + 1 / 2⌋) :
      |(k : ℝ) - a| ≤ 1 := by
    have h₁ := abs_le.mp (powSave_floor_error a)
    have h₂ := abs_le.mp (powSave_floor_error b)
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

private theorem powSave_rounded_chain (x : ℕ → Pt 1) (N : ℕ)
    (hstep : ∀ i < N, ‖x (i + 1) - x i‖ ≤ 1 / 2)
    (hbet : ∀ i < N,
      (min (powSave_roundPoint (x 0)).1 (powSave_roundPoint (x (i + 1))).1 ≤ (powSave_roundPoint (x
        i)).1 ∧
        (powSave_roundPoint (x i)).1 ≤ max (powSave_roundPoint (x 0)).1 (powSave_roundPoint (x (i +
          1))).1) ∧
      (min ((powSave_roundPoint (x 0)).2 0) ((powSave_roundPoint (x (i + 1))).2 0) ≤
        (powSave_roundPoint (x i)).2 0 ∧
        (powSave_roundPoint (x i)).2 0 ≤ max ((powSave_roundPoint (x 0)).2 0) ((powSave_roundPoint
          (x (i + 1))).2 0))) :
    ∃ p : (latticeGraph 1).Walk (powSave_roundPoint (x 0)) (powSave_roundPoint (x N)),
      p.length = l1Dist (powSave_roundPoint (x 0)) (powSave_roundPoint (x N)) ∧
      ∀ w ∈ p.support, ∃ i ≤ N, ‖point w - x i‖ ≤ 2 := by
  induction N with
  | zero =>
    refine ⟨Walk.nil, by simp only [Walk.length_nil, l1Dist_self], ?_⟩
    intro w hw
    have he : w = powSave_roundPoint (x 0) := by simpa only [Walk.support_nil, List.mem_singleton]
      using hw
    exact ⟨0, le_rfl, he ▸ (powSave_roundPoint_error (x 0)).trans (by norm_num)⟩
  | succ N ih =>
    obtain ⟨p, hp, hsup⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hbet i (Nat.lt_succ_of_lt hi))
    obtain ⟨q, hq, hqs⟩ := powSave_segment_step (hstep _ (Nat.lt_succ_self _))
    obtain ⟨hx, hy⟩ := hbet N (Nat.lt_succ_self N)
    refine ⟨p.append q, by rw [Walk.length_append, hp, hq, powSave_l1_add_of_between hx hy], ?_⟩
    intro w hw
    rcases (Walk.mem_support_append_iff _ _).mp hw with h | h
    · obtain ⟨i, hi, hw⟩ := hsup w h
      exact ⟨i, hi.trans (Nat.le_succ _), hw⟩
    · exact ⟨N, Nat.le_succ _, hqs w h⟩

/-- The switch band contains a staircase of length at most `S ‖v‖₁ + 2` with its endpoints
within one lattice unit of the two ends of the central segment. -/
theorem powSave_exists_staircase (z : Vertex 1) {v : Pt 1} (hv : ‖v‖ = 1)
    {S ε : ℝ} (hS : 0 < S) (hεS : 6 ≤ ε * S) :
    let vperp := pt2 (-(v.snd 0)) v.fst
    ∃ u w : Vertex 1, ∃ p : (latticeGraph 1).Walk u w,
      ‖point u - (point z - (2 * S) • v + (ε * S) • vperp)‖ ≤ 1 ∧
      ‖point w - (point z - S • v + (ε * S) • vperp)‖ ≤ 1 ∧
      (p.length : ℝ) ≤ S * (|v.fst| + |v.snd 0|) + 2 ∧
      ∀ x ∈ p.support, ∀ w : Vertex 1, ‖point w - point x‖ ≤ 1 → PowPatchBand z v S ε w := by
  dsimp only
  let vp := pt2 (-(v.snd 0)) v.fst
  let N := ⌈2 * S⌉₊
  have hN : 0 < (N : ℝ) := (by positivity : 0 < 2 * S).trans_le (Nat.le_ceil (2 * S))
  let τ (i : ℕ) := (i : ℝ) / N * S
  let x (i : ℕ) := point z + (-2 * S + τ i) • v + (ε * S) • vp
  have hτ (i : ℕ) (hi : i ≤ N) : 0 ≤ τ i ∧ τ i ≤ S := by
    refine ⟨by dsimp only [τ]; positivity, ?_⟩
    have hh : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hi)
    simpa only [τ, one_mul] using mul_le_mul_of_nonneg_right hh hS.le
  have hx₀ : x 0 = point z - (2 * S) • v + (ε * S) • vp := by
    simp only [x, τ, Nat.cast_zero, zero_div, zero_mul, add_zero, neg_mul, neg_smul, sub_eq_add_neg]
  have hxN : x N = point z - S • v + (ε * S) • vp := by
    simp only [x, τ, div_self hN.ne', one_mul, sub_eq_add_neg]
    rw [show -2 * S + S = -S by ring, neg_smul]
  have hstep (i : ℕ) (_hi : i < N) : ‖x (i + 1) - x i‖ ≤ 1 / 2 := by
    have he : x (i + 1) - x i = (S / N) • v := by
      dsimp only [x, τ]
      rw [Nat.cast_add, Nat.cast_one]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv, mul_one]
    apply (div_le_iff₀ hN).mpr
    linarith only [Nat.le_ceil (2 * S)]
  have hbetween (a b c : ℝ) (hb : b ≤ c) (hb₀ : 0 ≤ b) (d : ℝ) :
      min ⌊a + 1 / 2⌋ ⌊a + c * d + 1 / 2⌋ ≤ ⌊a + b * d + 1 / 2⌋ ∧
        ⌊a + b * d + 1 / 2⌋ ≤ max ⌊a + 1 / 2⌋ ⌊a + c * d + 1 / 2⌋ := by
    rcases le_total 0 d with hd | hd
    · exact ⟨(min_le_left _ _).trans (Int.floor_mono (by nlinarith only [mul_nonneg hb₀ hd])),
        (Int.floor_mono (by linarith only [mul_le_mul_of_nonneg_right hb hd])).trans (le_max_right _
        _)⟩
    · exact ⟨(min_le_right _ _).trans (Int.floor_mono
        (by linarith only [mul_le_mul_of_nonpos_right hb hd])),
        (Int.floor_mono (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb₀ hd])).trans
        (le_max_left _ _)⟩
  have hcoef (i : ℕ) : τ i ≤ τ (i + 1) := by dsimp only [τ]; gcongr; omega
  have hcoords (i : ℕ) : x i = x 0 + τ i • v := by
    dsimp only [x, τ]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, add_smul]
    abel
  obtain ⟨p, hlen, hsup⟩ := powSave_rounded_chain x N hstep (fun i hi => by
    have hb := hcoef i
    have hbi := (hτ i hi.le).1
    have hf (k : ℕ) : (x k).fst = (x 0).fst + τ k * v.fst := by rw [hcoords k]; rfl
    have ht (k : ℕ) : (x k).snd 0 = (x 0).snd 0 + τ k * v.snd 0 := by rw [hcoords k]; rfl
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
    unfold powSave_roundPoint
    dsimp only [vtx]
    rw [hf i, hf (i + 1), ht i, ht (i + 1)]
    exact ⟨hbetween (x 0).fst _ _ hb hbi v.fst,
      hbetween ((x 0).snd 0) _ _ hb hbi (v.snd 0)⟩)
  refine ⟨_, _, p, hx₀ ▸ powSave_roundPoint_error (x 0), hxN ▸ powSave_roundPoint_error (x N), ?_,
  ?_⟩
  · have hs : x N - x 0 = S • v := by rw [hxN, hx₀]; module
    have h₁ : (x N).fst - (x 0).fst = S * v.fst := congrArg (fun w : Pt 1 => w.fst) hs
    have h₂ : (x N).snd 0 - (x 0).snd 0 = S * v.snd 0 := congrArg (fun w : Pt 1 => w.snd 0) hs
    rw [hlen, ← Int.cast_natCast, powSave_l1_planar, Int.cast_add, Int.cast_abs, Int.cast_abs,
      Int.cast_sub, Int.cast_sub]
    rw [abs_sub_comm ((powSave_roundPoint (x 0)).1 : ℝ),
      abs_sub_comm ((powSave_roundPoint (x 0)).2 0 : ℝ)]
    have coord (a b : ℝ) : |(⌊b + 1 / 2⌋ : ℝ) - (⌊a + 1 / 2⌋ : ℝ)| ≤ |b - a| + 1 := by
      have h := abs_add_le (b - a) (((⌊b + 1 / 2⌋ : ℝ) - b) - ((⌊a + 1 / 2⌋ : ℝ) - a))
      have hh := abs_sub_le ((⌊b + 1 / 2⌋ : ℝ) - b) 0 ((⌊a + 1 / 2⌋ : ℝ) - a)
      rw [sub_zero, zero_sub, abs_neg] at hh
      rw [show b - a + (((⌊b + 1 / 2⌋ : ℝ) - b) - ((⌊a + 1 / 2⌋ : ℝ) - a)) =
        (⌊b + 1 / 2⌋ : ℝ) - (⌊a + 1 / 2⌋ : ℝ) by ring] at h
      linarith only [h, hh, powSave_floor_error a, powSave_floor_error b]
    have h := add_le_add (coord (x 0).fst (x N).fst) (coord ((x 0).snd 0) ((x N).snd 0))
    rw [h₁, h₂, abs_mul, abs_mul, abs_of_nonneg hS.le] at h
    exact h.trans (by ring_nf; exact le_rfl)
  · intro y hy w hw
    obtain ⟨i, hi, hid⟩ := hsup y hy
    have hdist : ‖point w - x i‖ ≤ 3 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (point y) _).trans (by linarith only [hw, hid])
    have hvp : ‖vp‖ = 1 := powPatch_perp_unit v hv
    have hve : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hpe : inner ℝ vp vp = 1 := by rw [real_inner_self_eq_norm_sq, hvp, one_pow]
    have hvp' : inner ℝ v vp = 0 := powPatch_inner_perp v
    have hpv : inner ℝ vp v = 0 := (real_inner_comm _ _).trans hvp'
    have hd : x i - point z = (-2 * S + τ i) • v + (ε * S) • vp := by dsimp only [x]; abel
    have hxin : inner ℝ (x i - point z) v = -2 * S + τ i := by
      rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hve, hpv]
      ring
    have hyin : inner ℝ (x i - point z) vp = ε * S := by
      rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvp', hpe]
      ring
    have near (u : Pt 1) (hu : ‖u‖ = 1) : |inner ℝ (point w - x i) u| ≤ 3 := by
      simpa only [hu, mul_one] using (abs_real_inner_le_norm (point w - x i) u).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg u))
    have h ξ (u : Pt 1) (hu : ‖u‖ = 1) (he : inner ℝ (x i - point z) u = ξ) :
        |inner ℝ (point w - point z) u - ξ| ≤ 3 := by
      rw [← he, ← inner_sub_left, sub_sub_sub_cancel_right]
      exact near u hu
    obtain ⟨hix, hix'⟩ := abs_le.mp (h _ _ hv hxin)
    obtain ⟨hiy, hiy'⟩ := abs_le.mp (h _ _ hvp hyin)
    obtain ⟨hti, hti'⟩ := hτ i hi
    exact ⟨by linarith only [hix, hti], by linarith only [hix', hti'],
      by linarith only [hiy, hεS], by linarith only [hiy', hεS]⟩

end FPPLattice
