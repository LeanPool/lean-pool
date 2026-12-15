/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
public import LeanPool.FPPFluctuations.Lattice.PowPatch.Crossing
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Algebra.Order.Round

/-! The vertical transversal in coordinates with a positive horizontal component. -/

public section

namespace FPPLattice

open AhlbergHoffman.Planar CurvatureVariance

/-- Euclidean coordinates of a vertex in the planar square lattice. -/
@[expose] def powPatchGridPoint (x : ℤ × ℤ) : Pt 1 := pt2 x.1 x.2

private theorem powPatch_gridPoint_sub (u v : ℤ × ℤ) :
    powPatchGridPoint u - powPatchGridPoint v = pt2 ((u.1 : ℝ) - v.1) ((u.2 : ℝ) - v.2) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    rfl

private theorem powPatch_gridPoint_dist (u v : ℤ × ℤ) :
    ‖powPatchGridPoint u - powPatchGridPoint v‖ ≤ |(u.1 : ℝ) - v.1| + |(u.2 : ℝ) - v.2| := by
  rw [powPatch_gridPoint_sub]
  exact pow_norm_pt2_le _ _

/-- A vertical transversal in the band detects the left side when the direction has horizontal
component at least one half. Indices of the line near the transversal lie in the finite strip
crossing, so only the last approach to the switch can contribute to the winding jump. -/
theorem powPatch_transversal_left {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (hfin : ColumnFinite ℓ) {s r N : ℤ} (hsr : s ≤ r) {x : ℤ × ℤ} {e : Pt 1} {ε S : ℝ}
    (he : ‖e‖ = 1) (he₁ : 1 / 2 ≤ e.fst) (hε : 0 < ε) (hε₀ : ε ≤ 1 / 100) (hS : 100 ≤ ε * S)
    (hstart : 4 * S ≤ ‖powPatchGridPoint (ℓ s) - powPatchGridPoint (ℓ r)‖)
    (hdomain : ∀ k, ‖powPatchGridPoint (ℓ k) - powPatchGridPoint x‖ ≤ 5 * ε * S + 2 →
      0 ≤ k ∧ k ≤ N)
    (hbefore : ∀ k, 0 ≤ k → k < s → 3 * S < ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r)‖)
    (hpre : ∀ k, s ≤ k → k ≤ r → ∃ a : ℝ, 0 ≤ a ∧
      ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r) + a • e‖ ≤ ε ^ 2 * S)
    (hpost : ∀ k, r ≤ k → k ≤ N → ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r)‖ ≤ 3 * S →
      ∃ a : ℝ, 0 ≤ a ∧ ‖powPatchGridPoint (ℓ k) - powPatchGridPoint (ℓ r) - a • e‖ ≤ ε ^ 2 * S)
    (hx :
      let w := powPatchGridPoint x - powPatchGridPoint (ℓ r);
      (-2 * S - 3 ≤ inner ℝ w e) ∧ inner ℝ w e ≤ -S + 3 ∧
      ε * S / 2 ≤ inner ℝ w (pt2 (-(e.snd 0)) e.fst) ∧
      inner ℝ w (pt2 (-(e.snd 0)) e.fst) ≤ 2 * ε * S) : IsLeftOf ℓ x := by
  let z := ℓ r
  let P (v : ℤ × ℤ) := powPatchGridPoint v
  let p := pt2 (-(e.snd 0)) e.fst
  let ξ (v : ℤ × ℤ) := inner ℝ (P v - P z) e
  let η (v : ℤ × ℤ) := inner ℝ (P v - P z) p
  let b := x.2 - ⌈5 * ε * S⌉
  have hSpos : 0 < S := by nlinarith only [hS, hε]
  have hSbig : 100 ≤ S := by nlinarith only [hS, mul_le_mul_of_nonneg_right hε₀ hSpos.le]
  have hεS : ε * S ≤ S / 100 := by linarith only [mul_le_mul_of_nonneg_right hε₀ hSpos.le]
  have hεsq : ε ^ 2 * S ≤ ε * S / 100 := by
    have h := mul_le_mul_of_nonneg_right hε₀ (mul_nonneg hε.le hSpos.le)
    linarith only [h]
  have herr : 0 ≤ ε ^ 2 * S := by positivity
  have hbc : b ≤ x.2 := by
    have h := Int.le_ceil (5 * ε * S)
    have hc : (0 : ℤ) ≤ ⌈5 * ε * S⌉ := by exact_mod_cast (show (0 : ℝ) ≤ (⌈5 * ε * S⌉ : ℤ) by
    positivity)
    dsimp [b]
    omega
  have hspan : 5 * ε * S ≤ (x.2 : ℝ) - b ∧ (x.2 : ℝ) - b ≤ 5 * ε * S + 1 := by
    have h₁ := Int.le_ceil (5 * ε * S)
    have h₂ := Int.ceil_lt_add_one (5 * ε * S)
    dsimp [b]
    push_cast
    constructor <;> linarith only [h₁, h₂]
  have hp : ‖p‖ = 1 := powPatch_perp_unit e he
  have hη (u v : ℤ × ℤ) : η u - η v = ((u.1 : ℝ) - v.1) * (-e.snd 0) + ((u.2 : ℝ) - v.2) * e.fst :=
  by
    change inner ℝ (P u - P z) p - inner ℝ (P v - P z) p = _
    rw [← inner_sub_left, sub_sub_sub_cancel_right, powPatch_inner_coords]
    rfl
  have hfp (v : ℤ × ℤ) : (v.1 : ℝ) - z.1 = ξ v * e.fst - η v * e.snd 0 := by
    have h := congrArg (fun w : Pt 1 => w.fst) (powPatch_coord_decompose (P v - P z) e he)
    change (v.1 : ℝ) - z.1 = ξ v * e.fst + η v * (-e.snd 0) at h
    linarith only [h]
  have ha := (stripCompare_abs_fst_le_norm e).trans_eq he
  have hb' := (stripCompare_abs_snd_le_norm e).trans_eq he
  have hμ : 0 ≤ e.fst := by linarith only [he₁]
  obtain ⟨hl, hu, hside, hside'⟩ : -2 * S - 3 ≤ ξ x ∧ ξ x ≤ -S + 3 ∧
      ε * S / 2 ≤ η x ∧ η x ≤ 2 * ε * S := hx
  have hξneg : ξ x ≤ 0 := by linarith only [hu, hSbig]
  have hηpos : 0 ≤ η x := by linarith only [hside, hS]
  have hηeps : ∀ k, s ≤ k → k ≤ r → |η (ℓ k)| ≤ ε ^ 2 * S := by
    intro k hk hkr
    obtain ⟨c, _, hc⟩ := hpre k hk hkr
    have h := abs_real_inner_le_norm (P (ℓ k) - P z + c • e) p
    rw [inner_add_left, real_inner_smul_left, powPatch_inner_perp, mul_zero, add_zero, hp, mul_one]
    at h
    exact h.trans hc
  have hξpost : ∀ k, r ≤ k → k ≤ N → ‖P (ℓ k) - P z‖ ≤ 3 * S → -ε ^ 2 * S ≤ ξ (ℓ k) := by
    intro k hk hkN hkn
    obtain ⟨c, hc, h⟩ := hpost k hk hkN hkn
    have h₂ := abs_real_inner_le_norm (P (ℓ k) - P z - c • e) e
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      mul_one] at h₂
    change |ξ (ℓ k) - c| ≤ _ at h₂
    linarith only [(abs_le.mp (h₂.trans h)).1, hc]
  have hleft : (ℓ s).1 ≤ x.1 := by
    obtain ⟨c, hc, h⟩ := hpre s le_rfl hsr
    have hdist := norm_sub_le (P (ℓ s) - P z + c • e) (c • e)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he, mul_one] at hdist
    have hcoord := (stripCompare_abs_fst_le_norm (P (ℓ s) - P z + c • e)).trans h
    change |((ℓ s).1 : ℝ) - z.1 + c * e.fst| ≤ _ at hcoord
    have hcoef := mul_le_mul_of_nonneg_right (show 4 * S - ε ^ 2 * S ≤ c by
      linarith only [hstart, hdist, h]) hμ
    have hx₁ := mul_le_mul_of_nonneg_right hl hμ
    have hx₂ := mul_le_mul_of_nonneg_left (abs_le.mp hb').2 hηpos
    have hh := mul_le_mul_of_nonneg_right he₁ hSpos.le
    have heps := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 herr
    have hlt : ((ℓ s).1 : ℝ) ≤ x.1 := by
      nlinarith only [(abs_le.mp hcoord).2, hcoef, hfp x, hx₁, hx₂, hh, heps, hside', hεS, hεsq,
        (abs_le.mp ha).2, hSbig]
    exact_mod_cast hlt
  have hright : x.1 < (ℓ r).1 := by
    have hx₁ := mul_le_mul_of_nonneg_right hu hμ
    have hx₂ := mul_le_mul_of_nonneg_left (abs_le.mp hb').1 hηpos
    have hh := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ S - 3 by linarith only [hSbig])
    have ht : (x.1 : ℝ) < z.1 := by nlinarith only [hfp x, hx₁, hx₂, hh, hside', hεS, hSbig]
    exact_mod_cast ht
  have hnormx : ‖P x - P z‖ ≤ 2 * S + 3 + 2 * ε * S := by
    have h := norm_add_le (ξ x • e) (η x • p)
    rw [norm_smul, norm_smul, he, hp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos hξneg, abs_of_nonneg hηpos] at h
    rw [← show P x - P z = ξ x • e + η x • p from powPatch_coord_decompose _ _ he] at h
    linarith only [h, hl, hside']
  have hwithin {v : ℤ × ℤ} (hcol : |(v.1 : ℝ) - x.1| ≤ 1) (hrow : b ≤ v.2 ∧ v.2 ≤ x.2) :
      ‖P v - P x‖ ≤ 5 * ε * S + 2 ∧ ‖P v - P z‖ ≤ 3 * S ∧ ξ v < -ε ^ 2 * S := by
    have hrow₁ : (b : ℝ) ≤ v.2 := by exact_mod_cast hrow.1
    have hrow₂ : (v.2 : ℝ) ≤ x.2 := by exact_mod_cast hrow.2
    have hrow' : |(v.2 : ℝ) - x.2| ≤ 5 * ε * S + 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrow₂)]
      linarith only [hspan.2, hrow₁]
    have hdist := powPatch_gridPoint_dist v x
    have hdist' : ‖P v - P x‖ ≤ 5 * ε * S + 2 := by linarith only [hdist, hcol, hrow']
    have htri := norm_sub_le_norm_sub_add_norm_sub (P v) (P x) (P z)
    have hdiff : |inner ℝ (P v - P x) e| ≤ ‖P v - P x‖ := by
      simpa only [he, mul_one] using abs_real_inner_le_norm (P v - P x) e
    have heq : inner ℝ (P v - P x) e = ξ v - ξ x := by
      change inner ℝ (P v - P x) e = inner ℝ (P v - P z) e - inner ℝ (P x - P z) e
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [heq] at hdiff
    exact ⟨hdist', by linarith only [htri, hnormx, hdist', hεS, hSbig],
      by linarith only [(abs_le.mp hdiff).2, hdist', hu, hεS, hεsq, hSbig, hS]⟩
  have hrestrict {k : ℤ} (hcol : |((ℓ k).1 : ℝ) - x.1| ≤ 1) (hrow : b ≤ (ℓ k).2 ∧ (ℓ k).2 ≤ x.2) :
      s ≤ k ∧ k < r := by
    obtain ⟨hnear, hball, hξbad⟩ := hwithin hcol hrow
    obtain ⟨hk, hkN⟩ := hdomain k hnear
    exact ⟨le_of_not_gt fun h => (hbefore k hk h).not_ge hball,
      lt_of_not_ge fun h => hξbad.not_ge (hξpost k h hkN hball)⟩
  have hrowBounds {k : ℤ} (hsk : s ≤ k) (hkr : k ≤ r) (hcol : |((ℓ k).1 : ℝ) - x.1| ≤ 1) :
      b < (ℓ k).2 ∧ (ℓ k).2 < x.2 := by
    have h := hηeps k hsk hkr
    have hcoord := hη x (ℓ k)
    have hdx : |(x.1 : ℝ) - (ℓ k).1| ≤ 1 := by rwa [abs_sub_comm]
    have hδa : |((x.1 : ℝ) - (ℓ k).1) * (-e.snd 0)| ≤ 1 := by
      rw [abs_mul, abs_neg]
      simpa only [one_mul] using mul_le_mul hdx hb' (abs_nonneg _) zero_le_one
    constructor
    · by_contra! hbad
      have hbad' : ((ℓ k).2 : ℝ) ≤ b := by exact_mod_cast hbad
      have hdiff : 5 * ε * S ≤ (x.2 : ℝ) - (ℓ k).2 := by linarith only [hbad', hspan.1]
      have hm := mul_le_mul hdiff he₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith only [hdiff, hS] : 0 ≤ (x.2 : ℝ) - (ℓ k).2)
      linarith only [hcoord, hm, (abs_le.mp hδa).1, hside', (abs_le.mp h).1, hεsq, hS]
    · by_contra! hbad
      have hbad' : (x.2 : ℝ) ≤ (ℓ k).2 := by exact_mod_cast hbad
      have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad') hμ
      linarith only [hcoord, hm, (abs_le.mp hδa).2, hside, (abs_le.mp h).2, hεsq, hS]
  have hends : (x.1, b) ∉ Set.range ℓ ∧ x ∉ Set.range ℓ := by
    constructor
    · rintro ⟨k, hk⟩
      have hec : |((ℓ k).1 : ℝ) - x.1| ≤ 1 := by simp [hk]
      have hrow : b ≤ (ℓ k).2 ∧ (ℓ k).2 ≤ x.2 := by simpa [hk] using hbc
      obtain ⟨hks, hkr⟩ := hrestrict hec hrow
      have hlt := (hrowBounds hks hkr.le hec).1
      simp [hk] at hlt
    · rintro ⟨k, hk⟩
      have hec : |((ℓ k).1 : ℝ) - x.1| ≤ 1 := by simp [hk]
      have hrow : b ≤ (ℓ k).2 ∧ (ℓ k).2 ≤ x.2 := by simpa [hk] using hbc
      obtain ⟨hks, hkr⟩ := hrestrict hec hrow
      have hlt := (hrowBounds hks hkr.le hec).2
      simp [hk] at hlt
  change IsLeftOf ℓ (x.1, x.2)
  apply powPatch_isLeftOf_of_vertical_crossing hℓ hfin hsr hbc hleft hright hends
  intro k hk
  have hadj := squareLattice_adj_iff.mp (hℓ.adj k)
  have hcols : ((ℓ k).1 = x.1 ∧ (ℓ (k + 1)).1 = x.1 + 1 ∨
      (ℓ k).1 = x.1 + 1 ∧ (ℓ (k + 1)).1 = x.1) ∧ (ℓ k).2 = (ℓ (k + 1)).2 := by
    unfold colRight at hk
    rcases hadj with hadj | hadj | hadj | hadj <;> split_ifs at hk <;> omega
  have hec : |((ℓ k).1 : ℝ) - x.1| ≤ 1 := by
    rcases hcols.1 with h | h <;> norm_num [h.1, Int.cast_add]
  refine ⟨fun h => hrestrict hec ⟨h.2.1.le, h.2.2⟩, fun h => ?_⟩
  obtain ⟨hb, hc⟩ := hrowBounds h.1 h.2.le hec
  exact ⟨hcols.2, hb, hc.le⟩

end FPPLattice
