/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullConcentricSpatialCollars
import Mathlib.Tactic.Linarith

/-! # Eq14 Physical Mid Cube Period Overlap -/

public section
noncomputable section
open Set
open scoped Pointwise

namespace C181Broader

/-- Literal Euclidean period translation with each coordinate equal to L k_i. -/
@[expose] def eq14PhysicalPeriodTranslate {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    PhysicalSpace d := WithLp.toLp 2 (fun i => L * (k i : ℝ))

/-- Actual membership in a translated mid-collar for a given displacement y.
This is the pointwise set whose counting function enters the positive
periodized convolution bound. -/
abbrev Eq14MidCubePeriodCopies {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (q L : ℝ)
    (x y : PhysicalSpace d) :=
  {j : Fin d → ℤ //
    x + eq14PhysicalPeriodTranslate L j - y ∈ eq14ConcentricPhysicalSubcube h k q}

/-- A coordinatewise parity injection gives the exact uniform overlap
bound 2^d across *all* period copies, for all translates x and y. It
requires the true mid-collar width qh<2L (later q<2 q_inner). -/
theorem eq14_mid_cube_period_overlap_parity {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (q : ℝ)
    {L : ℝ} (hL : 0 < L) (hW : q * h < 2 * L) (x y : PhysicalSpace d) :
    Nonempty (Eq14MidCubePeriodCopies h k q L x y ↪ (Fin d → Fin 2)) := by
  let encode (j : Eq14MidCubePeriodCopies h k q L x y) (i : Fin d) : Fin 2 :=
    ⟨(j.val i % 2).toNat, by omega⟩
  refine ⟨⟨encode, ?_⟩⟩
  intro u v huv
  apply Subtype.ext
  funext i
  have hMod : u.val i % 2 = v.val i % 2 := by
    have h := congrArg Fin.val (congrFun huv i)
    change (u.val i % 2).toNat = (v.val i % 2).toNat at h
    omega
  have hu := u.property i (mem_univ i)
  have hv := v.property i (mem_univ i)
  change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i + L * (u.val i : ℝ) - y.ofLp i ∧
    x.ofLp i + L * (u.val i : ℝ) - y.ofLp i ≤ (k i : ℝ) * h + q * h / 2 at hu
  change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i + L * (v.val i : ℝ) - y.ofLp i ∧
    x.ofLp i + L * (v.val i : ℝ) - y.ofLp i ≤ (k i : ℝ) * h + q * h / 2 at hv
  by_contra hne
  have huMod := Int.emod_add_ediv_mul (u.val i) 2
  have hvMod := Int.emod_add_ediv_mul (v.val i) 2
  have hi : (2 : ℤ) ≤ |u.val i-v.val i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      omega
  have hi' : (2 : ℝ) ≤ |(u.val i : ℝ)-(v.val i : ℝ)| := by exact_mod_cast hi
  have hCoord : |L * (u.val i : ℝ) - L * (v.val i : ℝ)| ≤ q * h :=
    abs_le.mpr ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩
  rw [← mul_sub, abs_mul, abs_of_pos hL] at hCoord
  have hContr := (mul_le_mul_of_nonneg_left hi' hL.le).trans hCoord
  linarith only [hContr, hW]

/-- The same all-copy overlap as a uniform finite cardinal bound. -/
theorem eq14_mid_cube_period_overlap_card {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (q : ℝ)
    {L : ℝ} (hL : 0 < L) (hW : q * h < 2 * L) (x y : PhysicalSpace d) :
    ∃ ft : Fintype (Eq14MidCubePeriodCopies h k q L x y),
      @Fintype.card (Eq14MidCubePeriodCopies h k q L x y) ft ≤ 2^d := by
  classical
  let f := (eq14_mid_cube_period_overlap_parity h k q hL hW x y).some
  let : Finite (Eq14MidCubePeriodCopies h k q L x y) := Finite.of_injective f f.injective
  let ft := Fintype.ofFinite (Eq14MidCubePeriodCopies h k q L x y)
  let : Fintype (Eq14MidCubePeriodCopies h k q L x y) := ft
  refine ⟨ft, ?_⟩
  have hCard := Fintype.card_le_of_injective f f.injective
  simpa only [Fintype.card_fun, Fintype.card_fin] using hCard

end C181Broader
