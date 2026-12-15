/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedCutoffForms

/-! Positive real ambient inverses on the native bounded-cutoff graph. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "State" => ConfigurationL2 N M
local notation "J" => oscillatorHilbertState N M 0 0

/-- Exact native graph solutions give a positive operator on real configuration L². -/
theorem native_cutoff_ambient_positive
    {B : Graph →L[ℝ] Graph →L[ℝ] ℝ} (hB : IsCoercive B)
    (hSym : ∀ x y, B x y = B y x) (S : State →L[ℝ] Graph)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) : ((J).comp S).IsPositive := by
  constructor
  · intro f k
    change ⟪J (S f), k⟫_ℝ = ⟪f, J (S k)⟫_ℝ
    calc
      _ = ⟪k, J (S f)⟫_ℝ := real_inner_comm _ _
      _ = B (S k) (S f) := (hS k (S f)).symm
      _ = B (S f) (S k) := hSym _ _
      _ = _ := hS f (S k)
  · intro f
    change 0 ≤ ⟪J (S f), f⟫_ℝ
    obtain ⟨c, hc, h⟩ := hB
    have hnonneg : 0 ≤ c * ‖S f‖ * ‖S f‖ :=
      mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)
    exact (hnonneg.trans (h (S f))).trans_eq ((hS f (S f)).trans (real_inner_comm _ _))

/-- The additional mass term is exactly the ambient resolvent shift equation. -/
theorem native_cutoff_resolvent_shift
    {B : Graph →L[ℝ] Graph →L[ℝ] ℝ} (hB : IsCoercive B)
    (S : State →L[ℝ] Graph) (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ)
    (f : State) (z : Graph) (q : ℝ) (hz : ∀ y, B z y + q * ⟪J z, J y⟫_ℝ = ⟪f, J y⟫_ℝ) :
    J z + q • J (S (J z)) = J (S f) := by
  let v := S (f - q • J z)
  have hBz (y : Graph) : B z y = B v y := by
    calc
      _ = ⟪f, J y⟫_ℝ - q * ⟪J z, J y⟫_ℝ := eq_sub_of_add_eq (hz y)
      _ = ⟪f, J y⟫_ℝ - ⟪q • J z, J y⟫_ℝ :=
        congrArg (⟪f, J y⟫_ℝ - ·) (real_inner_smul_left (J z) (J y) q).symm
      _ = ⟪f - q • J z, J y⟫_ℝ := (inner_sub_left (𝕜 := ℝ) f (q • J z) (J y)).symm
      _ = _ := (hS (f - q • J z) y).symm
  let e := z - v
  have he : B e e = 0 := by
    change B (z - v) e = 0
    rw [map_sub B z v]
    change B z e - B v e = 0
    exact sub_eq_zero.mpr (hBz e)
  obtain ⟨c, hc, hbound⟩ := hB
  have hpos : e = 0 := by
    by_contra hne
    have hnorm : 0 < ‖e‖ := norm_pos_iff.mpr hne
    have hp : 0 < c * ‖e‖ * ‖e‖ := mul_pos (mul_pos hc hnorm) hnorm
    have hz0 : c * ‖e‖ * ‖e‖ ≤ 0 := (hbound e).trans_eq he
    exact (not_le_of_gt hp) hz0
  have hv : z = v := sub_eq_zero.mp hpos
  have hvRead : v = S f - q • S (J z) := by
    unfold v
    exact (map_sub S f (q • J z)).trans
      (congrArg (fun x : Graph => S f - x) (map_smul S q (J z)))
  have hJ : J z = J (S f) - q • J (S (J z)) := by
    calc
      _ = J (S f - q • S (J z)) := congrArg J (hv.trans hvRead)
      _ = J (S f) - J (q • S (J z)) := map_sub (J) _ _
      _ = _ := congrArg (fun x : State => J (S f) - x) (map_smul (J) q (S (J z)))
  exact eq_sub_iff_add_eq.mp hJ


end C187.PassB
