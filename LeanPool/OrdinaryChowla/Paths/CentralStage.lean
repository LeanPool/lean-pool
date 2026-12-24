/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Stage
public import LeanPool.OrdinaryChowla.CentralLift.Gates
public import LeanPool.OrdinaryChowla.CentralLift.Advance

/-! # Parameter choices for the coloured central lifting argument

The initial cutoff depends on the number of colours at the first radius.
The later radii only affect packing, movement and the room for avoiding
the forbidden labels. Those costs are paid at separate powers of N.
-/

@[expose] public section
noncomputable section
open Filter Chowla.Clusters Chowla.CentralLift
namespace Chowla.Paths

variable {N C c a d J σ θ t D α w e : ℝ}

/-- The initial two-edge paths are grouped by horizontal sum. -/
theorem central_small (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192 * c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * (1 + J) * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have he : 24 * (1 + J) * testCut C c d J = 24 * testCut C c d 0 := by
    unfold testCut
    have h : 0 < 1 + J := by positivity
    field_simp
    ring
  rw [he]
  exact stage_small hc hp hc₁ hd hd1 le_rfl

theorem eventually_central_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192 * c ≤ 1)
    (ha : a * 1557 < 1 / 20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1 + J) * d ≤ 1 → N ^ (-a) ≤ 8 * d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1 : ℝ) / 10000)
      24 * (1 + J) * σ ≤ t ^ 3 ∧ StageParams N t D σ α θ w (600 * w / α) := by
  filter_upwards [eventually_stage hc hp hc₁ ha] with N h
  exact fun d J hd hd1 hj hj' hdens =>
    ⟨central_small hc hp hc₁ hd hd1 hj, h d J hd hd1 hj hj' hdens⟩

theorem colour_budget (hN : 1 ≤ N) (hbig : 2 ≤ N ^ ((3 : ℝ) / 10000)) :
    2 * N ^ ((9 : ℝ) / 10) * N ^ ((4 : ℝ) / 100) < N ^ ((989 : ℝ) / 1000) := by
  have hpos := zero_lt_one.trans_le hN
  have hgt : 1 < N := by
    by_contra! h
    rw [le_antisymm h hN, Real.one_rpow] at hbig
    norm_num at hbig
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le ((9 : ℝ) / 10)))
      (Real.rpow_nonneg hpos.le ((4 : ℝ) / 100))) ?_
  rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  exact Real.rpow_lt_rpow_of_exponent_lt hgt (by norm_num)

variable {A ι : Type*} {F : System A ι}

theorem StageParams.central_sized (h : StageParams F.N t D σ α θ F.weak e)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N ^ ((3 : ℝ) / 10000))
    (hsmall : F.Small (F.grow (F.outer (F.radii F.initial 11))))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N ^ ((4 : ℝ) / 100))
    (hj : (F.J : ℝ) ≤ F.N ^ ((9 : ℝ) / 10))
    (hpack : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10))
    (hmove : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)) :
    Chowla.CentralLift.Sized F σ θ := by
  have hb := F.le_grow (by linarith [F.base_ge] : 0 ≤ F.base)
  refine ⟨⟨hb, hN, hbig, hsmall, ?_, h.start, h.strong, h.fraction⟩, hpack, hmove⟩
  unfold System.occupancy
  rw [Nat.cast_mul, ← mul_assoc]
  apply lt_of_le_of_lt _ (colour_budget hN hbig)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hw
    (Nat.cast_nonneg _) (by positivity)

theorem central_room [Finite A] (M : Marked F)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N ^ ((3 : ℝ) / 10000))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N ^ ((4 : ℝ) / 100))
    (hbad : ∀ x, ((M.bad x).card : ℝ) ≤ F.N ^ ((9 : ℝ) / 10) / 2) : M.Room := by
  classical
  let _ := Fintype.ofFinite A
  intro x y
  have h₁ : 1 ≤ F.N ^ ((9 : ℝ) / 10) := Real.one_le_rpow hN (by norm_num)
  have h₂ : 1 + ((M.bad x).card : ℝ) + (M.bad y).card ≤ 2 * F.N ^ ((9 : ℝ) / 10) := by
    linarith [hbad x, hbad y]
  exact (mul_le_mul h₂ hw (Nat.cast_nonneg _) (by linarith)).trans_lt
    ((colour_budget hN hbig).trans_le (Real.rpow_le_rpow_of_exponent_le hN (show (989 : ℝ) / 1000 ≤
      995 / 1000 by norm_num)))

end Chowla.Paths
