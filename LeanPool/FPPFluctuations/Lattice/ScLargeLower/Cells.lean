/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScLargeCut
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite square cells and their displacement errors in the scaled chart. -/

public section

namespace FPPLattice

open CurvatureVariance Set

/-- Two mesh coordinates in the same finite integer interval. -/
@[expose] def ScLargeLowerCell (B : ℤ) :=
  (Finset.Icc (-B) B : Finset ℤ) × (Finset.Icc (-B) B : Finset ℤ)

instance (B : ℤ) : Fintype (ScLargeLowerCell B) :=
  inferInstanceAs (Fintype ((Finset.Icc (-B) B : Finset ℤ) × (Finset.Icc (-B) B : Finset ℤ)))

/-- The longitudinal center and transverse center associated with a grid label. -/
@[expose] def scLargeLowerCellCenter {B : ℤ} (h : ℝ) (c : ScLargeLowerCell B) : ℝ × ℝ :=
  (h * (c.1.val : ℝ), h * (c.2.val : ℝ))

/-- Vertices within one mesh unit of each coordinate of the cell center. -/
@[expose] def scLargeLowerCell {B : ℤ} (n t w h : ℝ) (c : ScLargeLowerCell B) :
    Set (Vertex 1) :=
  {u | |scCoordR n u - (scLargeLowerCellCenter h c).1| ≤ h ∧
    |scCoordY t w u - (scLargeLowerCellCenter h c).2| ≤ h}

private theorem scLargeLower_floor_mem {H h z : ℝ} (hh : 0 < h) (hz : |z| ≤ H) :
    ⌊z / h⌋ ∈ Finset.Icc (-⌈H / h⌉ - 1) (⌈H / h⌉ + 1) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have hc := Int.le_ceil (H / h)
  have hl' : -H / h ≤ z / h := div_le_div_of_nonneg_right hl hh.le
  have hu' : z / h ≤ H / h := div_le_div_of_nonneg_right hu hh.le
  have hf := Int.floor_le (z / h)
  have hf' := Int.lt_floor_add_one (z / h)
  apply Finset.mem_Icc.mpr
  constructor
  · have hc' : (-(⌈H / h⌉ : ℤ) : ℝ) - 1 ≤ (⌊z / h⌋ : ℝ) := by
      rw [neg_div] at hl'
      linarith only [hc, hl', hf']
    exact_mod_cast hc'
  · have hc' : (⌊z / h⌋ : ℝ) ≤ ((⌈H / h⌉ : ℤ) : ℝ) + 1 := by
      linarith only [hf, hu', hc]
    exact_mod_cast hc'

private theorem scLargeLower_floor_error {h z : ℝ} (hh : 0 < h) :
    |z - h * (⌊z / h⌋ : ℤ)| ≤ h := by
  have hf := (le_div_iff₀ hh).mp (Int.floor_le (z / h))
  have hf' := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z / h))
  rw [add_mul] at hf'
  exact abs_le.mpr ⟨by linarith only [hf, hh], by linarith only [hf']⟩

theorem scLargeLower_exists_cell {n t w h H : ℝ} (hh : 0 < h) (u : Vertex 1)
    (hu : max |scCoordR n u| |scCoordY t w u| ≤ H) :
    ∃ c : ScLargeLowerCell (⌈H / h⌉ + 1), u ∈ scLargeLowerCell n t w h c := by
  let r := scCoordR n u
  let y := scCoordY t w u
  have hr := scLargeLower_floor_mem hh ((le_max_left _ _).trans hu)
  have hy := scLargeLower_floor_mem hh ((le_max_right _ _).trans hu)
  have he : -(⌈H / h⌉ + 1 : ℤ) = -⌈H / h⌉ - 1 := by omega
  refine ⟨(⟨⌊r / h⌋, he.symm ▸ hr⟩, ⟨⌊y / h⌋, he.symm ▸ hy⟩), ?_⟩
  exact ⟨scLargeLower_floor_error hh, scLargeLower_floor_error hh⟩

theorem scLargeLower_coordR_sub (n : ℝ) (u v : Vertex 1) :
    scCoordR n (v - u) = scCoordR n v - scCoordR n u := by
  simp only [scCoordR, Prod.fst_sub, Int.cast_sub, sub_div]

theorem scLargeLower_coordY_sub (t w : ℝ) (u v : Vertex 1) :
    scCoordY t w (v - u) = scCoordY t w v - scCoordY t w u := by
  simp only [scCoordY, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, mul_sub]
  rw [← sub_div]
  congr 1
  ring

theorem scLargeLower_linear_sub (μ : PtNorm 1) (t b : ℝ) (u v : Vertex 1) :
    scLinear μ t b (v - u) = scLinear μ t b v - scLinear μ t b u := by
  simp only [scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem scLargeLower_linear_chart (μ : PtNorm 1) (b : ℝ) {n t w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (u : Vertex 1) :
    scLinear μ t b u =
      n * scCoordR n u * slopeCost μ t + b * w * scCoordY t w u := by
  rw [scLinear, scCoordR, scCoordY, mul_comm n, div_mul_cancel₀ _ hn.ne',
    mul_assoc, mul_comm w, div_mul_cancel₀ _ hw.ne']

theorem scLargeLower_center_error {B : ℤ} {n t w h : ℝ} {a b : ScLargeLowerCell B}
    {u v : Vertex 1} (hu : u ∈ scLargeLowerCell n t w h a)
    (hv : v ∈ scLargeLowerCell n t w h b) :
    |scCoordR n (v - u) - ((scLargeLowerCellCenter h b).1 - (scLargeLowerCellCenter h a).1)|
        ≤ 2 * h ∧
    |scCoordY t w (v - u) - ((scLargeLowerCellCenter h b).2 - (scLargeLowerCellCenter h a).2)|
        ≤ 2 * h := by
  rw [scLargeLower_coordR_sub, scLargeLower_coordY_sub]
  obtain ⟨hur, huy⟩ := hu
  obtain ⟨hvr, hvy⟩ := hv
  constructor <;> apply abs_le.mpr
  · obtain ⟨h₁, h₂⟩ := abs_le.mp hur
    obtain ⟨h₃, h₄⟩ := abs_le.mp hvr
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  · obtain ⟨h₁, h₂⟩ := abs_le.mp huy
    obtain ⟨h₃, h₄⟩ := abs_le.mp hvy
    constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem scLargeLower_cut_box {m : ℕ} (p : Fin (m + 1) → Vertex 1)
    (hzero : p 0 = 0) {n t w D : ℝ}
    (hstep : ∀ i : Fin m,
      max |scCoordR n (p i.succ - p i.castSucc)| |scCoordY t w (p i.succ - p i.castSucc)| ≤ D) :
    ∀ i : Fin (m + 1), max |scCoordR n (p i)| |scCoordY t w (p i)| ≤ (i.val : ℝ) * D := by
  intro i
  induction i using Fin.induction with
  | zero => simp [hzero, scCoordR, scCoordY]
  | succ i ih =>
    have hi := hstep i
    rw [scLargeLower_coordR_sub, scLargeLower_coordY_sub, max_le_iff] at hi
    obtain ⟨hr, hy⟩ := hi
    have hr' := (le_max_left _ _).trans ih
    have hy' := (le_max_right _ _).trans ih
    have hadd (f : Vertex 1 → ℝ) (hf : |f (p i.succ) - f (p i.castSucc)| ≤ D)
        (hp : |f (p i.castSucc)| ≤ (i.val : ℝ) * D) :
        |f (p i.succ)| ≤ (i.succ.val : ℝ) * D := by
      have hh := (abs_sub_le (f (p i.succ)) (f (p i.castSucc)) 0).trans
        (add_le_add hf (by simpa only [sub_zero] using hp))
      simpa only [sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        using hh
    exact max_le (hadd _ hr hr') (hadd _ hy hy')

end FPPLattice
