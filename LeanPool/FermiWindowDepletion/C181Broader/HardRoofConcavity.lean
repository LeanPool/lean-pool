/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofDirectionAdd
import all LeanPool.FermiWindowDepletion.C181Broader.HardRoofDirectionAdd
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hard Roof Concavity -/

public section
noncomputable section
open Filter Set
open scoped Topology Pointwise
namespace C181Broader

/-- Same-body hard-roof concavity. Floor the two *degrees* according to
the mixing fraction, then combine their true monic competitors by the
historical degree-subadditivity theorem. -/
theorem hardRoof_concave {d : ℕ} {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (he : E.Nonempty) (posF : HardPositive F E)
    (g : (Fin d → ℝ) → ℝ) (dir : ∀ x ∈ interior F, HardDir F E x (g x)) :
    ConcaveOn ℝ (interior F) g := by
  refine ⟨cF.interior, ?_⟩
  intro p hp q hq a b a0 b0 ab
  by_cases ha : a = 0
  · have h1 : b=1 := by linarith only [ha, ab]
    simp [ha, h1]
  by_cases hb : b = 0
  · have h1 : a=1 := by linarith only [hb, ab]
    simp [hb, h1]
  have ap : 0 < a := lt_of_le_of_ne a0 (Ne.symm ha)
  have bp : 0 < b := lt_of_le_of_ne b0 (Ne.symm hb)
  have a1 : a ≤ 1 := by linarith only [ab, b0]
  have hab' : 1-a=b := by linarith only [ab]
  have px : a • p + b • q ∈ interior F := cF.interior hp hq a0 b0 ab
  let m (n : ℕ) := ⌊a * (n : ℝ)⌋₊
  let l (n : ℕ) := n-m n
  have mLe (n : ℕ) : m n ≤ n := by
    have mulLe : a * (n : ℝ) ≤ (n : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg n)
    have h := (Nat.floor_le (mul_nonneg a0 (Nat.cast_nonneg n))).trans mulLe
    exact_mod_cast h
  have mAdd (n : ℕ) : m n + l n=n := Nat.add_sub_of_le (mLe n)
  have mTop : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop a ap
  have mRat : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop a0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have lRat : Tendsto (fun n : ℕ => (l n : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
    have h : Tendsto (fun n : ℕ => 1-(m n : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
      rw [← hab']
      exact tendsto_const_nhds.sub mRat
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have np : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ)<n).ne'
    simp only [l, Nat.cast_sub (mLe n), sub_div, div_self np]
  have lTop : Tendsto l atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have large : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ (b / 2) * (n : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos bp)).eventually_ge_atTop _
    have smallL := (tendsto_order.1 lRat).1 (b / 2) (half_lt_self bp)
    filter_upwards [large, smallL, eventually_gt_atTop (0 : ℕ)] with n hN lr hn
    have hh : (N : ℝ) ≤ (l n : ℝ) :=
      hN.trans ((le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ)<n)).1 lr.le)
    exact_mod_cast hh
  let k (n : ℕ) := fixedCellFloorMode n p
  let j (n : ℕ) := fixedCellFloorMode n q
  let z (n : ℕ) := k (m n) + j (l n)
  obtain ⟨kg, ks⟩ := hard_floor_seed hp
  obtain ⟨jg, js⟩ := hard_floor_seed hq
  have zg : ∀ᶠ n : ℕ in atTop, z n ∈ fixedCellLaurentGrade F n := by
    filter_upwards [mTop.eventually kg, lTop.eventually jg] with n hn hn'
    simpa only [z, mAdd n] using add_mem_laurent_grade cF hn hn'
  have zs : Tendsto (fun n => fixedCellRaySlope n (z n))
      atTop (𝓝 (a • p + b • q)) := by
    apply ((mRat.smul (ks.comp mTop)).add (lRat.smul (js.comp lTop))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), mTop.eventually (eventually_gt_atTop (0 : ℕ)),
      lTop.eventually (eventually_gt_atTop (0 : ℕ))] with n hn hM hL
    have nz : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ)<n).ne'
    have mz : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM : (0 : ℝ)<m n).ne'
    have lz : (l n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL : (0 : ℝ)<l n).ne'
    ext i
    simp only
      [Function.comp_apply, fixedCellRaySlope, z, k, j, Pi.add_apply, Int.cast_add, Pi.smul_apply,
        smul_eq_mul]
    field_simp [nz, mz, lz]
  let U (n : ℕ) (k : LaurentModes d) := fixedCellPrintedT F E n k
  have sub {x y : ℕ} (hx : 0 < x) (hy : 0 < y) {r t : LaurentModes d}
      (hr : r ∈ fixedCellLaurentGrade F x) (ht : t ∈ fixedCellLaurentGrade F y) :
      U (x + y) (r + t) ≤ U x r + U y t :=
    fixedCell_printed_t_subadditive cF hE he hr ht (posF _ hx _ hr) (posF _ hy _ ht)
      (posF _ (add_pos hx hy) _ (add_mem_laurent_grade cF hr ht))
  let f (n : ℕ) := -(U n (k n) / (n : ℝ))
  let h (n : ℕ) := -(U n (j n) / (n : ℝ))
  have lf : Tendsto f atTop (𝓝 (g p)) := dir p hp k kg ks
  have lh : Tendsto h atTop (𝓝 (g q)) := dir q hq j jg js
  have right : Tendsto (fun n => -(U n (z n) / (n : ℝ))) atTop (𝓝 (g (a • p + b • q))) :=
    dir _ px z zg zs
  have left : Tendsto (fun n => (m n : ℝ) / (n : ℝ) * f (m n) + (l n : ℝ) / (n : ℝ) * h (l n))
      atTop (𝓝 (a * g p + b * g q)) := (mRat.mul (lf.comp mTop)).add (lRat.mul (lh.comp lTop))
  change a * g p + b * g q ≤ g (a • p + b • q)
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [mTop.eventually kg, lTop.eventually jg, eventually_gt_atTop (0 : ℕ),
    mTop.eventually (eventually_gt_atTop (0 : ℕ)), lTop.eventually (eventually_gt_atTop (0 : ℕ))]
    with n kn jn hn hm hl
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have mz : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm : (0 : ℝ)<m n).ne'
  have lz : (l n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl : (0 : ℝ)<l n).ne'
  have main : U n (z n) ≤ U (m n) (k (m n)) + U (l n) (j (l n)) := by
    simpa only [z, mAdd n] using sub hm hl kn jn
  calc
    _ = -((U (m n) (k (m n)) + U (l n) (j (l n))) / (n : ℝ)) := by
      dsimp only [f, h]
      field_simp [np.ne', mz, lz]
      ring
    _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_right main np.le)

end C181Broader
