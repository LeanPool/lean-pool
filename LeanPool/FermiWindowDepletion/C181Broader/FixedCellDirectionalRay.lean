/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Directional Ray -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Pointwise Topology

namespace C181Broader

/-- Exact real direction of the integer mode in the positive Laurent grade. -/
def fixedCellRaySlope {d : ℕ} (n : ℕ) (k : LaurentModes d) : Fin d → ℝ :=
  fun i => (k i : ℝ) / (n : ℝ)

private theorem fixedCell_slope_mem_iff {d n : ℕ} {F : Set (Fin d → ℝ)}
    (hn : 0 < n) (k : LaurentModes d) :
    fixedCellRaySlope n k ∈ F ↔ k ∈ fixedCellLaurentGrade F n := by
  have nz : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  constructor
  · intro hk
    refine Set.mem_smul_set.mpr ⟨fixedCellRaySlope n k, hk, ?_⟩
    funext i
    change (n : ℝ) * ((k i : ℝ) / (n : ℝ)) = (k i : ℝ)
    field_simp [nz]
  · intro hk
    obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp hk
    have eq : fixedCellRaySlope n k = x := by
      funext i
      have hi := congrFun e i
      change (n : ℝ) * x i = (k i : ℝ) at hi
      change (k i : ℝ) / (n : ℝ) = x i
      rw [← hi]
      field_simp [nz]
    rwa [eq]

private theorem fixedCell_mode_cast_nsmul {d : ℕ} (k : LaurentModes d) (l : ℕ) (i : Fin d) :
    (((l • k) i : ℤ) : ℝ) = (l : ℝ) * (k i : ℝ) := by
  change ((l • k i : ℤ) : ℝ) = _
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

private theorem fixedCell_slope_on_ray {d r l : ℕ}
    (hr : 0 < r) (hl : 0 < l) (g : LaurentModes d) :
    fixedCellRaySlope (r * l) (l • g) = fixedCellRaySlope r g := by
  funext i
  change ((((l • g) i : ℤ) : ℝ) / ((r * l : ℕ) : ℝ)) = (g i : ℝ) / (r : ℝ)
  rw [fixedCell_mode_cast_nsmul, Nat.cast_mul]
  have rz : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne'
  have lz : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl : (0 : ℝ) < l).ne'
  apply (div_eq_div_iff (mul_ne_zero rz lz) rz).2
  ring

private theorem fixedCell_printed_t_add_positive {d n m : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (ne : E.Nonempty)
    (hPos : ∀ l > 0, ∀ u ∈ fixedCellLaurentGrade F l,
      0 < sInf (fixedCellMonicSupValues F E l u))
    (hn : 0 < n) (hm : 0 < m) {k j : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade F m) :
    fixedCellPrintedT F E (n + m) (k + j) ≤ fixedCellPrintedT F E n k + fixedCellPrintedT F E m j
      :=
  fixedCell_printed_t_subadditive cF hE ne hk hj (hPos n hn k hk) (hPos m hm j hj)
    (hPos (n + m) (Nat.add_pos_left hn m) (k + j) (add_mem_laurent_grade cF hk hj))

-- Use the ordinary default heartbeat budget.
/-- Exact printed normalized log norm converges on any fixed positive
integer ray in nF. Only the positive-grade floor and positivity/upper
bound already proved for the true exterior are consumed. No approach
from noncollinear lattice sequences is asserted. -/
theorem fixedCell_printed_ray_limit {d r : ℕ} {F : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (ne : E.Nonempty)
    (hPos : ∀ l > 0, ∀ u ∈ fixedCellLaurentGrade F l,
      0 < sInf (fixedCellMonicSupValues F E l u))
    {C : ℝ} (hC : 0 ≤ C)
    (hNorm : ∀ l > 0, ∀ u ∈ fixedCellLaurentGrade F l,
      -C * (l : ℝ) ≤ fixedCellPrintedT F E l u ∧ fixedCellPrintedT F E l u ≤ 0)
    (hr : 0 < r) (g : LaurentModes d) (hg : fixedCellRaySlope r g ∈ F) :
    ∃ a : ℝ, a ∈ Icc (-C) 0 ∧
      Tendsto (fun l : ℕ => fixedCellPrintedT F E (r * l) (l • g) / ((r * l : ℕ) : ℝ))
        atTop (𝓝 a) := by
  let u (l : ℕ) := if l=0 then 0 else fixedCellPrintedT F E (r * l) (l • g)
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have grade (l : ℕ) (hl : 0 < l) : l • g ∈ fixedCellLaurentGrade F (r * l) := by
    apply (fixedCell_slope_mem_iff (Nat.mul_pos hr hl) _).mp
    rwa [fixedCell_slope_on_ray hr hl]
  have sub : Subadditive u := by
    intro l m
    rcases l.eq_zero_or_pos with rfl|hl
    · simp [u]
    rcases m.eq_zero_or_pos with rfl|hm
    · simp [u]
    simp only [u, ite_eq_right hl.ne', ite_eq_right hm.ne', ite_eq_right (Nat.add_pos_left hl
      m).ne',
      Nat.mul_add, add_nsmul]
    exact fixedCell_printed_t_add_positive cF hE ne hPos
      (Nat.mul_pos hr hl) (Nat.mul_pos hr hm) (grade l hl) (grade m hm)
  have bu : BddBelow (range (fun l : ℕ => u l / (l : ℝ))) := by
    refine ⟨-C * (r : ℝ), ?_⟩
    rintro _ ⟨l, rfl⟩
    rcases l.eq_zero_or_pos with rfl|hl
    · simp only [Nat.cast_zero, div_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) rp.le
    apply (le_div_iff₀ (Nat.cast_pos.mpr hl : (0 : ℝ)<l)).2
    rw [show u l = fixedCellPrintedT F E (r * l) (l • g) by simp [u, hl.ne']]
    simpa only [Nat.cast_mul, mul_assoc] using
      (hNorm (r * l) (Nat.mul_pos hr hl) (l • g) (grade l hl)).1
  have tend := (sub.tendsto_lim bu).div_const (r : ℝ)
  have actual : Tendsto
      (fun l : ℕ => fixedCellPrintedT F E (r * l) (l • g) / ((r * l : ℕ) : ℝ))
      atTop (𝓝 (sub.lim / (r : ℝ))) := by
    apply tend.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    rw [show u l = fixedCellPrintedT F E (r * l) (l • g) by simp [u, hl.ne'],
      div_div, Nat.cast_mul, mul_comm (l : ℝ) (r : ℝ)]
  have bd : ∀ᶠ l : ℕ in atTop,
      -C ≤ fixedCellPrintedT F E (r * l) (l • g) / ((r * l : ℕ) : ℝ) ∧
        fixedCellPrintedT F E (r * l) (l • g) / ((r * l : ℕ) : ℝ) ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    have hlr : 0 < r * l := Nat.mul_pos hr hl
    obtain ⟨a, b⟩ := hNorm (r * l) hlr _ (grade l hl)
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hlr)).2 a,
      div_nonpos_of_nonpos_of_nonneg b (Nat.cast_nonneg _)⟩
  exact ⟨_, ⟨ge_of_tendsto actual (bd.mono fun _ x => x.1),
    le_of_tendsto actual (bd.mono fun _ x => x.2)⟩, actual⟩

-- Use the ordinary default heartbeat budget.
/-- The actual two integer differences for the rational-ray bracket remain
in nF. The factor η explicitly controls both residual directions through
the same convex body; neither residual is rounded or replaced. -/
theorem fixedCell_printed_ray_bracketing_grades {d r n a b : ℕ}
    {F : Set (Fin d → ℝ)} (cF : Convex ℝ F)
    (hr : 0 < r) (hn : 0 < n)
    (g k : LaurentModes d) {η : ℝ} (he : 0 < η)
    (hle : (r : ℝ) * (a : ℝ) ≤ (1 - η) * (n : ℝ))
    (hge : (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ))
    (h0 : fixedCellRaySlope r g ∈ F)
    (hplus : fixedCellRaySlope r g +
      η⁻¹ • (fixedCellRaySlope n k - fixedCellRaySlope r g) ∈ F)
    (hminus : fixedCellRaySlope r g -
      η⁻¹ • (fixedCellRaySlope n k - fixedCellRaySlope r g) ∈ F) :
    r * a < n ∧ n < r * b ∧
      k - a • g ∈ fixedCellLaurentGrade F (n-r * a) ∧
      b • g - k ∈ fixedCellLaurentGrade F (r * b-n) := by
  let q := fixedCellRaySlope r g
  let x := fixedCellRaySlope n k
  have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have rr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have pen : 0 < η * (n : ℝ) := mul_pos he nn
  have hna : r * a < n := by
    have : (r : ℝ) * (a : ℝ) < (n : ℝ) := by nlinarith only [hle, pen]
    exact_mod_cast this
  have hbn : n < r * b := by
    have : (n : ℝ) < (r : ℝ) * (b : ℝ) := by nlinarith only [hge, pen]
    exact_mod_cast this
  let dm : ℝ := ((n-r * a : ℕ) : ℝ)
  let dp : ℝ := ((r * b-n : ℕ) : ℝ)
  have em : dm = (n : ℝ) - (r : ℝ) * (a : ℝ) := by dsimp [dm]; rw [Nat.cast_sub hna.le,
    Nat.cast_mul]
  have ep : dp = (r : ℝ) * (b : ℝ) - (n : ℝ) := by dsimp [dp]; rw [Nat.cast_sub hbn.le,
    Nat.cast_mul]
  have lm : η * (n : ℝ) ≤ dm := by rw [em]; nlinarith only [hle]
  have lp : η * (n : ℝ) ≤ dp := by rw [ep]; nlinarith only [hge]
  have pm := pen.trans_le lm
  have pp := pen.trans_le lp
  have cp (z : ℝ) (hz : 0 < z) (hl : η * (n : ℝ) ≤ z) : η * (n : ℝ) / z ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos pen hz).le, (div_le_one₀ hz).2 hl⟩
  have memM : q + (η * (n : ℝ) / dm) • (η⁻¹ • (x-q)) ∈ F :=
    cF.add_smul_mem h0 hplus (cp dm pm lm)
  have memP : q + (η * (n : ℝ) / dp) • (-(η⁻¹ • (x-q))) ∈ F :=
    cF.add_smul_mem h0 (by simpa only [← sub_eq_add_neg] using hminus) (cp dp pp lp)
  refine ⟨hna, hbn, ?_, ?_⟩
  · change (fun i => ((k-a • g) i : ℝ)) ∈ dm • F
    refine Set.mem_smul_set.mpr ⟨_, memM, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Int.cast_sub,
      q, x, fixedCellRaySlope]
    field_simp [pm.ne', rr.ne', nn.ne', he.ne']
    rw [em, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · change (fun i => ((b • g-k) i : ℝ)) ∈ dp • F
    refine Set.mem_smul_set.mpr ⟨_, memP, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_sub,
      q, x, fixedCellRaySlope]
    field_simp [pp.ne', rr.ne', nn.ne', he.ne']
    rw [ep, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring

/-- Choose literal integer ray multiples, losing at most one ray step on
each side. Positivity of the lower multiple is the only finite-size cutoff. -/
theorem fixedCell_printed_ray_rounding {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {η : ℝ} (he : 0 < η) (hsize : (r : ℝ) ≤ (1 - η) * (n : ℝ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (1-η) * (n : ℝ)-(r : ℝ) < (r : ℝ) * (a : ℝ) ∧
      (r : ℝ) * (a : ℝ) ≤ (1-η) * (n : ℝ) ∧
      (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ) ∧
      (r : ℝ) * (b : ℝ) < (1 + η) * (n : ℝ) + (r : ℝ) := by
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let x := (1-η) * (n : ℝ) / (r : ℝ)
  let y := (1 + η) * (n : ℝ) / (r : ℝ)
  have hx : 1 ≤ x := (le_div_iff₀ rp).2 (by simpa only [one_mul] using hsize)
  have hy : 0 < y := div_pos (mul_pos (by linarith only [he]) (Nat.cast_pos.mpr hn)) rp
  have aPos : 0 < ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have bPos : 0 < ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr hy
  have xmin := (div_lt_iff₀ rp).1 (Nat.lt_floor_add_one x)
  have xmax := (le_div_iff₀ rp).1 (Nat.floor_le (zero_le_one.trans hx))
  have ymin := (div_le_iff₀ rp).1 (Nat.le_ceil y)
  have ymax := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hy.le) rp
  have yr : y * (r : ℝ)=(1 + η) * (n : ℝ) := by dsimp only [y]; field_simp [rp.ne']
  rw [add_mul, yr, one_mul] at ymax
  exact ⟨⌊x⌋₊, ⌈y⌉₊, aPos, bPos, by nlinarith only [xmin], by nlinarith only [xmax],
    by nlinarith only [ymin], by nlinarith only [ymax]⟩

/-- The exact finite hard t-comparison associated with the two residual
lattice modes. Directly uses the printed log-inf and exact grade. -/
theorem fixedCell_printed_ray_bracketing_t {d r n a b : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (ne : E.Nonempty)
    (hPos : ∀ l > 0, ∀ u ∈ fixedCellLaurentGrade F l,
      0 < sInf (fixedCellMonicSupValues F E l u))
    (hUpper : ∀ l > 0, ∀ u ∈ fixedCellLaurentGrade F l, fixedCellPrintedT F E l u ≤ 0)
    (hr : 0 < r) (ha : 0 < a) (_hb : 0 < b) (hn : 0 < n) (g k : LaurentModes d)
    (h0 : fixedCellRaySlope r g ∈ F) (hx : k ∈ fixedCellLaurentGrade F n)
    (hla : r * a < n) (hlb : n < r * b)
    (hm : k - a • g ∈ fixedCellLaurentGrade F (n - r * a))
    (hp : b • g - k ∈ fixedCellLaurentGrade F (r * b - n)) :
    fixedCellPrintedT F E (r * b) (b • g) ≤ fixedCellPrintedT F E n k ∧
      fixedCellPrintedT F E n k ≤ fixedCellPrintedT F E (r * a) (a • g) := by
  have ima : a • g ∈ fixedCellLaurentGrade F (r * a) :=
    (fixedCell_slope_mem_iff (Nat.mul_pos hr ha) _).mp (by rwa [fixedCell_slope_on_ray hr ha])
  have pM : 0 < n-r * a := Nat.sub_pos_of_lt hla
  have pP : 0 < r * b-n := Nat.sub_pos_of_lt hlb
  have tM := fixedCell_printed_t_add_positive cF hE ne hPos (Nat.mul_pos hr ha) pM ima hm
  have tP := fixedCell_printed_t_add_positive cF hE ne hPos hn pP hx hp
  rw [Nat.add_sub_of_le hla.le, show a • g + (k-a • g) = k by abel] at tM
  rw [Nat.add_sub_of_le hlb.le, show k + (b • g-k) = b • g by abel] at tP
  exact ⟨tP.trans (add_le_of_nonpos_right (hUpper _ pP _ hp)),
    tM.trans (add_le_of_nonpos_right (hUpper _ pM _ hm))⟩

end C181Broader
