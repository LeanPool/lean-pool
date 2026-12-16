/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.PtNorm
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Rounding of cap lengths and deterministic concatenation at the prescribed pin. -/

public section

open CurvatureVariance Set
open scoped ENNReal

namespace FPPLattice

private theorem int_return_duration_bounds (h : ℚ) (hh : 0 ≤ (h : ℝ)) (n : ℕ) :
    (h : ℝ) * n - 1 < (intDuration h n : ℝ) ∧ (intDuration h n : ℝ) ≤ (h : ℝ) * n := by
  have hf : 0 ≤ ⌊(h : ℝ) * n⌋ := Int.floor_nonneg.mpr (mul_nonneg hh (Nat.cast_nonneg _))
  have hm : (intDuration h n : ℤ) = ⌊(h : ℝ) * n⌋ := Int.toNat_of_nonneg hf
  have hm' : (intDuration h n : ℝ) = (⌊(h : ℝ) * n⌋ : ℤ) := by exact_mod_cast hm
  rw [hm']
  exact ⟨by linarith only [Int.lt_floor_add_one ((h : ℝ) * n)], Int.floor_le _⟩

theorem int_return_middle_duration (n : ℕ) : intDuration 1 n = n := by
  simp [intDuration]

theorem int_return_split (τ : ℚ) (hτ : 0 < (τ : ℝ)) (n : ℕ) (hn : 2 ≤ (τ : ℝ) * n) :
    let a := intDuration τ n
    let N := intDuration (1 + 2 * τ) n
    let m := N - (a + n)
    N = a + n + m ∧
      (|(a : ℝ) - (τ : ℝ) * n| ≤ 1 ∧ |(m : ℝ) - (τ : ℝ) * n| ≤ 1) ∧
      ((τ : ℝ) / 2 * n ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * (τ : ℝ) * n) ∧
      ((τ : ℝ) / 2 * n ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (τ : ℝ) * n) := by
  dsimp only
  let a := intDuration τ n
  let N := intDuration (1 + 2 * τ) n
  let m := N - (a + n)
  obtain ⟨ha', ha⟩ := int_return_duration_bounds τ hτ.le n
  obtain ⟨hN', hN⟩ := int_return_duration_bounds (1 + 2 * τ)
    (by push_cast; positivity) n
  push_cast at hN' hN
  have hal : (a : ℝ) + n ≤ (N : ℝ) := by change (a : ℝ) ≤ _ at ha; linarith only [ha, hN', hn]
  have haz : a + n ≤ N := by exact_mod_cast hal
  have he : N = a + n + m := (Nat.add_sub_of_le haz).symm
  have hmr : (N : ℝ) = a + n + m := by exact_mod_cast he
  refine ⟨he, ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    change (τ : ℝ) * n - 1 < (a : ℝ) at ha' <;>
    change (a : ℝ) ≤ (τ : ℝ) * n at ha <;>
    change (1 + 2 * (τ : ℝ)) * n - 1 < (N : ℝ) at hN' <;>
    change (N : ℝ) ≤ (1 + 2 * (τ : ℝ)) * n at hN <;>
    linarith only [hn, ha, ha', hN, hN', hmr]

theorem int_return_space_sub (t w : ℝ) (hw : 0 < w) (a c i j : ℤ) :
    (intSpace t w hw c j - intSpace t w hw a i) * w =
      ((j - i : ℤ) : ℝ) - t * ((c - a : ℤ) : ℝ) := by
  simp only [intSpace, scCoordY, vtx, Int.cast_sub]
  field_simp [hw.ne']
  ring

theorem int_return_secant_change (μ : PtNorm 1) (t b q γ : ℝ) (hq : 0 < q)
    (a c i j : ℤ) :
    let w := q ^ 2
    let hw := sq_pos_of_pos hq
    scLinear μ t (b + γ / q) (vtx c j - vtx a i) =
      scLinear μ t b (vtx c j - vtx a i) +
        q * (γ * (intSpace t w hw c j - intSpace t w hw a i)) := by
  dsimp only
  have h := int_return_space_sub t (q ^ 2) (sq_pos_of_pos hq) a c i j
  simp only [scLinear, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  field_simp [hq.ne']
  simp only [Int.cast_sub] at h ⊢
  linear_combination -γ * h

private theorem int_return_linear_add (μ : PtNorm 1) (t b : ℝ)
    (u v w : Vertex 1) :
    scLinear μ t b (v - u) + scLinear μ t b (w - v) = scLinear μ t b (w - u) := by
  simp only [scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem int_return_cap_bound (μ : PtNorm 1) (t b q γ ε T η : ℝ) (hq : 0 < q)
    (hε : 0 ≤ ε) (hγ : |γ| ≤ 1)
    (ω : Config 1) (a c i j : ℤ)
    (hd : |intSpace t (q ^ 2) (sq_pos_of_pos hq) c j -
           intSpace t (q ^ 2) (sq_pos_of_pos hq) a i| ≤ η)
    (hf : intFreeCost μ t b q hq ω (vtx a i) (vtx c j) ≤ T)
    (hs : stripTime a c ω (vtx a i) (vtx c j) ≤
      (passageTime ω (vtx a i) (vtx c j) : ℝ≥0∞) + ENNReal.ofReal (ε * q)) :
    0 ≤ q * (T + ε + η) + scLinear μ t (b + γ / q) (vtx c j - vtx a i) ∧
    stripTime a c ω (vtx a i) (vtx c j) ≤
      ENNReal.ofReal (q * (T + ε + η) + scLinear μ t (b + γ / q) (vtx c j - vtx a i)) := by
  let d := intSpace t (q ^ 2) (sq_pos_of_pos hq) c j - intSpace t (q ^ 2) (sq_pos_of_pos hq) a i
  have htilt : -η ≤ γ * d := by
    have hh : |γ * d| ≤ η := by
      rw [abs_mul]
      exact (mul_le_mul hγ hd (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    exact (abs_le.mp hh).1
  have hfree := (div_le_iff₀ hq).mp hf
  have hineq : (passageTime ω (vtx a i) (vtx c j) : ℝ) + ε * q ≤
      q * (T + ε + η) + scLinear μ t (b + γ / q) (vtx c j - vtx a i) := by
    rw [int_return_secant_change μ t b q γ hq]
    change -η ≤ γ * d at htilt
    linarith only [hfree, mul_le_mul_of_nonneg_left htilt hq.le,
      show γ * d = γ * (intSpace t (q ^ 2) (sq_pos_of_pos hq) c j -
        intSpace t (q ^ 2) (sq_pos_of_pos hq) a i) from rfl]
  refine ⟨(by positivity : 0 ≤ (passageTime ω (vtx a i) (vtx c j) : ℝ) + ε * q).trans hineq, ?_⟩
  apply hs.trans
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (mul_nonneg hε hq.le)]
  exact ENNReal.ofReal_le_ofReal hineq

theorem int_return_join_at_pin (μ : PtNorm 1) (n : ℕ) (t p lam H₁ H₂ H₃ : ℝ)
    (ω : Config 1) (a c i u v z : ℤ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ n)
    (h₁ : 0 ≤ H₁ + scLinear μ t p (vtx a u - vtx 0 i))
    (h₂ : 0 ≤ H₂ + scLinear μ t p (vtx c v - vtx a u))
    (h₃ : 0 ≤ H₃ + scLinear μ t p (vtx n z - vtx c v))
    (hs₁ : stripTime 0 a ω (vtx 0 i) (vtx a u) ≤
      ENNReal.ofReal (H₁ + scLinear μ t p (vtx a u - vtx 0 i)))
    (hs₂ : stripTime a c ω (vtx a u) (vtx c v) ≤
      ENNReal.ofReal (H₂ + scLinear μ t p (vtx c v - vtx a u)))
    (hs₃ : stripTime c n ω (vtx c v) (vtx n z) ≤
      ENNReal.ofReal (H₃ + scLinear μ t p (vtx n z - vtx c v))) :
    powPinCost μ n t p lam i z ω ≤ ((H₁ + H₂ + H₃ : ℝ) : EReal) := by
  let U := vtx 0 i
  let V := vtx a u
  let W := vtx c v
  let Z := vtx n z
  have hs : stripTime 0 n ω U Z ≤
      ENNReal.ofReal (H₁ + H₂ + H₃ + scLinear μ t p (Z - U)) := by
    have hfirst := (stripTime_anti le_rfl (hac.trans hc) ω U V).trans hs₁
    have hmid := (stripTime_anti ha hc ω V W).trans hs₂
    have hlast := (stripTime_anti (ha.trans hac) le_rfl ω W Z).trans hs₃
    refine (stripTime_triangle 0 n ω U W Z).trans
      ((add_le_add ((stripTime_triangle 0 n ω U V W).trans (add_le_add hfirst hmid)) hlast).trans
        ?_)
    rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃]
    apply ENNReal.ofReal_le_ofReal
    linarith only [int_return_linear_add μ t p U V W, int_return_linear_add μ t p U W Z]
  have hpos : 0 ≤ H₁ + H₂ + H₃ + scLinear μ t p (Z - U) := by
    linarith only [h₁, h₂, h₃, int_return_linear_add μ t p U V W,
      int_return_linear_add μ t p U W Z]
  unfold powPinCost termCost
  refine (iInf_le _ z).trans ?_
  have hlin : -(n * slopeCost μ t) - p * ((z : ℝ) - i - n * t) + lam * |(z : ℝ) - z| =
      -scLinear μ t p (Z - U) := by
    simp only [Z, U, scLinear, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      Int.cast_natCast, sub_zero, sub_self, abs_zero, mul_zero, add_zero]
    ring
  dsimp only
  rw [hlin]
  have he : ((ENNReal.ofReal (H₁ + H₂ + H₃ + scLinear μ t p (Z - U))) : EReal) =
      ((H₁ + H₂ + H₃ + scLinear μ t p (Z - U) : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos]
  calc
    _ ≤ ((ENNReal.ofReal (H₁ + H₂ + H₃ + scLinear μ t p (Z - U))) : EReal) +
        ((-scLinear μ t p (Z - U) : ℝ) : EReal) :=
      add_le_add_left (by exact_mod_cast hs) _
    _ = _ := by rw [he, ← EReal.coe_add, add_neg_cancel_right]

end FPPLattice
