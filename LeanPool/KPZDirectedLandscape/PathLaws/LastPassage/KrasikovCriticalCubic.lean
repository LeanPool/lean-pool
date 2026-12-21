/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! # Krasikov critical cubic -/

@[expose] public section

namespace PathLaws

/-- The choice `q = 0` in Krasikov, Lemma 4, equation (4), places a
nonnegative critical point strictly below `sqrt (2 * k - 1)`. -/
theorem krasikov_critical_lt_sqrt (k x : ℝ) (hk : 6 ≤ k) (hx : 0 ≤ x)
    (hU : ∀ q : ℝ, 0 < 2 * q * x ^ 3 - (2 * k + 2 + q ^ 2) * x ^ 2 -
      2 * q * (2 * k - 1) * x + 2 * k * (2 * k + q ^ 2)) :
    x < Real.sqrt (2 * k - 1) := by
  -- The quadratic specialization gives an upper bound for x squared.
  have hzero := hU 0
  have hsq : x ^ 2 < 2 * k - 1 := by
    by_contra h
    have hmul := mul_nonneg (show 0 ≤ 2 * k + 2 by linarith)
      (show 0 ≤ x ^ 2 - (2 * k - 1) by linarith)
    nlinarith
  -- Compare nonnegative square roots.
  have hroot := Real.sq_sqrt (show 0 ≤ 2 * k - 1 by linarith)
  have hroot_nonneg := Real.sqrt_nonneg (2 * k - 1)
  nlinarith

end PathLaws

namespace PathLaws

/-- The endpoint evaluation in Krasikov, Lemma 4, equation (4). -/
theorem krasikov_critical_endpoint (m k s r : ℝ) (hm : 3 / 2 < m)
    (hk : k = (27 * m ^ 12 - 1) / (54 * m ^ 6))
    (hs : s ^ 2 = 9 * m ^ 4 - 3) (hr : r ^ 2 = 2 * k - 1) :
    let q := (3 * m ^ 4 - 3 * m ^ 2 - 1) * s / (9 * m ^ 3)
    2 * q * r ^ 3 - (2 * k + 2 + q ^ 2) * r ^ 2 -
      2 * q * (2 * k - 1) * r + 2 * k * (2 * k + q ^ 2) =
      -2 * (9 * m ^ 8 - 15 * m ^ 4 + 1) / (9 * m ^ 4) := by
  have hm0 : m ≠ 0 := by linarith
  -- At the endpoint the terms linear in q cancel.
  have hend (q : ℝ) :
      2 * q * r ^ 3 - (2 * k + 2 + q ^ 2) * r ^ 2 -
        2 * q * (2 * k - 1) * r + 2 * k * (2 * k + q ^ 2) =
        q ^ 2 - 2 * k + 2 := by
    nlinarith [congrArg (fun t : ℝ => 2 * q * r * t) hr]
  dsimp only
  rw [hend, hk]
  -- Substitute the square of the radical and clear the nonzero denominator.
  rw [div_pow, mul_pow, hs]
  field_simp
  ring

end PathLaws

namespace PathLaws

/-- The displayed root in Krasikov, Lemma 4, equation (4), in radical form. -/
theorem krasikov_critical_root (m k s : ℝ) (hm : 3 / 2 < m)
    (hk : k = (27 * m ^ 12 - 1) / (54 * m ^ 6))
    (hs : s ^ 2 = 9 * m ^ 4 - 3) :
    let q := (3 * m ^ 4 - 3 * m ^ 2 - 1) * s / (9 * m ^ 3)
    let x := (3 * m ^ 4 - 1) * s / (9 * m ^ 3)
    2 * q * x ^ 3 - (2 * k + 2 + q ^ 2) * x ^ 2 -
      2 * q * (2 * k - 1) * x + 2 * k * (2 * k + q ^ 2) = 0 := by
  have hm0 : m ≠ 0 := by linarith
  -- Clear the denominators and substitute the radical's square.
  dsimp only
  rw [hk]
  field_simp
  ring_nf
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
  ring

end PathLaws

namespace PathLaws

/-- The endpoint value in Krasikov, Lemma 4, is strictly negative. -/
theorem krasikov_critical_endpoint_neg (m k s r : ℝ) (hm : 3 / 2 < m)
    (hk : k = (27 * m ^ 12 - 1) / (54 * m ^ 6))
    (hs : s ^ 2 = 9 * m ^ 4 - 3) (hr : r ^ 2 = 2 * k - 1) :
    let q := (3 * m ^ 4 - 3 * m ^ 2 - 1) * s / (9 * m ^ 3)
    2 * q * r ^ 3 - (2 * k + 2 + q ^ 2) * r ^ 2 -
      2 * q * (2 * k - 1) * r + 2 * k * (2 * k + q ^ 2) < 0 := by
  -- The printed endpoint evaluation reduces the sign to a quadratic in m⁴.
  dsimp only
  rw [krasikov_critical_endpoint m k s r hm hk hs hr]
  have hm2 : 2 < m ^ 2 := by nlinarith
  have hm4 : 4 < m ^ 4 := by nlinarith [sq_nonneg (m ^ 2 - 2)]
  have hpoly : 0 < 9 * m ^ 8 - 15 * m ^ 4 + 1 := by
    nlinarith [sq_nonneg (m ^ 4 - 4)]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

end PathLaws

namespace PathLaws

/-- The root in Krasikov, Lemma 4, yields the complementary-square identity
used in the comparison at the start of Lemma 5. -/
theorem krasikov_critical_root_square (m k s : ℝ) (hm : 3 / 2 < m)
    (hk : k = (27 * m ^ 12 - 1) / (54 * m ^ 6))
    (hs : s ^ 2 = 9 * m ^ 4 - 3) :
    2 * k - ((3 * m ^ 4 - 1) * s / (9 * m ^ 3)) ^ 2 =
      m ^ 2 - 1 / (3 * m ^ 2) := by
  have hm0 : m ≠ 0 := by linarith
  -- Substitute the defining relations and clear the nonzero denominators.
  rw [hk, div_pow, mul_pow, hs]
  field_simp
  ring

/-- Krasikov's displayed root is positive and lies below the endpoint in Lemma 4. -/
theorem krasikov_critical_root_between (m k s r : ℝ) (hm : 3 / 2 < m)
    (hk : k = (27 * m ^ 12 - 1) / (54 * m ^ 6))
    (hs : s ^ 2 = 9 * m ^ 4 - 3) (hspos : 0 ≤ s)
    (hr : r ^ 2 = 2 * k - 1) (hrpos : 0 ≤ r) :
    0 < (3 * m ^ 4 - 1) * s / (9 * m ^ 3) ∧
      (3 * m ^ 4 - 1) * s / (9 * m ^ 3) < r := by
  -- The radical and each factor in the displayed root are positive.
  have hm2 : 2 < m ^ 2 := by nlinarith
  have hm4 : 4 < m ^ 4 := by nlinarith [sq_nonneg (m ^ 2 - 2)]
  have hspos' : 0 < s := by nlinarith
  have hxpos : 0 < (3 * m ^ 4 - 1) * s / (9 * m ^ 3) := by
    apply div_pos (mul_pos (by linarith) hspos')
    positivity
  refine ⟨hxpos, ?_⟩
  -- The complementary-square identity compares the two nonnegative roots.
  have hid := krasikov_critical_root_square m k s hm hk hs
  have hdiv : 1 / (3 * m ^ 2) < 1 := by
    apply (div_lt_one (by positivity)).2
    nlinarith
  nlinarith

end PathLaws

namespace PathLaws

open Polynomial Filter

private theorem cubic_degree_and_leading (a b c d : ℝ) (ha : a ≠ 0) :
    let p := C a * X ^ 3 + C b * X ^ 2 + C c * X ^ 1 + C d * X ^ 0
    p.natDegree = 3 ∧ p.leadingCoeff = a := by
  -- Normalize the constant and linear powers to the cubic lemma's form.
  dsimp only
  simp only [pow_one, pow_zero, mul_one]
  exact ⟨Polynomial.natDegree_cubic ha, Polynomial.leadingCoeff_cubic ha⟩

private theorem cubic_eventually_positive (a b c d : ℝ) (ha : 0 < a) :
    ∀ᶠ t in atTop, 0 < a * t ^ 3 + b * t ^ 2 + c * t + d := by
  let p := C a * X ^ 3 + C b * X ^ 2 + C c * X ^ 1 + C d * X ^ 0
  obtain ⟨hdeg, hlead⟩ := cubic_degree_and_leading a b c d ha.ne'
  -- A positive leading coefficient gives the sign at positive infinity.
  have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; decide)
  have hlim := p.tendsto_atTop_of_leadingCoeff_nonneg hpos (hlead.symm ▸ ha.le)
  simpa only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one, pow_zero, mul_one]
    using hlim.eventually_gt_atTop (0 : ℝ)

private theorem cubic_nonpos_between (a b c d x₂ r x : ℝ) (ha : 0 < a) (hd : 0 < d)
    (h₂ : 0 < x₂) (h₂r : x₂ < r)
    (hroot : a * x₂ ^ 3 + b * x₂ ^ 2 + c * x₂ + d = 0)
    (hr : a * r ^ 3 + b * r ^ 2 + c * r + d < 0)
    (hleft : x₂ ≤ x) (hright : x ≤ r) :
    a * x ^ 3 + b * x ^ 2 + c * x + d ≤ 0 := by
  classical
  let u := fun t : ℝ => a * t ^ 3 + b * t ^ 2 + c * t + d
  have hcont : Continuous u := by unfold u; fun_prop
  have hzero : 0 < u 0 := by simpa [u] using hd
  -- Reflect and negate the cubic to use the leading sign at negative infinity.
  obtain ⟨L, hLpos, hL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (cubic_eventually_positive a (-b) c (-d) ha)).exists
  have hneg : u (-L) < 0 := by
    rw [show u (-L) = -(a * L ^ 3 + (-b) * L ^ 2 + c * L + (-d)) by dsimp [u]; ring]
    exact neg_neg_of_pos hL
  obtain ⟨x₁, hx₁, hroot₁⟩ := intermediate_value_Icc (neg_nonpos.mpr hLpos.le)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (u (-L)) (u 0) from ⟨hneg.le, hzero.le⟩)
  have hx₁' : x₁ < 0 := lt_of_le_of_ne hx₁.2 (fun h => hzero.ne' (h ▸ hroot₁))
  -- The positive leading sign and the negative endpoint give the rightmost root.
  obtain ⟨R, hRgt, hR⟩ := ((eventually_gt_atTop r).and
    (cubic_eventually_positive a b c d ha)).exists
  obtain ⟨x₃, hx₃, hroot₃⟩ := intermediate_value_Icc hRgt.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (u r) (u R) from ⟨hr.le, hR.le⟩)
  have hx₃' : r < x₃ := lt_of_le_of_ne hx₃.1 (fun h => hr.ne (h ▸ hroot₃))
  have h₂₃ : x₂ < x₃ := h₂r.trans hx₃'
  -- A positive value in the interval would force a fourth root before r.
  change u x ≤ 0
  by_contra! hx
  have hx₂x : x₂ < x := lt_of_le_of_ne hleft (fun h => hx.ne' (h ▸ hroot))
  obtain ⟨z, hz, hzroot⟩ := intermediate_value_Icc' hright hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (u r) (u x) from ⟨hr.le, hx.le⟩)
  have h₁₂ : x₁ < x₂ := hx₁'.trans h₂
  have h₂z : x₂ < z := hx₂x.trans_le hz.1
  have hz₃ : z < x₃ := hz.2.trans_lt hx₃'
  let p := C a * X ^ 3 + C b * X ^ 2 + C c * X ^ 1 + C d * X ^ 0
  obtain ⟨hdeg, hlead⟩ := cubic_degree_and_leading a b c d ha.ne'
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp (hlead.symm ▸ ha.ne')
  have hmem (t : ℝ) (ht : u t = 0) : t ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    simpa only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one, pow_zero, mul_one]
      using ht
  have hsubset : ({x₁, x₂, z, x₃} : Finset ℝ) ⊆ p.roots.toFinset := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hmem _ hroot₁
    · exact hmem _ hroot
    · exact hmem _ hzroot
    · exact hmem _ hroot₃
  have hsubsetRoots : ({x₁, x₂, z, x₃} : Finset ℝ).val ⊆ p.roots := by
    intro t ht
    exact Multiset.mem_toFinset.mp (hsubset ht)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsubsetRoots
  rw [hdeg] at hcard
  simp [Finset.card_insert_of_notMem, h₁₂.ne, (h₁₂.trans h₂z).ne,
    (h₁₂.trans h₂₃).ne, h₂z.ne, h₂₃.ne, hz₃.ne] at hcard

/-- Krasikov, Lemma 4, equation (4): strict positivity at every parameter
puts the nonnegative critical point below the displayed middle root. -/
theorem krasikov_critical_lt_rpow (k m x : ℝ) (hk : 6 ≤ k) (hm : 3 / 2 < m)
    (hkm : k = (27 * m ^ 12 - 1) / (54 * m ^ 6)) (hx : 0 ≤ x)
    (hU : ∀ q : ℝ, 0 < 2 * q * x ^ 3 - (2 * k + 2 + q ^ 2) * x ^ 2 -
      2 * q * (2 * k - 1) * x + 2 * k * (2 * k + q ^ 2)) :
    x < (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) * m ^ (-3 : ℝ) := by
  let r := Real.sqrt (2 * k - 1)
  let s := Real.sqrt (9 * m ^ 4 - 3)
  let q := (3 * m ^ 4 - 3 * m ^ 2 - 1) * s / (9 * m ^ 3)
  let x₂ := (3 * m ^ 4 - 1) * s / (9 * m ^ 3)
  -- Specialize q to zero, then check the signs and the displayed root for q₀.
  have hxr : x < r := krasikov_critical_lt_sqrt k x hk hx hU
  have hmpos : 0 < m := by linarith
  have hm2 : 2 < m ^ 2 := by nlinarith
  have hgap : 0 < m ^ 4 - m ^ 2 - 1 := by
    nlinarith [sq_nonneg (m ^ 2 - 2)]
  have hm4 : 0 < m ^ 4 - 1 / 3 := by linarith
  have hs : s ^ 2 = 9 * m ^ 4 - 3 := Real.sq_sqrt (by linarith)
  have hr : r ^ 2 = 2 * k - 1 := Real.sq_sqrt (by linarith)
  have hq : 0 < q := by
    exact div_pos (mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))) (by positivity)
  obtain ⟨h₂, h₂r⟩ := krasikov_critical_root_between m k s r hm hkm hs
    (Real.sqrt_nonneg _) hr (Real.sqrt_nonneg _)
  have hroot := krasikov_critical_root m k s hm hkm hs
  have hneg := krasikov_critical_endpoint_neg m k s r hm hkm hs hr
  -- The three-root sign argument excludes every x from the middle root to r.
  have hbound : x < x₂ := by
    by_contra! hx₂
    have hnonpos := cubic_nonpos_between (2 * q) (-(2 * k + 2 + q ^ 2))
      (-(2 * q * (2 * k - 1))) (2 * k * (2 * k + q ^ 2)) x₂ r x
      (by positivity) (by positivity) h₂ h₂r
      (by simpa only [neg_mul, ← sub_eq_add_neg] using hroot)
      (by simpa only [neg_mul, ← sub_eq_add_neg] using hneg) hx₂ hxr.le
    exact (not_lt_of_ge (by simpa only [neg_mul, ← sub_eq_add_neg] using hnonpos)) (hU q)
  -- Rewrite the radical as three times the square root of the power base.
  have hrad : s = 3 * Real.sqrt (m ^ 4 - 1 / 3) := by
    dsimp only [s]
    rw [show 9 * m ^ 4 - 3 = 9 * (m ^ 4 - 1 / 3) by ring, Real.sqrt_mul (by norm_num)]
    norm_num
  have hpower : (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) =
      (m ^ 4 - 1 / 3) * Real.sqrt (m ^ 4 - 1 / 3) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm4,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have heq : x₂ = (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) * m ^ (-3 : ℝ) := by
    dsimp only [x₂]
    rw [hrad, hpower, Real.rpow_neg hmpos.le, Real.rpow_ofNat]
    ring
  exact hbound.trans_eq heq

end PathLaws
