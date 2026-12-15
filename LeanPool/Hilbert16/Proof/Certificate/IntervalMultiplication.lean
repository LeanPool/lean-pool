/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision

/-!
# Signed interval multiplication for the independent certificate

Source: `literature/source/verify_template.py`, interval convention at line 4,
scale at lines 12–13, directed division at lines 17–18 and multiplication at
lines 43–45. DAG node: `R01_IntervalMultiplication`.

The theorem specifies the existing integer-pair operation at scale `2 ^ 960`.
Its conclusion has the argument order required by `ArithmeticCorrect.mul_sound`.
The raw operation takes the minimum and maximum of all four integer corner products,
then rounds outward after dividing by the fixed scale. No input sign restriction is
imposed. The statement and its proof use the existing definitions and the signed
directed-division dependency; no exponential or aggregate arithmetic result is assumed.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Multiplication of two ordered scaled intervals has ordered endpoints and encloses
the product of every pair of enclosed real values, with arbitrary input signs.

Source: `literature/source/verify_template.py`, lines 4, 12–18 and 43–45.
DAG node: `R01_IntervalMultiplication`; proof dependency: `R01_DirectedDivision`.
The source supplies the integer formula; the following seven steps give its arithmetic
justification. All inequalities involving real values use real casts of integer endpoints.

1. Write X = (l,u), Y = (v,w), S = 2^960 in the integers, and s = (S : real).
Both S and s are positive. By the existing enclosure definition, X encloses x iff
l/s <= x <= u/s, equivalently l <= s*x <= u. The same equivalence holds for Y.
Put P = min (min (l*v) (l*w)) (min (u*v) (u*w)) and
Q = max (max (l*v) (l*w)) (max (u*v) (u*w)), computed in the integers.
Unfolding the raw multiplication gives the output (q,c), where q = P / S uses
integer Euclidean division and c = ceilDiv Q S.

2. The defining min inequalities give P <= l*v, P <= l*w, P <= u*v and
P <= u*w. The max inequalities give all four reverse bounds by Q. Casting these
eight inequalities to the reals preserves both order and each endpoint product.

3. Suppose v <= eta <= w. For either t = l or t = u, if t >= 0 then
t*v <= t*eta <= t*w. If t <= 0 then t*w <= t*eta <= t*v. Step 2 bounds
the two outer corner products in both cases, so P <= l*eta <= Q and
P <= u*eta <= Q. A zero endpoint is included in either sign branch.

4. Suppose also l <= xi <= u. If eta >= 0, then
l*eta <= xi*eta <= u*eta; if eta <= 0, then
u*eta <= xi*eta <= l*eta. Step 3 therefore gives P <= xi*eta <= Q in
all cases. This argument uses no division by interval widths and permits singletons
and intervals crossing zero.

5. For any enclosed real x,y, take xi = s*x and eta = s*y. Step 1 supplies
the hypotheses of Step 4. Thus P <= (s*x)*(s*y) <= Q. Rewriting the middle
term as s*(s*(x*y)) and dividing by s > 0 gives P/s <= s*(x*y) <= Q/s.
These quotients are real quotients of cast integer numerators.

6. Apply `directedDivision_correct.floor_bounds` to P,S and
`directedDivision_correct.ceil_bounds` to Q,S. They give q <= P/s and Q/s <= c,
without restricting either numerator's sign. Combining with Step 5 gives
q <= s*(x*y) <= c. Divide by s > 0 to get q/s <= x*y <= c/s, exactly the
output enclosure. The two factors of scale come from raw product rescaling and
the interpretation of returned integer endpoints, respectively.

7. Since l <= u and v <= w, the real lower endpoints x0 = l/s and y0 = v/s
are enclosed by their input intervals. Step 6 gives q/s <= x0*y0 <= c/s.
Transitivity, multiplication by s > 0, and reflection of integer casts give q <= c,
the output orderedness. Pair it with Step 6 for arbitrary enclosed x,y.
This proves the conclusion using only the stated input ordering hypotheses.

For the signed singleton inputs (-1,-1) and (1,1), P = Q = -1 and the output
is (-1,0), enclosing -1/s^2. For two inputs (1,1), the output is (0,1).
Thus exact input singletons need not remain singletons after rounding. The zero
interval gives zero, and reversed endpoints are outside the hypotheses.
-/
theorem mul_sound (X Y : ScaledInterval) (hX : X.Ordered) (hY : Y.Ordered) :
    (mul X Y).Ordered ∧ ∀ x y : ℝ,
      X.Encloses x → Y.Encloses y → (mul X Y).Encloses (x * y) := by
  have hS : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) bits
  have hs : 0 < (scale : ℝ) := Int.cast_pos.mpr hS
  let P := min (min (X.1 * Y.1) (X.1 * Y.2)) (min (X.2 * Y.1) (X.2 * Y.2))
  let Q := max (max (X.1 * Y.1) (X.1 * Y.2)) (max (X.2 * Y.1) (X.2 * Y.2))
  have hcorner (a b : ℤ) (ha : a = X.1 ∨ a = X.2) (hb : b = Y.1 ∨ b = Y.2) :
      (P : ℝ) ≤ (a : ℝ) * (b : ℝ) ∧ (a : ℝ) * (b : ℝ) ≤ (Q : ℝ) := by
    rw [← Int.cast_mul, Int.cast_le, Int.cast_le]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [P, Q, min_le_iff, le_max_iff, le_refl, true_or, or_true, and_self]
  have hline (a b t k L U : ℝ) (ht : a ≤ t ∧ t ≤ b)
      (ha : L ≤ a * k ∧ a * k ≤ U) (hb : L ≤ b * k ∧ b * k ≤ U) :
      L ≤ t * k ∧ t * k ≤ U := by
    rcases le_total 0 k with hk | hk
    · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right ht.1 hk),
        (mul_le_mul_of_nonneg_right ht.2 hk).trans hb.2⟩
    · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right ht.2 hk),
        (mul_le_mul_of_nonpos_right ht.1 hk).trans ha.2⟩
  have hsound : ∀ x y : ℝ, X.Encloses x → Y.Encloses y →
      (mul X Y).Encloses (x * y) := by
    intro x y hx hy
    have hx' : (X.1 : ℝ) ≤ x * scale ∧ x * scale ≤ (X.2 : ℝ) :=
      ⟨(div_le_iff₀ hs).mp hx.1, (le_div_iff₀ hs).mp hx.2⟩
    have hy' : (Y.1 : ℝ) ≤ y * scale ∧ y * scale ≤ (Y.2 : ℝ) :=
      ⟨(div_le_iff₀ hs).mp hy.1, (le_div_iff₀ hs).mp hy.2⟩
    have hedge (a : ℤ) (ha : a = X.1 ∨ a = X.2) :
        (P : ℝ) ≤ (a : ℝ) * (y * scale) ∧ (a : ℝ) * (y * scale) ≤ (Q : ℝ) := by
      have h1 := hcorner a Y.1 ha (Or.inl rfl)
      have h2 := hcorner a Y.2 ha (Or.inr rfl)
      rw [mul_comm (a : ℝ) (Y.1 : ℝ)] at h1
      rw [mul_comm (a : ℝ) (Y.2 : ℝ)] at h2
      simpa only [mul_comm (y * (scale : ℝ)) (a : ℝ)] using
        hline Y.1 Y.2 (y * scale) a P Q hy' h1 h2
    have hp := hline X.1 X.2 (x * scale) (y * scale) P Q hx'
      (hedge X.1 (Or.inl rfl)) (hedge X.2 (Or.inr rfl))
    have heq : (x * (scale : ℝ)) * (y * scale) = x * y * scale * scale := by
      rw [mul_mul_mul_comm, ← mul_assoc]
    rw [heq] at hp
    have hlo := (directedDivision_correct.floor_bounds P scale hS).1
    have hhi := (directedDivision_correct.ceil_bounds Q scale hS).2
    change ((P / scale : ℤ) : ℝ) / scale ≤ x * y ∧
      x * y ≤ (ceilDiv Q scale : ℝ) / scale
    exact ⟨(div_le_iff₀ hs).mpr (hlo.trans ((div_le_iff₀ hs).mpr hp.1)),
      (le_div_iff₀ hs).mpr (((le_div_iff₀ hs).mpr hp.2).trans hhi)⟩
  refine ⟨?_, hsound⟩
  have hx : X.Encloses ((X.1 : ℝ) / scale) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr hX) hs.le⟩
  have hy : Y.Encloses ((Y.1 : ℝ) / scale) :=
    ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr hY) hs.le⟩
  have hout := hsound _ _ hx hy
  exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hs).mp (hout.1.trans hout.2))

end Hilbert16.Certificate.IntervalProgram
