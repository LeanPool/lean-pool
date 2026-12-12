/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.ENRElemComb
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

/-!
Proof of the incidence bound (2), of the kind introduced by Elekes, Nathanson and Ruzsa,
part 2: strictly convex functions.

For `f` strictly convex or strictly concave on `s`, and finite sets `X, Y, U, V` of reals,
the number `T` of `x ∈ X ∩ s` with `f x ∈ Y` satisfies

  `T * #U * #V ≤ 16 * ((P * #U * #V) ^ (2/3) + P + #U * #V)`,  `P = #(X + U) * #(Y + V)`,

where the sum sets may be replaced by arbitrary finite supersets `SX ⊇ X + U`, `SY ⊇ Y + V`.

Let `S` be the set of these `x` and let `m ∈ S` minimise `f` on `S`. A strictly convex `f` is
strictly increasing on the points of `S` to the right of `m` and strictly decreasing on those
to the left, and `x ↦ f (x + h) - f x` is injective for every `h > 0`. Hence the combinatorial
lemma `key_finset` applies to `f` on the right part and to `-f` on the left part, and one of
the two parts has at least `(T - 1) / 2` points. This gives `T ≤ 3` or
`T ^ 3 * (#U * #V) ≤ 4000 * P ^ 2` (`enr_nat`), from which the bound follows.
-/

@[expose] public section

open Finset

namespace RareDistances.ENRElem

/-! ### Strict convexity -/

open scoped Classical in
theorem four_point {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {x₁ x₂ h : ℝ} (hx : x₁ < x₂) (hh : 0 < h) (h1 : x₁ ∈ s) (h2 : x₂ + h ∈ s) :
    f x₂ + f (x₁ + h) < f x₁ + f (x₂ + h) := by
  have hLpos : 0 < x₂ + h - x₁ := by linarith
  have hL : x₂ + h - x₁ ≠ 0 := hLpos.ne'
  have hne : x₁ ≠ x₂ + h := by linarith
  have hd : 0 < x₂ - x₁ := by linarith
  have e1 := hf.2 h1 h2 hne (div_pos hh hLpos) (div_pos hd hLpos) (by field_simp; ring)
  have e2 := hf.2 h1 h2 hne (div_pos hd hLpos) (div_pos hh hLpos) (by field_simp; ring)
  have a1 : (h / (x₂ + h - x₁)) • x₁ + ((x₂ - x₁) / (x₂ + h - x₁)) • (x₂ + h) = x₂ := by
    simp only [smul_eq_mul]; field_simp; ring
  have a2 : ((x₂ - x₁) / (x₂ + h - x₁)) • x₁ + (h / (x₂ + h - x₁)) • (x₂ + h) = x₁ + h := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [a1] at e1
  rw [a2] at e2
  simp only [smul_eq_mul] at e1 e2
  have e3 : h / (x₂ + h - x₁) * f x₁ + (x₂ - x₁) / (x₂ + h - x₁) * f (x₂ + h) +
      ((x₂ - x₁) / (x₂ + h - x₁) * f x₁ + h / (x₂ + h - x₁) * f (x₂ + h)) =
      f x₁ + f (x₂ + h) := by
    field_simp; ring
  linarith

open scoped Classical in
/-- For strictly convex `f`, the increment over a step of fixed length increases strictly. -/
theorem diff_lt {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) {x x' y y' : ℝ}
    (hx : x ∈ s) (hy' : y' ∈ s) (hxx' : x < x') (hxy : x < y) (h : x' - x = y' - y) :
    f x' - f x < f y' - f y := by
  have e1 : x + (x' - x) = x' := by ring
  have e2 : y + (x' - x) = y' := by rw [h]; ring
  have key := four_point hf (x₁ := x) (x₂ := y) (h := x' - x) hxy (by linarith) hx
    (by rw [e2]; exact hy')
  rw [e1, e2] at key
  linarith

open scoped Classical in
/-- A strictly convex function increases strictly to the right of a point `m` with
`f m ≤ f x`. -/
theorem lt_of_min_left {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) {m x y : ℝ}
    (hm : m ∈ s) (hy : y ∈ s) (hmx : m < x) (hxy : x < y) (hfm : f m ≤ f x) : f x < f y := by
  have h := hf.slope_strict_mono_adjacent hm hy hmx hxy
  have h1 : 0 ≤ (f x - f m) / (x - m) := div_nonneg (by linarith) (by linarith)
  by_contra hc
  have h2 : (f y - f x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

open scoped Classical in
/-- A strictly convex function decreases strictly to the left of a point `m` with
`f m ≤ f y`. -/
theorem lt_of_min_right {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) {x y m : ℝ}
    (hx : x ∈ s) (hm : m ∈ s) (hxy : x < y) (hym : y < m) (hfm : f m ≤ f y) : f y < f x := by
  have h := hf.slope_strict_mono_adjacent hx hm hxy hym
  have h1 : (f m - f y) / (m - y) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  by_contra hc
  have h2 : 0 ≤ (f y - f x) / (y - x) := div_nonneg (by linarith) (by linarith)
  linarith

/-! ### The two monotone pieces -/

open scoped Classical in
theorem piece_right {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {S U V SX SY : Finset ℝ} {m : ℝ} (hS : ∀ x ∈ S, x ∈ s) (hm : m ∈ S)
    (hmin : ∀ x ∈ S, f m ≤ f x) (hSX : ∀ x ∈ S, ∀ u ∈ U, x + u ∈ SX)
    (hSY : ∀ x ∈ S, ∀ v ∈ V, f x + v ∈ SY) :
    (#(S.filter fun x => m < x) - 1) ^ 3 * (#U * #V) ≤ 32 * (#SX * #SY) ^ 2 := by
  apply key_finset (g := f)
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, -⟩ := mem_filter.1 hy
    exact lt_of_min_left hf (hS m hm) (hS y hy1) hx2 hxy (hmin x hx1)
  · intro x hx x' _ y _ y' hy' hxx' hxy h
    exact (diff_lt hf (hS x (mem_filter.1 hx).1) (hS y' (mem_filter.1 hy').1) hxx' hxy h).ne
  · exact fun x hx u hu => hSX x (mem_filter.1 hx).1 u hu
  · exact fun x hx v hv => hSY x (mem_filter.1 hx).1 v hv

open scoped Classical in
theorem piece_left {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {S U V SX SY : Finset ℝ} {m : ℝ} (hS : ∀ x ∈ S, x ∈ s) (hm : m ∈ S)
    (hmin : ∀ x ∈ S, f m ≤ f x) (hSX : ∀ x ∈ S, ∀ u ∈ U, x + u ∈ SX)
    (hSY : ∀ x ∈ S, ∀ v ∈ V, f x + v ∈ SY) :
    (#(S.filter fun x => x < m) - 1) ^ 3 * (#U * #V) ≤ 32 * (#SX * #SY) ^ 2 := by
  have key := key_finset (P := S.filter fun x => x < m) (U := U) (V := V.image Neg.neg)
    (G₁ := SX) (G₂ := SY.image Neg.neg) (g := fun x => -f x) ?_ ?_ ?_ ?_
  · rwa [card_image_of_injective _ neg_injective, card_image_of_injective _ neg_injective]
      at key
  · intro x hx y hy hxy
    obtain ⟨hx1, -⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    exact neg_lt_neg (lt_of_min_right hf (hS x hx1) (hS m hm) hxy hy2 (hmin y hy1))
  · intro x hx x' _ y _ y' hy' hxx' hxy h heq
    have h1 := diff_lt hf (hS x (mem_filter.1 hx).1) (hS y' (mem_filter.1 hy').1) hxx' hxy h
    linarith
  · exact fun x hx u hu => hSX x (mem_filter.1 hx).1 u hu
  · intro x hx v hv
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    exact mem_image.2 ⟨f x + v', hSY x (mem_filter.1 hx).1 v' hv', by ring⟩

/-! ### The bound in natural numbers -/

open scoped Classical in
theorem nat_arith {T mL mR N Q : ℕ} (hT : T ≤ mL + mR + 1)
    (hL : (mL - 1) ^ 3 * N ≤ 32 * Q ^ 2) (hR : (mR - 1) ^ 3 * N ≤ 32 * Q ^ 2) :
    T ≤ 3 ∨ T ^ 3 * N ≤ 4000 * Q ^ 2 := by
  rcases Nat.lt_or_ge T 4 with h | h
  · left; omega
  right
  have aux : ∀ k : ℕ, T ≤ 2 * k + 1 → (k - 1) ^ 3 * N ≤ 32 * Q ^ 2 →
      T ^ 3 * N ≤ 4000 * Q ^ 2 := by
    intro k hk hk'
    have h5 : T ≤ 5 * (k - 1) := by omega
    calc T ^ 3 * N ≤ (5 * (k - 1)) ^ 3 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h5 3)
      _ = 125 * ((k - 1) ^ 3 * N) := by ring
      _ ≤ 125 * (32 * Q ^ 2) := Nat.mul_le_mul_left _ hk'
      _ = 4000 * Q ^ 2 := by ring
  rcases Nat.le_total mL mR with h' | h'
  · exact aux mR (by omega) hR
  · exact aux mL (by omega) hL

open scoped Classical in
theorem enr_nat {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (X Y U V SX SY : Finset ℝ) (hSX : ∀ x ∈ X, ∀ u ∈ U, x + u ∈ SX)
    (hSY : ∀ y ∈ Y, ∀ v ∈ V, y + v ∈ SY) :
    #(X.filter fun x => x ∈ s ∧ f x ∈ Y) ≤ 3 ∨
      #(X.filter fun x => x ∈ s ∧ f x ∈ Y) ^ 3 * (#U * #V) ≤ 4000 * (#SX * #SY) ^ 2 := by
  rcases (X.filter fun x => x ∈ s ∧ f x ∈ Y).eq_empty_or_nonempty with h0 | hne
  · left; simp [h0]
  obtain ⟨m, hm, hmin⟩ := (X.filter fun x => x ∈ s ∧ f x ∈ Y).exists_min_image f hne
  have hS : ∀ x ∈ X.filter fun x => x ∈ s ∧ f x ∈ Y, x ∈ s := fun x hx => (mem_filter.1 hx).2.1
  have hSX' : ∀ x ∈ X.filter fun x => x ∈ s ∧ f x ∈ Y, ∀ u ∈ U, x + u ∈ SX :=
    fun x hx u hu => hSX x (mem_filter.1 hx).1 u hu
  have hSY' : ∀ x ∈ X.filter fun x => x ∈ s ∧ f x ∈ Y, ∀ v ∈ V, f x + v ∈ SY :=
    fun x hx v hv => hSY _ (mem_filter.1 hx).2.2 v hv
  have hR := piece_right hf hS hm hmin hSX' hSY'
  have hL := piece_left hf hS hm hmin hSX' hSY'
  generalize (X.filter fun x => x ∈ s ∧ f x ∈ Y) = S at *
  have hcard : #S ≤ #(S.filter fun x => x < m) + #(S.filter fun x => m < x) + 1 := by
    have hsub : S ⊆ (S.filter fun x => x < m) ∪ (S.filter fun x => m < x) ∪ {m} := by
      intro x hx
      rcases lt_trichotomy x m with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h⟩))
      · exact mem_union_right _ (mem_singleton.2 h)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, h⟩))
    calc #S ≤ #((S.filter fun x => x < m) ∪ (S.filter fun x => m < x) ∪ {m}) :=
          card_le_card hsub
      _ ≤ #((S.filter fun x => x < m) ∪ (S.filter fun x => m < x)) + #({m} : Finset ℝ) :=
          card_union_le _ _
      _ ≤ #(S.filter fun x => x < m) + #(S.filter fun x => m < x) + 1 := by
          rw [card_singleton]
          exact Nat.add_le_add_right (card_union_le _ _) _
  exact nat_arith hcard hL hR

/-! ### The incidence bound -/

open scoped Classical in
theorem enr_convex {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (X Y U V SX SY : Finset ℝ) (hSX : ∀ x ∈ X, ∀ u ∈ U, x + u ∈ SX)
    (hSY : ∀ y ∈ Y, ∀ v ∈ V, y + v ∈ SY) :
    (#(X.filter fun x => x ∈ s ∧ f x ∈ Y) : ℝ) * (#U * #V) ≤
      16 * (((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3) + #SX * #SY + #U * #V) := by
  have hP : (0 : ℝ) ≤ #SX * #SY := by positivity
  have hN : (0 : ℝ) ≤ #U * #V := by positivity
  have hz0 : 0 ≤ ((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg hP hN) _
  have hz3 : (((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3)) ^ 3 =
      ((#SX * #SY : ℝ) * (#U * #V)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hP hN), ← Real.rpow_natCast]
    norm_num
  have hnat := enr_nat hf X Y U V SX SY hSX hSY
  generalize #(X.filter fun x => x ∈ s ∧ f x ∈ Y) = T at *
  generalize ((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3) = z at *
  rcases hnat with h | h
  · have h' : (T : ℝ) ≤ 3 := by exact_mod_cast h
    have h1 : (T : ℝ) * (#U * #V) ≤ 3 * (#U * #V) := mul_le_mul_of_nonneg_right h' hN
    linarith
  · have h' : (T : ℝ) ^ 3 * (#U * #V) ≤ 4000 * ((#SX : ℝ) * #SY) ^ 2 := by exact_mod_cast h
    have key : ((T : ℝ) * (#U * #V)) ^ 3 ≤ (16 * z) ^ 3 := by
      calc ((T : ℝ) * (#U * #V)) ^ 3 = ((T : ℝ) ^ 3 * (#U * #V)) * ((#U : ℝ) * #V) ^ 2 := by
            ring
        _ ≤ (4000 * ((#SX : ℝ) * #SY) ^ 2) * ((#U : ℝ) * #V) ^ 2 :=
            mul_le_mul_of_nonneg_right h' (sq_nonneg _)
        _ = 4000 * z ^ 3 := by rw [hz3]; ring
        _ ≤ 4096 * z ^ 3 := by
            have := pow_nonneg hz0 3
            linarith
        _ = (16 * z) ^ 3 := by ring
    have h2 : (T : ℝ) * (#U * #V) ≤ 16 * z :=
      (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg _) hN) (by positivity)
        (by norm_num)).1 key
    linarith

open scoped Classical in
/-- **The incidence bound (2)**, for a function that is strictly convex or strictly concave
on a set `s`. (The continuity hypothesis is not used.) -/
theorem enr : ∃ c : ℝ, 0 < c ∧ ∀ (f : ℝ → ℝ) (s : Set ℝ),
    (StrictConvexOn ℝ s f ∨ StrictConcaveOn ℝ s f) → ContinuousOn f s →
    ∀ X Y U V SX SY : Finset ℝ, (∀ x ∈ X, ∀ u ∈ U, x + u ∈ SX) →
    (∀ y ∈ Y, ∀ v ∈ V, y + v ∈ SY) →
    (#(X.filter fun x => x ∈ s ∧ f x ∈ Y) : ℝ) * (#U * #V) ≤
      c * (((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3) + #SX * #SY + #U * #V) := by
  refine ⟨16, by norm_num, ?_⟩
  intro f s hf _ X Y U V SX SY hSX hSY
  rcases hf with hf | hf
  · exact enr_convex hf X Y U V SX SY hSX hSY
  · have hf' : StrictConvexOn ℝ s (-f) := neg_strictConvexOn_iff.2 hf
    have key := enr_convex hf' X (Y.image Neg.neg) U (V.image Neg.neg)
      SX (SY.image Neg.neg) hSX (by
        intro y hy v hv
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
        exact mem_image.2 ⟨y' + v', hSY _ hy' _ hv', by ring⟩)
    have hfilter : (X.filter fun x => x ∈ s ∧ (-f) x ∈ Y.image Neg.neg) =
        X.filter fun x => x ∈ s ∧ f x ∈ Y := by
      refine filter_congr fun x _ => ?_
      simp only [Pi.neg_apply, mem_image, neg_inj, exists_eq_right]
    rw [hfilter, card_image_of_injective _ neg_injective,
      card_image_of_injective _ neg_injective] at key
    exact key

end RareDistances.ENRElem
