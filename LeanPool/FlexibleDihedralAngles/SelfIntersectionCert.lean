/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/SelfIntersectionCert.lean`.
Modified for Lean Pool: module paths and the namespace `FlexibleDihedralAngles`. -/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, Evgenii Volokitin, "A
   flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral
   angles change during a flex", arXiv:2406.14147 (v2), https://arxiv.org/abs/2406.14147v2, DOI:
   https://doi.org/10.1134/S003744662406003X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import LeanPool.FlexibleDihedralAngles.SelfIntersection

/-!
# Interval-Arithmetic Certification of $\mathscr{M}$ and $\mathscr{P}$

Certified integer interval arithmetic on scale-$1000$ coordinate boxes and $D_4$-orbit-reduced
verification of non-self-intersection, sphere homeomorphism, facewise affine independence,
non-coplanar edge dihedrals, open stability, and statement-discrepancy witnesses for $\mathscr{M}$
and $\mathscr{P}$ from `arXiv:2406.14147v2`, proved under standard Lean axioms.

## Main declarations

- **Interval arithmetic**: `ivSub`, `ivAdd`, `ivMul`, `sixVolBox`, `boxSign`, `sixVol_mem_box`,
  `pairStep34Bool`, `pairStep34Bool_sound`.
- **Modified Steffen polyhedron $\mathscr{M}$**: `isStep34Certified_modSteffen`,
  `modSteffen_no_exceptional_cases`, `affineIndependent_face_modSteffen`,
  `hasNoSelfIntersections_modSteffen`, `nonempty_homeomorph_sphere_modSteffen`,
  `eventually_hasNoSelfIntersections_modSteffen`.
- **Flexible polyhedron $\mathscr{P}$**: `isStep34Certified_polyP`,
  `sixVol_adj_faces_polyP_ne_zero`, `affineIndependent_face_polyP`, `hasNoSelfIntersections_polyP`,
  `nonempty_homeomorph_sphere_polyP`, `eventually_hasNoSelfIntersections_polyP`,
  `polyP_step3_coplanar_det_zero_witness`.

## Source correspondence

- Formalized version: `arXiv:2406.14147v2`.
- `alex_volok_eng.tex`:
  - Lemma 3: `modSteffen_no_exceptional_cases`,
    `hasNoSelfIntersections_modSteffen`, `nonempty_homeomorph_sphere_modSteffen`.
  - Lemma 4: `hasNoSelfIntersections_polyP`,
    `nonempty_homeomorph_sphere_polyP`.
  - Section 7 open stability: `eventually_hasNoSelfIntersections_modSteffen`,
    `eventually_hasNoSelfIntersections_polyP`.

## Formalization Notes

- In `arXiv:2406.14147v2`, the proofs of Lemma 4 and the nearby
  self-intersection stability remark in Section 7 state that none of the
  determinants `(3)` and `(4)` vanish when the Section 5 algorithm is applied to $\mathscr{P}$.
  However, for the face $T_2 C_2 A_2$ (`{1, 4, 5}`) and the edge $T'_2 C'_2$ (`{9, 10}`),
  all four endpoints have third coordinate $z = 0$, so `sixVol` on `(T'_2, C'_2, T_2, C_2)` equals
  `0` while the remaining two determinants in `(4)` have opposite nonzero signs (see
  `polyP_step3_coplanar_det_zero_witness`). Using the sharp opposite-sign criterion
  `disjoint_convexHull_of_sixVol_opp_sign`, disjointness and open stability of
  non-self-intersection still hold.
-/

@[expose] public section

open Finset Set

namespace FlexibleDihedralAngles

/-! ### 1. Certified Integer Interval Arithmetic for `sixVol` -/

section IntervalArithmetic

/-- Closed integer interval subtraction `[a.1, a.2] - [b.1, b.2]`. -/
def ivSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.2, a.2 - b.1)

/-- Closed integer interval addition `[a.1, a.2] + [b.1, b.2]`. -/
def ivAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

/-- Closed integer interval multiplication `[a.1, a.2] * [b.1, b.2]`. -/
def ivMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  let p₁ := a.1 * b.1
  let p₂ := a.1 * b.2
  let p₃ := a.2 * b.1
  let p₄ := a.2 * b.2
  (min (min p₁ p₂) (min p₃ p₄), max (max p₁ p₂) (max p₃ p₄))

/-- Certified integer interval enclosure for `10^9 * sixVol (p x₀) (p x₁) (p x₂) (p x₃)` from
scale-`1000` coordinate boxes `lo hi : V → Fin 3 → ℤ`. -/
def sixVolBox {V : Type*} (lo hi : V → Fin 3 → ℤ) (x₀ x₁ x₂ x₃ : V) : ℤ × ℤ :=
  let c (x : V) (i : Fin 3) : ℤ × ℤ := (lo x i, hi x i)
  let u := fun i ↦ ivSub (c x₁ i) (c x₀ i)
  let v := fun i ↦ ivSub (c x₂ i) (c x₀ i)
  let w := fun i ↦ ivSub (c x₃ i) (c x₀ i)
  let t₀ := ivSub (ivMul (v 1) (w 2)) (ivMul (v 2) (w 1))
  let t₁ := ivSub (ivMul (v 0) (w 2)) (ivMul (v 2) (w 0))
  let t₂ := ivSub (ivMul (v 0) (w 1)) (ivMul (v 1) (w 0))
  ivAdd (ivSub (ivMul (u 0) t₀) (ivMul (u 1) t₁)) (ivMul (u 2) t₂)

/-- Certified sign of an integer interval: `1` if `0 < iv.1`, `-1` if `iv.2 < 0`, and `0`
otherwise. -/
def boxSign (iv : ℤ × ℤ) : ℤ :=
  if 0 < iv.1 then 1 else if iv.2 < 0 then -1 else 0

private lemma ivSub_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivSub a b).1 : ℝ) ≤ x - y ∧ x - y ≤ ((ivSub a b).2 : ℝ) := by
  simp only [ivSub, Int.cast_sub]
  exact ⟨by linarith, by linarith⟩

private lemma ivAdd_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivAdd a b).1 : ℝ) ≤ x + y ∧ x + y ≤ ((ivAdd a b).2 : ℝ) := by
  simp only [ivAdd, Int.cast_add]
  exact ⟨by linarith, by linarith⟩

private lemma mul_between_endpoints {u v t c : ℝ} (hut : u ≤ t) (htv : t ≤ v) :
    min (u * c) (v * c) ≤ t * c ∧ t * c ≤ max (u * c) (v * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hut hc),
      (mul_le_mul_of_nonneg_right htv hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right htv hc),
      (mul_le_mul_of_nonpos_right hut hc).trans (le_max_left _ _)⟩

private lemma ivMul_mem {a b : ℤ × ℤ} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivMul a b).1 : ℝ) ≤ x * y ∧ x * y ≤ ((ivMul a b).2 : ℝ) := by
  simp only [ivMul, Int.cast_min, Int.cast_max, Int.cast_mul]
  obtain ⟨hx1, hx2⟩ := mul_between_endpoints hx.1 hx.2 (c := y)
  obtain ⟨hy1l, hy1r⟩ := mul_between_endpoints hy.1 hy.2 (c := (a.1 : ℝ))
  obtain ⟨hy2l, hy2r⟩ := mul_between_endpoints hy.1 hy.2 (c := (a.2 : ℝ))
  rw [mul_comm y (a.1 : ℝ)] at hy1l hy1r
  rw [mul_comm y (a.2 : ℝ)] at hy2l hy2r
  constructor
  · calc min (min ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2)) (min ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2))
        ≤ min ((a.1 : ℝ) * y) ((a.2 : ℝ) * y) := by
          refine min_le_min ?_ ?_
          · rw [mul_comm (a.1 : ℝ) b.1, mul_comm (a.1 : ℝ) b.2]; exact hy1l
          · rw [mul_comm (a.2 : ℝ) b.1, mul_comm (a.2 : ℝ) b.2]; exact hy2l
      _ ≤ x * y := hx1
  · calc x * y ≤ max ((a.1 : ℝ) * y) ((a.2 : ℝ) * y) := hx2
      _ ≤ max (max ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2))
            (max ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2)) := by
          refine max_le_max ?_ ?_
          · rw [mul_comm (a.1 : ℝ) b.1, mul_comm (a.1 : ℝ) b.2]; exact hy1r
          · rw [mul_comm (a.2 : ℝ) b.1, mul_comm (a.2 : ℝ) b.2]; exact hy2r

/-- Soundness of `sixVolBox`: if `p` lies in `[lo v i, hi v i] / 1000`, then
`10^9 * sixVol (p x₀) (p x₁) (p x₂) (p x₃)` lies in `[iv.1, iv.2]`. -/
theorem sixVol_mem_box {V : Type*} {lo hi : V → Fin 3 → ℤ} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    (x₀ x₁ x₂ x₃ : V) :
    ((sixVolBox lo hi x₀ x₁ x₂ x₃).1 : ℝ) ≤ 10 ^ 9 * sixVol (p x₀) (p x₁) (p x₂) (p x₃) ∧
      10 ^ 9 * sixVol (p x₀) (p x₁) (p x₂) (p x₃) ≤ ((sixVolBox lo hi x₀ x₁ x₂ x₃).2 : ℝ) := by
  have hsub (u w : V) (i : Fin 3) :
      ((ivSub (lo u i, hi u i) (lo w i, hi w i)).1 : ℝ) ≤ 1000 * (p u i - p w i) ∧
      1000 * (p u i - p w i) ≤ ((ivSub (lo u i, hi u i) (lo w i, hi w i)).2 : ℝ) := by
    simpa only [mul_sub] using ivSub_mem (hbox u i) (hbox w i)
  have ht₀ := ivSub_mem (ivMul_mem (hsub x₂ x₀ 1) (hsub x₃ x₀ 2))
    (ivMul_mem (hsub x₂ x₀ 2) (hsub x₃ x₀ 1))
  have ht₁ := ivSub_mem (ivMul_mem (hsub x₂ x₀ 0) (hsub x₃ x₀ 2))
    (ivMul_mem (hsub x₂ x₀ 2) (hsub x₃ x₀ 0))
  have ht₂ := ivSub_mem (ivMul_mem (hsub x₂ x₀ 0) (hsub x₃ x₀ 1))
    (ivMul_mem (hsub x₂ x₀ 1) (hsub x₃ x₀ 0))
  have hcomb := ivAdd_mem
    (ivSub_mem (ivMul_mem (hsub x₁ x₀ 0) ht₀) (ivMul_mem (hsub x₁ x₀ 1) ht₁))
    (ivMul_mem (hsub x₁ x₀ 2) ht₂)
  have hpoly : 10 ^ 9 * sixVol (p x₀) (p x₁) (p x₂) (p x₃) =
      1000 * (p x₁ 0 - p x₀ 0) *
          (1000 * (p x₂ 1 - p x₀ 1) * (1000 * (p x₃ 2 - p x₀ 2)) -
            1000 * (p x₂ 2 - p x₀ 2) * (1000 * (p x₃ 1 - p x₀ 1))) -
        1000 * (p x₁ 1 - p x₀ 1) *
          (1000 * (p x₂ 0 - p x₀ 0) * (1000 * (p x₃ 2 - p x₀ 2)) -
            1000 * (p x₂ 2 - p x₀ 2) * (1000 * (p x₃ 0 - p x₀ 0))) +
        1000 * (p x₁ 2 - p x₀ 2) *
          (1000 * (p x₂ 0 - p x₀ 0) * (1000 * (p x₃ 1 - p x₀ 1)) -
            1000 * (p x₂ 1 - p x₀ 1) * (1000 * (p x₃ 0 - p x₀ 0))) := by
    rw [sixVol_def]
    ring
  rw [hpoly]
  exact hcomb

private lemma pos_of_boxSign_eq_one {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {x₀ x₁ x₂ x₃ : V} (hs : boxSign (sixVolBox lo hi x₀ x₁ x₂ x₃) = 1) :
    0 < sixVol (p x₀) (p x₁) (p x₂) (p x₃) := by
  have hlo := (sixVol_mem_box hbox x₀ x₁ x₂ x₃).1
  dsimp only [boxSign] at hs
  by_cases hpos : 0 < (sixVolBox lo hi x₀ x₁ x₂ x₃).1
  · have hposR : (0 : ℝ) < ((sixVolBox lo hi x₀ x₁ x₂ x₃).1 : ℝ) := Int.cast_pos.mpr hpos
    nlinarith
  · by_cases hneg : (sixVolBox lo hi x₀ x₁ x₂ x₃).2 < 0 <;> simp [hpos, hneg] at hs

private lemma neg_of_boxSign_eq_neg_one {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {x₀ x₁ x₂ x₃ : V} (hs : boxSign (sixVolBox lo hi x₀ x₁ x₂ x₃) = -1) :
    sixVol (p x₀) (p x₁) (p x₂) (p x₃) < 0 := by
  have hhi := (sixVol_mem_box hbox x₀ x₁ x₂ x₃).2
  dsimp only [boxSign] at hs
  by_cases hpos : 0 < (sixVolBox lo hi x₀ x₁ x₂ x₃).1
  · simp [hpos] at hs
  · by_cases hneg : (sixVolBox lo hi x₀ x₁ x₂ x₃).2 < 0
    · have hnegR : ((sixVolBox lo hi x₀ x₁ x₂ x₃).2 : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      nlinarith
    · simp [hpos, hneg] at hs

private lemma ne_zero_of_boxSign_ne_zero {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {x₀ x₁ x₂ x₃ : V} (hs : boxSign (sixVolBox lo hi x₀ x₁ x₂ x₃) ≠ 0) :
    sixVol (p x₀) (p x₁) (p x₂) (p x₃) ≠ 0 := by
  dsimp only [boxSign] at hs
  split_ifs at hs with hpos hneg
  · have hlo := (sixVol_mem_box hbox x₀ x₁ x₂ x₃).1
    have hposR : (0 : ℝ) < ((sixVolBox lo hi x₀ x₁ x₂ x₃).1 : ℝ) := Int.cast_pos.mpr hpos
    intro h0; rw [h0, mul_zero] at hlo; linarith
  · have hhi := (sixVol_mem_box hbox x₀ x₁ x₂ x₃).2
    have hnegR : ((sixVolBox lo hi x₀ x₁ x₂ x₃).2 : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    intro h0; rw [h0, mul_zero] at hhi; linarith
  · exact absurd rfl hs

private lemma mul_pos_of_boxSign_mul_pos {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {a b c d e f g h : V}
    (hpos : boxSign (sixVolBox lo hi a b c d) * boxSign (sixVolBox lo hi e f g h) > 0) :
    0 < sixVol (p a) (p b) (p c) (p d) * sixVol (p e) (p f) (p g) (p h) := by
  have hr : ∀ iv : ℤ × ℤ, boxSign iv = 1 ∨ boxSign iv = -1 ∨ boxSign iv = 0 := by
    intro iv; dsimp only [boxSign]; split_ifs <;> simp
  rcases hr (sixVolBox lo hi a b c d) with ha | ha | ha <;>
    rcases hr (sixVolBox lo hi e f g h) with hb | hb | hb
  · exact mul_pos (pos_of_boxSign_eq_one hbox ha) (pos_of_boxSign_eq_one hbox hb)
  · rw [ha, hb] at hpos; omega
  · rw [ha, hb] at hpos; omega
  · rw [ha, hb] at hpos; omega
  · exact mul_pos_of_neg_of_neg (neg_of_boxSign_eq_neg_one hbox ha)
      (neg_of_boxSign_eq_neg_one hbox hb)
  · rw [ha, hb] at hpos; omega
  · rw [ha, hb] at hpos; omega
  · rw [ha, hb] at hpos; omega
  · rw [ha, hb] at hpos; omega

private lemma mul_neg_of_boxSign_mul_neg {V : Type*} {lo hi : V → Fin 3 → ℤ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {a b c d e f g h : V}
    (hneg : boxSign (sixVolBox lo hi a b c d) * boxSign (sixVolBox lo hi e f g h) < 0) :
    sixVol (p a) (p b) (p c) (p d) * sixVol (p e) (p f) (p g) (p h) < 0 := by
  have hr : ∀ iv : ℤ × ℤ, boxSign iv = 1 ∨ boxSign iv = -1 ∨ boxSign iv = 0 := by
    intro iv; dsimp only [boxSign]; split_ifs <;> simp
  rcases hr (sixVolBox lo hi a b c d) with ha | ha | ha <;>
    rcases hr (sixVolBox lo hi e f g h) with hb | hb | hb
  · rw [ha, hb] at hneg; omega
  · exact mul_neg_of_pos_of_neg (pos_of_boxSign_eq_one hbox ha)
      (neg_of_boxSign_eq_neg_one hbox hb)
  · rw [ha, hb] at hneg; omega
  · exact mul_neg_of_neg_of_pos (neg_of_boxSign_eq_neg_one hbox ha)
      (pos_of_boxSign_eq_one hbox hb)
  · rw [ha, hb] at hneg; omega
  · rw [ha, hb] at hneg; omega
  · rw [ha, hb] at hneg; omega
  · rw [ha, hb] at hneg; omega
  · rw [ha, hb] at hneg; omega

/-- Boolean interval-arithmetic check of the open determinant-sign disjointness condition for a
single ordered triangle `(a, b, c)` and edge `(z₁, z₂)` against scale-`1000` coordinate boxes
`(lo, hi)`. -/
def pairStep34Bool {n : ℕ} (lo hi : Fin n → Fin 3 → ℤ)
    (t : Fin n × Fin n × Fin n) (e : Fin n × Fin n) : Bool :=
  let (a, b, c) := t
  let (z₁, z₂) := e
  if z₁ != a && z₁ != b && z₁ != c && z₂ != a && z₂ != b && z₂ != c then
    let d1 := boxSign (sixVolBox lo hi a b c z₁)
    let d2 := boxSign (sixVolBox lo hi a b c z₂)
    if d1 * d2 > 0 then true
    else
      let e1 := boxSign (sixVolBox lo hi z₁ z₂ a b)
      let e2 := boxSign (sixVolBox lo hi z₁ z₂ b c)
      let e3 := boxSign (sixVolBox lo hi z₁ z₂ c a)
      (e1 * e2 < 0) || (e2 * e3 < 0) || (e3 * e1 < 0)
  else if (z₁ == a || z₁ == b || z₁ == c) && !(z₂ == a || z₂ == b || z₂ == c) then
    boxSign (sixVolBox lo hi a b c z₂) != 0
  else if (z₂ == a || z₂ == b || z₂ == c) && !(z₁ == a || z₁ == b || z₁ == c) then
    boxSign (sixVolBox lo hi a b c z₁) != 0
  else
    true

private lemma step3_opp_sign_perm {V : Type*} [DecidableEq V]
    (p : V → EuclideanSpace ℝ (Fin 3)) {a b c y₁ y₂ y₃ z₁ z₂ w₁ w₂ : V}
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (heqt : ({y₁, y₂, y₃} : Finset V) = {a, b, c})
    (heqe : ({w₁, w₂} : Finset V) = {z₁, z₂}) (hw12 : w₁ ≠ w₂)
    (h : sixVol (p z₁) (p z₂) (p a) (p b) * sixVol (p z₁) (p z₂) (p b) (p c) < 0 ∨
      sixVol (p z₁) (p z₂) (p b) (p c) * sixVol (p z₁) (p z₂) (p c) (p a) < 0 ∨
      sixVol (p z₁) (p z₂) (p c) (p a) * sixVol (p z₁) (p z₂) (p a) (p b) < 0) :
    sixVol (p w₁) (p w₂) (p y₁) (p y₂) * sixVol (p w₁) (p w₂) (p y₂) (p y₃) < 0 ∨
    sixVol (p w₁) (p w₂) (p y₂) (p y₃) * sixVol (p w₁) (p w₂) (p y₃) (p y₁) < 0 ∨
    sixVol (p w₁) (p w₂) (p y₃) (p y₁) * sixVol (p w₁) (p w₂) (p y₁) (p y₂) < 0 := by
  have hsw_sgn : (w₁ = z₁ ∧ w₂ = z₂) ∨ (w₁ = z₂ ∧ w₂ = z₁) := by
    have hw1 : w₁ = z₁ ∨ w₁ = z₂ := by
      have : w₁ ∈ ({z₁, z₂} : Finset V) := heqe ▸ by simp
      simpa using this
    have hw2 : w₂ = z₁ ∨ w₂ = z₂ := by
      have : w₂ ∈ ({z₁, z₂} : Finset V) := heqe ▸ by simp
      simpa using this
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
    · exact absurd rfl hw12
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hw12
  have hbase : sixVol (p w₁) (p w₂) (p a) (p b) * sixVol (p w₁) (p w₂) (p b) (p c) < 0 ∨
      sixVol (p w₁) (p w₂) (p b) (p c) * sixVol (p w₁) (p w₂) (p c) (p a) < 0 ∨
      sixVol (p w₁) (p w₂) (p c) (p a) * sixVol (p w₁) (p w₂) (p a) (p b) < 0 := by
    rcases hsw_sgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · have hs : ∀ u v, sixVol (p w₂) (p w₁) (p u) (p v) = -sixVol (p w₁) (p w₂) (p u) (p v) :=
        fun u v ↦ by rw [sixVol_def, sixVol_def]; ring
      simpa only [hs, neg_mul_neg] using h
  have hy1 : y₁ = a ∨ y₁ = b ∨ y₁ = c := by
    have : y₁ ∈ ({a, b, c} : Finset V) := heqt ▸ by simp
    simpa using this
  have hy2 : y₂ = a ∨ y₂ = b ∨ y₂ = c := by
    have : y₂ ∈ ({a, b, c} : Finset V) := heqt ▸ by simp
    simpa using this
  have hy3 : y₃ = a ∨ y₃ = b ∨ y₃ = c := by
    have : y₃ ∈ ({a, b, c} : Finset V) := heqt ▸ by simp
    simpa using this
  have hcyc : ∀ {x y z : V},
      sixVol (p w₁) (p w₂) (p x) (p y) * sixVol (p w₁) (p w₂) (p y) (p z) < 0 ∨
      sixVol (p w₁) (p w₂) (p y) (p z) * sixVol (p w₁) (p w₂) (p z) (p x) < 0 ∨
      sixVol (p w₁) (p w₂) (p z) (p x) * sixVol (p w₁) (p w₂) (p x) (p y) < 0 →
      sixVol (p w₁) (p w₂) (p y) (p z) * sixVol (p w₁) (p w₂) (p z) (p x) < 0 ∨
      sixVol (p w₁) (p w₂) (p z) (p x) * sixVol (p w₁) (p w₂) (p x) (p y) < 0 ∨
      sixVol (p w₁) (p w₂) (p x) (p y) * sixVol (p w₁) (p w₂) (p y) (p z) < 0 := by
    rintro x y z (h1 | h2 | h3)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  have hrev : ∀ {x y z : V},
      sixVol (p w₁) (p w₂) (p x) (p y) * sixVol (p w₁) (p w₂) (p y) (p z) < 0 ∨
      sixVol (p w₁) (p w₂) (p y) (p z) * sixVol (p w₁) (p w₂) (p z) (p x) < 0 ∨
      sixVol (p w₁) (p w₂) (p z) (p x) * sixVol (p w₁) (p w₂) (p x) (p y) < 0 →
      sixVol (p w₁) (p w₂) (p x) (p z) * sixVol (p w₁) (p w₂) (p z) (p y) < 0 ∨
      sixVol (p w₁) (p w₂) (p z) (p y) * sixVol (p w₁) (p w₂) (p y) (p x) < 0 ∨
      sixVol (p w₁) (p w₂) (p y) (p x) * sixVol (p w₁) (p w₂) (p x) (p z) < 0 := by
    intro x y z hxyz
    have hr1 : ∀ u v : V,
        sixVol (p w₁) (p w₂) (p u) (p v) = -sixVol (p w₁) (p w₂) (p v) (p u) :=
      fun u v ↦ sixVol_swap23 (p w₁) (p w₂) (p v) (p u)
    rcases hxyz with h1 | h2 | h3
    · refine Or.inr (Or.inl ?_)
      rwa [hr1 z y, hr1 y x, neg_mul_neg, mul_comm]
    · refine Or.inl ?_
      rwa [hr1 x z, hr1 z y, neg_mul_neg, mul_comm]
    · refine Or.inr (Or.inr ?_)
      rwa [hr1 y x, hr1 x z, neg_mul_neg, mul_comm]
  rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl <;>
    rcases hy3 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hy12
    | exact absurd rfl hy13
    | exact absurd rfl hy23
    | exact hbase
    | exact hcyc hbase
    | exact hcyc (hcyc hbase)
    | exact hrev hbase
    | exact hrev (hcyc hbase)
    | exact hrev (hcyc (hcyc hbase))

/-- Soundness of `pairStep34Bool`: when the boolean check passes on `(a, b, c)` and `(z₁, z₂)`,
all permutations of `(a, b, c)` and `(z₁, z₂)` satisfy the open determinant-sign disjointness
condition. -/
theorem pairStep34Bool_sound {n : ℕ} {lo hi : Fin n → Fin 3 → ℤ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hbox : ∀ v i, (lo v i : ℝ) ≤ 1000 * p v i ∧ 1000 * p v i ≤ (hi v i : ℝ))
    {a b c z₁ z₂ : Fin n} (hbool : pairStep34Bool lo hi (a, b, c) (z₁, z₂) = true) :
    (∀ y₁ y₂ y₃ : Fin n, ({a, b, c} : Finset (Fin n)) = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ w₁ w₂ : Fin n, ({z₁, z₂} : Finset (Fin n)) = {w₁, w₂} → w₁ ≠ w₂ →
      Disjoint ({a, b, c} : Finset (Fin n)) {z₁, z₂} →
        0 < sixVol (p y₁) (p y₂) (p y₃) (p w₁) * sixVol (p y₁) (p y₂) (p y₃) (p w₂) ∨
        sixVol (p w₁) (p w₂) (p y₁) (p y₂) * sixVol (p w₁) (p w₂) (p y₂) (p y₃) < 0 ∨
        sixVol (p w₁) (p w₂) (p y₂) (p y₃) * sixVol (p w₁) (p w₂) (p y₃) (p y₁) < 0 ∨
        sixVol (p w₁) (p w₂) (p y₃) (p y₁) * sixVol (p w₁) (p w₂) (p y₁) (p y₂) < 0) ∧
    (∀ y₁ y₂ y₃ w : Fin n, ({a, b, c} : Finset (Fin n)) = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ({z₁, z₂} : Finset (Fin n)) = {y₁, w} → y₁ ≠ w → w ∉ ({a, b, c} : Finset (Fin n)) →
        sixVol (p y₁) (p y₂) (p y₃) (p w) ≠ 0) := by
  constructor
  · intro y₁ y₂ y₃ heqt hy12 hy13 hy23 w₁ w₂ heqe hw12 hdisj
    have hnot : (z₁ != a && z₁ != b && z₁ != c && z₂ != a && z₂ != b && z₂ != c) = true := by
      have hz1 : z₁ ∉ ({a, b, c} : Finset (Fin n)) :=
        Finset.disjoint_right.mp hdisj (by simp)
      have hz2 : z₂ ∉ ({a, b, c} : Finset (Fin n)) :=
        Finset.disjoint_right.mp hdisj (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
      simp [hz1.1, hz1.2.1, hz1.2.2, hz2.1, hz2.2.1, hz2.2.2]
    dsimp only [pairStep34Bool] at hbool
    rw [ite_eq_left hnot] at hbool
    by_cases hdpos : boxSign (sixVolBox lo hi a b c z₁) *
        boxSign (sixVolBox lo hi a b c z₂) > 0
    · left
      have hmul := mul_pos_of_boxSign_mul_pos hbox hdpos
      have hsw_prod : sixVol (p y₁) (p y₂) (p y₃) (p w₁) *
          sixVol (p y₁) (p y₂) (p y₃) (p w₂) =
          sixVol (p y₁) (p y₂) (p y₃) (p z₁) * sixVol (p y₁) (p y₂) (p y₃) (p z₂) := by
        have hw1 : w₁ = z₁ ∨ w₁ = z₂ := by
          have : w₁ ∈ ({z₁, z₂} : Finset (Fin n)) := heqe.symm ▸ by simp
          simpa using this
        have hw2 : w₂ = z₁ ∨ w₂ = z₂ := by
          have : w₂ ∈ ({z₁, z₂} : Finset (Fin n)) := heqe.symm ▸ by simp
          simpa using this
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact absurd rfl hw12
        · rfl
        · ring
        · exact absurd rfl hw12
      rw [hsw_prod]
      rcases sixVol_perm3_sign_eq p hy12 hy13 hy23 heqt.symm with hs | hs
      · rw [hs (p z₁), hs (p z₂)]; exact hmul
      · rw [hs (p z₁), hs (p z₂), neg_mul_neg]; exact hmul
    · right
      rw [ite_eq_right (by simpa using hdpos)] at hbool
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbool
      have he_disj : sixVol (p z₁) (p z₂) (p a) (p b) * sixVol (p z₁) (p z₂) (p b) (p c) < 0 ∨
          sixVol (p z₁) (p z₂) (p b) (p c) * sixVol (p z₁) (p z₂) (p c) (p a) < 0 ∨
          sixVol (p z₁) (p z₂) (p c) (p a) * sixVol (p z₁) (p z₂) (p a) (p b) < 0 := by
        rcases hbool with (h12 | h23) | h31
        · exact Or.inl (mul_neg_of_boxSign_mul_neg hbox h12)
        · exact Or.inr (Or.inl (mul_neg_of_boxSign_mul_neg hbox h23))
        · exact Or.inr (Or.inr (mul_neg_of_boxSign_mul_neg hbox h31))
      exact step3_opp_sign_perm p hy12 hy13 hy23 heqt.symm heqe.symm hw12 he_disj
  · intro y₁ y₂ y₃ w heqt hy12 hy13 hy23 heqe hy1w hw_not
    have hy1_mem : y₁ ∈ ({a, b, c} : Finset (Fin n)) := by rw [heqt]; simp
    have hz12_mem : y₁ ∈ ({z₁, z₂} : Finset (Fin n)) ∧ w ∈ ({z₁, z₂} : Finset (Fin n)) := by
      rw [heqe]; simp
    have hy1_z : y₁ = z₁ ∨ y₁ = z₂ := by simpa using hz12_mem.1
    have hw_z : w = z₁ ∨ w = z₂ := by simpa using hz12_mem.2
    have hnz_base : sixVol (p a) (p b) (p c) (p w) ≠ 0 := by
      dsimp only [pairStep34Bool] at hbool
      rcases hy1_z with rfl | rfl <;> rcases hw_z with rfl | rfl
      · exact absurd rfl hy1w
      · have hy1_in : (y₁ == a || y₁ == b || y₁ == c) = true := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
          rcases hy1_mem with rfl | rfl | rfl <;> simp
        have hw_out : (w == a || w == b || w == c) = false := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
          simp [hw_not.1, hw_not.2.1, hw_not.2.2]
        have h1 : (y₁ != a && y₁ != b && y₁ != c && w != a && w != b && w != c) = false := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
          rcases hy1_mem with rfl | rfl | rfl <;> simp
        rw [ite_eq_right (by simp [h1])] at hbool
        have h2 : ((y₁ == a || y₁ == b || y₁ == c) && !(w == a || w == b || w == c)) = true := by
          simp [hy1_in, hw_out]
        rw [ite_eq_left h2] at hbool
        exact ne_zero_of_boxSign_ne_zero hbox (by simpa using hbool)
      · have hy1_in : (y₁ == a || y₁ == b || y₁ == c) = true := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
          rcases hy1_mem with rfl | rfl | rfl <;> simp
        have hw_out : (w == a || w == b || w == c) = false := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
          simp [hw_not.1, hw_not.2.1, hw_not.2.2]
        have h1 : (w != a && w != b && w != c && y₁ != a && y₁ != b && y₁ != c) = false := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
          rcases hy1_mem with rfl | rfl | rfl <;> simp
        rw [ite_eq_right (by simp [h1])] at hbool
        have h2 : ((w == a || w == b || w == c) && !(y₁ == a || y₁ == b || y₁ == c)) = false := by
          simp [hy1_in, hw_out]
        rw [ite_eq_right (by rw [h2]; decide)] at hbool
        have h3 : ((y₁ == a || y₁ == b || y₁ == c) && !(w == a || w == b || w == c)) = true := by
          simp [hy1_in, hw_out]
        rw [ite_eq_left h3] at hbool
        exact ne_zero_of_boxSign_ne_zero hbox (by simpa using hbool)
      · exact absurd rfl hy1w
    rcases sixVol_perm3_sign_eq p hy12 hy13 hy23 heqt.symm with hs | hs
    · rwa [hs (p w)]
    · rwa [hs (p w), neg_ne_zero]

private lemma affineIndependent_triple_of_perm {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 3)} {a b c y₁ y₂ y₃ : V}
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (heq : ({y₁, y₂, y₃} : Finset V) = {a, b, c})
    (haff : AffineIndependent ℝ ![p a, p b, p c]) :
    AffineIndependent ℝ ![p y₁, p y₂, p y₃] := by
  have h1 : AffineIndependent ℝ (fun v : ({a, b, c} : Finset V) ↦ p v.1) := by
    by_cases hab : a = b
    · subst hab
      have h01 : (![p a, p a, p c] : Fin 3 → EuclideanSpace ℝ (Fin 3)) 0 = ![p a, p a, p c] 1 := rfl
      have hinj := haff.injective
      exact absurd (hinj h01) (by decide)
    · by_cases hac : a = c
      · subst hac
        have h02 : (![p a, p b, p a] : Fin 3 → EuclideanSpace ℝ (Fin 3)) 0 =
            ![p a, p b, p a] 2 := rfl
        exact absurd (haff.injective h02) (by decide)
      · by_cases hbc : b = c
        · subst hbc
          have h12 : (![p a, p b, p b] : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1 =
              ![p a, p b, p b] 2 := rfl
          exact absurd (haff.injective h12) (by decide)
        · exact (affineIndependent_finset_of_triple hab hac hbc rfl).mpr haff
  have h2 : AffineIndependent ℝ (fun v : ({y₁, y₂, y₃} : Finset V) ↦ p v.1) := by
    rwa [heq]
  exact (affineIndependent_finset_of_triple hy12 hy13 hy23 rfl).mp h2

end IntervalArithmetic

/-! ### 2. Embeddedness and Open Stability of $\mathscr{M}$ -/

section EmbeddednessM

private def modSteffenCheckTris1 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 5), (0, 2, 6), (0, 5, 6), (1, 3, 7), (1, 4, 5), (1, 4, 7), (2, 3, 8)]

private def modSteffenCheckTris2 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(2, 4, 6), (2, 4, 8), (3, 7, 8), (4, 5, 6), (4, 7, 8), (0, 1, 3), (0, 2, 3)]

private def modSteffenCheckEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 7), (2, 3), (2, 4),
   (2, 6), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (7, 8)]

private lemma modSteffenCheck1_ok :
    (modSteffenCheckTris1.all fun t ↦ modSteffenCheckEdges.all fun e ↦
      pairStep34Bool modSteffenBoxLo modSteffenBoxHi t e) = true := by
  decide

private lemma modSteffenCheck2_ok :
    (modSteffenCheckTris2.all fun t ↦ modSteffenCheckEdges.all fun e ↦
      pairStep34Bool modSteffenBoxLo modSteffenBoxHi t e) = true := by
  decide

private lemma mem_modSteffenCheckTris_of_mem {t : Finset (Fin 9)} (ht : t ∈ modSteffenTriangles) :
    ∃ x ∈ modSteffenCheckTris1 ++ modSteffenCheckTris2, t = {x.1, x.2.1, x.2.2} := by
  rw [modSteffenTriangles_def] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 1, 5), by decide, rfl⟩
  · exact ⟨(0, 2, 6), by decide, rfl⟩
  · exact ⟨(0, 5, 6), by decide, rfl⟩
  · exact ⟨(1, 3, 7), by decide, rfl⟩
  · exact ⟨(1, 4, 5), by decide, rfl⟩
  · exact ⟨(1, 4, 7), by decide, rfl⟩
  · exact ⟨(2, 3, 8), by decide, rfl⟩
  · exact ⟨(2, 4, 6), by decide, rfl⟩
  · exact ⟨(2, 4, 8), by decide, rfl⟩
  · exact ⟨(3, 7, 8), by decide, rfl⟩
  · exact ⟨(4, 5, 6), by decide, rfl⟩
  · exact ⟨(4, 7, 8), by decide, rfl⟩
  · exact ⟨(0, 1, 3), by decide, rfl⟩
  · exact ⟨(0, 2, 3), by decide, rfl⟩

private lemma mem_modSteffenCheckEdges_of_mem {e : Finset (Fin 9)} (he : e ∈ modSteffenEdges) :
    ∃ x ∈ modSteffenCheckEdges, e = {x.1, x.2} := by
  rw [modSteffenEdges_def, mem_edgesOfTriangles_iff] at he
  obtain ⟨hcard, t, ht, hsub⟩ := he
  obtain ⟨⟨a, b, c⟩, htri, rfl⟩ := mem_modSteffenCheckTris_of_mem ht
  obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp hcard
  have hsub' : ({u, v} : Finset (Fin 9)) ⊆ {a, b, c} := he_eq ▸ hsub
  have hu : u = a ∨ u = b ∨ u = c := by
    have : u ∈ ({a, b, c} : Finset (Fin 9)) := hsub' (by simp)
    simpa using this
  have hv : v = a ∨ v = b ∨ v = c := by
    have : v ∈ ({a, b, c} : Finset (Fin 9)) := hsub' (by simp)
    simpa using this
  have he_tri : ({u, v} : Finset (Fin 9)) = {a, b} ∨
      ({u, v} : Finset (Fin 9)) = {a, c} ∨
      ({u, v} : Finset (Fin 9)) = {b, c} := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl huv
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl huv
  have ht_edges_all :
      ((modSteffenCheckTris1 ++ modSteffenCheckTris2).all fun p ↦
        let hasPair (x y : Fin 9) : Bool :=
          modSteffenCheckEdges.any fun q ↦ (q.1 == x && q.2 == y) || (q.1 == y && q.2 == x)
        hasPair p.1 p.2.1 && hasPair p.1 p.2.2 && hasPair p.2.1 p.2.2) = true := by
    decide
  have hpair_ok : ∀ x y : Fin 9,
      (modSteffenCheckEdges.any fun q ↦ (q.1 == x && q.2 == y) || (q.1 == y && q.2 == x)) = true →
      ∃ q ∈ modSteffenCheckEdges, ({x, y} : Finset (Fin 9)) = {q.1, q.2} := by
    intro x y h
    obtain ⟨q, hqm, hq⟩ := List.any_eq_true.mp h
    refine ⟨q, hqm, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have ht_ok := List.all_eq_true.mp ht_edges_all (a, b, c) htri
  simp only [Bool.and_eq_true] at ht_ok
  rw [he_eq]
  rcases he_tri with h | h | h <;> rw [h]
  · exact hpair_ok a b ht_ok.1.1
  · exact hpair_ok a c ht_ok.1.2
  · exact hpair_ok b c ht_ok.2

/-- Certified open determinant-sign property for $\mathscr{M}$. -/
theorem isStep34Certified_modSteffen :
    IsStep34Certified modSteffenTriangles modSteffenEdges modSteffenPos := by
  have hall : ∀ t ∈ modSteffenCheckTris1 ++ modSteffenCheckTris2,
      ∀ e ∈ modSteffenCheckEdges,
      pairStep34Bool modSteffenBoxLo modSteffenBoxHi t e = true := by
    intro t ht e he
    rw [List.mem_append] at ht
    rcases ht with h1 | h2
    · exact List.all_eq_true.mp (List.all_eq_true.mp modSteffenCheck1_ok t h1) e he
    · exact List.all_eq_true.mp (List.all_eq_true.mp modSteffenCheck2_ok t h2) e he
  constructor
  · intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he z₁ _ z₂ _ he_eq hz12 hdisj
    obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_modSteffenCheckTris_of_mem ht
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_modSteffenCheckEdges_of_mem he
    exact (pairStep34Bool_sound modSteffenPos_mem_box (hall _ ht_mem _ he_mem)).1
      y₁ y₂ y₃ ht_eq hy12 hy13 hy23 z₁ z₂ he_eq hz12 hdisj
  · intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he w _ he_eq hy1w hw_not
    obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_modSteffenCheckTris_of_mem ht
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_modSteffenCheckEdges_of_mem he
    exact (pairStep34Bool_sound modSteffenPos_mem_box (hall _ ht_mem _ he_mem)).2
      y₁ y₂ y₃ w ht_eq hy12 hy13 hy23 he_eq hy1w hw_not

private def pairNoExceptionalBool {n : ℕ} (lo hi : Fin n → Fin 3 → ℤ)
    (t : Fin n × Fin n × Fin n) (e : Fin n × Fin n) : Bool :=
  let (a, b, c) := t
  let (z₁, z₂) := e
  if z₁ != a && z₁ != b && z₁ != c && z₂ != a && z₂ != b && z₂ != c then
    boxSign (sixVolBox lo hi a b c z₁) != 0 &&
    boxSign (sixVolBox lo hi a b c z₂) != 0 &&
    boxSign (sixVolBox lo hi z₁ z₂ a b) != 0 &&
    boxSign (sixVolBox lo hi z₁ z₂ b c) != 0 &&
    boxSign (sixVolBox lo hi z₁ z₂ c a) != 0
  else if (z₁ == a || z₁ == b || z₁ == c) && !(z₂ == a || z₂ == b || z₂ == c) then
    boxSign (sixVolBox lo hi a b c z₂) != 0
  else if (z₂ == a || z₂ == b || z₂ == c) && !(z₁ == a || z₁ == b || z₁ == c) then
    boxSign (sixVolBox lo hi a b c z₁) != 0
  else
    true

private lemma modSteffenNoEx1_ok :
    (modSteffenCheckTris1.all fun t ↦ modSteffenCheckEdges.all fun e ↦
      pairNoExceptionalBool modSteffenBoxLo modSteffenBoxHi t e) = true := by
  decide

private lemma modSteffenNoEx2_ok :
    (modSteffenCheckTris2.all fun t ↦ modSteffenCheckEdges.all fun e ↦
      pairNoExceptionalBool modSteffenBoxLo modSteffenBoxHi t e) = true := by
  decide

/-- For every triangle `t` and edge `e` of $\mathscr{M}$, if `t` and `e` are disjoint then all five
orientation determinants are strictly nonzero, and if `t ∩ e = {y₁}` with `e = {y₁, w}` and
`w ∉ t` then `sixVol` on `(t, w)` is strictly nonzero. -/
theorem modSteffen_no_exceptional_cases :
    (∀ t ∈ modSteffenTriangles, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ e ∈ modSteffenEdges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
        sixVol (modSteffenPos y₁) (modSteffenPos y₂) (modSteffenPos y₃) (modSteffenPos z₁) ≠ 0 ∧
        sixVol (modSteffenPos y₁) (modSteffenPos y₂) (modSteffenPos y₃) (modSteffenPos z₂) ≠ 0 ∧
        sixVol (modSteffenPos z₁) (modSteffenPos z₂) (modSteffenPos y₁) (modSteffenPos y₂) ≠ 0 ∧
        sixVol (modSteffenPos z₁) (modSteffenPos z₂) (modSteffenPos y₂) (modSteffenPos y₃) ≠ 0 ∧
        sixVol (modSteffenPos z₁) (modSteffenPos z₂) (modSteffenPos y₃) (modSteffenPos y₁) ≠ 0) ∧
    (∀ t ∈ modSteffenTriangles, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ e ∈ modSteffenEdges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
        sixVol (modSteffenPos y₁) (modSteffenPos y₂) (modSteffenPos y₃) (modSteffenPos w) ≠ 0) := by
  refine ⟨?_, isStep34Certified_modSteffen.2⟩
  intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he z₁ _ z₂ _ he_eq hz12 hdisj
  obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_modSteffenCheckTris_of_mem ht
  obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_modSteffenCheckEdges_of_mem he
  have hbool : pairNoExceptionalBool modSteffenBoxLo modSteffenBoxHi (a, b, c) (u₁, u₂) = true := by
    rw [List.mem_append] at ht_mem
    rcases ht_mem with h1 | h2
    · exact List.all_eq_true.mp (List.all_eq_true.mp modSteffenNoEx1_ok (a, b, c) h1)
        (u₁, u₂) he_mem
    · exact List.all_eq_true.mp (List.all_eq_true.mp modSteffenNoEx2_ok (a, b, c) h2)
        (u₁, u₂) he_mem
  have hnot : (u₁ != a && u₁ != b && u₁ != c && u₂ != a && u₂ != b && u₂ != c) = true := by
    have hz1 : u₁ ∉ ({a, b, c} : Finset (Fin 9)) := Finset.disjoint_right.mp hdisj (by simp)
    have hz2 : u₂ ∉ ({a, b, c} : Finset (Fin 9)) := Finset.disjoint_right.mp hdisj (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
    simp [hz1.1, hz1.2.1, hz1.2.2, hz2.1, hz2.2.1, hz2.2.2]
  dsimp only [pairNoExceptionalBool] at hbool
  rw [ite_eq_left hnot] at hbool
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbool
  rcases hbool with ⟨⟨⟨⟨hu1, hu2⟩, he1⟩, he2⟩, he3⟩
  have hnz_u1 := ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box hu1
  have hnz_u2 := ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box hu2
  have hnz_e1 := ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box he1
  have hnz_e2 := ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box he2
  have hnz_e3 := ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box he3
  have hz_perm : (z₁ = u₁ ∧ z₂ = u₂) ∨ (z₁ = u₂ ∧ z₂ = u₁) := by
    have hz1m : z₁ = u₁ ∨ z₁ = u₂ := by
      have : z₁ ∈ ({u₁, u₂} : Finset (Fin 9)) := he_eq.symm ▸ by simp
      simpa using this
    have hz2m : z₂ = u₁ ∨ z₂ = u₂ := by
      have : z₂ ∈ ({u₁, u₂} : Finset (Fin 9)) := he_eq.symm ▸ by simp
      simpa using this
    rcases hz1m with rfl | rfl <;> rcases hz2m with rfl | rfl
    · exact absurd rfl hz12
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hz12
  have hd_fun : ∀ u, sixVol (modSteffenPos y₁) (modSteffenPos y₂) (modSteffenPos y₃)
      (modSteffenPos u) ≠ 0 ↔
      sixVol (modSteffenPos a) (modSteffenPos b) (modSteffenPos c) (modSteffenPos u) ≠ 0 := by
    intro u
    rcases sixVol_perm3_sign_eq modSteffenPos hy12 hy13 hy23 ht_eq.symm with hs | hs
    · rw [hs (modSteffenPos u)]
    · rw [hs (modSteffenPos u), neg_ne_zero]
  have he_fun : ∀ p q : Fin 9,
      sixVol (modSteffenPos z₁) (modSteffenPos z₂) (modSteffenPos p) (modSteffenPos q) ≠ 0 ↔
      sixVol (modSteffenPos u₁) (modSteffenPos u₂) (modSteffenPos p) (modSteffenPos q) ≠ 0 := by
    intro p q
    rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hsw : sixVol (modSteffenPos z₁) (modSteffenPos z₂) (modSteffenPos p) (modSteffenPos q) =
          -sixVol (modSteffenPos z₂) (modSteffenPos z₁) (modSteffenPos p) (modSteffenPos q) := by
        rw [sixVol_def, sixVol_def]; ring
      rw [hsw, neg_ne_zero]
  have hy1m : y₁ = a ∨ y₁ = b ∨ y₁ = c := by
    have : y₁ ∈ ({a, b, c} : Finset (Fin 9)) := ht_eq ▸ by simp
    simpa using this
  have hy2m : y₂ = a ∨ y₂ = b ∨ y₂ = c := by
    have : y₂ ∈ ({a, b, c} : Finset (Fin 9)) := ht_eq ▸ by simp
    simpa using this
  have hy3m : y₃ = a ∨ y₃ = b ∨ y₃ = c := by
    have : y₃ ∈ ({a, b, c} : Finset (Fin 9)) := ht_eq ▸ by simp
    simpa using this
  have hpair : ∀ p q : Fin 9, (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
      (p = b ∧ q = c) ∨ (p = c ∧ q = b) ∨ (p = c ∧ q = a) ∨ (p = a ∧ q = c) →
      sixVol (modSteffenPos u₁) (modSteffenPos u₂) (modSteffenPos p) (modSteffenPos q) ≠ 0 := by
    intro p q hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnz_e1
    · rwa [sixVol_swap23, neg_ne_zero]
    · exact hnz_e2
    · rwa [sixVol_swap23, neg_ne_zero]
    · exact hnz_e3
    · rwa [sixVol_swap23, neg_ne_zero]
  have hpair_yz : ∀ {p q : Fin 9}, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) → p ≠ q →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
      (p = b ∧ q = c) ∨ (p = c ∧ q = b) ∨ (p = c ∧ q = a) ∨ (p = a ∧ q = c) := by
    intro p q hp hq hpq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hpq
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd rfl hpq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_fun]; rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnz_u1
    · exact hnz_u2
  · rw [hd_fun]; rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnz_u2
    · exact hnz_u1
  · rw [he_fun]; exact hpair y₁ y₂ (hpair_yz hy1m hy2m hy12)
  · rw [he_fun]; exact hpair y₂ y₃ (hpair_yz hy2m hy3m hy23)
  · rw [he_fun]; exact hpair y₃ y₁ (hpair_yz hy3m hy1m hy13.symm)

private lemma modSteffenEdgeData_sixVol_ok :
    (modSteffenEdgeData.all fun p ↦
      boxSign (sixVolBox modSteffenBoxLo modSteffenBoxHi p.1 p.2.1 p.2.2.1 p.2.2.2) != 0) =
      true := by
  decide

/-- Every triangular face of $\mathscr{M}$ has affinely independent vertices in $\mathbb{R}^3$. -/
theorem affineIndependent_face_modSteffen :
    ∀ t ∈ modSteffenTriangles, AffineIndependent ℝ (fun v : t ↦ modSteffenPos v.1) := by
  intro t ht
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, ht_eq⟩ :=
    Finset.card_eq_three.mp (card_eq_three_of_mem_modSteffenTriangles ht)
  have he : ({y₁, y₂} : Finset (Fin 9)) ∈ modSteffenEdges :=
    mem_edgesOfTriangles_iff.mpr
      ⟨Finset.card_pair hy12, t, ht, by rw [ht_eq]; intro z hz; simp at hz ⊢; tauto⟩
  obtain ⟨a, b, c, d, habcd, he_eq⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges he
  have hspec := modSteffenEdgeData_spec habcd
  have hnz : sixVol (modSteffenPos a) (modSteffenPos b) (modSteffenPos c) (modSteffenPos d) ≠ 0 :=
    ne_zero_of_boxSign_ne_zero modSteffenPos_mem_box (by
      simpa using List.all_eq_true.mp modSteffenEdgeData_sixVol_ok (a, b, c, d) habcd)
  have h4 : AffineIndependent ℝ
      ![modSteffenPos a, modSteffenPos b, modSteffenPos c, modSteffenPos d] :=
    (sixVol_ne_zero_iff_affineIndependent _ _ _ _).mp hnz
  have hmem_t : t = {a, b, c} ∨ t = {a, b, d} :=
    hspec.2.2.2.2.2.2 t ht (by rw [← he_eq, ht_eq]; intro z hz; simp at hz ⊢; tauto)
  have haff3 : AffineIndependent ℝ ![modSteffenPos y₁, modSteffenPos y₂, modSteffenPos y₃] := by
    rcases hmem_t with htc | htd
    · have h4' : AffineIndependent ℝ ![modSteffenPos a, modSteffenPos b, modSteffenPos c] := by
        let f : Fin 3 ↪ Fin 4 :=
          ⟨Fin.castSucc, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
        have hc : (![modSteffenPos a, modSteffenPos b, modSteffenPos c, modSteffenPos d] ∘ f) =
            ![modSteffenPos a, modSteffenPos b, modSteffenPos c] := by
          ext i j; fin_cases i <;> rfl
        rw [← hc]; exact h4.comp_embedding f
      exact affineIndependent_triple_of_perm hy12 hy13 hy23 (ht_eq.symm.trans htc) h4'
    · have h4' : AffineIndependent ℝ ![modSteffenPos a, modSteffenPos b, modSteffenPos d] := by
        let f : Fin 3 ↪ Fin 4 :=
          ⟨fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 3,
            fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        have hc : (![modSteffenPos a, modSteffenPos b, modSteffenPos c, modSteffenPos d] ∘ f) =
            ![modSteffenPos a, modSteffenPos b, modSteffenPos d] := by
          ext i j; fin_cases i <;> rfl
        rw [← hc]; exact h4.comp_embedding f
      exact affineIndependent_triple_of_perm hy12 hy13 hy23 (ht_eq.symm.trans htd) h4'
  exact (affineIndependent_finset_of_triple hy12 hy13 hy23 ht_eq).mpr haff3

/-- The realized modified Steffen polyhedron $\mathscr{M}$ has no self-intersections. -/
theorem hasNoSelfIntersections_modSteffen :
    HasNoSelfIntersections modSteffenComplex modSteffenPos :=
  hasNoSelfIntersections_of_isStep34Certified
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_modSteffenTriangles ht)
    affineIndependent_face_modSteffen
    (modSteffenEdges_def ▸ isStep34Certified_modSteffen)

/-- The realized modified Steffen polyhedron $\mathscr{M}$ is homeomorphic to the unit sphere
$\mathbb{S}^2 \subseteq \mathbb{R}^3$. -/
theorem nonempty_homeomorph_sphere_modSteffen :
    Nonempty (polyhedronSet modSteffenComplex modSteffenPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_sphere_of_isCombinatorialSphere
    isCombinatorialSphere_modSteffenComplex hasNoSelfIntersections_modSteffen

/-- Every sufficiently small perturbation of `modSteffenPos` yields a polyhedron without
self-intersections. -/
theorem eventually_hasNoSelfIntersections_modSteffen :
    ∀ᶠ q in nhds modSteffenPos, HasNoSelfIntersections modSteffenComplex q :=
  eventually_hasNoSelfIntersections
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_modSteffenTriangles ht)
    affineIndependent_face_modSteffen
    (modSteffenEdges_def ▸ isStep34Certified_modSteffen)

end EmbeddednessM

/-! ### 3. Embeddedness, Open Stability, and Erratum Witness of $\mathscr{P}$ -/

section EmbeddednessP

private def polyPOrbitCheckTris : List (Fin 26 × Fin 26 × Fin 26) :=
  [(0, 1, 5), (0, 2, 6), (0, 5, 6), (1, 4, 5), (1, 4, 7), (4, 5, 6)]

private def polyPCheckEdges1 : List (Fin 26 × Fin 26) :=
  (polyPEdgeData.take 36).map (fun p ↦ (p.1, p.2.1))

private def polyPCheckEdges2 : List (Fin 26 × Fin 26) :=
  (polyPEdgeData.drop 36).map (fun p ↦ (p.1, p.2.1))

private lemma polyPOrbitCheck1_ok :
    (polyPOrbitCheckTris.all fun t ↦ polyPCheckEdges1.all fun e ↦
      pairStep34Bool polyPBoxLo polyPBoxHi t e) = true := by
  decide

private lemma polyPOrbitCheck2_ok :
    (polyPOrbitCheckTris.all fun t ↦ polyPCheckEdges2.all fun e ↦
      pairStep34Bool polyPBoxLo polyPBoxHi t e) = true := by
  decide

private lemma mem_polyPOrbitCheckTris_of_mem {r : Finset (Fin 26)} (hr : r ∈ polyPOrbitFaceReps) :
    ∃ x ∈ polyPOrbitCheckTris, r = {x.1, x.2.1, x.2.2} := by
  rw [polyPOrbitFaceReps_def] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 1, 5), by decide, rfl⟩
  · exact ⟨(0, 2, 6), by decide, rfl⟩
  · exact ⟨(0, 5, 6), by decide, rfl⟩
  · exact ⟨(1, 4, 5), by decide, rfl⟩
  · exact ⟨(1, 4, 7), by decide, rfl⟩
  · exact ⟨(4, 5, 6), by decide, rfl⟩

private lemma polyPOrbitRep_certified :
    IsStep34Certified polyPOrbitFaceReps polyPEdges polyPPos := by
  have hall : ∀ t ∈ polyPOrbitCheckTris, ∀ e ∈ polyPCheckEdges1 ++ polyPCheckEdges2,
      pairStep34Bool polyPBoxLo polyPBoxHi t e = true := by
    intro t ht e he
    rw [List.mem_append] at he
    rcases he with h1 | h2
    · exact List.all_eq_true.mp (List.all_eq_true.mp polyPOrbitCheck1_ok t ht) e h1
    · exact List.all_eq_true.mp (List.all_eq_true.mp polyPOrbitCheck2_ok t ht) e h2
  have hed : ∀ e ∈ polyPEdges, ∃ x ∈ polyPCheckEdges1 ++ polyPCheckEdges2, e = {x.1, x.2} := by
    intro e he
    obtain ⟨a, b, c, d, habcd, rfl⟩ := exists_mem_polyPEdgeData_of_mem_polyPEdges he
    refine ⟨(a, b), ?_, rfl⟩
    have hsplit : polyPEdgeData = polyPEdgeData.take 36 ++ polyPEdgeData.drop 36 :=
      (List.take_append_drop 36 polyPEdgeData).symm
    rw [hsplit, List.mem_append] at habcd
    rcases habcd with h1 | h2
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, b, c, d), h1, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, c, d), h2, rfl⟩)
  constructor
  · intro r hr y₁ _ y₂ _ y₃ _ hr_eq hy12 hy13 hy23 e he z₁ _ z₂ _ he_eq hz12 hdisj
    obtain ⟨⟨a, b, c⟩, hr_mem, rfl⟩ := mem_polyPOrbitCheckTris_of_mem hr
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := hed e he
    exact (pairStep34Bool_sound polyPPos_mem_box (hall _ hr_mem _ he_mem)).1
      y₁ y₂ y₃ hr_eq hy12 hy13 hy23 z₁ z₂ he_eq hz12 hdisj
  · intro r hr y₁ _ y₂ _ y₃ _ hr_eq hy12 hy13 hy23 e he w _ he_eq hy1w hw_not
    obtain ⟨⟨a, b, c⟩, hr_mem, rfl⟩ := mem_polyPOrbitCheckTris_of_mem hr
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := hed e he
    exact (pairStep34Bool_sound polyPPos_mem_box (hall _ hr_mem _ he_mem)).2
      y₁ y₂ y₃ w hr_eq hy12 hy13 hy23 he_eq hy1w hw_not

private lemma polyPPos_rotK_iterate (k : ℕ) (v : Fin 26) :
    polyPPos ((rotKIdx^[k]) v) = (rotK^[k]) (polyPPos v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, rotK_polyPPos]

private lemma sixVol_rotK_iterate (k : ℕ) (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)) :
    sixVol ((rotK^[k]) x₀) ((rotK^[k]) x₁) ((rotK^[k]) x₂) ((rotK^[k]) x₃) =
      sixVol x₀ x₁ x₂ x₃ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', sixVol_rotK, ih]

private lemma rotKIdx_iterate_symm_cancel (k : ℕ) (x : Fin 26) :
    (rotKIdx^[k]) ((rotKIdx.symm^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]

private lemma rotKIdx_symm_iterate_cancel (k : ℕ) (x : Fin 26) :
    (rotKIdx.symm^[k]) ((rotKIdx^[k]) x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]

private lemma mem_polyPEdges_image_rotKIdx_symm {e : Finset (Fin 26)} (he : e ∈ polyPEdges) :
    e.image rotKIdx.symm ∈ polyPEdges := by
  rw [polyPEdges_def, mem_edgesOfTriangles_iff] at he ⊢
  obtain ⟨hcard, t, ht, hsub⟩ := he
  refine ⟨?_, t.image rotKIdx.symm, ?_, Finset.image_subset_image hsub⟩
  · rwa [Finset.card_image_of_injective _ rotKIdx.symm.injective]
  · have h3 : t.image rotKIdx.symm = ((t.image rotKIdx).image rotKIdx).image rotKIdx := by
      ext z
      simp only [Finset.mem_image, rotKIdx_symm_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨rotKIdx (rotKIdx x), ⟨rotKIdx x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [h3]
    exact mem_polyPTriangles_image_rotKIdx
      (mem_polyPTriangles_image_rotKIdx (mem_polyPTriangles_image_rotKIdx ht))

private lemma mem_polyPEdges_image_rotKIdx_iterate_symm (k : ℕ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges) :
    e.image (rotKIdx.symm^[k]) ∈ polyPEdges := by
  induction k generalizing e with
  | zero => simpa using he
  | succ k ih =>
    have himg :
        e.image (rotKIdx.symm^[k + 1]) = (e.image rotKIdx.symm).image (rotKIdx.symm^[k]) := by
      ext z
      simp only [Finset.mem_image, Function.iterate_succ_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨rotKIdx.symm x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg]
    exact ih (mem_polyPEdges_image_rotKIdx_symm he)

private lemma mem_polyPEdges_image_rotL_rotK_iterate_symm (k : ℕ) {e : Finset (Fin 26)}
    (he : e ∈ polyPEdges) :
    e.image (fun x ↦ (rotKIdx.symm^[k]) (rotLIdx x)) ∈ polyPEdges := by
  have h1 : e.image rotLIdx ∈ polyPEdges := mem_polyPEdges_image_rotLIdx he
  have h2 : (e.image rotLIdx).image (rotKIdx.symm^[k]) ∈ polyPEdges :=
    mem_polyPEdges_image_rotKIdx_iterate_symm k h1
  have himg : (e.image rotLIdx).image (rotKIdx.symm^[k]) =
      e.image (fun x ↦ (rotKIdx.symm^[k]) (rotLIdx x)) := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨rotLIdx x, ⟨x, hx, rfl⟩, rfl⟩
  rwa [← himg]

private lemma disjoint_image_of_injective_aux {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
  obtain ⟨b, hb, hfab⟩ := Finset.mem_image.mp hyt
  exact Finset.disjoint_left.mp h ha (hf hfab ▸ hb)

/-- Certified open determinant-sign property for $\mathscr{P}$, proved via $D_4$-orbit reduction to
the $6$ representative triangles `polyPOrbitFaceReps`. -/
theorem isStep34Certified_polyP :
    IsStep34Certified polyPTriangles polyPEdges polyPPos := by
  constructor
  · intro t ht y₁ hy₁ y₂ hy₂ y₃ hy₃ ht_eq hy12 hy13 hy23 e he z₁ hz₁ z₂ hz₂ he_eq hz12 hdisj
    obtain ⟨r, hr, k, rfl | htk⟩ := mem_polyPTriangles_iff_orbit.mp ht
    · let inv : Fin 26 ≃ Fin 26 :=
        { toFun := rotKIdx.symm^[k.1]
          invFun := rotKIdx^[k.1]
          left_inv := fun x ↦ rotKIdx_iterate_symm_cancel k.1 x
          right_inv := fun x ↦ rotKIdx_symm_iterate_cancel k.1 x }
      have hrinv : (r.image (rotKIdx^[k.1])).image inv = r := by
        ext x
        simp only [Finset.mem_image, inv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [rotKIdx_symm_iterate_cancel]
        · intro hx
          exact ⟨(rotKIdx^[k.1]) x, ⟨x, hx, rfl⟩, rotKIdx_symm_iterate_cancel k.1 x⟩
      have heinv : e.image inv ∈ polyPEdges := mem_polyPEdges_image_rotKIdx_iterate_symm k.1 he
      have hdisj' : Disjoint r (e.image inv) := by
        rw [← hrinv]
        exact disjoint_image_of_injective_aux inv.injective hdisj
      have hrep := polyPOrbitRep_certified.1 r hr (inv y₁) (hrinv ▸ Finset.mem_image_of_mem _ hy₁)
        (inv y₂) (hrinv ▸ Finset.mem_image_of_mem _ hy₂)
        (inv y₃) (hrinv ▸ Finset.mem_image_of_mem _ hy₃)
        (by rw [← hrinv, ht_eq]; ext; simp) (inv.injective.ne hy12) (inv.injective.ne hy13)
        (inv.injective.ne hy23) (e.image inv) heinv (inv z₁) (Finset.mem_image_of_mem _ hz₁)
        (inv z₂) (Finset.mem_image_of_mem _ hz₂) (by rw [he_eq]; ext; simp)
        (inv.injective.ne hz12) hdisj'
      have hvol : ∀ a b c d : Fin 26,
          sixVol (polyPPos (inv a)) (polyPPos (inv b)) (polyPPos (inv c)) (polyPPos (inv d)) =
          sixVol (polyPPos a) (polyPPos b) (polyPPos c) (polyPPos d) := by
        intro a b c d
        have ha : polyPPos a = (rotK^[k.1]) (polyPPos (inv a)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hb : polyPPos b = (rotK^[k.1]) (polyPPos (inv b)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hc : polyPPos c = (rotK^[k.1]) (polyPPos (inv c)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hd : polyPPos d = (rotK^[k.1]) (polyPPos (inv d)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        conv_rhs => rw [ha, hb, hc, hd, sixVol_rotK_iterate]
      simpa only [hvol] using hrep
    · let inv : Fin 26 ≃ Fin 26 :=
        { toFun := fun x ↦ (rotKIdx.symm^[k.1]) (rotLIdx x)
          invFun := fun x ↦ rotLIdx ((rotKIdx^[k.1]) x)
          left_inv := fun x ↦ by
            simp only; rw [rotKIdx_iterate_symm_cancel, rotLIdx_apply_self]
          right_inv := fun x ↦ by
            simp only; rw [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel] }
      have hrinv : ((r.image (rotKIdx^[k.1])).image rotLIdx).image inv = r := by
        ext x
        simp only [Finset.mem_image, inv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          rwa [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel]
        · intro hx
          refine ⟨rotLIdx ((rotKIdx^[k.1]) x), ⟨(rotKIdx^[k.1]) x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
          rw [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel]
      have htk' : t.image inv = r := by rw [htk]; exact hrinv
      have heinv : e.image inv ∈ polyPEdges :=
        mem_polyPEdges_image_rotL_rotK_iterate_symm k.1 he
      have hdisj' : Disjoint r (e.image inv) := by
        rw [← htk']
        exact disjoint_image_of_injective_aux inv.injective hdisj
      have hrep := polyPOrbitRep_certified.1 r hr (inv y₁) (htk' ▸ Finset.mem_image_of_mem _ hy₁)
        (inv y₂) (htk' ▸ Finset.mem_image_of_mem _ hy₂)
        (inv y₃) (htk' ▸ Finset.mem_image_of_mem _ hy₃)
        (by rw [← htk', ht_eq]; ext; simp) (inv.injective.ne hy12) (inv.injective.ne hy13)
        (inv.injective.ne hy23) (e.image inv) heinv (inv z₁) (Finset.mem_image_of_mem _ hz₁)
        (inv z₂) (Finset.mem_image_of_mem _ hz₂) (by rw [he_eq]; ext; simp)
        (inv.injective.ne hz12) hdisj'
      have hvol : ∀ a b c d : Fin 26,
          sixVol (polyPPos (inv a)) (polyPPos (inv b)) (polyPPos (inv c)) (polyPPos (inv d)) =
          sixVol (polyPPos a) (polyPPos b) (polyPPos c) (polyPPos d) := by
        intro a b c d
        have ha : polyPPos a = rotL ((rotK^[k.1]) (polyPPos (inv a))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hb : polyPPos b = rotL ((rotK^[k.1]) (polyPPos (inv b))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hc : polyPPos c = rotL ((rotK^[k.1]) (polyPPos (inv c))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hd : polyPPos d = rotL ((rotK^[k.1]) (polyPPos (inv d))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        conv_rhs => rw [ha, hb, hc, hd, sixVol_rotL, sixVol_rotK_iterate]
      simpa only [hvol] using hrep
  · intro t ht y₁ hy₁ y₂ hy₂ y₃ hy₃ ht_eq hy12 hy13 hy23 e he w hw he_eq hy1w hw_not
    obtain ⟨r, hr, k, htk | htk⟩ := mem_polyPTriangles_iff_orbit.mp ht
    · let inv : Fin 26 ≃ Fin 26 :=
        { toFun := rotKIdx.symm^[k.1]
          invFun := rotKIdx^[k.1]
          left_inv := fun x ↦ rotKIdx_iterate_symm_cancel k.1 x
          right_inv := fun x ↦ rotKIdx_symm_iterate_cancel k.1 x }
      have hrinv : t.image inv = r := by
        rw [htk]
        ext x
        simp only [Finset.mem_image, inv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [rotKIdx_symm_iterate_cancel]
        · intro hx
          exact ⟨(rotKIdx^[k.1]) x, ⟨x, hx, rfl⟩, rotKIdx_symm_iterate_cancel k.1 x⟩
      have heinv : e.image inv ∈ polyPEdges := mem_polyPEdges_image_rotKIdx_iterate_symm k.1 he
      have hw_not' : inv w ∉ r := by
        rw [← hrinv]
        intro hmem
        obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hmem
        exact hw_not (inv.injective huw ▸ hu)
      have hrep := polyPOrbitRep_certified.2 r hr (inv y₁) (hrinv ▸ Finset.mem_image_of_mem _ hy₁)
        (inv y₂) (hrinv ▸ Finset.mem_image_of_mem _ hy₂)
        (inv y₃) (hrinv ▸ Finset.mem_image_of_mem _ hy₃)
        (by rw [← hrinv, ht_eq]; ext; simp) (inv.injective.ne hy12) (inv.injective.ne hy13)
        (inv.injective.ne hy23) (e.image inv) heinv (inv w) (Finset.mem_image_of_mem _ hw)
        (by rw [he_eq]; ext; simp) (inv.injective.ne hy1w) hw_not'
      have hvol : sixVol (polyPPos (inv y₁)) (polyPPos (inv y₂)) (polyPPos (inv y₃))
          (polyPPos (inv w)) =
          sixVol (polyPPos y₁) (polyPPos y₂) (polyPPos y₃) (polyPPos w) := by
        have ha : polyPPos y₁ = (rotK^[k.1]) (polyPPos (inv y₁)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hb : polyPPos y₂ = (rotK^[k.1]) (polyPPos (inv y₂)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hc : polyPPos y₃ = (rotK^[k.1]) (polyPPos (inv y₃)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hd : polyPPos w = (rotK^[k.1]) (polyPPos (inv w)) := by
          rw [← polyPPos_rotK_iterate]; simp [inv, rotKIdx_iterate_symm_cancel]
        conv_rhs => rw [ha, hb, hc, hd, sixVol_rotK_iterate]
      rwa [← hvol]
    · let inv : Fin 26 ≃ Fin 26 :=
        { toFun := fun x ↦ (rotKIdx.symm^[k.1]) (rotLIdx x)
          invFun := fun x ↦ rotLIdx ((rotKIdx^[k.1]) x)
          left_inv := fun x ↦ by
            simp only; rw [rotKIdx_iterate_symm_cancel, rotLIdx_apply_self]
          right_inv := fun x ↦ by
            simp only; rw [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel] }
      have hrinv : t.image inv = r := by
        rw [htk]
        ext x
        simp only [Finset.mem_image, inv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          rwa [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel]
        · intro hx
          refine ⟨rotLIdx ((rotKIdx^[k.1]) x), ⟨(rotKIdx^[k.1]) x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
          rw [rotLIdx_apply_self, rotKIdx_symm_iterate_cancel]
      have heinv : e.image inv ∈ polyPEdges :=
        mem_polyPEdges_image_rotL_rotK_iterate_symm k.1 he
      have hw_not' : inv w ∉ r := by
        rw [← hrinv]
        intro hmem
        obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hmem
        exact hw_not (inv.injective huw ▸ hu)
      have hrep := polyPOrbitRep_certified.2 r hr (inv y₁) (hrinv ▸ Finset.mem_image_of_mem _ hy₁)
        (inv y₂) (hrinv ▸ Finset.mem_image_of_mem _ hy₂)
        (inv y₃) (hrinv ▸ Finset.mem_image_of_mem _ hy₃)
        (by rw [← hrinv, ht_eq]; ext; simp) (inv.injective.ne hy12) (inv.injective.ne hy13)
        (inv.injective.ne hy23) (e.image inv) heinv (inv w) (Finset.mem_image_of_mem _ hw)
        (by rw [he_eq]; ext; simp) (inv.injective.ne hy1w) hw_not'
      have hvol : sixVol (polyPPos (inv y₁)) (polyPPos (inv y₂)) (polyPPos (inv y₃))
          (polyPPos (inv w)) =
          sixVol (polyPPos y₁) (polyPPos y₂) (polyPPos y₃) (polyPPos w) := by
        have ha : polyPPos y₁ = rotL ((rotK^[k.1]) (polyPPos (inv y₁))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hb : polyPPos y₂ = rotL ((rotK^[k.1]) (polyPPos (inv y₂))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hc : polyPPos y₃ = rotL ((rotK^[k.1]) (polyPPos (inv y₃))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        have hd : polyPPos w = rotL ((rotK^[k.1]) (polyPPos (inv w))) := by
          rw [← polyPPos_rotK_iterate, rotL_polyPPos]; simp [inv, rotKIdx_iterate_symm_cancel]
        conv_rhs => rw [ha, hb, hc, hd, sixVol_rotL, sixVol_rotK_iterate]
      rwa [← hvol]

private lemma polyPEdgeData1_sixVol_ok :
    ((polyPEdgeData.take 36).all fun p ↦
      boxSign (sixVolBox polyPBoxLo polyPBoxHi p.1 p.2.1 p.2.2.1 p.2.2.2) != 0) = true := by
  decide

private lemma polyPEdgeData2_sixVol_ok :
    ((polyPEdgeData.drop 36).all fun p ↦
      boxSign (sixVolBox polyPBoxLo polyPBoxHi p.1 p.2.1 p.2.2.1 p.2.2.2) != 0) = true := by
  decide

/-- For every edge `{a, b}` of $\mathscr{P}$ with adjacent faces `{a, b, c}` and `{a, b, d}`,
the four vertices `a, b, c, d` have nonzero `sixVol` (non-coplanar dihedral angle). -/
theorem sixVol_adj_faces_polyP_ne_zero {a b c d : Fin 26}
    (h : (a, b, c, d) ∈ polyPEdgeData) :
    sixVol (polyPPos a) (polyPPos b) (polyPPos c) (polyPPos d) ≠ 0 := by
  have hsplit : polyPEdgeData = polyPEdgeData.take 36 ++ polyPEdgeData.drop 36 :=
    (List.take_append_drop 36 polyPEdgeData).symm
  rw [hsplit, List.mem_append] at h
  refine ne_zero_of_boxSign_ne_zero polyPPos_mem_box ?_
  rcases h with h1 | h2
  · simpa using List.all_eq_true.mp polyPEdgeData1_sixVol_ok (a, b, c, d) h1
  · simpa using List.all_eq_true.mp polyPEdgeData2_sixVol_ok (a, b, c, d) h2

/-- Every triangular face of $\mathscr{P}$ has affinely independent vertices in $\mathbb{R}^3$. -/
theorem affineIndependent_face_polyP :
    ∀ t ∈ polyPTriangles, AffineIndependent ℝ (fun v : t ↦ polyPPos v.1) := by
  intro t ht
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, ht_eq⟩ :=
    Finset.card_eq_three.mp (card_eq_three_of_mem_polyPTriangles ht)
  have he : ({y₁, y₂} : Finset (Fin 26)) ∈ polyPEdges :=
    mem_edgesOfTriangles_iff.mpr
      ⟨Finset.card_pair hy12, t, ht, by rw [ht_eq]; intro z hz; simp at hz ⊢; tauto⟩
  obtain ⟨a, b, c, d, habcd, he_eq⟩ := exists_mem_polyPEdgeData_of_mem_polyPEdges he
  have hspec := polyPEdgeData_spec habcd
  have hnz : sixVol (polyPPos a) (polyPPos b) (polyPPos c) (polyPPos d) ≠ 0 :=
    sixVol_adj_faces_polyP_ne_zero habcd
  have h4 : AffineIndependent ℝ ![polyPPos a, polyPPos b, polyPPos c, polyPPos d] :=
    (sixVol_ne_zero_iff_affineIndependent _ _ _ _).mp hnz
  have hmem_t : t = {a, b, c} ∨ t = {a, b, d} := by
    have ht1 : ({a, b} : Finset (Fin 26)) ⊆ t := by
      intro z hz
      have hz' : z ∈ ({y₁, y₂} : Finset (Fin 26)) := by rwa [he_eq]
      rw [ht_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    exact hspec.2.2.2.2.2.2 t ht ht1
  have haff3 : AffineIndependent ℝ ![polyPPos y₁, polyPPos y₂, polyPPos y₃] := by
    rcases hmem_t with htc | htd
    · have h4' : AffineIndependent ℝ ![polyPPos a, polyPPos b, polyPPos c] := by
        let f : Fin 3 ↪ Fin 4 :=
          ⟨Fin.castSucc, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
        have hc : (![polyPPos a, polyPPos b, polyPPos c, polyPPos d] ∘ f) =
            ![polyPPos a, polyPPos b, polyPPos c] := by
          ext i j; fin_cases i <;> rfl
        rw [← hc]; exact h4.comp_embedding f
      exact affineIndependent_triple_of_perm hy12 hy13 hy23 (ht_eq.symm.trans htc) h4'
    · have h4' : AffineIndependent ℝ ![polyPPos a, polyPPos b, polyPPos d] := by
        let f : Fin 3 ↪ Fin 4 :=
          ⟨fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | _ => 3,
            fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        have hc : (![polyPPos a, polyPPos b, polyPPos c, polyPPos d] ∘ f) =
            ![polyPPos a, polyPPos b, polyPPos d] := by
          ext i j; fin_cases i <;> rfl
        rw [← hc]; exact h4.comp_embedding f
      exact affineIndependent_triple_of_perm hy12 hy13 hy23 (ht_eq.symm.trans htd) h4'
  exact (affineIndependent_finset_of_triple hy12 hy13 hy23 ht_eq).mpr haff3

/-- The realized polyhedron $\mathscr{P}$ has no self-intersections. -/
theorem hasNoSelfIntersections_polyP :
    HasNoSelfIntersections polyPComplex polyPPos :=
  hasNoSelfIntersections_of_isStep34Certified
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_polyPTriangles ht)
    affineIndependent_face_polyP
    (polyPEdges_def ▸ isStep34Certified_polyP)

/-- The realized polyhedron $\mathscr{P}$ is homeomorphic to the unit sphere
$\mathbb{S}^2 \subseteq \mathbb{R}^3$. -/
theorem nonempty_homeomorph_sphere_polyP :
    Nonempty (polyhedronSet polyPComplex polyPPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_sphere_of_isCombinatorialSphere
    isCombinatorialSphere_polyPComplex hasNoSelfIntersections_polyP

/-- Every sufficiently small perturbation of `polyPPos` yields a polyhedron without
self-intersections. -/
theorem eventually_hasNoSelfIntersections_polyP :
    ∀ᶠ q in nhds polyPPos, HasNoSelfIntersections polyPComplex q :=
  eventually_hasNoSelfIntersections
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_polyPTriangles ht)
    affineIndependent_face_polyP
    (polyPEdges_def ▸ isStep34Certified_polyP)

/-- Coplanarity witness on $\mathscr{P}$: for the non-incident face $T_2 C_2 A_2$ (`{1, 4, 5}`)
and edge $T'_2 C'_2$ (`{9, 10}`) of $\mathscr{P}$, the two face-plane orientation determinants are
nonzero with opposite signs, all four vertices $T'_2, C'_2, T_2, C_2$ lie in the plane $z = 0$ so
`sixVol (polyPPos 9) (polyPPos 10) (polyPPos 1) (polyPPos 4) = 0`, and the remaining two cyclic
edge-vs-triangle-edge determinants have strictly opposite signs and certify disjointness. -/
theorem polyP_step3_coplanar_det_zero_witness :
    ({1, 4, 5} : Finset (Fin 26)) ∈ polyPTriangles ∧
    ({9, 10} : Finset (Fin 26)) ∈ polyPEdges ∧
    Disjoint ({1, 4, 5} : Finset (Fin 26)) {9, 10} ∧
    sixVol (polyPPos 1) (polyPPos 4) (polyPPos 5) (polyPPos 9) *
      sixVol (polyPPos 1) (polyPPos 4) (polyPPos 5) (polyPPos 10) < 0 ∧
    sixVol (polyPPos 9) (polyPPos 10) (polyPPos 1) (polyPPos 4) = 0 ∧
    sixVol (polyPPos 9) (polyPPos 10) (polyPPos 4) (polyPPos 5) *
      sixVol (polyPPos 9) (polyPPos 10) (polyPPos 5) (polyPPos 1) < 0 ∧
    convexHull ℝ (polyPPos '' ({1, 4, 5} : Set (Fin 26))) ∩
      convexHull ℝ (polyPPos '' ({9, 10} : Set (Fin 26))) = ∅ := by
  have h145 : ({1, 4, 5} : Finset (Fin 26)) ∈ polyPTriangles := by
    rw [polyPTriangles_def]
    simp
  have h910 : ({9, 10} : Finset (Fin 26)) ∈ polyPEdges := by
    rw [polyPEdges_def, mem_edgesOfTriangles_iff]
    refine ⟨by decide, {9, 10, 11}, ?_, by intro z hz; simp at hz ⊢; tauto⟩
    rw [polyPTriangles_def]
    simp
  have hdisj : Disjoint ({1, 4, 5} : Finset (Fin 26)) {9, 10} := by decide
  have heq3 : sixVol (polyPPos 1) (polyPPos 4) (polyPPos 5) (polyPPos 9) *
      sixVol (polyPPos 1) (polyPPos 4) (polyPPos 5) (polyPPos 10) < 0 := by
    have hneg3 : boxSign (sixVolBox polyPBoxLo polyPBoxHi 1 4 5 9) *
        boxSign (sixVolBox polyPBoxLo polyPBoxHi 1 4 5 10) < 0 := by decide
    exact mul_neg_of_boxSign_mul_neg polyPPos_mem_box hneg3
  have hz1 : polyPPos 1 2 = 0 := by simp
  have hz4 : polyPPos 4 2 = 0 := by simp
  have hz9 : polyPPos 9 2 = 0 := by simp
  have hz10 : polyPPos 10 2 = 0 := by simp
  have hzero : sixVol (polyPPos 9) (polyPPos 10) (polyPPos 1) (polyPPos 4) = 0 := by
    rw [sixVol_def, hz1, hz4, hz9, hz10]
    ring
  have hopp : sixVol (polyPPos 9) (polyPPos 10) (polyPPos 4) (polyPPos 5) *
      sixVol (polyPPos 9) (polyPPos 10) (polyPPos 5) (polyPPos 1) < 0 := by
    have hneg : boxSign (sixVolBox polyPBoxLo polyPBoxHi 9 10 4 5) *
        boxSign (sixVolBox polyPBoxLo polyPBoxHi 9 10 5 1) < 0 := by decide
    exact mul_neg_of_boxSign_mul_neg polyPPos_mem_box hneg
  have hempty : convexHull ℝ (polyPPos '' ({1, 4, 5} : Set (Fin 26))) ∩
      convexHull ℝ (polyPPos '' ({9, 10} : Set (Fin 26))) = ∅ := by
    have him1 : polyPPos '' ({1, 4, 5} : Set (Fin 26)) =
        ({polyPPos 1, polyPPos 4, polyPPos 5} : Set (EuclideanSpace ℝ (Fin 3))) := by simp
    have him2 : polyPPos '' ({9, 10} : Set (Fin 26)) =
        ({polyPPos 9, polyPPos 10} : Set (EuclideanSpace ℝ (Fin 3))) := by simp
    rw [him1, him2]
    exact disjoint_convexHull_of_sixVol_opp_sign (Or.inr (Or.inl hopp))
  exact ⟨h145, h910, hdisj, heq3, hzero, hopp, hempty⟩

end EmbeddednessP

end FlexibleDihedralAngles
