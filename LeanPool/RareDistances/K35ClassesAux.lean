/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.K35Gram
public import LeanPool.RareDistances.Plane
public import LeanPool.RareDistances.Counting

/-!
Lemma 2.1 for `K_{3,5}` configurations (`classes35`), part 1: for fixed lengths `ℓ`
there are at most `42` *normalised* configurations (`ncard_normSet`).

A configuration `(p, q)` (three distinct points `p`, five points `q`, no three of the `q`'s
collinear) is normalised if `p 0 = 0` and `p 1` is a positive real number. Write
`p 1 = x₁`, `p 2 = (c, d)`, `q k = (a k, b k)`.

* Case N (`d ≠ 0`, `NormN`). The Gram matrix `(x₁², x₁ c, c² + d²)` of `(p 1, p 2)` lies in
  the set of `K35Gram.gram_finite`, which has at most five elements, and the configuration is
  determined by its Gram matrix and the sign of `d`: at most `10` configurations.
* Case C (`d = 0`, `NormC`). The lengths determine `x₁`, `c` and the `a k`, and `b k` up to
  sign: at most `2⁵ = 32` configurations.

Everything is done in real coordinates.
-/

@[expose] public section

open Finset

namespace RareDistances.K35Classes

open scoped Classical in
/-- The normalised configurations with lengths `ℓ`: `p 0 = 0`, `p 1` is a positive real
number, the `p`'s are distinct, no three `q`'s are collinear, and `|p i - q k| = ℓ (i, k)`. -/
def NormSet (ℓ : Fin 3 × Fin 5 → ℝ) : Set ((Fin 3 → ℂ) × (Fin 5 → ℂ)) :=
  {G | G.1 0 = 0 ∧ (G.1 1).im = 0 ∧ 0 < (G.1 1).re ∧ Function.Injective G.1 ∧
    (∀ i j k : Fin 5, i < j → j < k → cross (G.2 j - G.2 i) (G.2 k - G.2 i) ≠ 0) ∧
    ∀ i k, dist (G.1 i) (G.2 k) = ℓ (i, k)}

open scoped Classical in
/-- Case N: the `p`'s are not collinear. -/
def NormN (ℓ : Fin 3 × Fin 5 → ℝ) : Set ((Fin 3 → ℂ) × (Fin 5 → ℂ)) :=
  {G | G ∈ NormSet ℓ ∧ (G.1 2).im ≠ 0}

open scoped Classical in
/-- Case C: the `p`'s are collinear. -/
def NormC (ℓ : Fin 3 × Fin 5 → ℝ) : Set ((Fin 3 → ℂ) × (Fin 5 → ℂ)) :=
  {G | G ∈ NormSet ℓ ∧ (G.1 2).im = 0}

open scoped Classical in
/-- A set that is mapped injectively into a finset `U` is finite with at most `#U`
elements. -/
theorem finite_ncard_of_injOn {α β : Type*} {T : Set α} (f : α → β) (U : Finset β)
    (hmap : ∀ x ∈ T, f x ∈ U) (hinj : Set.InjOn f T) : T.Finite ∧ T.ncard ≤ #U := by
  have hmap' : ∀ x ∈ T, f x ∈ (↑U : Set β) := fun x hx => mem_coe.2 (hmap x hx)
  have hfin : T.Finite := Set.Finite.of_injOn hmap' hinj U.finite_toSet
  exact ⟨hfin, (Set.ncard_le_ncard_of_injOn _ hmap' hinj U.finite_toSet).trans_eq
    (Set.ncard_coe_finset U)⟩

/-! ### Coordinates of a normalised configuration -/

section Coordinates

variable {ℓ ℓ' : Fin 3 × Fin 5 → ℝ} {G G' : (Fin 3 → ℂ) × (Fin 5 → ℂ)}

open scoped Classical in
theorem sq0 (h : G ∈ NormSet ℓ) (k : Fin 5) :
    ℓ (0, k) ^ 2 = (G.2 k).re ^ 2 + (G.2 k).im ^ 2 := by
  obtain ⟨h0, -, -, -, -, hd⟩ := h
  rw [← hd 0 k, dist_sq_eq, h0]
  simp only [Complex.zero_re, Complex.zero_im]
  ring

open scoped Classical in
theorem sq1 (h : G ∈ NormSet ℓ) (k : Fin 5) :
    ℓ (1, k) ^ 2 = ((G.1 1).re - (G.2 k).re) ^ 2 + (G.2 k).im ^ 2 := by
  obtain ⟨-, h1, -, -, -, hd⟩ := h
  rw [← hd 1 k, dist_sq_eq, h1]
  ring

open scoped Classical in
theorem sq2 (h : G ∈ NormSet ℓ) (k : Fin 5) :
    ℓ (2, k) ^ 2 = ((G.1 2).re - (G.2 k).re) ^ 2 + ((G.1 2).im - (G.2 k).im) ^ 2 := by
  rw [← h.2.2.2.2.2 2 k, dist_sq_eq]

open scoped Classical in
/-- No three `q`'s are collinear, in coordinates. -/
theorem cross_coord (h : G ∈ NormSet ℓ) {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    ((G.2 j).re - (G.2 i).re) * ((G.2 k).im - (G.2 i).im) -
      ((G.2 j).im - (G.2 i).im) * ((G.2 k).re - (G.2 i).re) ≠ 0 := by
  have := h.2.2.2.2.1 i j k hij hjk
  simp only [cross, Complex.sub_re, Complex.sub_im] at this
  exact this

open scoped Classical in
theorem p2_ne_p0 (h : G ∈ NormSet ℓ) : ¬ ((G.1 2).re = 0 ∧ (G.1 2).im = 0) := by
  rintro ⟨hr, hi⟩
  have e : G.1 2 = G.1 0 := by
    rw [h.1]
    exact Complex.ext hr hi
  exact absurd (h.2.2.2.1 e) (by decide)

open scoped Classical in
theorem p2_ne_p1 (h : G ∈ NormSet ℓ) : ¬ ((G.1 2).re = (G.1 1).re ∧ (G.1 2).im = 0) := by
  rintro ⟨hr, hi⟩
  have e : G.1 2 = G.1 1 := Complex.ext hr (hi.trans h.2.1.symm)
  exact absurd (h.2.2.2.1 e) (by decide)

open scoped Classical in
/-- Two normalised configurations with the same coordinates are equal. -/
theorem ext_norm (h : G ∈ NormSet ℓ) (h' : G' ∈ NormSet ℓ')
    (h1 : (G.1 1).re = (G'.1 1).re) (h2r : (G.1 2).re = (G'.1 2).re)
    (h2i : (G.1 2).im = (G'.1 2).im) (hr : ∀ k, (G.2 k).re = (G'.2 k).re)
    (hi : ∀ k, (G.2 k).im = (G'.2 k).im) : G = G' := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => Complex.ext (hr k) (hi k))
  fin_cases i
  · exact h.1.trans h'.1.symm
  · exact Complex.ext h1 (h.2.1.trans h'.2.1.symm)
  · exact Complex.ext h2r h2i

open scoped Classical in
/-- Two positive numbers with the same square are equal. -/
theorem eq_of_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y := by
  have h0 : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1 <;> linarith

end Coordinates

/-! ### Case N -/

section CaseN

variable {ℓ : Fin 3 × Fin 5 → ℝ} {G G' : (Fin 3 → ℂ) × (Fin 5 → ℂ)}

open scoped Classical in
/-- The data `ξ k = (gx ℓ k, gy ℓ k)` and `u k = gu ℓ k` of `K35Gram.gram_finite`. -/
def gx (ℓ : Fin 3 × Fin 5 → ℝ) (k : Fin 5) : ℝ := ℓ (1, k) ^ 2 - ℓ (0, k) ^ 2

open scoped Classical in
/-- See `gx`. -/
def gy (ℓ : Fin 3 × Fin 5 → ℝ) (k : Fin 5) : ℝ := ℓ (2, k) ^ 2 - ℓ (0, k) ^ 2

open scoped Classical in
/-- See `gx`. -/
def gu (ℓ : Fin 3 × Fin 5 → ℝ) (k : Fin 5) : ℝ := ℓ (0, k) ^ 2

open scoped Classical in
/-- The set of `K35Gram.gram_finite` for the data computed from `ℓ`. -/
def GramSet (ℓ : Fin 3 × Fin 5 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {M : ℝ × ℝ × ℝ | 0 < M.1 ∧ 0 < M.1 * M.2.2 - M.2.1 ^ 2 ∧
    ∀ k, 4 * gu ℓ k * (M.1 * M.2.2 - M.2.1 ^ 2) =
      M.2.2 * (gx ℓ k - M.1) ^ 2 - 2 * M.2.1 * (gx ℓ k - M.1) * (gy ℓ k - M.2.2) +
        M.1 * (gy ℓ k - M.2.2) ^ 2}

open scoped Classical in
/-- The Gram matrix of `(p 1, p 2)` in a normalised configuration. -/
noncomputable def gram (G : (Fin 3 → ℂ) × (Fin 5 → ℂ)) : ℝ × ℝ × ℝ :=
  ((G.1 1).re ^ 2, (G.1 1).re * (G.1 2).re, (G.1 2).re ^ 2 + (G.1 2).im ^ 2)

open scoped Classical in
theorem gram_mem (h : G ∈ NormN ℓ) : gram G ∈ GramSet ℓ := by
  obtain ⟨h, hd⟩ := h
  have hx := h.2.2.1
  refine ⟨?_, ?_, fun k => ?_⟩
  · change 0 < (G.1 1).re ^ 2
    positivity
  · change 0 < (G.1 1).re ^ 2 * ((G.1 2).re ^ 2 + (G.1 2).im ^ 2) - ((G.1 1).re * (G.1 2).re) ^ 2
    have e : (G.1 1).re ^ 2 * ((G.1 2).re ^ 2 + (G.1 2).im ^ 2) - ((G.1 1).re * (G.1 2).re) ^ 2 =
        ((G.1 1).re * (G.1 2).im) ^ 2 := by ring
    rw [e]
    positivity
  · change 4 * gu ℓ k * ((G.1 1).re ^ 2 * ((G.1 2).re ^ 2 + (G.1 2).im ^ 2) -
        ((G.1 1).re * (G.1 2).re) ^ 2) =
      ((G.1 2).re ^ 2 + (G.1 2).im ^ 2) * (gx ℓ k - (G.1 1).re ^ 2) ^ 2 -
        2 * ((G.1 1).re * (G.1 2).re) * (gx ℓ k - (G.1 1).re ^ 2) *
          (gy ℓ k - ((G.1 2).re ^ 2 + (G.1 2).im ^ 2)) +
        (G.1 1).re ^ 2 * (gy ℓ k - ((G.1 2).re ^ 2 + (G.1 2).im ^ 2)) ^ 2
    simp only [gx, gy, gu]
    rw [sq0 h k, sq1 h k, sq2 h k]
    ring

open scoped Classical in
/-- In Case N no three of the points `ξ k` are collinear. -/
theorem gen_of_mem (h : G ∈ NormN ℓ) (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
    (gx ℓ j - gx ℓ i) * (gy ℓ k - gy ℓ i) - (gy ℓ j - gy ℓ i) * (gx ℓ k - gx ℓ i) ≠ 0 := by
  obtain ⟨h, hd⟩ := h
  have hc := cross_coord h hij hjk
  have hx := h.2.2.1
  have e : (gx ℓ j - gx ℓ i) * (gy ℓ k - gy ℓ i) - (gy ℓ j - gy ℓ i) * (gx ℓ k - gx ℓ i) =
      4 * (G.1 1).re * (G.1 2).im * (((G.2 j).re - (G.2 i).re) * ((G.2 k).im - (G.2 i).im) -
        ((G.2 j).im - (G.2 i).im) * ((G.2 k).re - (G.2 i).re)) := by
    simp only [gx, gy]
    rw [sq0 h i, sq0 h j, sq0 h k, sq1 h i, sq1 h j, sq1 h k, sq2 h i, sq2 h j, sq2 h k]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hx.ne') hd) hc

open scoped Classical in
/-- A Case-N configuration is determined by its Gram matrix and the sign of `(p 2).im`. -/
theorem injN (h : G ∈ NormN ℓ) (h' : G' ∈ NormN ℓ) (hg : gram G = gram G')
    (hs : 0 < (G.1 2).im ↔ 0 < (G'.1 2).im) : G = G' := by
  obtain ⟨h, hd⟩ := h
  obtain ⟨h', hd'⟩ := h'
  have hx := h.2.2.1
  have hx' := h'.2.2.1
  simp only [gram, Prod.mk.injEq] at hg
  obtain ⟨hA, hB, hC⟩ := hg
  have e1 : (G.1 1).re = (G'.1 1).re := eq_of_sq_eq hx hx' hA
  have e2 : (G.1 2).re = (G'.1 2).re := by
    rw [← e1] at hB
    exact mul_left_cancel₀ hx.ne' hB
  have e3 : (G.1 2).im = (G'.1 2).im := by
    have h0 : ((G.1 2).im - (G'.1 2).im) * ((G.1 2).im + (G'.1 2).im) = 0 := by
      rw [e2] at hC
      linear_combination hC
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · rcases lt_or_gt_of_ne hd with hneg | hpos
      · have h2 : 0 < (G'.1 2).im := by linarith
        have h3 := hs.2 h2
        linarith
      · have h3 := hs.1 hpos
        linarith
  have e4 : ∀ k, (G.2 k).re = (G'.2 k).re := by
    intro k
    have a0 := sq0 h k
    have a1 := sq1 h k
    have b0 := sq0 h' k
    have b1 := sq1 h' k
    rw [← e1] at b1
    have h0 : (G.1 1).re * ((G.2 k).re - (G'.2 k).re) = 0 := by
      linear_combination (1 / 2 : ℝ) * (a1 - a0 - b1 + b0)
    have h1 := (mul_eq_zero.1 h0).resolve_left hx.ne'
    linarith
  have e5 : ∀ k, (G.2 k).im = (G'.2 k).im := by
    intro k
    have a0 := sq0 h k
    have a2 := sq2 h k
    have b0 := sq0 h' k
    have b2 := sq2 h' k
    rw [← e2, ← e3, ← e4 k] at b2
    rw [← e4 k] at b0
    have h0 : (G.1 2).im * ((G.2 k).im - (G'.2 k).im) = 0 := by
      linear_combination (1 / 2 : ℝ) * (a2 - a0 - b2 + b0)
    have h1 := (mul_eq_zero.1 h0).resolve_left hd
    linarith
  exact ext_norm h h' e1 e2 e3 e4 e5

open scoped Classical in
/-- At most ten normalised configurations in Case N. -/
theorem ncard_normN (ℓ : Fin 3 × Fin 5 → ℝ) : (NormN ℓ).Finite ∧ (NormN ℓ).ncard ≤ 10 := by
  rcases Set.eq_empty_or_nonempty (NormN ℓ) with h0 | ⟨G₀, hG₀⟩
  · rw [h0]
    exact ⟨Set.finite_empty, by simp⟩
  · obtain ⟨hfin, hcard⟩ : (GramSet ℓ).Finite ∧ (GramSet ℓ).ncard ≤ 5 :=
      K35Gram.gram_finite (gx ℓ) (gy ℓ) (gu ℓ) (gen_of_mem hG₀)
    have key := finite_ncard_of_injOn (T := NormN ℓ)
      (fun G => (gram G, decide (0 < (G.1 2).im))) (hfin.toFinset ×ˢ (univ : Finset Bool))
      (fun G hG => mem_product.2
        ⟨(Set.Finite.mem_toFinset hfin).2 (gram_mem hG), mem_univ _⟩)
      (by
        intro G hG G' hG' he
        simp only [Prod.mk.injEq, decide_eq_decide] at he
        exact injN hG hG' he.1 he.2)
    refine ⟨key.1, key.2.trans ?_⟩
    rw [card_product, ← Set.ncard_eq_toFinset_card _ hfin, card_univ, Fintype.card_bool]
    omega

end CaseN

/-! ### Case C -/

section CaseC

variable {ℓ : Fin 3 × Fin 5 → ℝ} {G G' : (Fin 3 → ℂ) × (Fin 5 → ℂ)}

open scoped Classical in
/-- The first coordinates of the `q`'s are not all equal. -/
theorem exists_re_ne (h : G ∈ NormSet ℓ) : ∃ k, (G.2 k).re ≠ (G.2 0).re := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have hc := cross_coord h (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  rw [hne 1, hne 2] at hc
  exact hc (by ring)

open scoped Classical in
/-- The algebra of Case C: the numbers `x² - 2 x a` and `c² - 2 c a` at two points with
different `a` determine `x > 0` and `c ∉ {0, x}`. -/
theorem caseC_alg {x c x' c' a0 a0' ak ak' : ℝ} (hx : 0 < x) (hx' : 0 < x') (hc : c ≠ 0)
    (hcx : c ≠ x) (hk : ak ≠ a0)
    (E10 : x ^ 2 - 2 * x * a0 = x' ^ 2 - 2 * x' * a0')
    (E1k : x ^ 2 - 2 * x * ak = x' ^ 2 - 2 * x' * ak')
    (E20 : c ^ 2 - 2 * c * a0 = c' ^ 2 - 2 * c' * a0')
    (E2k : c ^ 2 - 2 * c * ak = c' ^ 2 - 2 * c' * ak') : x = x' ∧ c = c' := by
  have F1 : x * (ak - a0) = x' * (ak' - a0') := by
    linear_combination (-1 / 2 : ℝ) * (E1k - E10)
  have F2 : c * (ak - a0) = c' * (ak' - a0') := by
    linear_combination (-1 / 2 : ℝ) * (E2k - E20)
  have hδ : ak - a0 ≠ 0 := sub_ne_zero.2 hk
  have hδ' : ak' - a0' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at F1
    exact mul_ne_zero hx.ne' hδ F1
  have S : c * x' = x * c' := by
    have h0 : (ak' - a0') * (c * x' - x * c') = 0 := by
      linear_combination (-c) * F1 + x * F2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hδ')
  have T : c * (x - c) = c' * (x' - c') := by
    have h0 : x * (c * (x - c) - c' * (x' - c')) = 0 := by
      linear_combination c * E10 - x * E20 + (x' - 2 * a0') * S
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hx.ne')
  have U : c * (x - c) * (x ^ 2 - x' ^ 2) = 0 := by
    linear_combination x ^ 2 * T + (-x * x' + c * x' + x * c') * S
  have hxx : x = x' := by
    have h2 : x ^ 2 - x' ^ 2 = 0 :=
      (mul_eq_zero.1 U).resolve_left (mul_ne_zero hc (sub_ne_zero.2 (Ne.symm hcx)))
    exact eq_of_sq_eq hx hx' (sub_eq_zero.1 h2)
  refine ⟨hxx, ?_⟩
  rw [← hxx] at S
  have h0 : x * (c - c') = 0 := by linear_combination S
  have h1 := (mul_eq_zero.1 h0).resolve_left hx.ne'
  linarith

open scoped Classical in
/-- A Case-C configuration is determined by the signs of the `(q k).im`. -/
theorem injC (h : G ∈ NormC ℓ) (h' : G' ∈ NormC ℓ)
    (hs : ∀ k, 0 ≤ (G.2 k).im ↔ 0 ≤ (G'.2 k).im) : G = G' := by
  obtain ⟨h, hd⟩ := h
  obtain ⟨h', hd'⟩ := h'
  have hx := h.2.2.1
  have hx' := h'.2.2.1
  have hc : (G.1 2).re ≠ 0 := fun h0 => p2_ne_p0 h ⟨h0, hd⟩
  have hcx : (G.1 2).re ≠ (G.1 1).re := fun h0 => p2_ne_p1 h ⟨h0, hd⟩
  obtain ⟨k₀, hk₀⟩ := exists_re_ne h
  have E1 : ∀ k, (G.1 1).re ^ 2 - 2 * (G.1 1).re * (G.2 k).re =
      (G'.1 1).re ^ 2 - 2 * (G'.1 1).re * (G'.2 k).re := by
    intro k
    linear_combination sq0 h k - sq1 h k + sq1 h' k - sq0 h' k
  have E2 : ∀ k, (G.1 2).re ^ 2 - 2 * (G.1 2).re * (G.2 k).re =
      (G'.1 2).re ^ 2 - 2 * (G'.1 2).re * (G'.2 k).re := by
    intro k
    have a2 := sq2 h k
    have b2 := sq2 h' k
    rw [hd] at a2
    rw [hd'] at b2
    linear_combination sq0 h k - a2 + b2 - sq0 h' k
  obtain ⟨e1, e2⟩ := caseC_alg hx hx' hc hcx hk₀ (E1 0) (E1 k₀) (E2 0) (E2 k₀)
  have e4 : ∀ k, (G.2 k).re = (G'.2 k).re := by
    intro k
    have h1 := E1 k
    rw [← e1] at h1
    have h0 : (G.1 1).re * ((G.2 k).re - (G'.2 k).re) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h1
    have h2 := (mul_eq_zero.1 h0).resolve_left hx.ne'
    linarith
  have e5 : ∀ k, (G.2 k).im = (G'.2 k).im := by
    intro k
    have a0 := sq0 h k
    have b0 := sq0 h' k
    rw [← e4 k] at b0
    have h0 : ((G.2 k).im - (G'.2 k).im) * ((G.2 k).im + (G'.2 k).im) = 0 := by
      linear_combination b0 - a0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · by_cases hb : 0 ≤ (G.2 k).im
      · have hb' := (hs k).1 hb
        linarith
      · have hb' : ¬ 0 ≤ (G'.2 k).im := fun h2 => hb ((hs k).2 h2)
        exfalso
        apply hb
        linarith [not_le.1 hb']
  exact ext_norm h h' e1 e2 (hd.trans hd'.symm) e4 e5

open scoped Classical in
/-- At most `32` normalised configurations in Case C. -/
theorem ncard_normC (ℓ : Fin 3 × Fin 5 → ℝ) : (NormC ℓ).Finite ∧ (NormC ℓ).ncard ≤ 32 := by
  have key := finite_ncard_of_injOn (T := NormC ℓ)
    (fun G => fun k : Fin 5 => decide (0 ≤ (G.2 k).im)) (univ : Finset (Fin 5 → Bool))
    (fun _ _ => mem_univ _)
    (by
      intro G hG G' hG' he
      refine injC hG hG' fun k => ?_
      have h1 := congrFun he k
      simpa only [decide_eq_decide] using h1)
  refine ⟨key.1, key.2.trans_eq ?_⟩
  simp

end CaseC

open scoped Classical in
/-- **At most `42` normalised configurations** with given lengths. -/
theorem ncard_normSet (ℓ : Fin 3 × Fin 5 → ℝ) :
    (NormSet ℓ).Finite ∧ (NormSet ℓ).ncard ≤ 42 := by
  have hU : NormSet ℓ = NormN ℓ ∪ NormC ℓ := by
    ext G
    constructor
    · intro h
      by_cases hd : (G.1 2).im = 0
      · exact Or.inr ⟨h, hd⟩
      · exact Or.inl ⟨h, hd⟩
    · rintro (h | h) <;> exact h.1
  obtain ⟨fN, cN⟩ := ncard_normN ℓ
  obtain ⟨fC, cC⟩ := ncard_normC ℓ
  rw [hU]
  exact ⟨fN.union fC, (Set.ncard_union_le _ _).trans (by omega)⟩

end RareDistances.K35Classes
