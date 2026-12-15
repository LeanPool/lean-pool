/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic

/-!
# The S-lemma

For polynomials `g` and `h` of degree at most `2`, with `h(x₀) > 0` at some point `x₀`:

* **The S-lemma** (`SoS.Derives.s_lemma`): if `g(x) ≥ 0` wherever `h(x) ≥ 0`, then
  `{h ≥ 0} ⊢ g ≥ 0`, in degree `max (deg g) (deg h)`, with at most one hypothesis in each term of
  the proof,
  and size `‖g‖₁ + 2 (g(x₀) / h(x₀)) ‖h‖₁`: `g = σ + λ h` for a constant `λ ≥ 0` and a nonnegative
  quadratic `σ = g - λ h` (`SoS.exists_s_lemma`), which is a sum of squares
  (`SoS.isSumSq_of_totalDegree_le_two`). Evaluating at `x₀` gives `λ ≤ g(x₀) / h(x₀)`.

**Proof** of the existence of `λ`. For quadratic forms `P` and `Q` on a real vector space with
`P(y₀) > 0` at some `y₀` and `Q ≥ 0` wherever `P ≥ 0` (`SoS.s_lemma_quadraticMap`):
* if `P(y₁) > 0 > P(y₂)`, then `Q(y₁) P(y₂) ≤ Q(y₂) P(y₁)`: `s ↦ P(s y₁ + y₂)` has roots
  `s₋ < 0 < s₊`, where `Q ≥ 0`, and with `κ = Q(y₁)/P(y₁)` the function `s ↦ (Q - κ P)(s y₁ + y₂)`
  is affine, nonnegative at `s₋` and `s₊`, hence at `0`;
* so `λ = max(0, sup {Q(y)/P(y) : P(y) < 0})` is finite (at most `Q(y₀)/P(y₀)`), at most every
  `Q(y)/P(y)` with `P(y) > 0`, and `Q - λ P ≥ 0`.

For `g` and `h`, apply this to the homogenizations `c t² + 2 t ⟨b, x⟩ + xᵀ M x` of
`c + 2 ⟨b, x⟩ + xᵀ M x`, the quadratic forms of `SoS.quadHomMatrix`: at `t ≠ 0` they are
`t² g(x/t)` and `t² h(x/t)`; at `t = 0`, along `x₀ + s x` the sign of `h` is eventually that of
`h(x₀) > 0` (for `s` of a suitable sign), so the leading coefficient of `g(x₀ + s x)` is
nonnegative.

## References

* [V. A. Yakubovich, *S-procedure in nonlinear control theory*][Yak71]
* [I. Pólik and T. Terlaky, *A survey of the S-lemma*][PT07]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-! ### Quadratic forms -/

section QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `R(s u + v) = s² R(u) + s B(u, v) + R(v)` for the polar form `B`. -/
private theorem quadraticMap_smul_add (R : QuadraticMap ℝ V ℝ) (s : ℝ) (u v : V) :
    R (s • u + v) = s ^ 2 * R u + s * QuadraticMap.polar R u v + R v := by
  have h := QuadraticMap.polar_smul_left (Q := R) s u v
  rw [QuadraticMap.polar, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [QuadraticMap.polar] at h ⊢
  linear_combination h

/-- **The two-point inequality**: if `Q ≥ 0` wherever `P ≥ 0`, and `P(y₁) > 0 > P(y₂)`, then
`Q(y₁) P(y₂) ≤ Q(y₂) P(y₁)`. -/
private theorem two_point (P Q : QuadraticMap ℝ V ℝ) (h : ∀ y, 0 ≤ P y → 0 ≤ Q y) {y₁ y₂ : V}
    (h₁ : 0 < P y₁) (h₂ : P y₂ < 0) : Q y₁ * P y₂ ≤ Q y₂ * P y₁ := by
  set a := P y₁
  set β := QuadraticMap.polar P y₁ y₂
  set γ := P y₂
  set D := β ^ 2 - 4 * a * γ
  have hD : β ^ 2 < D := by simp only [D]; nlinarith
  have hD0 : 0 ≤ D := (sq_nonneg β).trans hD.le
  set r := Real.sqrt D
  have hr : r ^ 2 = D := Real.sq_sqrt hD0
  have hβr : |β| < r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  have hβ1 := le_abs_self β
  have hβ2 := neg_abs_le β
  -- The roots `s± = (-β ± r) / (2a)` of `s ↦ P(s y₁ + y₂)`.
  set sm := (-β - r) / (2 * a)
  set sp := (-β + r) / (2 * a)
  have hsm : sm < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hsp : 0 < sp := div_pos (by linarith) (by linarith)
  have hroot : ∀ s, (2 * a * s + β) ^ 2 = D → P (s • y₁ + y₂) = 0 := fun s hs ↦ by
    rw [quadraticMap_smul_add]
    have ha : a ≠ 0 := h₁.ne'
    have h4 : 4 * a * (a * s ^ 2 + β * s + γ) = 0 := by
      simp only [D] at hs
      linear_combination hs
    have h5 : a * s ^ 2 + β * s + γ = 0 :=
      (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) ha)
    simp only [a, β, γ] at h5
    linarith
  have hm := hroot sm (by
    rw [show 2 * a * sm + β = -r by simp only [sm]; field_simp; ring, neg_sq, hr])
  have hp := hroot sp (by
    rw [show 2 * a * sp + β = r by simp only [sp]; field_simp; ring, hr])
  have qm := h _ hm.ge
  have qp := h _ hp.ge
  rw [quadraticMap_smul_add] at qm qp hm hp
  -- `(Q - κ P)(s y₁ + y₂)` is affine in `s`, nonnegative at `sm < 0 < sp`.
  set κ := Q y₁ / a
  have hκ : Q y₁ = κ * a := by simp only [κ]; field_simp
  set m := QuadraticMap.polar Q y₁ y₂ - κ * β
  set c₀ := Q y₂ - κ * γ
  have haff : ∀ s, m * s + c₀ = (s ^ 2 * Q y₁ + s * QuadraticMap.polar Q y₁ y₂ + Q y₂) -
      κ * (s ^ 2 * a + s * β + γ) := fun s ↦ by
    simp only [m, c₀]
    rw [hκ]
    ring
  have hm' : 0 ≤ m * sm + c₀ := by
    have : sm ^ 2 * a + sm * β + γ = 0 := hm
    rw [haff, this, mul_zero, sub_zero]
    exact qm
  have hp' : 0 ≤ m * sp + c₀ := by
    have : sp ^ 2 * a + sp * β + γ = 0 := hp
    rw [haff, this, mul_zero, sub_zero]
    exact qp
  have hc₀ : 0 ≤ c₀ := by nlinarith [mul_nonneg hsp.le hm', mul_nonneg (neg_nonneg.2 hsm.le) hp']
  have : 0 ≤ (Q y₂ - κ * γ) * a := mul_nonneg hc₀ h₁.le
  rw [hκ]
  linarith

/-- **The S-lemma for quadratic forms**: if `P(y₀) > 0` and `Q ≥ 0` wherever `P ≥ 0`, then
`Q - λ P ≥ 0` everywhere for some `λ ≥ 0`. -/
theorem s_lemma_quadraticMap (P Q : QuadraticMap ℝ V ℝ) {y₀ : V} (hy₀ : 0 < P y₀)
    (h : ∀ y, 0 ≤ P y → 0 ≤ Q y) : ∃ l : ℝ, 0 ≤ l ∧ ∀ y, 0 ≤ Q y - l * P y := by
  set L : Set ℝ := {r | ∃ y, P y < 0 ∧ r = Q y / P y}
  have hle : ∀ y₁, 0 < P y₁ → ∀ r ∈ L, r ≤ Q y₁ / P y₁ := by
    rintro y₁ h₁ r ⟨y, hy, rfl⟩
    rw [div_le_iff_of_neg hy, div_mul_eq_mul_div, div_le_iff₀ h₁]
    exact two_point P Q h h₁ hy
  have hbdd : BddAbove L := ⟨_, hle y₀ hy₀⟩
  refine ⟨max 0 (sSup L), le_max_left _ _, fun y ↦ ?_⟩
  rcases lt_trichotomy (P y) 0 with hy | hy | hy
  · have hmem : Q y / P y ≤ max 0 (sSup L) :=
      (le_csSup hbdd ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    rw [div_le_iff_of_neg hy] at hmem
    linarith
  · rw [hy, mul_zero, sub_zero]
    exact h y hy.ge
  · have hQ : 0 ≤ Q y := h y hy.le
    have hl : max 0 (sSup L) ≤ Q y / P y :=
      max_le (div_nonneg hQ hy.le) (Real.sSup_le (hle y hy) (div_nonneg hQ hy.le))
    rw [le_div_iff₀ hy] at hl
    linarith

end QuadraticMap

/-! ### Polynomials of degree at most `2` -/

variable {ι : Type*}

/-- `(t, x)` as a point of `Option ι → ℝ`. -/
private def hom (t : ℝ) (x : ι → ℝ) : Option ι → ℝ := fun u ↦ u.elim t x

/-- At `t = 1`, the homogenization is the polynomial. -/
private theorem toQuadraticForm'_quadHomMatrix_hom_one [Fintype ι] [DecidableEq ι] (c : ℝ)
    (b : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (quadHomMatrix c b M).toQuadraticForm' (hom 1 x) = eval x (quadPoly c b M) := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct_quadHomMatrix_mulVec, eval_quadPoly]
  simp [hom]

/-- **The S-lemma**: for polynomials `g` and `h` of degree at most `2` with `h(x₀) > 0`, if
`g(x) ≥ 0` wherever `h(x) ≥ 0`, then `g - λ h ≥ 0` everywhere for some `λ ≥ 0`. -/
theorem exists_s_lemma [Finite ι] {g h : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ 2)
    (hh : h.totalDegree ≤ 2) {x₀ : ι → ℝ} (hx₀ : 0 < eval x₀ h)
    (himp : ∀ x, 0 ≤ eval x h → 0 ≤ eval x g) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x, 0 ≤ eval x g - l * eval x h := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨cg, bg, Mg, rfl⟩ := exists_quadPoly hg
  obtain ⟨ch, bh, Mh, rfl⟩ := exists_quadPoly hh
  set G := (quadHomMatrix cg bg Mg).toQuadraticForm'
  set H := (quadHomMatrix ch bh Mh).toQuadraticForm'
  have hG1 : ∀ x, G (hom 1 x) = eval x (quadPoly cg bg Mg) :=
    toQuadraticForm'_quadHomMatrix_hom_one cg bg Mg
  have hH1 : ∀ x, H (hom 1 x) = eval x (quadPoly ch bh Mh) :=
    toQuadraticForm'_quadHomMatrix_hom_one ch bh Mh
  -- Scaling: `hom t x = t • hom 1 (t⁻¹ • x)` for `t ≠ 0`.
  have hscale : ∀ (t : ℝ) (x : ι → ℝ), t ≠ 0 → hom t x = t • hom 1 (t⁻¹ • x) := fun t x ht ↦ by
    funext u
    cases u with
    | none => simp [hom]
    | some i => simp [hom, ht]
  -- The line `x₀ + s x`: `hom 1 (x₀ + s • x) = s • hom 0 x + hom 1 x₀`.
  have hline : ∀ (x : ι → ℝ) (s : ℝ), hom 1 (x₀ + s • x) = s • hom 0 x + hom 1 x₀ := by
    intro x s
    funext u
    cases u with
    | none => simp [hom]
    | some i => simp [hom, add_comm]
  have hhom : ∀ y, 0 ≤ H y → 0 ≤ G y := by
    intro y hy
    set t := y none
    set x : ι → ℝ := fun i ↦ y (some i)
    have hyx : y = hom t x := by
      funext u
      cases u <;> rfl
    rw [hyx] at hy ⊢
    by_cases ht : t = 0
    · -- `t = 0`: along `x₀ + s x`, with `s` of the sign of the linear coefficient of `h`.
      rw [ht] at hy ⊢
      set σ : ℝ := if 0 ≤ QuadraticMap.polar H (hom 0 x) (hom 1 x₀) then 1 else -1
      have hσ : 0 ≤ σ * QuadraticMap.polar H (hom 0 x) (hom 1 x₀) := by
        simp only [σ]
        split_ifs with hp
        · linarith
        · linarith
      have hσ2 : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
      refine nonneg_of_forall_one_le_quadratic_nonneg
        (β := σ * QuadraticMap.polar G (hom 0 x) (hom 1 x₀)) (c := G (hom 1 x₀)) fun s hs ↦ ?_
      have hHs : 0 ≤ H (hom 1 (x₀ + (σ * s) • x)) := by
        rw [hline, quadraticMap_smul_add, hH1, mul_pow, hσ2, one_mul]
        have : 0 ≤ σ * s * QuadraticMap.polar H (hom 0 x) (hom 1 x₀) := by
          rw [mul_comm σ s, mul_assoc]
          exact mul_nonneg (by linarith) hσ
        nlinarith [sq_nonneg s]
      have hGs := himp _ (by rwa [← hH1])
      rw [← hG1, hline, quadraticMap_smul_add, mul_pow, hσ2, one_mul] at hGs
      linarith
    · -- `t ≠ 0`: scaling.
      rw [hscale t x ht, QuadraticMap.map_smul, smul_eq_mul] at hy ⊢
      have ht2 : 0 < t * t := mul_self_pos.2 ht
      have hy' : 0 ≤ H (hom 1 (t⁻¹ • x)) := nonneg_of_mul_nonneg_right
        (by linarith [mul_comm (t * t) (H (hom 1 (t⁻¹ • x)))]) ht2
      rw [hH1] at hy'
      have := himp _ hy'
      rw [← hG1] at this
      exact mul_nonneg ht2.le this
  obtain ⟨l, hl, hQ⟩ := s_lemma_quadraticMap H G (y₀ := hom 1 x₀) (by rwa [hH1]) hhom
  refine ⟨l, hl, fun x ↦ ?_⟩
  have := hQ (hom 1 x)
  rwa [hG1, hH1] at this

namespace Derives

/-- **The S-lemma**: for polynomials `g` and `h` of degree at most `2` with `h(x₀) > 0`, if
`g(x) ≥ 0` wherever `h(x) ≥ 0`, then `{h ≥ 0} ⊢ g ≥ 0`, in degree `max (deg g) (deg h)`, with at
most one hypothesis in each term of the proof, and size `‖g‖₁ + 2 (g(x₀) / h(x₀)) ‖h‖₁`.

Known; from the S-lemma [Yak71] (see [PT07, Theorem 2.2]), as a nonnegative quadratic polynomial
is a sum of squares. -/
theorem s_lemma [Finite ι] {g h : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ 2)
    (hh : h.totalDegree ≤ 2) {x₀ : ι → ℝ} (hx₀ : 0 < eval x₀ h)
    (himp : ∀ x, 0 ≤ eval x h → 0 ≤ eval x g) :
    Derives (System.ineqs {h}) (max g.totalDegree h.totalDegree) 1
      (coeffNorm1 g + 2 * (eval x₀ g / eval x₀ h) * coeffNorm1 h) g := by
  obtain ⟨l, hl, hgl⟩ := exists_s_lemma hg hh hx₀ himp
  have hlx : l ≤ eval x₀ g / eval x₀ h := by
    rw [le_div_iff₀ hx₀]
    linarith [hgl x₀]
  have hCn : coeffNorm1 (C l * h) = l * coeffNorm1 h := by
    rw [coeffNorm1_C_mul, abs_of_nonneg hl]
  have hσd : (g - C l * h).totalDegree ≤ max g.totalDegree h.totalDegree :=
    totalDegree_sub_le_of_le le_rfl (totalDegree_C_mul_le l h)
  have hσ : IsSumSq (g - C l * h) :=
    isSumSq_of_totalDegree_le_two (hσd.trans (max_le hg hh)) fun x ↦ by
      simpa using hgl x
  have h₁ := of_isSumSq (q := 1) (System.ineqs {h}) hσ hσd
    ((coeffNorm1_sub_le _ _).trans (le_of_eq (by rw [hCn])))
  have h₂ := (of_mem (A := System.ineqs {h}) (k := max g.totalDegree h.totalDegree) (q := 1)
    (Set.mem_singleton h)
    (le_max_right _ _)).C_mul hl
  refine ((h₁.add h₂).mono_size ?_).congr (by ring)
  have := mul_le_mul_of_nonneg_right hlx (coeffNorm1_nonneg h)
  linarith

end Derives

end SoS
