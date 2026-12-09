/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.K35GramPoly
public import LeanPool.RareDistances.K35GramConic
public import Mathlib.Tactic.Positivity

/-!
At most five Gram matrices, part 3: proof of `gram_finite`.

Let `G = [[A, B], [B, C]]` be positive definite and `H = G⁻¹ = [[h₁, h₂], [h₂, h₃]]`. The
condition of `gram_finite` at the point `(x, y, u)` reads
`4 u = h₁ x² + 2 h₂ x y + h₃ y² - 2 L₁ x - 2 L₂ y + c`, where `(L₁, L₂) = H g`, `c = gᵀ H g`
and `g = (A, C) = (h₃, h₁) / det H` (`adm_param`). The difference of two such quadratics
vanishes at the five points, so by `conic_unique` all admissible `(H, L, c)` lie on a line
`(H₀, L₀, c₀) + μ (K, ΔL, Δc)`. The identities `L det H = H (h₃, h₁)` and
`c (det H)² = (h₃, h₁) H (h₃, h₁)ᵀ` become polynomial equations in `μ` of degrees at most
`3, 3, 5` (`Mset`), and they do not all vanish identically (`no_degenerate`).
-/

@[expose] public section

namespace RareDistances.K35Gram

/-- **The inverse Gram matrix parametrisation.** -/
theorem adm_param (x y u : Fin 5 → ℝ) (A B C : ℝ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2)
    (h : ∀ k, 4 * u k * (A * C - B ^ 2) =
      C * (x k - A) ^ 2 - 2 * B * (x k - A) * (y k - C) + A * (y k - C) ^ 2) :
    ∃ h1 h2 h3 L1 L2 cc : ℝ, 0 < h1 * h3 - h2 ^ 2 ∧ 0 < cc ∧
      L1 * (h1 * h3 - h2 ^ 2) = h1 * (h3 + h2) ∧
      L2 * (h1 * h3 - h2 ^ 2) = h3 * (h2 + h1) ∧
      cc * (h1 * h3 - h2 ^ 2) ^ 2 = h1 * h3 * (h1 + 2 * h2 + h3) ∧
      (A, B, C) =
        (h3 / (h1 * h3 - h2 ^ 2), -h2 / (h1 * h3 - h2 ^ 2), h1 / (h1 * h3 - h2 ^ 2)) ∧
      ∀ k, 4 * u k =
        h1 * x k ^ 2 + 2 * h2 * x k * y k + h3 * y k ^ 2 - 2 * L1 * x k - 2 * L2 * y k + cc := by
  have hC : 0 < C := by
    have hAC : 0 < A * C := by nlinarith [sq_nonneg B]
    exact (pos_iff_pos_of_mul_pos hAC).mp hA
  have hS : 0 < A + C - 2 * B := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (A - C), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * B - (A + C))
      (by linarith : (0 : ℝ) ≤ 2 * B + (A + C))]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = A * C - B ^ 2 := ⟨_, rfl⟩
  rw [← hDdef] at hD h
  have hD0 : D ≠ 0 := hD.ne'
  have hδ : C / D * (A / D) - (-B / D) ^ 2 = 1 / D := by
    field_simp
    rw [hDdef]
    ring
  have eA : A / D / (1 / D) = A := by field_simp
  have eB : -(-B / D) / (1 / D) = B := by field_simp
  have eC : C / D / (1 / D) = C := by field_simp
  refine ⟨C / D, -B / D, A / D, C * (A - B) / D, A * (C - B) / D,
    A * C * (A + C - 2 * B) / D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hδ]
    positivity
  · exact div_pos (mul_pos (mul_pos hA hC) hS) hD
  · rw [hδ]
    field_simp
    ring
  · rw [hδ]
    field_simp
    ring
  · rw [hδ]
    field_simp
    ring
  · rw [hδ, eA, eB, eC]
  · intro k
    have hk := h k
    field_simp
    linear_combination hk

/-- The polynomial constraints on the parameter `μ` of the line `H₀ + μ K` of inverse Gram
matrices: `L det H = H (h₃, h₁)` (two equations) and `c (det H)² = (h₃, h₁) H (h₃, h₁)ᵀ`,
with `H = [[p, q], [q, r]] + μ [[a, b], [b, c]]`, `L = (l, l') + μ (m, m')` and
`c = c0 + μ dc`. -/
def Mset (p q r l l' c0 a b c m m' dc : ℝ) : Set ℝ :=
  {μ | (l + μ * m) * ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2) =
        (p + μ * a) * ((r + μ * c) + (q + μ * b)) ∧
      (l' + μ * m') * ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2) =
        (r + μ * c) * ((q + μ * b) + (p + μ * a)) ∧
      (c0 + μ * dc) * ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2) ^ 2 =
        (p + μ * a) * (r + μ * c) * ((p + μ * a) + 2 * (q + μ * b) + (r + μ * c))}

/-- The Gram matrix whose inverse is `[[p, q], [q, r]] + μ [[a, b], [b, c]]`. -/
noncomputable def Gof (p q r a b c μ : ℝ) : ℝ × ℝ × ℝ :=
  ((r + μ * c) / ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2),
    -(q + μ * b) / ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2),
    (p + μ * a) / ((p + μ * a) * (r + μ * c) - (q + μ * b) ^ 2))

/-- From `d t² + B t + C d = 0` with `d ≠ 0` to a monic equation. -/
theorem monic_of_scaled (t B C d : ℝ) (hd : d ≠ 0) (h : d * t ^ 2 + B * t + C * d = 0) :
    t ^ 2 + B / d * t + C = 0 := by
  field_simp
  linear_combination h

/-- The third constraint is not identically zero unless two explicit coefficients vanish. -/
theorem M_bound_of_E2 (p q r l l' c0 a b c m m' dc : ℝ)
    (h : ¬ (c0 * (a * c - b ^ 2) ^ 2 +
          2 * dc * (p * c + a * r - 2 * q * b) * (a * c - b ^ 2) = 0 ∧
        dc * (a * c - b ^ 2) ^ 2 = 0)) :
    (Mset p q r l l' c0 a b c m m' dc).Finite ∧
      (Mset p q r l l' c0 a b c m m' dc).ncard ≤ 5 := by
  refine roots_le_five
    (c0 * (p * r - q ^ 2) ^ 2 - p * r * (p + 2 * q + r))
    (2 * c0 * (p * r - q ^ 2) * (p * c + a * r - 2 * q * b) + dc * (p * r - q ^ 2) ^ 2 -
      (p * r * (a + 2 * b + c) + (p * c + a * r) * (p + 2 * q + r)))
    (c0 * ((p * c + a * r - 2 * q * b) ^ 2 + 2 * (p * r - q ^ 2) * (a * c - b ^ 2)) +
      2 * dc * (p * r - q ^ 2) * (p * c + a * r - 2 * q * b) -
      ((p * c + a * r) * (a + 2 * b + c) + a * c * (p + 2 * q + r)))
    (2 * c0 * (p * c + a * r - 2 * q * b) * (a * c - b ^ 2) +
      dc * ((p * c + a * r - 2 * q * b) ^ 2 + 2 * (p * r - q ^ 2) * (a * c - b ^ 2)) -
      a * c * (a + 2 * b + c))
    (c0 * (a * c - b ^ 2) ^ 2 + 2 * dc * (p * c + a * r - 2 * q * b) * (a * c - b ^ 2))
    (dc * (a * c - b ^ 2) ^ 2)
    (fun hh => h ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩) _ ?_
  rintro μ ⟨-, -, h3⟩
  linear_combination h3

/-- The first constraint is not identically zero unless an explicit coefficient vanishes. -/
theorem M_bound_of_E1a (p q r l l' c0 a b c m m' dc : ℝ)
    (h : l * (a * c - b ^ 2) + m * (p * c + a * r - 2 * q * b) - a * (c + b) ≠ 0) :
    (Mset p q r l l' c0 a b c m m' dc).Finite ∧
      (Mset p q r l l' c0 a b c m m' dc).ncard ≤ 5 := by
  refine roots_le_five
    (l * (p * r - q ^ 2) - p * (r + q))
    (l * (p * c + a * r - 2 * q * b) + m * (p * r - q ^ 2) - (p * (c + b) + a * (r + q)))
    (l * (a * c - b ^ 2) + m * (p * c + a * r - 2 * q * b) - a * (c + b))
    (m * (a * c - b ^ 2)) 0 0
    (fun hh => h hh.2.2.1) _ ?_
  rintro μ ⟨h1, -, -⟩
  linear_combination h1

/-- The second constraint is not identically zero unless an explicit coefficient vanishes. -/
theorem M_bound_of_E1b (p q r l l' c0 a b c m m' dc : ℝ)
    (h : l' * (a * c - b ^ 2) + m' * (p * c + a * r - 2 * q * b) - c * (b + a) ≠ 0) :
    (Mset p q r l l' c0 a b c m m' dc).Finite ∧
      (Mset p q r l l' c0 a b c m m' dc).ncard ≤ 5 := by
  refine roots_le_five
    (l' * (p * r - q ^ 2) - r * (q + p))
    (l' * (p * c + a * r - 2 * q * b) + m' * (p * r - q ^ 2) - (r * (b + a) + c * (q + p)))
    (l' * (a * c - b ^ 2) + m' * (p * c + a * r - 2 * q * b) - c * (b + a))
    (m' * (a * c - b ^ 2)) 0 0
    (fun hh => h hh.2.2.1) _ ?_
  rintro μ ⟨-, h2, -⟩
  linear_combination h2

/-- **The constraints are not all identically zero.** If the four relevant coefficients
vanish, then either `K` is non-singular and `c₀ = 0`, or `K` has rank one and the conic
`κ` degenerates to two parallel lines, which cannot contain five points in general
position. -/
theorem no_degenerate (x y : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0)
    (p q r l l' c0 a b c m m' dc : ℝ) (hδ : 0 < p * r - q ^ 2) (hc0 : 0 < c0)
    (hK : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (hκ : ∀ k, a * x k ^ 2 + 2 * b * x k * y k + c * y k ^ 2 - 2 * m * x k - 2 * m' * y k +
      dc = 0)
    (h5 : dc * (a * c - b ^ 2) ^ 2 = 0)
    (h4 : c0 * (a * c - b ^ 2) ^ 2 +
      2 * dc * (p * c + a * r - 2 * q * b) * (a * c - b ^ 2) = 0)
    (ha2 : l * (a * c - b ^ 2) + m * (p * c + a * r - 2 * q * b) - a * (c + b) = 0)
    (hb2 : l' * (a * c - b ^ 2) + m' * (p * c + a * r - 2 * q * b) - c * (b + a) = 0) :
    False := by
  by_cases hd : a * c - b ^ 2 = 0
  · -- `K` has rank one
    have hac : a ≠ 0 ∨ c ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨ha, hc⟩ := hh
      apply hK
      refine ⟨ha, ?_, hc⟩
      have hb : b ^ 2 = 0 := by
        rw [ha] at hd
        linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hb
    rcases hac with ha | hc
    · have hD1 : p * c + a * r - 2 * q * b ≠ 0 := by
        intro h0
        have e : (p * b - q * a) ^ 2 + (p * r - q ^ 2) * a ^ 2 =
            p * a * (p * c + a * r - 2 * q * b) - p ^ 2 * (a * c - b ^ 2) := by ring
        have pos : 0 < (p * b - q * a) ^ 2 + (p * r - q ^ 2) * a ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hδ (by positivity))
        rw [e, h0, hd] at pos
        simp at pos
      refine degenerate_false x y hgen a b
        (-(2 * a * (c + b)) / (p * c + a * r - 2 * q * b)) (a * dc) (Or.inl ha) ?_
      intro k
      apply monic_of_scaled _ _ _ _ hD1
      linear_combination a * (p * c + a * r - 2 * q * b) * hκ k +
        (2 * a * y k - (p * c + a * r - 2 * q * b) * y k ^ 2 - 2 * a * x k * l -
          2 * a * y k * l') * hd + 2 * a * x k * ha2 + 2 * a * y k * hb2
    · have hD1 : p * c + a * r - 2 * q * b ≠ 0 := by
        intro h0
        have e : (r * b - q * c) ^ 2 + (p * r - q ^ 2) * c ^ 2 =
            r * c * (p * c + a * r - 2 * q * b) - r ^ 2 * (a * c - b ^ 2) := by ring
        have pos : 0 < (r * b - q * c) ^ 2 + (p * r - q ^ 2) * c ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hδ (by positivity))
        rw [e, h0, hd] at pos
        simp at pos
      refine degenerate_false x y hgen b c
        (-(2 * c * (b + a)) / (p * c + a * r - 2 * q * b)) (c * dc) (Or.inr hc) ?_
      intro k
      apply monic_of_scaled _ _ _ _ hD1
      linear_combination c * (p * c + a * r - 2 * q * b) * hκ k +
        (2 * c * x k - (p * c + a * r - 2 * q * b) * x k ^ 2 - 2 * c * x k * l -
          2 * c * y k * l') * hd + 2 * c * x k * ha2 + 2 * c * y k * hb2
  · -- `K` is non-singular
    have hd2 : (a * c - b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hdc : dc = 0 := (mul_eq_zero.mp h5).resolve_right hd2
    rw [hdc] at h4
    have h4' : c0 * (a * c - b ^ 2) ^ 2 = 0 := by linarith
    have : c0 = 0 := (mul_eq_zero.mp h4').resolve_right hd2
    linarith

/-- At most five parameters `μ` satisfy the constraints. -/
theorem M_bound (x y : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0)
    (p q r l l' c0 a b c m m' dc : ℝ) (hδ : 0 < p * r - q ^ 2) (hc0 : 0 < c0)
    (hK : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (hκ : ∀ k, a * x k ^ 2 + 2 * b * x k * y k + c * y k ^ 2 - 2 * m * x k - 2 * m' * y k +
      dc = 0) :
    (Mset p q r l l' c0 a b c m m' dc).Finite ∧
      (Mset p q r l l' c0 a b c m m' dc).ncard ≤ 5 := by
  by_cases h45 : c0 * (a * c - b ^ 2) ^ 2 +
      2 * dc * (p * c + a * r - 2 * q * b) * (a * c - b ^ 2) = 0 ∧
      dc * (a * c - b ^ 2) ^ 2 = 0
  · by_cases ha2 : l * (a * c - b ^ 2) + m * (p * c + a * r - 2 * q * b) - a * (c + b) = 0
    · by_cases hb2 :
          l' * (a * c - b ^ 2) + m' * (p * c + a * r - 2 * q * b) - c * (b + a) = 0
      · exact (no_degenerate x y hgen p q r l l' c0 a b c m m' dc hδ hc0 hK hκ h45.2 h45.1
          ha2 hb2).elim
      · exact M_bound_of_E1b p q r l l' c0 a b c m m' dc hb2
    · exact M_bound_of_E1a p q r l l' c0 a b c m m' dc ha2
  · exact M_bound_of_E2 p q r l l' c0 a b c m m' dc h45

/-- `gram_finite` for any set of admissible Gram matrices. -/
theorem gram_finite_aux (x y u : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0)
    (S : Set (ℝ × ℝ × ℝ))
    (hS : ∀ G ∈ S, 0 < G.1 ∧ 0 < G.1 * G.2.2 - G.2.1 ^ 2 ∧
      ∀ k, 4 * u k * (G.1 * G.2.2 - G.2.1 ^ 2) =
        G.2.2 * (x k - G.1) ^ 2 - 2 * G.2.1 * (x k - G.1) * (y k - G.2.2) +
          G.1 * (y k - G.2.2) ^ 2) :
    S.Finite ∧ S.ncard ≤ 5 := by
  by_cases hsub : S.Subsingleton
  · exact ⟨hsub.finite, ((Set.ncard_le_one hsub.finite).mpr
      (fun a ha b hb => hsub ha hb)).trans (by norm_num)⟩
  obtain ⟨G0, hG0, G1, hG1, hne⟩ := Set.not_subsingleton_iff.mp hsub
  obtain ⟨p, q, r, l, l', c0, hδ0, hc0, -, -, -, eG0, hu0⟩ :=
    adm_param x y u G0.1 G0.2.1 G0.2.2 (hS G0 hG0).1 (hS G0 hG0).2.1 (hS G0 hG0).2.2
  obtain ⟨p1, q1, r1, l1, l1', c1, -, -, -, -, -, eG1, hu1⟩ :=
    adm_param x y u G1.1 G1.2.1 G1.2.2 (hS G1 hG1).1 (hS G1 hG1).2.1 (hS G1 hG1).2.2
  have hK : ¬ (p1 - p = 0 ∧ q1 - q = 0 ∧ r1 - r = 0) := by
    rintro ⟨ha, hb, hc⟩
    apply hne
    have e1 : p1 = p := by linarith
    have e2 : q1 = q := by linarith
    have e3 : r1 = r := by linarith
    rw [e1, e2, e3] at eG1
    exact eG0.trans eG1.symm
  have hκ : ∀ k, (p1 - p) * x k ^ 2 + 2 * (q1 - q) * x k * y k + (r1 - r) * y k ^ 2 -
      2 * (l1 - l) * x k - 2 * (l1' - l') * y k + (c1 - c0) = 0 := by
    intro k
    linear_combination hu0 k - hu1 k
  obtain ⟨hMfin, hMcard⟩ := M_bound x y hgen p q r l l' c0 (p1 - p) (q1 - q) (r1 - r)
    (l1 - l) (l1' - l') (c1 - c0) hδ0 hc0 hK hκ
  have hsubset : S ⊆ Gof p q r (p1 - p) (q1 - q) (r1 - r) ''
      Mset p q r l l' c0 (p1 - p) (q1 - q) (r1 - r) (l1 - l) (l1' - l') (c1 - c0) := by
    intro G hG
    obtain ⟨h1, h2, h3, L1, L2, cc, -, -, g1, g2, g3, eG, hu⟩ :=
      adm_param x y u G.1 G.2.1 G.2.2 (hS G hG).1 (hS G hG).2.1 (hS G hG).2.2
    obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ := conic_unique x y hgen
      (p1 - p) (2 * (q1 - q)) (r1 - r) (-2 * (l1 - l)) (-2 * (l1' - l')) (c1 - c0)
      (h1 - p) (2 * (h2 - q)) (h3 - r) (-2 * (L1 - l)) (-2 * (L2 - l')) (cc - c0)
      (fun k => by
        simp only [Q]
        linear_combination hκ k)
      (fun k => by
        simp only [Q]
        linear_combination hu0 k - hu k)
      (by
        rintro ⟨ha, hb, hc, -, -, -⟩
        exact hK ⟨ha, by linarith, hc⟩)
    have n1 : h1 = p + μ * (p1 - p) := by linarith
    have n2 : h2 = q + μ * (q1 - q) := by linarith
    have n3 : h3 = r + μ * (r1 - r) := by linarith
    have n4 : L1 = l + μ * (l1 - l) := by linarith
    have n5 : L2 = l' + μ * (l1' - l') := by linarith
    have n6 : cc = c0 + μ * (c1 - c0) := by linarith
    subst n1 n2 n3 n4 n5 n6
    exact ⟨μ, ⟨g1, g2, g3⟩, eG.symm⟩
  exact ⟨(hMfin.image _).subset hsubset,
    (Set.ncard_le_ncard hsubset (hMfin.image _)).trans
      ((Set.ncard_image_le hMfin).trans hMcard)⟩

/-- **At most five Gram matrices.** Let `(x k, y k)`, `k < 5`, be five points of the plane,
no three collinear, and `u k` real numbers. There are at most five positive definite
symmetric matrices `G = [[A, B], [B, C]]` such that for all `k`
`4 u_k det G = (ξ_k - g)ᵀ adj(G) (ξ_k - g)`, where `ξ_k = (x k, y k)` and `g = (A, C)`. -/
theorem gram_finite (x y u : Fin 5 → ℝ)
    (hgen : ∀ i j k : Fin 5, i < j → j < k →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0) :
    {G : ℝ × ℝ × ℝ | 0 < G.1 ∧ 0 < G.1 * G.2.2 - G.2.1 ^ 2 ∧
      ∀ k, 4 * u k * (G.1 * G.2.2 - G.2.1 ^ 2) =
        G.2.2 * (x k - G.1) ^ 2 - 2 * G.2.1 * (x k - G.1) * (y k - G.2.2) +
          G.1 * (y k - G.2.2) ^ 2}.Finite ∧
    {G : ℝ × ℝ × ℝ | 0 < G.1 ∧ 0 < G.1 * G.2.2 - G.2.1 ^ 2 ∧
      ∀ k, 4 * u k * (G.1 * G.2.2 - G.2.1 ^ 2) =
        G.2.2 * (x k - G.1) ^ 2 - 2 * G.2.1 * (x k - G.1) * (y k - G.2.2) +
          G.1 * (y k - G.2.2) ^ 2}.ncard ≤ 5 :=
  gram_finite_aux x y u hgen _ (fun _ hG => hG)

end RareDistances.K35Gram
