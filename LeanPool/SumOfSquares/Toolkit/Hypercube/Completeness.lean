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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Boolean
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# Completeness on the cube

For a polynomial `g` in Boolean variables `xᵢ = X i`, `i : τ`, `n = |τ|`, that is nonnegative on
`{0, 1}^τ`:

* **Completeness on the cube** (`SoS.Derives.boolean_complete`): `g` is a sum of squares modulo
  the equalities `xᵢ² = xᵢ` (`SoS.booleanSystem univ id`), in degree `D = max (2K) (deg g)` with
  `K = ⌊(n + min (deg g) n)/2⌋`, with no hypotheses in any term of the proof, and size
  `(4 D + 1) 18^n ‖g‖₁`.
  The squares are of polynomials of degree at most `K`. For `deg g ≥ n` the degree is
  `max (2n) (deg g)`.
* **Even polynomials** (`SoS.Derives.boolean_complete_of_symm`): if moreover `g(1 - x) = g(x)` on
  the cube (only even-degree monomials in the `±1` coordinates `1 - 2xᵢ`, as for Max-Cut), the
  same holds with `K = ⌊(n - 1)/2⌋ + ⌊min (deg g) n / 2⌋`, one less unless `n` is odd and
  `min (deg g) n` is even.
* Points and characters: the points of `{0, 1}^τ` (`SoS.Cube.point`), the characters
  `χ_S = ∏_{i ∈ S} (1 - 2 xᵢ)` (`SoS.Cube.chiPoly`, injective in `S`); a polynomial that vanishes on
  the cube is a derived equality in its degree (`SoS.Cube.derivesEq_of_eval_point_eq_zero`).

**Proof.** In the basis of characters `χ_S = ∏_{i ∈ S} (1 - 2 xᵢ)` (`SoS.Cube.chiPoly`), the
values of `g` on the cube have the Gram matrix `Q_{S,T} = ĝ(S ∆ T)`:
`2^n g(x) = ∑_{S,T} Q_{S,T} χ_S(x) χ_T(x)`, and `vᵀ Q v = 2^{-n} ∑ₓ g(x) (∑_S v_S χ_S(x))² ≥ 0`.
* `ĝ(U) = 0` for `|U| > deg g` (`SoS.Cube.sum_eval_mul_chi_eq_zero`), so `Q_{S,T} = 0` unless
  `||S| - |T|| ≤ d = min (deg g) n`.
* Eliminating the sets in order of size (a banded Cholesky decomposition) gives
  `Q = ∑ᵤ cᵤ q_u q_uᵀ` with `cᵤ ≥ 0` and `q_u` supported on the sets of sizes
  `|u|, …, |u| + d`: each step subtracts `Q_{·u} Q_{u·}/Q_{uu}`, whose fill-in stays among the
  sets of these sizes.
* `h_u = ∑_S q_{u,S} χ_S` has degree at most `K` if `|u| + d ≤ K`. Otherwise
  `χ_{τ ∖ S} = χ_τ χ_S` and `χ_τ² = 1` on the cube, so `∑_S q_{u,S} χ_{τ ∖ S}` has the same
  square on the cube and degree at most `n - |u| ≤ K`, since `n + d ≤ 2K + 1`.
* `G = 2^{-n} ∑ᵤ cᵤ h_u²` equals `g` on the cube, so `g - G` is a derived equality
  (`SoS.DerivesEq.sub_multilinearPart`). The size uses `∑ᵤ cᵤ ‖q_u‖² = tr Q = ∑ₓ g(x)`.

**Even polynomials.** If `g(1 - x) = g(x)`, then `ĝ(U) = 0` for odd `|U|`, since
`χ_U(1 - x) = (-1)^{|U|} χ_U(x)`, so `d = 2 ⌊min (deg g) n / 2⌋` bounds the sizes of the sets
`U` with `ĝ(U) ≠ 0`, and `Q_{S,T} = 0` unless `|S| ≡ |T| (mod 2)`. Fix `i₀ ∈ τ` and
`j = ⌊(n - d)/2⌋`, and translate each set by `A(S) = {i₀}` if `|S| + j` is even and by
`A(S) = ∅` otherwise, so that every level `|S ∆ A(S)|` has the parity of `j + 1`. Eliminating in
order of level keeps `A = A(u)` on the support of `q_u`, so `∑_S q_{u,S} χ_{S ∆ A(u)}` or
`∑_S q_{u,S} χ_{τ ∖ (S ∆ A(u))}` has the same square on the cube as `h_u`, and one of them has
degree at most `K' = ⌊(n + d - 1)/2⌋`: for `n + d` even, the only level `m` with `m + d > K'` and
`n - m > K'` is `m = j`, which has the other parity.

**Optimality** (not formalized). For every `deg g ≥ 2`, both degrees are needed for some `g`; for
`deg g = 1`, degree `2` suffices (see the Tightness appendix).

## References

* [S. Sakaue, A. Takeda, S. Kim, and N. Ito, *Exact semidefinite programming relaxations with
  truncated moment matrix for binary polynomial optimization problems*][STKI17]
* [H. Fawzi, J. Saunderson, and P. A. Parrilo, *Sparse sums of squares on finite abelian groups and
  improved semidefinite lifts*][FSP16]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-! ### Banded positive semidefinite forms -/

namespace Banded

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q` is positive semidefinite: `∑_{S,T} v_S Q_{S,T} v_T ≥ 0` for every `v`. -/
private def PSD (Q : V → V → ℝ) : Prop := ∀ v : V → ℝ, 0 ≤ ∑ S, ∑ T, v S * Q S T * v T

/-- The form at `s eᵤ + e_T`. -/
private theorem form_pair (Q : V → V → ℝ) {u T : V} (s : ℝ) :
    ∑ S, ∑ T', ((if S = u then s else 0) + (if S = T then 1 else 0)) * Q S T' *
        ((if T' = u then s else 0) + (if T' = T then 1 else 0)) =
      s * Q u u * s + s * Q u T + Q T u * s + Q T T := by
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    one_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- The form at `v - t eᵤ`. -/
private theorem form_sub (Q : V → V → ℝ) (v : V → ℝ) (u : V) (t : ℝ) :
    ∑ S, ∑ T, (v S - if S = u then t else 0) * Q S T * (v T - if T = u then t else 0) =
      ∑ S, ∑ T, v S * Q S T * v T - t * ∑ T, Q u T * v T - t * ∑ S, v S * Q S u +
        t * Q u u * t := by
  have key : ∑ S, ∑ T, (if S = u then t * Q S T * v T else 0) = ∑ T, t * Q u T * v T := by
    rw [sum_comm]
    simp
  simp only [sub_mul, mul_sub, sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, mul_sum, key]
  ring_nf

omit [DecidableEq V] in
/-- A zero diagonal entry of a positive semidefinite form has a zero row. -/
private theorem row_eq_zero {Q : V → V → ℝ} (hQ : PSD Q) (hs : ∀ S T, Q S T = Q T S) {u : V}
    (hu : Q u u = 0) (T : V) : Q u T = 0 := by
  classical
  by_contra h
  have hTu : T ≠ u := fun h' ↦ h (h' ▸ hu)
  have h2 := hQ fun S ↦ (if S = u then -(Q T T + 1) / (2 * Q u T) else 0) +
    (if S = T then 1 else 0)
  rw [form_pair, hu, hs T u] at h2
  have : -(Q T T + 1) / (2 * Q u T) * Q u T = -(Q T T + 1) / 2 := by
    field_simp
  nlinarith

omit [DecidableEq V] in
/-- The diagonal of a positive semidefinite form is nonnegative. -/
private theorem diag_nonneg {Q : V → V → ℝ} (hQ : PSD Q) (u : V) : 0 ≤ Q u u := by
  classical
  have h := hQ fun S ↦ if S = u then 1 else 0
  simpa only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul, sum_ite_eq', mem_univ,
    ↓reduceIte] using h

omit [DecidableEq V] in
/-- **The Schur complement** of a positive diagonal entry: `Q - Q_{·u} Q_{u·}/Q_{uu}` is positive
semidefinite. -/
private theorem psd_schur {Q : V → V → ℝ} (hQ : PSD Q) (hs : ∀ S T, Q S T = Q T S) {u : V}
    (hu : 0 < Q u u) : PSD fun S T ↦ Q S T - Q S u * Q u T / Q u u := by
  classical
  intro v
  set b := ∑ T, Q u T * v T
  have hb : ∑ S, v S * Q S u = b := sum_congr rfl fun S _ ↦ by rw [hs S u, mul_comm]
  have h := hQ fun S ↦ v S - if S = u then b / Q u u else 0
  rw [form_sub, hb] at h
  have hv : ∑ S, ∑ T, v S * (Q S T - Q S u * Q u T / Q u u) * v T =
      ∑ S, ∑ T, v S * Q S T * v T - b * b / Q u u := by
    have h1 : ∑ S, ∑ T, v S * (Q S u * Q u T / Q u u) * v T = (∑ S, v S * Q S u) * b / Q u u := by
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun T _ ↦ by ring
    rw [hb] at h1
    rw [← h1, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ ↦ by rw [← sum_sub_distrib]; exact sum_congr rfl fun T _ ↦ by ring
  rw [hv]
  have : b / Q u u * Q u u * (b / Q u u) = b * b / Q u u := by field_simp
  have : b / Q u u * b = b * b / Q u u := by ring
  linarith

omit [DecidableEq V] in
/-- **Banded Cholesky decomposition.** A symmetric positive semidefinite form `Q` on the vertices
in `R`, with `blk S = blk T` and `lev S ≤ lev T + d` whenever `Q_{S,T} ≠ 0`, is a sum
`∑ᵤ cᵤ q_u q_uᵀ` with `cᵤ ≥ 0` of rank-one forms, where `q_u` is supported on the vertices `S` with
`blk S = blk u` and `lev u ≤ lev S ≤ lev u + d`: eliminate a vertex of least level. -/
private theorem cholesky {β : Type*} (blk : V → β) (lev : V → ℕ) (d : ℕ) :
    ∀ (k : ℕ) (R : Finset V), R.card = k →
    ∀ Q : V → V → ℝ, PSD Q → (∀ S T, Q S T = Q T S) → (∀ S T, Q S T ≠ 0 → S ∈ R) →
    (∀ S T, Q S T ≠ 0 → blk S = blk T ∧ lev S ≤ lev T + d) →
    ∃ (c : V → ℝ) (q : V → V → ℝ), (∀ u, 0 ≤ c u) ∧
      (∀ u S, q u S ≠ 0 → blk S = blk u ∧ lev u ≤ lev S ∧ lev S ≤ lev u + d) ∧
      (∀ u, u ∉ R → c u = 0) ∧ ∀ S T, Q S T = ∑ u, c u * q u S * q u T := by
  classical
  intro k
  induction k with
  | zero =>
    intro R hR Q _ _ hsupp _
    rw [card_eq_zero] at hR
    subst hR
    refine ⟨0, 0, fun _ ↦ le_rfl, fun _ _ h ↦ absurd rfl h, fun _ _ ↦ rfl, fun S T ↦ ?_⟩
    by_contra h
    exact notMem_empty S (hsupp S T (by simpa using h))
  | succ k ih =>
    intro R hR Q hQ hs hsupp hband
    have hne : R.Nonempty := card_pos.1 (by omega)
    obtain ⟨u, huR, humin⟩ := exists_min_image R lev hne
    have hRe : (R.erase u).card = k := by rw [card_erase_of_mem huR]; omega
    have hsupp' : ∀ S T, Q S T ≠ 0 → T ∈ R := fun S T h ↦ hsupp T S (by rwa [hs])
    rcases (diag_nonneg hQ u).eq_or_lt with ha | ha
    · -- A zero diagonal entry: the row of `u` vanishes.
      have hrow := row_eq_zero hQ hs ha.symm
      obtain ⟨c, q, hc0, hwin, hcR, hdec⟩ := ih (R.erase u) hRe Q hQ hs
        (fun S T h ↦ mem_erase.2 ⟨fun hS ↦ h (hS ▸ hrow T), hsupp S T h⟩) hband
      exact ⟨c, q, hc0, hwin, fun w hw ↦ hcR w fun h ↦ hw (mem_of_mem_erase h), hdec⟩
    · -- Eliminate `u`.
      set a := Q u u
      set Q' : V → V → ℝ := fun S T ↦ Q S T - Q S u * Q u T / a with hQ'
      have hQ'0 : ∀ S T, Q' S T ≠ 0 → Q S T ≠ 0 ∨ (Q S u ≠ 0 ∧ Q u T ≠ 0) := fun S T h ↦ by
        by_cases hST : Q S T = 0
        · by_cases hSu : Q S u = 0
          · exact absurd (by simp [hQ', hST, hSu]) h
          · by_cases huT : Q u T = 0
            · exact absurd (by simp [hQ', hST, huT]) h
            · exact Or.inr ⟨hSu, huT⟩
        · exact Or.inl hST
      obtain ⟨c, q, hc0, hwin, hcR, hdec⟩ := ih (R.erase u) hRe Q' (psd_schur hQ hs ha)
        (fun S T ↦ by simp only [hQ']; rw [hs S T, hs S u, hs u T]; ring)
        (fun S T h ↦ by
          refine mem_erase.2 ⟨fun hS ↦ h ?_, ?_⟩
          · subst hS
            simp only [hQ']
            field_simp
            ring
          · rcases hQ'0 S T h with h' | h'
            · exact hsupp S T h'
            · exact hsupp S u h'.1)
        (fun S T h ↦ by
          rcases hQ'0 S T h with h' | h'
          · exact hband S T h'
          · exact ⟨(hband S u h'.1).1.trans (hband u T h'.2).1, (hband S u h'.1).2.trans
              (Nat.add_le_add_right (humin T (hsupp' u T h'.2)) d)⟩)
      have hcu : c u = 0 := hcR u (notMem_erase u R)
      refine ⟨Function.update c u a⁻¹, Function.update q u fun S ↦ Q S u, fun w ↦ ?_,
        fun w S h ↦ ?_, fun w hw ↦ ?_, fun S T ↦ ?_⟩
      · by_cases hw : w = u
        · subst hw
          simpa using ha.le
        · simpa [hw] using hc0 w
      · by_cases hw : w = u
        · subst hw
          simp only [Function.update_self] at h
          exact ⟨(hband S w h).1, humin S (hsupp S w h), (hband S w h).2⟩
        · simp only [Function.update_of_ne hw] at h
          exact hwin w S h
      · have hwu : w ≠ u := fun h ↦ hw (h ▸ huR)
        rw [Function.update_of_ne hwu]
        exact hcR w fun h ↦ hw (mem_of_mem_erase h)
      · rw [← add_sum_erase _ _ (mem_univ u)]
        simp only [Function.update_self]
        have herase : ∑ w ∈ univ.erase u, Function.update c u a⁻¹ w *
            Function.update q u (fun S ↦ Q S u) w S * Function.update q u (fun S ↦ Q S u) w T =
              ∑ w, c w * q w S * q w T := by
          rw [← add_sum_erase _ _ (mem_univ u), hcu, zero_mul, zero_mul, zero_add]
          exact sum_congr rfl fun w hw ↦ by
            rw [Function.update_of_ne (ne_of_mem_erase hw), Function.update_of_ne
              (ne_of_mem_erase hw)]
        rw [herase, ← hdec S T]
        simp only [hQ']
        rw [hs u T]
        field_simp
        ring

end Banded

/-! ### Characters as polynomials in Boolean variables -/

namespace Cube

variable {τ : Type*}

/-- The point of `{0, 1}^τ` with coordinates `a`: `1` where `a` is `true`. -/
def point (a : τ → Bool) : τ → ℝ := fun i ↦ if a i then 1 else 0

theorem point_mem (a : τ → Bool) (i : τ) : point a i = 0 ∨ point a i = 1 := by
  unfold point
  split_ifs <;> simp

/-- The character `χ_S = ∏_{i ∈ S} (1 - 2 xᵢ)` as a polynomial in Boolean variables `xᵢ = X i`. -/
noncomputable def chiPoly (S : Finset τ) : MvPolynomial τ ℝ := ∏ i ∈ S, (1 - C 2 * X i)

theorem eval_chiPoly (S : Finset τ) (a : τ → Bool) : eval (point a) (chiPoly S) = chi S a := by
  rw [chiPoly, map_prod, chi]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [point, sgn, map_sub, map_one, map_mul, eval_C, eval_X]
  split_ifs <;> norm_num

theorem totalDegree_chiPoly_le (S : Finset τ) : (chiPoly S).totalDegree ≤ S.card :=
  (totalDegree_prod_le_of_le S fun i _ ↦ totalDegree_sub_le_of_le (totalDegree_one.trans_le
    zero_le_one) ((totalDegree_C_mul_le _ _).trans (totalDegree_X i).le)).trans_eq (mul_one _)

theorem coeffNorm1_chiPoly_le (S : Finset τ) : coeffNorm1 (chiPoly S) ≤ 3 ^ S.card := by
  calc coeffNorm1 (chiPoly S) ≤ ∏ i ∈ S, coeffNorm1 (1 - C 2 * X i : MvPolynomial τ ℝ) :=
        coeffNorm1_prod_le _ _
    _ ≤ ∏ _i ∈ S, (3 : ℝ) := prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _) fun i _ ↦
        (coeffNorm1_sub_le_of_le (b := 2) coeffNorm1_one.le (by simp)).trans_eq (by norm_num)
    _ = 3 ^ S.card := by simp

/-- Distinct sets have distinct characters. -/
theorem chiPoly_injective [Finite τ] :
    Function.Injective (chiPoly : Finset τ → MvPolynomial τ ℝ) := by
  classical
  have := Fintype.ofFinite τ
  intro S T h
  have hc : ∀ a, chi T a = chi S a := fun a ↦ by
    rw [← eval_chiPoly, ← h, eval_chiPoly]
  by_contra hST
  have h1 := sum_chi_mul_chi S T
  have h2 := sum_chi_mul_chi S S
  rw [ite_eq_right hST] at h1
  rw [ite_eq_left rfl] at h2
  simp only [hc] at h1
  exact pow_ne_zero _ two_ne_zero (h2.symm.trans h1)

variable [Fintype τ] [DecidableEq τ]

/-- **Fourier support**: the values on `{0, 1}^τ` of a polynomial of degree less than `|U|` have
no Fourier weight on `U`. -/
theorem sum_eval_mul_chi_eq_zero (g : MvPolynomial τ ℝ) {U : Finset τ}
    (hU : g.totalDegree < U.card) : ∑ a : τ → Bool, eval (point a) g * chi U a = 0 := by
  have hm : ∀ m ∈ g.support, ∑ a : τ → Bool, (∏ i, point a i ^ m i) * chi U a = 0 := by
    intro m hm
    obtain ⟨j, hjU, hj⟩ : ∃ j ∈ U, m j = 0 := by
      by_contra h
      simp only [not_exists, not_and] at h
      have hsub : U ⊆ m.support := fun j hj ↦ Finsupp.mem_support_iff.2 (h j hj)
      have h1 : U.card ≤ ∑ j ∈ U, m j :=
        (card_eq_sum_ones U).le.trans (sum_le_sum fun j hj ↦ Nat.one_le_iff_ne_zero.2 (h j hj))
      have h2 : ∑ j ∈ U, m j ≤ m.degree := sum_le_sum_of_subset hsub
      have h3 : m.degree ≤ g.totalDegree := le_totalDegree hm
      omega
    simp only [chi_eq_prod_univ, ← prod_mul_distrib, point]
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦
      (if b then (1 : ℝ) else 0) ^ m i * (if i ∈ U then sgn b else 1))]
    exact prod_eq_zero (mem_univ j) (by simp [hj, hjU, sgn])
  calc ∑ a, eval (point a) g * chi U a
      = ∑ m ∈ g.support, g.coeff m * ∑ a : τ → Bool, (∏ i, point a i ^ m i) * chi U a := by
        simp only [eval_eq', sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun m _ ↦ sum_congr rfl fun a _ ↦ by ring
    _ = 0 := sum_eq_zero fun m hm' ↦ by rw [hm m hm', mul_zero]

/-- An even function, `g(¬x) = g(x)`, has `ĝ(S ∆ T) = 0` unless `|S| + |T|` is even. -/
private theorem even_card_add_card_of_fourierCoeff_ne_zero {g : (τ → Bool) → ℝ}
    (hg : ∀ x, g (fun i ↦ !x i) = g x) {S T : Finset τ} (h : fourierCoeff g (symmDiff S T) ≠ 0) :
    Even (S.card + T.card) := by
  by_contra hodd
  have hm : (-1 : ℝ) ^ S.card * (-1) ^ T.card = -1 := by
    rw [← pow_add]
    exact (Nat.not_even_iff_odd.1 hodd).neg_one_pow
  have e : ∑ x, g x * chi (symmDiff S T) x = -∑ x, g x * chi (symmDiff S T) x := by
    rw [neg_eq_neg_one_mul, mul_sum]
    refine Fintype.sum_bijective (fun x i ↦ !x i)
      (Function.Involutive.bijective fun x ↦ funext fun i ↦ Bool.not_not (x i)) _ _ fun x ↦ ?_
    simp only [hg]
    simp only [← chi_mul_chi]
    simp only [chi_not]
    linear_combination (g x * chi S x * chi T x) * hm
  have h0 : ∑ x, g x * chi (symmDiff S T) x = 0 := by linarith
  exact h (by rw [fourierCoeff, h0, zero_div])

/-! ### Polynomials vanishing on the cube -/

omit [DecidableEq τ] in
/-- The equalities `xᵢ² = xᵢ` hold on `{0, 1}^τ`. -/
theorem eval_point_eq_zero_of_mem (a : τ → Bool) {h : MvPolynomial τ ℝ}
    (hh : h ∈ (booleanSystem univ id).eq) : eval (point a) h = 0 := by
  obtain ⟨i, -, rfl⟩ := mem_booleanSystem.1 hh
  rcases point_mem a i with h | h <;> simp [h]

omit [DecidableEq τ] in
/-- A polynomial of degree at most `k` that vanishes on `{0, 1}^τ` is a derived equality from
`xᵢ² = xᵢ`, in degree `k` and size `2 k ‖e‖₁`. -/
theorem derivesEq_of_eval_point_eq_zero {e : MvPolynomial τ ℝ} {k : ℕ} (hk : e.totalDegree ≤ k)
    (he : ∀ a, eval (point a) e = 0) :
    DerivesEq (booleanSystem univ id) k (2 * k * coeffNorm1 e) e := by
  have h0 : multilinearPart e = 0 := multilinearPart_eq_zero fun x hx ↦ by
    have hx' : x = point fun i ↦ decide (x i = 1) :=
      funext fun i ↦ by rcases hx i with h | h <;> simp [point, h]
    rw [hx']
    exact he _
  refine ((DerivesEq.sub_multilinearPart e).mono hk ?_).congr (by rw [h0, sub_zero])
  gcongr

end Cube

/-! ### Completeness -/

/-- `∑ᵤ cᵤ (∑_S q_{u,S} y_S)² = ∑_{S,T} (∑ᵤ cᵤ q_{u,S} q_{u,T}) y_S y_T`. -/
private theorem sum_mul_sq_sum {U W : Type*} [Fintype U] [Fintype W] (c : U → ℝ)
    (q : U → W → ℝ) (y : W → ℝ) :
    ∑ u, c u * (∑ S, q u S * y S) ^ 2 = ∑ S, ∑ T, (∑ u, c u * q u S * q u T) * (y S * y T) := by
  simp only [sq, mul_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ ↦ sum_congr rfl fun u _ ↦ by ring

namespace Derives

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The Gram matrix `Q_{S,T} = ĝ(S ∆ T)` of the values of `g` on the cube, in the basis of
characters, is `∑ᵤ cᵤ q_u q_uᵀ` with `cᵤ ≥ 0` and `q_u` supported on the sets `S` with
`A(S) = A(u)` and levels `|u ∆ A(u)| ≤ |S ∆ A(S)| ≤ |u ∆ A(u)| + d`, for a bound `d` on the
sizes of the sets `U` with `ĝ(U) ≠ 0` and a translation `A` with `A(S) = A(T)` whenever
`Q_{S,T} ≠ 0`. -/
private theorem gram_eq_sum (g : MvPolynomial τ ℝ)
    (hg : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → 0 ≤ eval x g) (A : Finset τ → Finset τ) (d : ℕ)
    (hdeg : ∀ U, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) U ≠ 0 → U.card ≤ d)
    (hA : ∀ S T, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) (symmDiff S T) ≠ 0 →
      A S = A T) :
    ∃ (c : Finset τ → ℝ) (q : Finset τ → Finset τ → ℝ), (∀ u, 0 ≤ c u) ∧
      (∀ u S, q u S ≠ 0 → A S = A u ∧ (symmDiff u (A u)).card ≤ (symmDiff S (A S)).card ∧
        (symmDiff S (A S)).card ≤ (symmDiff u (A u)).card + d) ∧
      ∀ S T, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) (symmDiff S T) =
        ∑ u, c u * q u S * q u T := by
  set n := Fintype.card τ with hn
  set G0 : (τ → Bool) → ℝ := fun a ↦ eval (Cube.point a) g with hG0
  set Q : Finset τ → Finset τ → ℝ := fun S T ↦ Cube.fourierCoeff G0 (symmDiff S T) with hQ
  have hpsd : Banded.PSD Q := fun v ↦ by
    have e : ∑ S, ∑ T, v S * Q S T * v T =
        ∑ a, (2 ^ n)⁻¹ * G0 a * (∑ S, Cube.chi S a * v S) ^ 2 := by
      rw [sum_mul_sq_sum (fun a ↦ (2 ^ n)⁻¹ * G0 a) (fun a S ↦ Cube.chi S a) v]
      refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
      simp only [hQ, Cube.fourierCoeff, ← Cube.chi_mul_chi, ← hn, div_eq_inv_mul, mul_sum,
        sum_mul]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [e]
    exact sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (by positivity) (hg _ (Cube.point_mem a)))
      (sq_nonneg _)
  have hsymm : ∀ S T, Q S T = Q T S := fun S T ↦ by simp only [hQ, symmDiff_comm]
  have hband : ∀ S T, Q S T ≠ 0 →
      A S = A T ∧ (symmDiff S (A S)).card ≤ (symmDiff T (A T)).card + d := by
    intro S T h
    have h1 : (symmDiff S T).card ≤ d := hdeg _ h
    -- `|X| ≤ |X ∆ Y| + |Y|` for `X = S ∆ A(S)` and `Y = T ∆ A(T)`, where `X ∆ Y = S ∆ T`.
    have e : symmDiff (symmDiff S (A S)) (symmDiff T (A T)) = symmDiff S T := by
      rw [hA S T h, symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
    have h3 := (card_le_card (le_symmDiff_sup_right (symmDiff S (A S))
      (symmDiff T (A T)))).trans (card_union_le _ _)
    rw [e] at h3
    exact ⟨hA S T h, by omega⟩
  obtain ⟨c, q, hc0, hwin, -, hdec⟩ := Banded.cholesky A (fun S ↦ (symmDiff S (A S)).card) d _
    univ rfl Q hpsd hsymm (fun _ _ _ ↦ mem_univ _) hband
  exact ⟨c, q, hc0, hwin, hdec⟩

omit [DecidableEq τ] in
/-- The size of `G = 2^{-n} ∑ᵤ cᵤ P_u²` for `‖P_u‖₁ ≤ 3^n ∑_S |q_{u,S}|`, from the trace
`∑ᵤ cᵤ ∑_S q_{u,S}² ≤ 2^n ‖g‖₁`. -/
private theorem coeffNorm1_sum_C_mul_sq_le {c : Finset τ → ℝ} {q : Finset τ → Finset τ → ℝ}
    {P : Finset τ → MvPolynomial τ ℝ} {M : ℝ} (hc0 : ∀ u, 0 ≤ c u)
    (hPn : ∀ u, coeffNorm1 (P u) ≤ 3 ^ Fintype.card τ * ∑ S, |q u S|)
    (htr : ∑ u, c u * ∑ S, q u S ^ 2 ≤ 2 ^ Fintype.card τ * M) :
    coeffNorm1 (∑ u, C (c u / 2 ^ Fintype.card τ) * P u ^ 2) ≤ 18 ^ Fintype.card τ * M := by
  set n := Fintype.card τ with hn
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hterm : ∀ u, coeffNorm1 (C (c u / 2 ^ n) * P u ^ 2) ≤
      9 ^ n * (c u * ∑ S, q u S ^ 2) := fun u ↦ by
    rw [coeffNorm1_C_mul, abs_of_nonneg (div_nonneg (hc0 u) hN.le)]
    have h2 : (∑ S, |q u S|) ^ 2 ≤ 2 ^ n * ∑ S, q u S ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Finset τ)))
        (f := fun S ↦ |q u S|)
      simpa [card_univ, Fintype.card_finset, sq_abs, ← hn] using this
    have h3 : coeffNorm1 (P u ^ 2) ≤ 9 ^ n * (2 ^ n * ∑ S, q u S ^ 2) := by
      have h1 := coeffNorm1_pow_le_of_le (hPn u) 2
      rw [mul_pow, ← pow_mul, show 3 ^ (n * 2) = (9 : ℝ) ^ n by rw [pow_mul']; norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc c u / 2 ^ n * coeffNorm1 (P u ^ 2)
        ≤ c u / 2 ^ n * (9 ^ n * (2 ^ n * ∑ S, q u S ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg (hc0 u) hN.le)
      _ = 9 ^ n * (c u * ∑ S, q u S ^ 2) := by field_simp
  calc coeffNorm1 (∑ u, C (c u / 2 ^ n) * P u ^ 2)
      ≤ ∑ u, coeffNorm1 (C (c u / 2 ^ n) * P u ^ 2) := coeffNorm1_sum_le _ _
    _ ≤ ∑ u, 9 ^ n * (c u * ∑ S, q u S ^ 2) := sum_le_sum fun u _ ↦ hterm u
    _ = 9 ^ n * ∑ u, c u * ∑ S, q u S ^ 2 := by rw [← mul_sum]
    _ ≤ 9 ^ n * (2 ^ n * M) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = 18 ^ n * M := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- A sum of squares `G` of degree at most `2K` with `‖G‖₁ ≤ 18^n ‖g‖₁` that equals `g` on the
cube, for `d` and a translation `A` as in `gram_eq_sum` such that every level `m = |S ∆ A(S)|`
has `m + d ≤ K` or `n - m ≤ K`. -/
private theorem exists_isSumSq_eval_eq (g : MvPolynomial τ ℝ)
    (hg : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → 0 ≤ eval x g) (A : Finset τ → Finset τ) (K d : ℕ)
    (hdeg : ∀ U, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) U ≠ 0 → U.card ≤ d)
    (hA : ∀ S T, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) (symmDiff S T) ≠ 0 →
      A S = A T)
    (hK : ∀ S, (symmDiff S (A S)).card + d ≤ K ∨
      Fintype.card τ - (symmDiff S (A S)).card ≤ K) :
    ∃ G : MvPolynomial τ ℝ, IsSumSq G ∧ G.totalDegree ≤ 2 * K ∧
      coeffNorm1 G ≤ 18 ^ Fintype.card τ * coeffNorm1 g ∧
      ∀ a : τ → Bool, eval (Cube.point a) G = eval (Cube.point a) g := by
  obtain ⟨c, q, hc0, hwin, hdec⟩ := gram_eq_sum g hg A d hdeg hA
  set n := Fintype.card τ with hn
  set G0 : (τ → Bool) → ℝ := fun a ↦ eval (Cube.point a) g with hG0
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  -- The squares `∑_S q_{u,S} χ_{S ∆ B(u)}`, translated into the levels `≤ K`.
  set B : Finset τ → Finset τ := fun u ↦
    if (symmDiff u (A u)).card + d ≤ K then A u else univ \ A u with hB
  set P : Finset τ → MvPolynomial τ ℝ := fun u ↦
    ∑ S, C (q u S) * Cube.chiPoly (symmDiff S (B u)) with hP
  have hPeval : ∀ u a, eval (Cube.point a) (P u) ^ 2 = (∑ S, Cube.chi S a * q u S) ^ 2 := by
    intro u a
    simp only [hP, map_sum, map_mul, eval_C, Cube.eval_chiPoly, ← Cube.chi_mul_chi]
    rw [show ∑ S, q u S * (Cube.chi S a * Cube.chi (B u) a) =
        Cube.chi (B u) a * ∑ S, Cube.chi S a * q u S by
      rw [mul_sum]
      exact sum_congr rfl fun S _ ↦ by ring, mul_pow, Cube.chi_sq, one_mul]
  have hPdeg : ∀ u, (P u).totalDegree ≤ K := fun u ↦ totalDegree_finsetSum_le fun S _ ↦ by
    by_cases hq : q u S = 0
    · simp [hq]
    · obtain ⟨hAS, h1, h2⟩ := hwin u S hq
      rw [hAS] at h1 h2
      refine (totalDegree_C_mul_le _ _).trans ((Cube.totalDegree_chiPoly_le _).trans ?_)
      by_cases hu : (symmDiff u (A u)).card + d ≤ K
      · simp only [hB, hu, ↓reduceIte]
        omega
      · have e : symmDiff S (univ \ A u) = univ \ symmDiff S (A u) := by
          ext x
          simp only [mem_symmDiff, mem_sdiff, mem_univ, true_and]
          tauto
        simp only [hB, hu, ↓reduceIte, e, card_univ_sdiff]
        have := hK u
        omega
  have hPn : ∀ u, coeffNorm1 (P u) ≤ 3 ^ n * ∑ S, |q u S| := fun u ↦ by
    refine (coeffNorm1_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rw [coeffNorm1_C_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Cube.coeffNorm1_chiPoly_le _).trans
      (pow_le_pow_right₀ (by norm_num) (card_le_univ _))) (abs_nonneg _)
  refine ⟨∑ u, C (c u / 2 ^ n) * P u ^ 2,
    IsSumSq.sum fun u _ ↦ isSumSq_C_mul (div_nonneg (hc0 u) hN.le) (IsSumSq.sq _),
    totalDegree_finsetSum_le fun u _ ↦ (totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le 2 (hPdeg u)),
    coeffNorm1_sum_C_mul_sq_le hc0 hPn ?_, fun a ↦ ?_⟩
  · -- The trace: `∑ᵤ cᵤ ‖q_u‖² = tr Q = ∑ₓ g(x) ≤ 2^n ‖g‖₁`.
    have hG0le : ∀ a, G0 a ≤ coeffNorm1 g := fun a ↦ (le_abs_self _).trans (by
      simpa using abs_eval_le (p := g) (b := Cube.point a) le_rfl fun i ↦ by
        unfold Cube.point
        split_ifs <;> simp)
    calc ∑ u, c u * ∑ S, q u S ^ 2 = ∑ S, ∑ u, c u * q u S * q u S := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun S _ ↦ sum_congr rfl fun u _ ↦ by ring
      _ = ∑ S, Cube.fourierCoeff G0 (symmDiff S S) := sum_congr rfl fun S _ ↦ (hdec S S).symm
      _ = ∑ a, G0 a := by
          simp only [symmDiff_self, bot_eq_empty]
          rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, ← hn, Cube.fourierCoeff]
          simp only [Cube.chi_empty, mul_one, ← hn]
          push_cast
          field_simp
      _ ≤ ∑ _a : τ → Bool, coeffNorm1 g := sum_le_sum fun a _ ↦ hG0le a
      _ = 2 ^ n * coeffNorm1 g := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, ← hn]
          push_cast
          ring
  · -- `G = g` on the cube.
    have e1 : eval (Cube.point a) (∑ u, C (c u / 2 ^ n) * P u ^ 2) =
        (2 ^ n)⁻¹ * ∑ S, ∑ T,
          Cube.fourierCoeff G0 (symmDiff S T) * (Cube.chi S a * Cube.chi T a) := by
      have h := sum_mul_sq_sum (fun u ↦ c u / 2 ^ n) q (fun S ↦ Cube.chi S a)
      simp only [map_sum, map_mul, map_pow, eval_C, hPeval]
      simp_rw [mul_comm (Cube.chi _ a) (q _ _)]
      rw [h, mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [hdec S T, sum_mul, sum_mul, mul_sum]
      exact sum_congr rfl fun u _ ↦ by ring
    have e2 : ∀ S, ∑ T, Cube.fourierCoeff G0 (symmDiff S T) * (Cube.chi S a * Cube.chi T a) =
        G0 a := fun S ↦ by
      simp only [Cube.chi_mul_chi]
      rw [← Cube.sum_fourierCoeff_mul_chi G0 a]
      exact Equiv.sum_comp (Function.Involutive.toPerm (symmDiff S)
        (symmDiff_symmDiff_cancel_left S)) (fun U ↦ Cube.fourierCoeff G0 U * Cube.chi U a)
    rw [e1, sum_congr rfl fun S _ ↦ e2 S, sum_const, card_univ, Fintype.card_finset,
      nsmul_eq_mul, ← hn]
    push_cast
    field_simp
    rfl

/-- The Fourier coefficients of the values of `g` on the cube vanish on sets of size above
`min (deg g) n`. -/
private theorem card_le_of_fourierCoeff_ne_zero (g : MvPolynomial τ ℝ) {U : Finset τ}
    (h : Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) U ≠ 0) :
    U.card ≤ min g.totalDegree (Fintype.card τ) := by
  refine le_min (by_contra fun hlt ↦ h ?_) (card_le_univ U)
  rw [Cube.fourierCoeff, Cube.sum_eval_mul_chi_eq_zero g (not_le.1 hlt), zero_div]

/-- Completeness on the cube in degree `D = max (2K) (deg g)`, with no hypotheses in any term of the
proof, and
size `(4 D + 1) 18^n ‖g‖₁`, for `d` and a translation `A` as in `exists_isSumSq_eval_eq`. -/
private theorem boolean_complete_of_translation (g : MvPolynomial τ ℝ)
    (hg : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → 0 ≤ eval x g) (A : Finset τ → Finset τ) (K d : ℕ)
    (hdeg : ∀ U, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) U ≠ 0 → U.card ≤ d)
    (hA : ∀ S T, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) (symmDiff S T) ≠ 0 →
      A S = A T)
    (hK : ∀ S, (symmDiff S (A S)).card + d ≤ K ∨
      Fintype.card τ - (symmDiff S (A S)).card ≤ K) :
    Derives (booleanSystem univ id) (max (2 * K) g.totalDegree) 0
      (((4 * max (2 * K) g.totalDegree + 1 : ℕ) : ℝ) * 18 ^ Fintype.card τ * coeffNorm1 g) g := by
  obtain ⟨G, hGsos, hGdeg, hGn, hGeval⟩ := exists_isSumSq_eval_eq g hg A K d hdeg hA hK
  set n := Fintype.card τ with hn
  set D := max (2 * K) g.totalDegree with hD
  have hg0 := coeffNorm1_nonneg g
  -- `g - G` vanishes on the cube, so it is a derived equality.
  have hI := Cube.derivesEq_of_eval_point_eq_zero (e := g - G) le_rfl fun a ↦ by
    rw [map_sub, hGeval, sub_self]
  have hId : (g - G).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le (le_max_right _ _) (hGdeg.trans (le_max_left _ _)))
  have hIn : coeffNorm1 (g - G) ≤ (1 + 18 ^ n) * coeffNorm1 g := by
    have := coeffNorm1_sub_le g G
    linarith
  have h₁ := of_isSumSq (k := D) (q := 0) (Z := 18 ^ n * coeffNorm1 g) (booleanSystem univ id)
    hGsos (hGdeg.trans (le_max_left _ _)) hGn
  have h₂ := (hI.derives (q := 0)).mono hId (Z' := 2 * D * ((1 + 18 ^ n) * coeffNorm1 g)) (by
    have hD' : ((g - G).totalDegree : ℝ) ≤ D := by exact_mod_cast hId
    exact mul_le_mul (by linarith) hIn (coeffNorm1_nonneg _) (by positivity))
  refine ((h₁.add h₂).mono_size ?_).congr (by ring)
  have h18 : (1 : ℝ) ≤ 18 ^ n := one_le_pow₀ (by norm_num)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  push_cast
  linarith [mul_nonneg hD0 hg0,
    mul_nonneg (mul_nonneg hD0 hg0) (by linarith : (0 : ℝ) ≤ 18 ^ n - 1)]

omit [DecidableEq τ] in
/-- **Completeness on the cube**: a polynomial `g` in Boolean variables `xᵢ = X i`, `i : τ`, that
is nonnegative on `{0, 1}^τ` is a sum of squares modulo the equalities `xᵢ² = xᵢ`, in degree
`D = max (2K) (deg g)`, `K = ⌊(n + min (deg g) n)/2⌋`, `n = |τ|`, with no hypotheses in
any term of the proof, and size `(4 D + 1) 18^n ‖g‖₁`. For `deg g ≥ n` the degree is
`max (2n) (deg g)`.

Known; for the semidefinite relaxation (the dual of these proofs), in this degree, in [STKI17]
(squares of degree `⌈(n + deg g - 1)/2⌉`). -/
theorem boolean_complete (g : MvPolynomial τ ℝ)
    (hg : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → 0 ≤ eval x g) :
    Derives (booleanSystem univ id)
      (max (2 * ((Fintype.card τ + min g.totalDegree (Fintype.card τ)) / 2)) g.totalDegree) 0
      (((4 * max (2 * ((Fintype.card τ + min g.totalDegree (Fintype.card τ)) / 2))
        g.totalDegree + 1 : ℕ) : ℝ) * 18 ^ Fintype.card τ * coeffNorm1 g) g := by
  classical
  exact boolean_complete_of_translation g hg (fun _ ↦ ∅) _ (min g.totalDegree (Fintype.card τ))
    (fun _ ↦ card_le_of_fourierCoeff_ne_zero g) (fun _ _ _ ↦ rfl) fun _ ↦ by omega

omit [Fintype τ] in
/-- `|S ∆ {i}| = |S| ± 1` has the other parity. -/
private theorem card_symmDiff_singleton_mod_two_ne (S : Finset τ) (i : τ) :
    (symmDiff S {i}).card % 2 ≠ S.card % 2 := by
  by_cases hi : i ∈ S
  · have e : symmDiff S {i} = S.erase i := by
      ext x
      by_cases hx : x = i <;> simp [mem_symmDiff, hx, hi]
    have := card_pos.2 ⟨i, hi⟩
    rw [e, card_erase_of_mem hi]
    omega
  · have e : symmDiff S {i} = insert i S := by
      ext x
      by_cases hx : x = i <;> simp [mem_symmDiff, hx, hi]
    rw [e, card_insert_of_notMem hi]
    omega

omit [DecidableEq τ] in
/-- **Completeness on the cube for even polynomials**: a polynomial `g` in Boolean variables
`xᵢ = X i`, `i : τ`, that is nonnegative on `{0, 1}^τ` and satisfies `g(1 - x) = g(x)` there
(only even-degree monomials in the `±1` coordinates `1 - 2xᵢ`, e.g. Max-Cut) is a sum of squares
modulo the equalities `xᵢ² = xᵢ`, in degree `D = max (2K) (deg g)`,
`K = ⌊(n - 1)/2⌋ + ⌊min (deg g) n / 2⌋`, `n = |τ|`, with no hypotheses in any term of the proof, and
size
`(4 D + 1) 18^n ‖g‖₁`.

Known; for `g(1 - x) = g(x)`, also in this degree in [STKI17, §4] (only even-degree monomials in
`±1` coordinates; squares of degree `⌈(n + deg g - 2)/2⌉`), which extends [FSP16, Theorem 2]
(quadratic forms). -/
theorem boolean_complete_of_symm (g : MvPolynomial τ ℝ)
    (hg : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → 0 ≤ eval x g)
    (hs : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → eval (fun i ↦ 1 - x i) g = eval x g) :
    Derives (booleanSystem univ id)
      (max (2 * ((Fintype.card τ - 1) / 2 + min g.totalDegree (Fintype.card τ) / 2))
        g.totalDegree) 0
      (((4 * max (2 * ((Fintype.card τ - 1) / 2 + min g.totalDegree (Fintype.card τ) / 2))
        g.totalDegree + 1 : ℕ) : ℝ) * 18 ^ Fintype.card τ * coeffNorm1 g) g := by
  classical
  have hs' : ∀ a : τ → Bool, eval (Cube.point fun i ↦ !a i) g = eval (Cube.point a) g :=
    fun a ↦ by
      have e : (Cube.point fun i ↦ !a i) = fun i ↦ 1 - Cube.point a i := funext fun i ↦ by
        unfold Cube.point
        cases h : a i <;> simp [h]
      rw [e, hs _ (Cube.point_mem a)]
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨i₀⟩⟩
  · -- No coordinates: every level is `0`.
    have h0 : Fintype.card τ = 0 := Fintype.card_eq_zero
    refine boolean_complete_of_translation g hg (fun _ ↦ ∅) _ 0
      (fun U _ ↦ (card_le_univ U).trans h0.le) (fun _ _ _ ↦ rfl) fun S ↦ ?_
    have := card_le_univ (symmDiff S ((fun _ ↦ (∅ : Finset τ)) S))
    omega
  -- Translate the sets `S` with `|S| + j` even by `{i₀}`, `j = ⌊(n - d)/2⌋`: every level
  -- `|S ∆ A(S)|` then has the parity of `j + 1`.
  have hn : 0 < Fintype.card τ := Fintype.card_pos_iff.2 ⟨i₀⟩
  -- The Fourier support has even sizes, at most `d = 2 ⌊min (deg g) n / 2⌋`.
  have hdeg : ∀ U, Cube.fourierCoeff (fun a ↦ eval (Cube.point a) g) U ≠ 0 →
      U.card ≤ 2 * (min g.totalDegree (Fintype.card τ) / 2) := fun U hU ↦ by
    have h₁ := card_le_of_fourierCoeff_ne_zero g hU
    have e : symmDiff U (∅ : Finset τ) = U := by rw [← bot_eq_empty, symmDiff_bot]
    have h₂ := Nat.even_iff.1 (Cube.even_card_add_card_of_fourierCoeff_ne_zero
      (g := fun a ↦ eval (Cube.point a) g) hs' (S := U) (T := ∅) (by rw [e]; exact hU))
    rw [card_empty, add_zero] at h₂
    omega
  have hd : min g.totalDegree (Fintype.card τ) ≤ Fintype.card τ := min_le_right _ _
  set j := (Fintype.card τ - 2 * (min g.totalDegree (Fintype.card τ) / 2)) / 2 with hj
  refine boolean_complete_of_translation g hg (fun S ↦ if (S.card + j) % 2 = 0 then {i₀} else ∅)
    _ _ hdeg (fun S T h ↦ ?_) fun S ↦ ?_
  · have he := Nat.even_iff.1 (Cube.even_card_add_card_of_fourierCoeff_ne_zero
      (g := fun a ↦ eval (Cube.point a) g) hs' h)
    split_ifs <;> first | rfl | omega
  · have hlev : (symmDiff S (if (S.card + j) % 2 = 0 then {i₀} else ∅)).card % 2 ≠ j % 2 := by
      split_ifs with h
      · have := card_symmDiff_singleton_mod_two_ne S i₀
        omega
      · rw [← bot_eq_empty, symmDiff_bot]
        omega
    have := card_le_univ (symmDiff S (if (S.card + j) % 2 = 0 then {i₀} else ∅))
    omega

end Derives

end SoS
