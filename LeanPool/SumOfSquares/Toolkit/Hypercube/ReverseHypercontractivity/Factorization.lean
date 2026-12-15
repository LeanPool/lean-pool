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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dividing Gram matrices of complex polynomials

For a matrix `F` of complex polynomials (rows `ι`, columns `κ`), `F^⋆ F` (`Polynomial.conjGram`)
is the matrix of the Hermitian products `∑ᵣ conj(F r i) F r j` of its columns, where `conj p`
conjugates the coefficients of `p`; at a real `t` it is the Gram matrix of the columns of `F(t)`.

* `Polynomial.conjGram_unitary`: `(V F)^⋆ (V F) = F^⋆ F` for a unitary matrix `V`.
* **Removing a factor** (`Polynomial.exists_conjGram_eq_of_eq_mul`): if
  `F^⋆ F = (t - z)(t - z_bar) H`, then `H = G^⋆ G` for a matrix `G` with the same rows and
  `deg G ≤ deg F - 1`.
* `Polynomial.exists_quadratic_dvd`: a real polynomial of positive degree without real roots has
  a real factor `(t - z)(t - z_bar)`.
* **Removing a real factor** (`Polynomial.exists_conjGram_eq_of_eq_map_mul`): if `F^⋆ F = B H`
  for a monic real `B` of degree `2n` without real roots, then `H = G^⋆ G` for a matrix `G` with
  the same rows and `deg G ≤ deg F - n`.

**Proof.** At `t = z` the hypothesis says that the columns of `F(z_bar)` are orthogonal to those of
`F(z)`. A unitary `V` diagonalizing `F(z) F(z)^⋆` makes every row of `V F(z)` or of `V F(z_bar)`
vanish: a row with eigenvalue `0` vanishes in `V F(z)`, and the other rows vanish in `V F(z_bar)`,
as `(V F(z_bar))^⋆ (V F(z)) (V F(z))^⋆ = 0`. So each row of `V F` is `(t - w)` times a row of `G`,
for `w = z` or `w = z_bar`, and `(t - w_bar)(t - w) = (t - z)(t - z_bar)`. For a real factor `B`,
by the
fundamental theorem of algebra `B` has a root `z`, not real, so `(t - z)(t - z_bar)` is a real
quadratic factor of `B`; remove one at a time.
-/

@[expose] public section

namespace Polynomial

open Finset ComplexConjugate

variable {ι κ : Type*} [Fintype ι]

/-- The Gram matrix `F^⋆ F` of the columns of a matrix `F` of complex polynomials:
`∑ᵣ conj(F r i) F r j`, where `conj` conjugates the coefficients. -/
noncomputable def conjGram (F : ι → κ → ℂ[X]) (i j : κ) : ℂ[X] :=
  ∑ r, (F r i).map (starRingEnd ℂ) * F r j

/-- Conjugating the coefficients commutes with evaluation at the conjugate point. -/
theorem eval_map_conj (p : ℂ[X]) (z : ℂ) :
    (p.map (starRingEnd ℂ)).eval z = conj (p.eval (conj z)) := by
  rw [eval_map, ← eval₂_id, hom_eval₂, RingHom.comp_id, Complex.conj_conj]

/-- **Unitary invariance**: `(V F)^⋆ (V F) = F^⋆ F` for a unitary matrix `V`. -/
theorem conjGram_unitary [DecidableEq ι] {V : Matrix ι ι ℂ} (hV : V.conjTranspose * V = 1)
    (F : ι → κ → ℂ[X]) : conjGram (fun r j ↦ ∑ s, C (V r s) * F s j) = conjGram F := by
  funext i j
  have hδ : ∀ s u, ∑ r, star (V r s) * V r u = if s = u then 1 else 0 := fun s u ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV s) u
  calc conjGram (fun r j ↦ ∑ s, C (V r s) * F s j) i j
      = ∑ r, ∑ s, ∑ u, C (star (V r s) * V r u) * ((F s i).map (starRingEnd ℂ) * F u j) := by
        simp only [conjGram, Polynomial.map_sum, Polynomial.map_mul, map_C, sum_mul_sum]
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun u _ ↦ ?_
        rw [C_mul, RCLike.star_def]
        ring
    _ = ∑ s, ∑ u, C (∑ r, star (V r s) * V r u) * ((F s i).map (starRingEnd ℂ) * F u j) := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_comm]
        simp only [map_sum, sum_mul]
    _ = conjGram F i j := by
        simp only [hδ, conjGram, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, ite_true]

open scoped ComplexOrder in
/-- If `W^⋆ Z = 0`, a unitary `V` makes every row of `V Z` or of `V W` vanish: `V` diagonalizes
`Z Z^⋆`. -/
private theorem exists_unitary_rows_eq_zero [DecidableEq ι] [Finite κ] {Z W : Matrix ι κ ℂ}
    (h : W.conjTranspose * Z = 0) : ∃ V : Matrix ι ι ℂ, V.conjTranspose * V = 1 ∧
      ∀ r, (∀ j, (V * Z) r j = 0) ∨ ∀ j, (V * W) r j = 0 := by
  have := Fintype.ofFinite κ
  have hS := Matrix.isHermitian_mul_conjTranspose_self Z
  set U := hS.eigenvectorUnitary
  set V : Matrix ι ι ℂ := star (U : Matrix ι ι ℂ)
  have hV : V.conjTranspose * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
    exact Unitary.coe_mul_star_self U
  have hD : (V * Z) * (V * Z).conjTranspose =
      Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    rw [← hS.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_apply,
      Matrix.conjTranspose_mul]
    simp only [V, U, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Unitary.coe_star]
  refine ⟨V, hV, fun r ↦ ?_⟩
  by_cases hev : hS.eigenvalues r = 0
  · left
    have hr := congrFun (congrFun hD r) r
    rw [Matrix.diagonal_apply_eq, Function.comp_apply, hev, RCLike.ofReal_zero,
      Matrix.mul_apply] at hr
    simp only [Matrix.conjTranspose_apply] at hr
    exact congrFun (dotProduct_self_star_eq_zero.1 hr)
  · right
    have hWZ : (V * W).conjTranspose * (V * Z) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.conjTranspose, hV,
        Matrix.one_mul, h]
    have h0 : (V * W).conjTranspose * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues : ι → ℂ) =
        0 := by
      rw [← hD, ← Matrix.mul_assoc, hWZ, Matrix.zero_mul]
    intro j
    have hj := congrFun (congrFun h0 j) r
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply] at hj
    simpa using (mul_eq_zero.1 hj).resolve_right (RCLike.ofReal_ne_zero (K := ℂ).2 hev)

/-- At a common root `z` of the entries of `F^⋆ F`, the columns of `F(z_bar)` are orthogonal to
those
of `F(z)`. -/
private theorem conjTranspose_mul_eval_eq_zero {F : ι → κ → ℂ[X]} {z : ℂ}
    (h : ∀ i j, (conjGram F i j).eval z = 0) :
    (Matrix.of fun r j ↦ (F r j).eval (conj z)).conjTranspose *
      Matrix.of (fun r j ↦ (F r j).eval z) = 0 := by
  ext i j
  simpa [conjGram, eval_finsetSum, eval_mul, eval_map_conj, Matrix.mul_apply] using h i j

/-- **Removing a factor `(t - z)(t - z_bar)`**: if `F^⋆ F = (t - z)(t - z_bar) H` and `deg F ≤ d
+ 1`,
then `H = G^⋆ G` for a matrix `G` with the same rows and `deg G ≤ d`. -/
theorem exists_conjGram_eq_of_eq_mul [Finite κ] {z : ℂ} {d : ℕ}
    {F : ι → κ → ℂ[X]} (hF : ∀ r j, (F r j).natDegree ≤ d + 1) {H : κ → κ → ℂ[X]}
    (h : ∀ i j, conjGram F i j = (X - C z) * (X - C (conj z)) * H i j) :
    ∃ G : ι → κ → ℂ[X], (∀ r j, (G r j).natDegree ≤ d) ∧ conjGram G = H := by
  classical
  obtain ⟨V, hV, hrow⟩ := exists_unitary_rows_eq_zero
    (conjTranspose_mul_eval_eq_zero (F := F) (z := z) fun i j ↦ by simp [h])
  set F' : ι → κ → ℂ[X] := fun r j ↦ ∑ s, C (V r s) * F s j
  have heval : ∀ w r j, (F' r j).eval w = (V * Matrix.of fun r j ↦ (F r j).eval w) r j :=
    fun w r j ↦ by simp [F', eval_finsetSum, Matrix.mul_apply]
  have hw : ∀ r, ∃ w, (w = z ∨ w = conj z) ∧ ∀ j, (F' r j).IsRoot w := fun r ↦ by
    rcases hrow r with h0 | h0
    · exact ⟨z, Or.inl rfl, fun j ↦ by rw [IsRoot.def, heval]; exact h0 j⟩
    · exact ⟨conj z, Or.inr rfl, fun j ↦ by rw [IsRoot.def, heval]; exact h0 j⟩
  choose w hwz hroot using hw
  have hdiv : ∀ r j, ∃ g : ℂ[X], F' r j = (X - C (w r)) * g ∧ g.natDegree ≤ d := fun r j ↦ by
    refine ⟨F' r j /ₘ (X - C (w r)), (mul_divByMonic_eq_iff_isRoot.2 (hroot r j)).symm, ?_⟩
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    have : (F' r j).natDegree ≤ d + 1 :=
      natDegree_sum_le_of_forall_le _ _ fun s _ ↦ (natDegree_C_mul_le _ _).trans (hF s j)
    omega
  choose G hG hGd using hdiv
  refine ⟨G, hGd, ?_⟩
  funext i j
  have hq : ∀ r, (X - C (w r)).map (starRingEnd ℂ) * (X - C (w r)) =
      (X - C z) * (X - C (conj z)) := fun r ↦ by
    rcases hwz r with hr | hr <;> rw [hr] <;> simp [mul_comm]
  have hFG : conjGram F' i j = (X - C z) * (X - C (conj z)) * conjGram G i j := by
    simp only [conjGram, mul_sum, hG, Polynomial.map_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← hq r]
    ring
  refine mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero z) (X_sub_C_ne_zero (conj z))) ?_
  rw [← hFG, conjGram_unitary hV, h]

/-- A real polynomial of positive degree without real roots has a monic quadratic factor
`(t - z)(t - z_bar)`. -/
theorem exists_quadratic_dvd {B : ℝ[X]} (hB : 0 < B.natDegree) (hroot : ∀ t : ℝ, B.eval t ≠ 0) :
    ∃ (z : ℂ) (q : ℝ[X]), q.Monic ∧ q.natDegree = 2 ∧ q ∣ B ∧
      q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (conj z)) := by
  set φ := algebraMap ℝ ℂ
  have hφ : (starRingEnd ℂ).comp φ = φ := RingHom.ext fun x ↦ Complex.conj_ofReal x
  obtain ⟨z, hz⟩ := Complex.exists_root (f := B.map φ)
    (by rwa [degree_map, ← natDegree_pos_iff_degree_pos])
  have hz' : (B.map φ).IsRoot (conj z) := by
    rw [IsRoot.def, eval_map, ← Complex.conj_conj (conj z), Complex.conj_conj, ← hφ,
      ← hom_eval₂, ← eval_map, hz.eq_zero, map_zero]
  have hne : conj z ≠ z := fun h ↦ hroot z.re <| by
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using Complex.conj_eq_iff_im.1 h)
    have h0 := hz.eq_zero
    rw [hzr, eval_map] at h0
    exact φ.injective (((eval₂_at_apply φ z.re).symm.trans h0).trans (map_zero φ).symm)
  set q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
  have hq : q.map φ = (X - C z) * (X - C (conj z)) := by
    simp only [q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C]
    rw [show φ (2 * z.re) = z + conj z from (Complex.add_conj z).symm,
      show φ (Complex.normSq z) = z * conj z from (Complex.mul_conj z).symm, C_add, C_mul]
    ring
  have hmon : ((X - C z) * (X - C (conj z))).Monic := (monic_X_sub_C z).mul (monic_X_sub_C _)
  have hqm : q.Monic := by rw [← monic_map_iff (f := φ), hq]; exact hmon
  refine ⟨z, q, hqm, ?_, ?_, hq⟩
  · rw [← natDegree_map_eq_of_injective φ.injective, hq, (monic_X_sub_C z).natDegree_mul
      (monic_X_sub_C _), natDegree_X_sub_C, natDegree_X_sub_C]
  · rw [← map_dvd_map φ φ.injective hqm, hq]
    obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 hz
    have hP' : P.IsRoot (conj z) := by
      have h0 := hz'.eq_zero
      rw [hP, eval_mul, eval_sub, eval_X, eval_C] at h0
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.2 hP'
    exact ⟨P₂, by rw [hP, hP₂, mul_assoc]⟩

/-- **Removing a real factor**: if `F^⋆ F = B H` for a monic real `B` of degree `2n` without real
roots and `deg F ≤ d + n`, then `H = G^⋆ G` for a matrix `G` with the same rows and
`deg G ≤ d`. -/
theorem exists_conjGram_eq_of_eq_map_mul [Finite κ] (n : ℕ) {B : ℝ[X]}
    (hB : B.Monic) (hdeg : B.natDegree = 2 * n) (hroot : ∀ t : ℝ, B.eval t ≠ 0) {d : ℕ}
    {F : ι → κ → ℂ[X]} (hF : ∀ r j, (F r j).natDegree ≤ d + n) {H : κ → κ → ℂ[X]}
    (h : ∀ i j, conjGram F i j = B.map (algebraMap ℝ ℂ) * H i j) :
    ∃ G : ι → κ → ℂ[X], (∀ r j, (G r j).natDegree ≤ d) ∧ conjGram G = H := by
  induction n generalizing B F H with
  | zero =>
    rw [eq_one_of_monic_natDegree_zero hB hdeg] at h
    refine ⟨F, hF, ?_⟩
    funext i j
    simpa using h i j
  | succ n ih =>
    obtain ⟨z, q, hq, hq2, ⟨B', rfl⟩, hqz⟩ := exists_quadratic_dvd (by omega) hroot
    have hB' : B'.Monic := hq.of_mul_monic_left hB
    obtain ⟨G, hG, hGF⟩ := exists_conjGram_eq_of_eq_mul (z := z) (d := d + n)
      (H := fun i j ↦ B'.map (algebraMap ℝ ℂ) * H i j) (fun r j ↦ (hF r j).trans (by omega))
      fun i j ↦ by rw [h, Polynomial.map_mul, hqz, mul_assoc]
    refine ih hB' (by rw [hq.natDegree_mul hB', hq2] at hdeg; omega) (fun t ↦ ?_) hG
      fun i j ↦ by rw [hGF]
    have := hroot t
    rw [eval_mul] at this
    exact right_ne_zero_of_mul this

end Polynomial
