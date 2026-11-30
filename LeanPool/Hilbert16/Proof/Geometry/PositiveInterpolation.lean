/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Degrees
public import LeanPool.Hilbert16.Algebra.MvPolynomial.UnivariateLiftDegree
public import Mathlib.Basic.Real.Basic

/-!
# Positive squared Lagrange interpolation on a horizontal grid

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–203.
The standing assumption `s ≥ 2` is at line 166. This is the construction in DAG node
`G02_PositiveInterpolation`: coordinate `0` is the abscissa and coordinate `1` is the height.
The source has no empty rows. For the DAG's extension to arbitrary rows with at most `2s`
nodes, an empty row contributes the constant polynomial `1`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

/-- The inner squared Lagrange interpolant from §2.2, lines 199–203 of the source TeX.
For an empty row we use `1`, as specified by `G02_PositiveInterpolation`; using the empty
sum instead would destroy strict positivity at that row height. Values of `d` outside `R`
are unused. The construction supplies all polynomial coefficients explicitly. -/
def positiveInterpolationRow (R : Finset ℝ) (d : ℝ → ℝ) : Polynomial ℝ := by
  classical
  exact if R.Nonempty then ∑ r ∈ R, Polynomial.C (d r) * Lagrange.basis R id r ^ 2 else 1

/-- The bivariate squared tensor Lagrange polynomial of §2.2, lines 199–203 of the source
TeX. The outer basis uses the row heights `c`; `positiveInterpolationRow` supplies each
inner polynomial. `Polynomial.eval₂` embeds these polynomials in coordinates `1` and `0`
respectively, so this is an actual element of `MvPolynomial (Fin 2) ℝ`. -/
def positiveInterpolant {s : ℕ} (c : Fin (2 * s + 1) → ℝ)
    (R : Fin (2 * s + 1) → Finset ℝ) (d : Fin (2 * s + 1) → ℝ → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ j : Fin (2 * s + 1),
    (Lagrange.basis Finset.univ c j).eval₂ MvPolynomial.C (MvPolynomial.X 1) ^ 2 *
      (positiveInterpolationRow (R j) (d j)).eval₂ MvPolynomial.C (MvPolynomial.X 0)

/-- Positive interpolation with the source degree budget.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–203,
with `s ≥ 2` from line 166; DAG node `G02_PositiveInterpolation`.

Proof: Write `L_j = Lagrange.basis univ c j`, and for `r ∈ R j` write
`B_{j,r} = Lagrange.basis (R j) id r`. Injectivity of `c` gives distinct heights, and
the inner nodes are distinct because they form a finite set. In a nonempty row,
`Lagrange.sum_basis` gives `∑ r ∈ R j, B_{j,r} = 1`. After evaluation at any real `x`,
some basis value is nonzero. Its square times the strictly positive datum is positive;
all other terms are nonnegative. Thus the row polynomial is positive at every `x`.
For an empty row it is the constant `1`, with the same conclusion. Applying
`Lagrange.sum_basis` to the nonempty outer index set gives, at any real `y`, some
nonzero `L_j(y)`. The corresponding outer summand is strictly positive and the others
are nonnegative. Evaluation commutes with the coordinate lifts, sums, products and
powers, so this proves strict positivity on the entire plane.

At a prescribed point `(r,c j)`, `Lagrange.eval_basis_self` and
`Lagrange.eval_basis_of_ne` make the outer basis values the Kronecker delta at `j`.
Since `r ∈ R j`, that row is nonempty; the same two identities make its inner basis
values the Kronecker delta at `r`. The double sum therefore evaluates to `d j r`.

For the degree bound, `Lagrange.natDegree_basis` gives outer degree `2*s` and inner
degree `(R j).card - 1`. Alternatively, expand each basis into its normalized linear
factors. Embedding a linear factor in either coordinate has total degree at most one,
so the product bounds give the same upper degrees after embedding. Squaring the outer
factor gives total degree at most `4*s`. In a nonempty row, the cardinal bound gives
inner squared degree at most `2*(2*s-1) = 4*s-2`; constants and sums do not increase this
bound. An empty row has degree zero, also within this bound. Products add the bounds
and the outer sum preserves them, giving total degree at most `8*s-2`.

The construction is independent for each of the three weight tables in §2.2. For a
fixed grid its coefficients depend linearly on the nonempty-row data (affinely if
empty rows occur). In particular the formula also defines the parameter family used
at line 213; the conclusions apply at each parameter where the nodal data stay positive.
-/
theorem positiveInterpolation (s : ℕ) (hs : 2 ≤ s)
    (c : Fin (2 * s + 1) → ℝ) (hc : Function.Injective c)
    (R : Fin (2 * s + 1) → Finset ℝ) (hR : ∀ j, (R j).card ≤ 2 * s)
    (d : Fin (2 * s + 1) → ℝ → ℝ) (hd : ∀ j, ∀ r ∈ R j, 0 < d j r) :
    let W := positiveInterpolant c R d
    (∀ z : Fin 2 → ℝ, 0 < MvPolynomial.eval z W) ∧
      (∀ j, ∀ r ∈ R j,
        MvPolynomial.eval (fun k : Fin 2 ↦ if k = 0 then r else c j) W = d j r) ∧
      W.totalDegree ≤ 8 * s - 2 := by
  classical
  dsimp only
  have heval (p : Polynomial ℝ) (i : Fin 2) (z : Fin 2 → ℝ) :
      MvPolynomial.eval z (p.eval₂ MvPolynomial.C (MvPolynomial.X i)) = p.eval (z i) := by
    have hcomp : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [Polynomial.hom_eval₂, hcomp, MvPolynomial.eval_X]
    rfl
  have hW (z : Fin 2 → ℝ) :
      MvPolynomial.eval z (positiveInterpolant c R d) =
        ∑ j, (Lagrange.basis Finset.univ c j).eval (z 1) ^ 2 *
          (positiveInterpolationRow (R j) (d j)).eval (z 0) := by
    simp only [positiveInterpolant, map_sum, map_mul, map_pow, heval]
  have hrow_pos (j : Fin (2 * s + 1)) (x : ℝ) :
      0 < (positiveInterpolationRow (R j) (d j)).eval x := by
    by_cases hne : (R j).Nonempty
    · have hsum : ∑ r ∈ R j, (Lagrange.basis (R j) id r).eval x = 1 := by
        simpa only [Polynomial.eval_finsetSum, Polynomial.eval_one] using
          congrArg (Polynomial.eval x) (Lagrange.sum_basis Function.injective_id.injOn hne)
      obtain ⟨r, hr, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (∑ r ∈ R j, (Lagrange.basis (R j) id r).eval x) ≠ 0 by rw [hsum]; exact one_ne_zero)
      simp only [positiveInterpolationRow, ite_eq_left hne, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      exact Finset.sum_pos' (fun r hr ↦ mul_nonneg (hd j r hr).le (sq_nonneg _))
        ⟨r, hr, mul_pos (hd j r hr) (sq_pos_of_ne_zero hval)⟩
    · simp [positiveInterpolationRow, hne]
  have hrow_eval (j : Fin (2 * s + 1)) (r : ℝ) (hr : r ∈ R j) :
      (positiveInterpolationRow (R j) (d j)).eval r = d j r := by
    simp only [positiveInterpolationRow, ite_eq_left (show (R j).Nonempty from ⟨r, hr⟩),
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    rw [Finset.sum_eq_single r]
    · have hself : (Lagrange.basis (R j) id r).eval r = 1 :=
        Lagrange.eval_basis_self Function.injective_id.injOn hr
      simp [hself]
    · intro t ht htr
      have hother : (Lagrange.basis (R j) id t).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) htr hr
      simp [hother]
    · exact fun h ↦ (h hr).elim
  have hrow_deg (j : Fin (2 * s + 1)) :
      ((positiveInterpolationRow (R j) (d j)).eval₂ MvPolynomial.C
        (MvPolynomial.X (0 : Fin 2))).totalDegree ≤ 4 * s - 2 := by
    by_cases hne : (R j).Nonempty
    · simp only [positiveInterpolationRow, ite_eq_left hne, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro r hr
      have hbase := MvPolynomial.totalDegree_univariateLift_le
        (Lagrange.basis (R j) id r) (0 : Fin 2)
      rw [Lagrange.natDegree_basis Function.injective_id.injOn hr] at hbase
      have hpow := MvPolynomial.totalDegree_pow
        ((Lagrange.basis (R j) id r).eval₂ MvPolynomial.C
          (MvPolynomial.X (0 : Fin 2))) 2
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (d j r))
        (((Lagrange.basis (R j) id r).eval₂ MvPolynomial.C
          (MvPolynomial.X (0 : Fin 2))) ^ 2)
      rw [MvPolynomial.totalDegree_C] at hmul
      have hcard := hR j
      omega
    · simp [positiveInterpolationRow, hne]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [hW]
    have hsum : ∑ j, (Lagrange.basis Finset.univ c j).eval (z 1) = 1 := by
      simpa only [Polynomial.eval_finsetSum, Polynomial.eval_one] using
        congrArg (Polynomial.eval (z 1))
          (Lagrange.sum_basis hc.injOn (Finset.univ_nonempty :
            (Finset.univ : Finset (Fin (2 * s + 1))).Nonempty))
    obtain ⟨j, hj, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ j, (Lagrange.basis Finset.univ c j).eval (z 1)) ≠ 0 by
        rw [hsum]; exact one_ne_zero)
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (hrow_pos j (z 0)).le)
      ⟨j, hj, mul_pos (sq_pos_of_ne_zero hval) (hrow_pos j (z 0))⟩
  · intro j r hr
    rw [hW]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ j), hrow_eval j r hr]
      simp
    · intro k hk hkj
      rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j)]
      simp
    · simp
  · unfold positiveInterpolant
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    have hbase := MvPolynomial.totalDegree_univariateLift_le
      (Lagrange.basis Finset.univ c j) (1 : Fin 2)
    rw [Lagrange.natDegree_basis hc.injOn (Finset.mem_univ j)] at hbase
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hbase
    have hpow := MvPolynomial.totalDegree_pow
      ((Lagrange.basis Finset.univ c j).eval₂ MvPolynomial.C
        (MvPolynomial.X (1 : Fin 2))) 2
    have hmul := MvPolynomial.totalDegree_mul
      (((Lagrange.basis Finset.univ c j).eval₂ MvPolynomial.C
        (MvPolynomial.X (1 : Fin 2))) ^ 2)
      ((positiveInterpolationRow (R j) (d j)).eval₂ MvPolynomial.C
        (MvPolynomial.X (0 : Fin 2)))
    have hrow := hrow_deg j
    omega

end Hilbert16
