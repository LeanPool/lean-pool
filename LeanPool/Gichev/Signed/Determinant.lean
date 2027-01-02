/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Factors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-! # Independence of the local determinants, including singular zeros

A multiple of the determinant in the ideal (f, g) has multiplier vanishing
at the corresponding point. This follows directly from the adjugate and
the two syzygies of a coprime pair. No simplicity or leading-term
assumption at infinity is required. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset

variable {n : ℕ} {f g h : Form} {p : Point}

/-- The two linear forms cutting out the chosen line. -/
def U (p : Point) : Form := X 0 - C p.1 * X 2
/-- The second translated homogeneous coordinate `Y - p₂ Z` centered at `p`. -/
def V (p : Point) : Form := X 1 - C p.2 * X 2

theorem Rows.multiplier (D : Rows n f g p) (hfg : IsRelPrime f g) (hg : g ≠ 0)
    (hh : h * D.det ∈ Ideal.span ({f, g} : Set Form)) : onChart h p = 0 := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hh
  have hx : U p * D.det = D.d * f - D.b * g := D.adjugate.1
  have hy : V p * D.det = D.a * g - D.c * f := D.adjugate.2
  have hx' : g ∣ (h * D.d - U p * a) * f := by
    refine ⟨h * D.b + U p * b, ?_⟩
    linear_combination -h * hx - (U p) * hab
  have hy' : g ∣ (h * D.c + V p * a) * f := by
    refine ⟨h * D.a - V p * b, ?_⟩
    linear_combination h * hy + (V p) * hab
  obtain ⟨r, hr⟩ := hfg.symm.dvd_of_dvd_mul_right hx'
  obtain ⟨s, hs⟩ := hfg.symm.dvd_of_dvd_mul_right hy'
  have he : h = U p * s + V p * r := by
    apply mul_right_cancel₀ hg
    have hg' : g = D.c * U p + D.d * V p := D.second
    linear_combination h * hg' + (U p) * hs + (V p) * hr
  rw [onChart, he]
  simp [U, V, affine]

theorem Rows.not_mem (D : Rows n f g p) (hfg : IsRelPrime f g) (hg : g ≠ 0) :
    D.det ∉ Ideal.span ({f, g} : Set Form) := by
  intro hd
  have he := D.multiplier hfg hg (h := 1) (by rwa [one_mul])
  simp [onChart] at he

theorem Rows.killed (D : Rows n f g p) (t : ℝ) :
    (U p + C t * V p) * D.det ∈ Ideal.span ({f, g} : Set Form) := by
  apply Ideal.mem_span_pair.mpr
  refine ⟨D.d - C t * D.c, C t * D.a - D.b, ?_⟩
  have hx : U p * D.det = D.d * f - D.b * g := D.adjugate.1
  have hy : V p * D.det = D.a * g - D.c * f := D.adjugate.2
  linear_combination -hx - (C t) * hy

variable {P : Type} [Fintype P]

theorem Chart.independent_ideal (D : Chart P n f g) (hfg : IsRelPrime f g) (hg : g ≠ 0)
    (a : P → ℝ) (ha : (∑ i, a i • (D.rows i).det) ∈ Ideal.span ({f, g} : Set Form)) :
    ∀ i, a i = 0 := by
  classical
  let I := Ideal.span ({f, g} : Set Form)
  obtain ⟨t, ht⟩ := separating_projection D.center D.distinct
  let l (j : P) := U (D.center j) + C t * V (D.center j)
  intro i
  let m := ∏ j ∈ univ.erase i, l j
  have hn : onChart m (D.center i) ≠ 0 := by
    rw [onChart, show m = ∏ j ∈ univ.erase i, l j from rfl, map_prod]
    refine prod_ne_zero_iff.mpr fun j hj h => (mem_erase.mp hj).1 (ht ?_)
    simp [l, U, V, affine] at h
    dsimp only
    linear_combination -h
  have hx : (∑ j ∈ univ.erase i, m * (a j • (D.rows j).det)) ∈ I := by
    refine I.sum_mem fun j hj => ?_
    obtain ⟨r, hr⟩ : l j ∣ m := dvd_prod_of_mem l hj
    rw [hr, smul_eq_C_mul, show l j * r * (C (a j) * (D.rows j).det) =
      (r * C (a j)) * (l j * (D.rows j).det) by ring]
    exact I.mul_mem_left _ ((D.rows j).killed t)
  have hy : m * (∑ j, a j • (D.rows j).det) ∈ I := I.mul_mem_left m ha
  rw [mul_sum, ← add_sum_erase _ _ (mem_univ i)] at hy
  have hz : (m * C (a i)) * (D.rows i).det ∈ I := by
    rw [mul_assoc, ← smul_eq_C_mul]
    exact (I.add_mem_iff_left hx).mp hy
  have he := (D.rows i).multiplier hfg hg hz
  rw [onChart, map_mul, eval_C] at he
  exact (mul_eq_zero.mp he).resolve_left hn

omit [Fintype P] in
theorem Chart.independent_reduction [Finite P] {A : Type} [AddCommGroup A] [Module ℝ A]
    (D : Chart P n f g) (hfg : IsRelPrime f g) (hg : g ≠ 0)
    (r : Form →ₗ[ℝ] A)
    (hr : ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → r p = 0 →
      p ∈ Ideal.span ({f, g} : Set Form)) :
    LinearIndependent ℝ (fun i => r (D.rows i).det) := by
  let := Fintype.ofFinite P
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply D.independent_ideal hfg hg a
  apply hr
  · apply IsHomogeneous.sum
    intro i _
    rw [smul_eq_C_mul]
    exact (D.rows i).homogeneous.C_mul _
  · simpa only [map_sum, map_smul] using ha

end ForgetDB.Harmonics.Signed
