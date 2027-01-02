/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.HigherZeros

/-!
# Harmonic polynomials realizing the higher-dimensional examples
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Higher
open MvPolynomial Finset ComplexConjugate

variable {ι : Type} [Fintype ι] {n m : ℕ}
/-- Complex polynomials in the ambient coordinates indexed by `ι`. -/
abbrev Poly (ι : Type) := MvPolynomial ι ℂ
/-- A homogeneous polynomial of degree `n` whose Euclidean Laplacian vanishes. -/
def Solid (n : ℕ) (p : Poly ι) :=
  p.IsHomogeneous n ∧ ∑ i, pderiv i (pderiv i p) = 0

variable {p q : Poly ι}

theorem Solid.plus (hp : Solid n p) (hq : Solid n q) : Solid n (p + q) := by
  refine ⟨hp.1.add hq.1, ?_⟩
  simp only [map_add, sum_add_distrib, hp.2, hq.2, add_zero]

theorem Solid.scale (hp : Solid n p) (c : ℂ) : Solid n (C c * p) := by
  refine ⟨hp.1.C_mul c, ?_⟩
  simp only [pderiv_C_mul, ← mul_sum, hp.2, mul_zero]

theorem Solid.disjoint (hp : Solid n p) (hq : Solid m q)
    (h : ∀ i, pderiv i p = 0 ∨ pderiv i q = 0) : Solid (n + m) (p * q) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  calc
    _ = ∑ i, (pderiv i (pderiv i p) * q + p * pderiv i (pderiv i q)) := by
      apply sum_congr rfl
      intro i _
      rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
      rcases h i with hi|hi <;> simp [hi]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, hp.2, hq.2];simp

theorem single (a : ι) : Solid 1 (X a : Poly ι) := by
  classical
  refine ⟨isHomogeneous_X _ _, sum_eq_zero (fun i _ => ?_)⟩
  by_cases hi : a = i
  · rw [hi, pderiv_X_self, pderiv_one]
  · rw [pderiv_X_of_ne hi, map_zero]

/-- The power `(X a + c X b)^n` of a linear form in two coordinates. -/
def wave (a b : ι) (c : ℂ) (n : ℕ) : Poly ι := (X a + C c * X b) ^ n

omit [Fintype ι] in
theorem away {a b i : ι} (ha : a ≠ i) (hb : b ≠ i) (c : ℂ) (n : ℕ) :
    pderiv i (wave a b c n) = 0 := by
  simp [wave, pderiv_X_of_ne ha, pderiv_X_of_ne hb]

theorem pure_wave {a b : ι} (hab : a ≠ b) {c : ℂ} (hc : c ^ 2 = -1) (n : ℕ) :
    Solid n (wave a b c n) := by
  classical
  let p := wave a b c n
  have he : pderiv b p = C c * pderiv a p := by
    simp [p, wave, pderiv_X_of_ne hab, pderiv_X_of_ne hab.symm]
    ring
  have hl : pderiv b (pderiv b p) = -(pderiv a (pderiv a p)) := by
    rw [he, pderiv_C_mul, pderiv_comm b a, he, pderiv_C_mul, ← mul_assoc, ← map_mul, ← sq, hc]
    simp
  have hs : (∑ i, pderiv i (pderiv i p)) = ∑ i ∈ ({a, b} : Finset ι), pderiv i (pderiv i p) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [show pderiv i p = 0 from away (Ne.symm hi.1) (Ne.symm hi.2) _ _, map_zero]
  refine ⟨?_, hs.trans ?_⟩
  · simpa only [one_mul, wave] using
      ((isHomogeneous_X ℂ a).add ((isHomogeneous_X ℂ b).C_mul c)).pow n
  · rw [sum_pair hab, hl, add_neg_cancel]

theorem double_wave {a b u v : ι} (hab : a ≠ b) (huv : u ≠ v)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v)
    {c c' : ℂ} (hc : c ^ 2 = -1) (hc' : c' ^ 2 = -1) (n m : ℕ) :
    Solid (n + m) (wave a b c n * wave u v c' m) := by
  apply (pure_wave hab hc n).disjoint (pure_wave huv hc' m)
  intro i
  by_cases ha : a = i
  · subst i;exact Or.inr (away hau.symm hav.symm _ _)
  by_cases hb : b = i
  · subst i;exact Or.inr (away hbu.symm hbv.symm _ _)
  exact Or.inl (away ha hb _ _)

/-- A sum of two waves, the second multiplied by `X y`, whose real part gives `aux`. -/
def extra (y v x : ι) (n : ℕ) := wave y x Complex.I n + X y * wave v x Complex.I (n - 1)

theorem extra_solid {y v x : ι} (hy : y ≠ v) (hx : y ≠ x) (hv : v ≠ x)
    (hn : 0 < n) : Solid n (extra y v x n) := by
  apply (pure_wave hx Complex.I_sq n).plus
  have h : Solid (1 + (n - 1)) ((X y : Poly ι) * wave v x Complex.I (n - 1)) := by
    apply (single y).disjoint (pure_wave hv Complex.I_sq _)
    intro i
    by_cases hi : y = i
    · subst i;exact Or.inr (away hy.symm hx.symm _ _)
    exact Or.inl (pderiv_X_of_ne hi)
  rwa [show 1 + (n - 1) = n by omega] at h

variable {j d e : ℕ}
/-- The four real coordinates of `z` and `w` together with `j` additional coordinates. -/
abbrev Vars (j : ℕ) := Fin 4 ⊕ Fin j

/-- The polynomial realizing the first two real equations as the components of `pair`. -/
def firstPair (j d e : ℕ) : Poly (Vars j) :=
  wave (.inl 0) (.inl 1) Complex.I (2 * d + e) +
  wave (.inl 0) (.inl 1) (-Complex.I) e * wave (.inl 2) (.inl 3) Complex.I (2 * d)

/-- A rotation of the phase monomial plus a scaled correction, with real part `third`. -/
def poleForm (j d e : ℕ) : Poly (Vars j) :=
  C (-Complex.I) * (wave (.inl 0) (.inl 1) Complex.I (d + e) *
    wave (.inl 2) (.inl 3) (-Complex.I) d) +
  C ((((2 : ℝ) ^ (2 * d + e + 2))⁻¹ : ℝ) : ℂ) * extra (.inl 2) (.inl 3) (.inl 0) (2 * d + e)

/-- The polynomial whose real part imposes the auxiliary equation for coordinate `i`. -/
def remaining (i : Fin j) (n : ℕ) : Poly (Vars j) :=
  extra (.inr i) (.inl 3) (.inl 0) n

theorem harmonic_forms (j d e : ℕ) (hn : 0 < 2 * d + e) :
    Solid (2 * d + e) (firstPair j d e) ∧ Solid (2 * d + e) (poleForm j d e) ∧
    ∀ i : Fin j, Solid (2 * d + e) (remaining i (2 * d + e)) := by
  let a : Vars j := .inl 0
  let b : Vars j := .inl 1
  let u : Vars j := .inl 2
  let v : Vars j := .inl 3
  have hab : a ≠ b := by simp [a, b]
  have huv : u ≠ v := by simp [u, v]
  have hau : a ≠ u := by simp [a, u]
  have hav : a ≠ v := by simp [a, v]
  have hbu : b ≠ u := by simp [b, u]
  have hbv : b ≠ v := by simp [b, v]
  have hc : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have h1 := double_wave hab huv hau hav hbu hbv hc Complex.I_sq e (2 * d)
  have h2 := double_wave hab huv hau hav hbu hbv Complex.I_sq hc (d + e) d
  rw [Nat.add_comm e] at h1
  rw [show d + e + d = 2 * d + e by omega] at h2
  refine ⟨(pure_wave hab Complex.I_sq _).plus h1, (h2.scale (-Complex.I)).plus
    ((extra_solid huv hau.symm hav.symm hn).scale ((((2 : ℝ) ^ (2 * d + e + 2))⁻¹ : ℝ) : ℂ)), ?_⟩
  exact fun i => extra_solid (by simp) (by simp) hav.symm hn

/-- The ambient coordinate vector formed from the parts of `z` and `w` and the entries of `Y`. -/
def coords (z w : ℂ) (Y : Fin j → ℝ) : Vars j → ℂ :=
  Sum.elim ![(z.re : ℂ), (z.im : ℂ), (w.re : ℂ), (w.im : ℂ)] (fun i => (Y i : ℂ))

omit [Fintype ι] in
theorem eval_wave (x : ι → ℂ) (a b : ι) (c : ℂ) (k : ℕ) :
    eval x (wave a b c k) = (x a + c * x b) ^ k := by simp [wave]

omit [Fintype ι] in
theorem eval_extra (w : ι → ℂ) (y v x : ι) (Y V X : ℝ)
    (hy : w y = Y) (hv : w v = V) (hx : w x = X) (k : ℕ) :
    (eval w (extra y v x k)).re = aux k Y V X := by
  have he (r : ℝ) : (r : ℂ) + Complex.I * X = ⟨r, X⟩ := by
    rw [mul_comm, Complex.mk_eq_add_mul_I]
  rw [extra, map_add, map_mul, eval_wave, eval_wave, eval_X, hy, hv, hx, he, he]
  simp [aux]

theorem same_values (d e : ℕ) (z w : ℂ) (Y : Fin j → ℝ) :
    let E := eval (coords z w Y)
    E (firstPair j d e) = pair d e z w ∧
    (E (poleForm j d e)).re = third d e z w ∧
    ∀ i, (E (remaining i (2 * d + e))).re = aux (2 * d + e) (Y i) w.im z.re := by
  let V := coords z w Y
  have he (u : ℂ) : (u.re : ℂ) + Complex.I * u.im = u := by
    rw [mul_comm, Complex.re_add_im]
  have he' (u : ℂ) : (u.re : ℂ) + -Complex.I * u.im = conj u := by
    apply Complex.ext <;> simp
  have hp (k : ℕ) : eval V (wave (.inl 0) (.inl 1) Complex.I k) = z ^ k := by
    rw [eval_wave];exact congrArg (·^k) (he z)
  have hq (k : ℕ) : eval V (wave (.inl 0) (.inl 1) (-Complex.I) k) = (conj z) ^ k := by
    rw [eval_wave];exact congrArg (·^k) (he' z)
  have hs (k : ℕ) : eval V (wave (.inl 2) (.inl 3) Complex.I k) = w ^ k := by
    rw [eval_wave];exact congrArg (·^k) (he w)
  have ht (k : ℕ) : eval V (wave (.inl 2) (.inl 3) (-Complex.I) k) = (conj w) ^ k := by
    rw [eval_wave];exact congrArg (·^k) (he' w)
  dsimp only
  constructor
  · rw [firstPair, map_add, map_mul, hp, hq, hs];rfl
  constructor
  · have hu := eval_extra V (.inl 2) (.inl 3) (.inl 0) w.re w.im z.re rfl rfl rfl (2 * d + e)
    unfold V at hu
    rw [poleForm, map_add, map_mul, map_mul, map_mul, eval_C, eval_C, hp, ht]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hu]
    simp [third, phase, div_eq_mul_inv, mul_comm]
  · exact fun i => eval_extra V (.inr i) (.inl 3) (.inl 0) (Y i) w.im z.re rfl rfl rfl _

end ForgetDB.Harmonics.Signed.Gichev.Higher
