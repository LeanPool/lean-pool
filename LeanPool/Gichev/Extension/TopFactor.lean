/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Dimension
public import LeanPool.Gichev.Final.Conic

/-!
# Homogeneous common factors of ternary forms
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
/-- Homogenizing any given factorization of a homogeneous ternary form. -/
theorem take_top {p q : Form} {n : ℕ} (h : (p * q).IsHomogeneous n)
    (hd : p.totalDegree + q.totalDegree = n) :
    p * q = homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  ext1 d
  conv => lhs; rw [← homogeneousComponent_eq_self h]
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  have helper (w : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) (hw : w ∈ antidiagonal d) :
      Finsupp.degree w.1 + Finsupp.degree w.2 = Finsupp.degree d :=
    (map_add Finsupp.degree w.1 w.2).symm.trans (congrArg Finsupp.degree (mem_antidiagonal.mp hw))
  split
  next h' =>
    apply sum_congr rfl
    intro w hw
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hp : p.coeff w.1 = 0
    · simp [hp]
    by_cases hq : q.coeff w.2 = 0
    · simp [hq]
    have hl : Finsupp.degree w.1 ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr hp)
    have hr : Finsupp.degree w.2 ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr hq)
    have hs := helper w hw
    rw [ite_eq_left (show Finsupp.degree w.1 = p.totalDegree by omega),
      ite_eq_left (show Finsupp.degree w.2 = q.totalDegree by omega)]
  next h' =>
    symm
    apply sum_eq_zero
    intro w hw
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hs := helper w hw
    split_ifs <;> first | omega | simp

theorem top_factor {n : ℕ} {p d : Form} (hp : p.IsHomogeneous n) (hn : p ≠ 0) (hd : d ∣ p) :
    d.totalDegree ≤ n ∧ ∃ q : Form, q.IsHomogeneous (n - d.totalDegree) ∧ q ≠ 0 ∧
      p = homogeneousComponent d.totalDegree d * q := by
  obtain ⟨r, rfl⟩ := hd
  have hd' : d ≠ 0 := left_ne_zero_of_mul hn
  have hr' : r ≠ 0 := right_ne_zero_of_mul hn
  have hx := hp.totalDegree hn
  rw [totalDegree_mul_of_isDomain hd' hr'] at hx
  have he := take_top hp hx
  refine ⟨by omega, _, ?_, ?_, he⟩
  · rw [show n - d.totalDegree = r.totalDegree by omega]
    exact homogeneousComponent_isHomogeneous _ _
  · intro h; rw [he, h, mul_zero] at hn; contradiction

theorem common_factor {n : ℕ} {p q : Form} (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (hp' : p ≠ 0) (hq' : q ≠ 0) :
    ∃ (l r : ℕ) (w u v : Form), l + r = n ∧ w.IsHomogeneous l ∧ u.IsHomogeneous r ∧
      v.IsHomogeneous r ∧ u ≠ 0 ∧ v ≠ 0 ∧ IsRelPrime u v ∧ p = w * u ∧ q = w * v := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases good : IsRelPrime p q
    · exact ⟨0, n, 1, p, q, zero_add _, by simpa using (isHomogeneous_C (Fin 3) (1 : ℝ)),
        hp, hq, hp', hq', good, (one_mul _).symm, (one_mul _).symm⟩
    unfold IsRelPrime at good
    push Not at good
    obtain ⟨d, h₁, h₂, hn⟩ := good
    have dn : d ≠ 0 := by intro h; rw [h, zero_dvd_iff] at h₁; contradiction
    have dp : 0 < d.totalDegree := by
      by_contra! h
      have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
      have hs : d.coeff 0 ≠ 0 := by intro e; rw [he, e, map_zero] at dn; contradiction
      exact hn (he.symm ▸ (isUnit_iff_ne_zero.mpr hs).map C)
    obtain ⟨hl, f, hf, hfn, he⟩ := top_factor hp hp' h₁
    obtain ⟨_, g, hg, hgn, he'⟩ := top_factor hq hq' h₂
    obtain ⟨l, r, w, u, v, hk, hw, hu, hv, nu, nv, rel, eu, ev⟩ :=
      ih _ (by omega : n - d.totalDegree < n) hf hg hfn hgn
    exact ⟨d.totalDegree + l, r, _, u, v, by omega,
      (homogeneousComponent_isHomogeneous _ d).mul hw, hu, hv,
      nu, nv, rel, by rw [he, eu, mul_assoc], by rw [he', ev, mul_assoc]⟩
end Conic
end
