/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Lower
public import LeanPool.Gichev.Three.JetHigh

/-!
# Transversality at the poles in higher dimensions
-/

@[expose] public section

noncomputable section
namespace Extremal
open MvPolynomial Finset ForgetDB.Harmonics.Signed.Gichev.Higher
variable {j d e : ℕ}
/-- Indices of the three basic equations and the j additional equations on the sphere. -/
abbrev Rows (j : ℕ) := Fin 3 ⊕ Fin j
/-- The ambient real coordinate space of dimension `4 + j` for the sphere construction. -/
abbrev Space (j : ℕ) := Vars j → ℝ
/-- The complex coordinate formed from the first two real components. -/
def Z (x : Space j) : ℂ := ⟨x (.inl 0), x (.inl 1)⟩
/-- The complex coordinate formed from the third and fourth real components. -/
def W (x : Space j) : ℂ := ⟨x (.inl 2), x (.inl 3)⟩
/-- The extra real coordinates beyond the two complex ones. -/
def Ys (x : Space j) (i : Fin j) := x (.inr i)
/-- A degree `2 * d + e` system whose first two real equations come from one complex form. -/
def family (j d e : ℕ) : Rows j → Poly (Vars j) :=
  Sum.elim ![firstPair j d e, C (-Complex.I) * firstPair j d e, poleForm j d e]
    (fun i => remaining i (2 * d + e))

theorem solidFamily (h : 0 < 2 * d + e) (i : Rows j) :
    Solid (2 * d + e) (family j d e i) := by
  obtain ⟨hp, ht, hr⟩ := harmonic_forms j d e h
  rcases i with i|i
  · fin_cases i
    · exact hp
    · exact hp.scale _
    exact ht
  exact hr i

lemma real_coords (x : Space j) : (fun i => (x i : ℂ)) = coords (Z x) (W x) (Ys x) := by
  funext i; rcases i with i|i
  · fin_cases i <;> rfl
  rfl

theorem vals (x : Space j) (d e : ℕ) :
    val (family j d e (.inl 0)) x = (pair d e (Z x) (W x)).re ∧
    val (family j d e (.inl 1)) x = (pair d e (Z x) (W x)).im ∧
    val (family j d e (.inl 2)) x = third d e (Z x) (W x) ∧
    ∀ i, val (family j d e (.inr i)) x = aux (2 * d + e) (Ys x i) (W x).im (Z x).re := by
  obtain ⟨hp, ht, hr⟩ := same_values d e (Z x) (W x) (Ys x)
  unfold val
  rw [real_coords x]
  refine ⟨congrArg Complex.re hp, ?_, ht, hr⟩
  change (eval _ (C (-Complex.I) * firstPair j d e)).re = _
  rw [map_mul, eval_C, hp]
  simp

lemma sphereEq (x : Space j) : (∑ i, (x i) ^ 2) = 1 ↔ unit (Z x) (W x) (Ys x) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [unit, Complex.sq_norm, Complex.normSq_apply, Z, W, Ys]
  ring_nf

lemma rootsEq (x : Space j) :
    Roots (family j d e) x ↔ common d e (Z x) (W x) (Ys x) := by
  rw [Roots, sphereEq, common]
  obtain ⟨hr, hi, ht, hy⟩ := vals x d e
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨Complex.ext (hr.symm.trans (h _)) (hi.symm.trans (h _)),
      ht.symm.trans (h _), fun i => (hy i).symm.trans (h _)⟩
  rintro ⟨hp, hq, hw⟩ (i|i)
  · fin_cases i
    · exact hr.trans (by simp [hp])
    · exact hi.trans (by simp [hp])
    exact ht.trans hq
  exact (hy i).trans (hw i)

/-- The unit vector on the positive imaginary axis of the second complex coordinate. -/
def axisPt (j : ℕ) : Space j := Pi.single (.inl 3) 1
theorem odd_case (hd : 0 < d) (x : Space j) :
    Roots (family j d 1) x ↔ x = axisPt j ∨ x = -axisPt j := by
  rw [rootsEq, odd_two hd]
  constructor
  · rintro ⟨hz, hw, hy⟩
    have ha : x (.inl 0) = 0 := congrArg Complex.re hz
    have hb : x (.inl 1) = 0 := congrArg Complex.im hz
    have he (i) : x (.inr i) = 0 := congrFun hy i
    rcases hw with hw|hw
    · left
      have hc : x (.inl 2) = 0 := congrArg Complex.re hw
      have hf : x (.inl 3) = 1 := congrArg Complex.im hw
      funext i;rcases i with i|i
      · fin_cases i <;> simp [ha, hb, hc, hf, axisPt]
      simp [axisPt, he]
    right
    have hc : x (.inl 2) = 0 := by simpa [W] using congrArg Complex.re hw
    have hf : x (.inl 3) = -1 := congrArg Complex.im hw
    funext i;rcases i with i|i
    · fin_cases i <;> simp [ha, hb, hc, hf, axisPt]
    simp [axisPt, he]
  rintro (rfl|rfl) <;> simp [axisPt, Z, W, Ys, Complex.ext_iff, _root_.funext_iff]

variable {ι J : Type} [Fintype ι]
/-- The affine line through `x` with velocity `v`. -/
def along (x v : ι → ℝ) (t : ℝ) := x + t • v
/-- The joint differential has trivial kernel on vectors perpendicular to `x`. -/
def Simple (p : J → Poly ι) (x : ι → ℝ) :=
  ∀ v : ι → ℝ, (∑ i, x i * v i) = 0 →
    (∀ i, HasDerivAt (fun t => val (p i) (along x v t)) 0 0) → v = 0
omit [Fintype ι] in
@[simp] lemma along0 (x v : ι → ℝ) : along x v 0 = x := by simp [along]
omit [Fintype ι] in
lemma diff (x v : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => along x v t i) (v i) 0 := by
  have hh := ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  rw [one_mul] at hh
  exact hh

theorem regular (hd : 0 < d) (x : Space j) (hx : Roots (family j d 1) x) :
    Simple (family j d 1) x := by
  obtain ⟨hz, hw, hy⟩ := (odd_two hd).mp ((rootsEq x).mp hx)
  have he : (W x).re = 0 := by rcases hw with h|h <;> simp [h]
  have hi : (W x).im ^ 2 = 1 := by rcases hw with h|h <;> simp [h]
  have hn : W x ≠ 0 := by intro h; simp [h] at hi
  intro v ht hv
  have hZ : HasDerivAt (fun t => Z (along x v t)) (Z v) 0 := mkDeriv (diff x v _) (diff x v _)
  have hW : HasDerivAt (fun t => W (along x v t)) (W v) 0 := mkDeriv (diff x v _) (diff x v _)
  have hv0 := hv (.inl 0)
  have hv1 := hv (.inl 1)
  have hv2 := hv (.inl 2)
  simp_rw [fun y => (vals y d 1).1] at hv0
  simp_rw [fun y => (vals y d 1).2.1] at hv1
  simp_rw [fun y => (vals y d 1).2.2.1] at hv2
  have hvz := splitJet hd hZ hW (by simpa using hz) (by simpa using hn) hv0 hv1
  have hvu := poleJet hd hZ hW (by simpa using hz) (by simpa using he) (by simpa using hi) hv2
  have hvy (i : Fin j) : v (.inr i) = 0 := by
    have hi' := hv (.inr i)
    simp_rw [fun y => (vals y d 1).2.2.2 i] at hi'
    have hxy : x (.inr i) = 0 := congrFun hy i
    exact (auxDeriv hd (diff x v (.inr i)) (imagPart hW) (realPart hZ)
      (by simp [hxy]) (by simp [hz]) (by simp [hi])).unique hi'
  have hv3 : v (.inl 3) = 0 := by
    rcases (odd_case hd x).mp hx with rfl|rfl <;> simpa [axisPt, Pi.single_apply] using ht
  funext i
  rcases i with i|i
  · fin_cases i
    · exact congrArg Complex.re hvz
    · exact congrArg Complex.im hvz
    · exact hvu
    exact hv3
  exact hvy i
end Extremal
