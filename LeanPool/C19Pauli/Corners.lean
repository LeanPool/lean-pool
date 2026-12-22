/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Directions

/-! Exact transport of spin measurements through the two corner maps. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

/-- Hermitian pairing of corner amplitudes, conjugate linear in its first argument. -/
def inner8 (z w : CubicalCell8) : ℂ := ∑ j, star (z j) * w j

theorem embed_pair (b : Bool) (z w : CubicalCell4) :
    inner8 (embed b z) (embed b w) = 2 * cubicalCell4Inner z w := by
  cases b <;> simp [embed, inner8, cubicalCell4Inner, Fin.sum_univ_succ,
    cubicalDiracEmbedMinus, cubicalDiracEmbedPlus, cubicalEmbedMinus, cubicalEmbedPlus,
    standardToCubicalMinus, standardToCubicalPlus] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem copies_orthogonal (z w : CubicalCell4) :
    inner8 (embed false z) (embed true w) = 0 := by
  simp [embed, inner8, Fin.sum_univ_succ, cubicalDiracEmbedMinus, cubicalDiracEmbedPlus,
    cubicalEmbedMinus, cubicalEmbedPlus, standardToCubicalMinus, standardToCubicalPlus]
  ring_nf
  simp [Complex.I_sq]

/-- Linear combination of the three signed corner generators in direction u. -/
def along8 (u : Direction) (z : CubicalCell8) : CubicalCell8 := fun j =>
  u.x * cubicalSpin 0 z j + u.y * cubicalSpin 1 z j + u.z * cubicalSpin 2 z j

theorem embed_spin (b : Bool) (u : Direction) (z : CubicalCell4) :
    along8 u (embed b z) = embed b (along u z) := by
  have h (a : Axis) : cubicalSpin a (embed b z) = embed b (standardCubicalSpin a z) := by
    cases b
    · exact (both_copies a z).1
    · exact (both_copies a z).2
  unfold along8 along
  rw [h, h, h]
  have e := embed_linear b 1 (u.z : ℂ)
    (fun j => u.x * standardCubicalSpin 0 z j + u.y * standardCubicalSpin 1 z j)
    (standardCubicalSpin 2 z)
  rw [embed_linear b (u.x : ℂ) (u.y : ℂ)] at e
  simpa only [one_mul] using e.symm

/-- For a unit direction, the two components have eigenvalues r/2 with r = ±1. -/
def projectSpin (u : Direction) (r : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun j => (1/2 : ℂ)*z j + r*along u z j

theorem project_eigen (u : Direction) (hu : u.dot u = 1) (r : ℝ) (hr : r ^ 2 = 1)
    (z : CubicalCell4) :
    along u (projectSpin u r z) = fun j => (r : ℂ)/2 * projectSpin u r z j := by
  have hc : (r : ℂ)^2 = 1 := by exact_mod_cast hr
  unfold projectSpin
  rw [along_linear, along_square, hu]
  funext j
  push_cast
  ring_nf
  rw [hc]
  ring

theorem project_twice (u : Direction) (hu : u.dot u = 1) (r : ℝ) (hr : r ^ 2 = 1)
    (z : CubicalCell4) :
    projectSpin u r (projectSpin u r z) = projectSpin u r z := by
  have hc : (r : ℂ)^2 = 1 := by exact_mod_cast hr
  funext j
  change (1/2 : ℂ)*projectSpin u r z j + r*along u (projectSpin u r z) j = _
  rw [project_eigen u hu r hr]
  ring_nf
  rw [hc]
  ring

theorem project_sum (u : Direction) (z : CubicalCell4) :
    (fun j => projectSpin u 1 z j + projectSpin u (-1) z j) = z := by
  funext j
  simp [projectSpin]
  ring

theorem project_orthogonal (u : Direction) (hu : u.dot u = 1) (z w : CubicalCell4) :
    cubicalCell4Inner (projectSpin u 1 z) (projectSpin u (-1) w) = 0 := by
  have h := along_adjoint u (projectSpin u 1 z) (projectSpin u (-1) w)
  rw [project_eigen u hu _ (by norm_num), project_eigen u hu _ (by norm_num)] at h
  have aux (a b : CubicalCell4) (r s : ℂ)
      (hs : cubicalCell4Inner (fun j => r * a j) b =
        cubicalCell4Inner a (fun j => s * b j)) :
      conj r * cubicalCell4Inner a b = s * cubicalCell4Inner a b := by
    calc
      _ = cubicalCell4Inner (fun j => r * a j) b := by
        simp [cubicalCell4Inner, Finset.mul_sum, mul_assoc]
      _ = cubicalCell4Inner a (fun j => s * b j) := hs
      _ = _ := by
        simp only [cubicalCell4Inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
  have e := aux _ _ _ _ h
  apply (mul_eq_zero.mp (show (conj ((↑(1:ℝ):ℂ)/2) - (↑(-1:ℝ):ℂ)/2) *
    cubicalCell4Inner (projectSpin u 1 z) (projectSpin u (-1) w) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left
  norm_num [map_ofNat]

/-- Corner representation of the spin projection for a unit axis and sign r. -/
def project8 (u : Direction) (r : ℝ) (z : CubicalCell8) : CubicalCell8 :=
  fun j => (1/2 : ℂ)*z j + r*along8 u z j

theorem embed_project (b : Bool) (u : Direction) (r : ℝ) (z : CubicalCell4) :
    project8 u r (embed b z) = embed b (projectSpin u r z) := by
  unfold project8 projectSpin
  rw [embed_spin, embed_linear]

private theorem embed_intensity {ι : Type*} (b : Bool) (s : Finset ι) (F : ι → CubicalCell4) :
    (∑ k ∈ s, inner8 (embed b (F k)) (embed b (F k))).re =
      2 * ∑ k ∈ s, cubicalCell4Density (F k) := by
  simp only [embed_pair, inner_self, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, zero_mul, sub_zero]

/-- Corner embeddings preserve the projected intensity fraction of any finite family. -/
theorem embed_weight {ι : Type*} (b : Bool) (s : Finset ι) (F : ι → CubicalCell4)
    (u : Direction) (r : ℝ) :
    (∑ k ∈ s, inner8 (project8 u r (embed b (F k))) (project8 u r (embed b (F k)))).re /
        (∑ k ∈ s, inner8 (embed b (F k)) (embed b (F k))).re =
      (∑ k ∈ s, cubicalCell4Density (projectSpin u r (F k))) /
        (∑ k ∈ s, cubicalCell4Density (F k)) := by
  simp_rw [embed_project]
  rw [embed_intensity, embed_intensity, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Total squared norm over the eight corners in the packet window. -/
def mass8 (p : Packet) (G : Site → CubicalCell8) : ℝ :=
  (∑ x ∈ p.s, inner8 (G x) (G x)).re

/-- Normalized spin mean computed in the eight corner coordinates. -/
def mean8 (p : Packet) (G : Site → CubicalCell8) (u : Direction) : ℝ :=
  (∑ x ∈ p.s, inner8 (G x) (along8 u (G x))).re / mass8 p G

/-- Root mean square spin deviation in the eight corner coordinates. -/
def spread8 (p : Packet) (G : Site → CubicalCell8) (u : Direction) : ℝ :=
  Real.sqrt (mass8 p (fun x j => along8 u (G x) j - mean8 p G u * G x j) / mass8 p G)

theorem mass8_embed (b : Bool) (p : Packet) (F : SpinField) :
    mass8 p (fun x => embed b (F x)) = 2 * intensity p.s F := by
  simpa only [mass8, intensity_eq] using embed_intensity b p.s F

theorem mean8_embed (b : Bool) (p : Packet) (F : SpinField) (u : Direction) :
    mean8 p (fun x => embed b (F x)) u =
      (pairing p F (fun x => along u (F x))).re / intensity p.s F := by
  unfold mean8
  rw [mass8_embed]
  simp only [embed_spin, embed_pair, ← Finset.mul_sum, pairing, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem spread8_embed (b : Bool) (p : Packet) (F : SpinField) (a : Axis) :
    spread8 p (fun x => embed b (F x)) (axisDir a) = sigma p F a := by
  unfold spread8
  rw [mean8_embed, mass8_embed]
  simp only [embed_spin, along_axis]
  have h : (fun x j => embed b (standardCubicalSpin a (F x)) j -
        (avg p F a : ℂ) * embed b (F x) j) = fun x => embed b (fluct p F a x) := by
    funext x
    change _ = embed b (fun j => standardCubicalSpin a (F x) j - (avg p F a : ℂ) * F x j)
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using
      (embed_linear b 1 (-(avg p F a : ℂ)) (standardCubicalSpin a (F x)) (F x)).symm
  change Real.sqrt (mass8 p (fun x j => embed b (standardCubicalSpin a (F x)) j -
    (avg p F a : ℂ) * embed b (F x) j) / _) = _
  rw [h]
  rw [mass8_embed, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_div (intensity_nonneg _ _)]
  rfl

theorem weight8_embed (b : Bool) (p : Packet) (F : SpinField) (u : Direction) (r : ℝ) :
    mass8 p (fun x => project8 u r (embed b (F x))) / mass8 p (fun x => embed b (F x)) =
      intensity p.s (fun x => projectSpin u r (F x)) / intensity p.s F := by
  simpa only [mass8, intensity_eq] using embed_weight b p.s F u r

end C19Pauli
