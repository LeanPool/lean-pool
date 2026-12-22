/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Readout

/-! # Arm symmetry and the first signal -/

@[expose] public section

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

/-- Internal reflection on the two native field triples. -/
def flipV (v : C3) : C3 := fun j => if j = 1 then -v j else v j
/-- Induced reflection on exterior components. -/
def flipW (v : C3) : C3 := fun j => if j = 1 then v j else -v j

/-- Invert all lattice axes and reflect the internal component. -/
def mirror (q : Field) : Field :=
  ⟨fun x => flipV (q.psi (-x)), fun x => flipV (q.chi (-x))⟩

theorem twice (q : Field) : mirror (mirror q) = q := by
  have e (v : C3) : flipV (flipV v) = v := by
    funext j
    by_cases h : j = 1 <;> simp [flipV, h]
  simp [mirror, e]

theorem density_flip (v : C3) : density (flipV v) = density v := by
  simp [density, flipV, Fin.sum_univ_succ]

theorem wedge_flip (u v : C3) : wedge (flipV u) (flipV v) = flipW (wedge u v) := by
  funext j
  fin_cases j <;> simp [wedge, flipV, flipW] <;> ring

theorem adj_flip (c w : C3) : adj (flipV c) (flipW w) = flipV (adj c w) := by
  funext j
  fin_cases j <;> simp [adj, flipV, flipW]
  ring

theorem reverse_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => f (-y)) x =
    scalarC19Laplacian infiniteGeometry f (-x) := by
  have inv (n : C19Neighbor) : c19Reverse (c19Reverse n) = n := by fin_cases n <;> rfl
  have hw (n : C19Neighbor) : c19Weight (c19Reverse n) = c19Weight n := by fin_cases n <;> rfl
  have site (n : C19Neighbor) :
      -(infiniteGeometry.neighbor x n) = infiniteGeometry.neighbor (-x) (c19Reverse n) := by
    funext j
    simp [infiniteGeometry, c19_reverse_coord, neg_add_rev, add_comm]
  unfold scalarC19Laplacian
  apply Finset.sum_bij (fun n _ => c19Reverse n)
  · exact fun _ _ => Finset.mem_univ _
  · intro a _ b _ eq
    simpa only [inv] using congrArg c19Reverse eq
  · exact fun n _ => ⟨c19Reverse n, Finset.mem_univ _, inv n⟩
  · intro n _
    simp only [hw, site]

theorem neg_sum (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => -f y) x =
    -scalarC19Laplacian infiniteGeometry f x := by
  unfold scalarC19Laplacian
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  ring

theorem mirror_area (q : Field) (x : CubicSite) :
    areaLap (mirror q) x = flipW (areaLap q (-x)) := by
  funext j
  by_cases e : j = 1 <;>
    simp only [areaLap, lap, mirror, wedge_flip, flipW, e, ite_true, ite_false,
      neg_sum]
  · exact reverse_sum (fun y => wedge (q.chi y) (q.psi y) 1) x
  · exact congrArg Neg.neg (reverse_sum (fun y => wedge (q.chi y) (q.psi y) j) x)

theorem mirror_spring (q : Field) (x : CubicSite) :
    lap (mirror q).chi x = flipV (lap q.chi (-x)) := by
  funext j
  by_cases e : j = 1 <;>
    simp only [lap, mirror, flipV, e, ite_true, ite_false, neg_sum]
  · exact congrArg Neg.neg (reverse_sum (fun y => q.chi y 1) x)
  · exact reverse_sum (fun y => q.chi y j) x

private theorem addV (u v : C3) :
    c3Add (flipV u) (flipV v) = flipV (c3Add u v) := by
  funext j
  by_cases e : j = 1 <;> simp [c3Add, LeanDirac.c3Add, flipV, e, add_comm]

private theorem scaleV (a : ℝ) (u : C3) :
    c3ScaleReal a (flipV u) = flipV (c3ScaleReal a u) := by
  funext j
  by_cases e : j = 1 <;> simp [c3ScaleReal, LeanDirac.c3ScaleReal, flipV, e]

theorem mirror_gradP (q : Field) (x : CubicSite) :
    gradP (mirror q) x = flipV (gradP q (-x)) := by
  unfold gradP
  rw [mirror_area]
  simp only [mirror, density_flip, adj_flip, scaleV, addV]

theorem mirror_gradC (q : Field) (x : CubicSite) :
    gradC (mirror q) x = flipV (gradC q (-x)) := by
  unfold gradC
  rw [mirror_area, mirror_spring]
  simp only [mirror, density_flip, adj_flip, scaleV, addV]

theorem mirror_next (h : ℝ) (p q : Field) :
    next h (mirror p) (mirror q) = mirror (next h p q) := by
  have e (u v w : C3) : advance h (flipV u) (flipV v) (flipV w) =
      flipV (advance h u v w) := by
    funext j
    by_cases hj : j = 1 <;> simp [advance, flipV, hj]
    ring
  unfold next
  simp only [mirror_gradP, mirror_gradC]
  simp only [mirror, e]

end C19Born
end

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

open C19Pauli
open LeanDirac (UniformCell2 uniformCell2Density)

/-- The positive face site of the matched receiver. -/
def arm : CubicSite := fun j => if j = 0 then 1 else 0

theorem arm_ne : arm ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [arm] at this

theorem distinct : arm ≠ -arm := by
  intro h
  have := congrFun h 0
  norm_num [arm] at this

/-- Common longitudinal matter b, a central signal z, and two real references
with amplitude a. They coexist in a single state. Only initial data are set. -/
def lab (a : ℝ) (b z : ℂ) : Field where
  psi x j :=
    if j = 0 then (if x = 0 then z else 0) +
      (if x = arm then (a : ℂ) else 0) + (if -x = arm then (a : ℂ) else 0)
    else if j = 1 then
      (if x = arm then (a : ℂ) else 0) - (if -x = arm then (a : ℂ) else 0)
    else b
  chi _ := Receiver.axial

theorem occupied (a : ℝ) (b z : ℂ) (hb : b ≠ 0) (x : CubicSite) :
    (lab a b z).psi x ≠ 0 := fun h => hb (congrFun h 2)

theorem lab_fixed (a : ℝ) (b z : ℂ) : mirror (lab a b z) = lab a b z := by
  unfold mirror lab
  rw [State.mk.injEq]
  constructor
  · funext x j
    fin_cases j <;> simp [flipV]
    ring
  · funext x j
    fin_cases j <;> simp [flipV, Receiver.axial]

theorem source (a : ℝ) (b z : ℂ) :
    Receiver.transverse ((lab a b z).psi 0) = fun j => z * C19Pauli.basis 0 j := by
  funext j
  fin_cases j <;> simp [Receiver.transverse, lab, Ne.symm arm_ne, C19Pauli.basis]

/-- Squared transverse projections at an individual material site. -/
def strength (q : Field) (x : CubicSite) (r : ℝ) :=
  uniformCell2Density (filter2 (axisDir 2) r (Receiver.transverse (q.psi x)))

theorem exchange (q : Field) (x : CubicSite) (r : ℝ) :
    strength (mirror q) x r = strength q (-x) (-r) := by
  have e : filter2 (axisDir 2) r (Receiver.transverse ((mirror q).psi x)) =
      fun j => if j = 1 then
        -(filter2 (axisDir 2) (-r) (Receiver.transverse (q.psi (-x))) j)
      else filter2 (axisDir 2) (-r) (Receiver.transverse (q.psi (-x))) j := by
    funext j
    fin_cases j <;> simp [mirror, flipV, filter2, axisDir, block, Receiver.transverse] <;> ring
  unfold strength
  rw [e]
  simp [uniformCell2Density, Fin.sum_univ_succ]

theorem central_halves (a : ℝ) (b z : ℂ) (r : ℝ) (hr : r ^ 2 = 1) :
    strength (lab a b z) 0 r = Complex.normSq z / 2 := by
  rw [strength, source]
  rcases sq_eq_one_iff.mp hr with e | e <;> subst r <;>
    norm_num [uniformCell2Density, Fin.sum_univ_succ, filter2, axisDir, block,
      C19Pauli.basis, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

end C19Born
end

noncomputable section
namespace C19Born
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

private theorem near_origin : ∀ n : C19Neighbor,
    infiniteGeometry.neighbor arm n = 0 ↔ n = 1 := by decide

private theorem field_off (a : ℝ) (b z : ℂ) (x : CubicSite) (hx : x ≠ 0) :
    (lab a b z).psi x = (lab a b 0).psi x := by
  funext j
  simp [lab, hx]

private theorem lap_delta (a : ℝ) (b z : ℂ) :
    areaLap (lab a b z) arm 1 - areaLap (lab a b 0) arm 1 = 38 * z := by
  unfold areaLap lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : C19Neighbor)]
  · dsimp only
    rw [(near_origin 1).mpr rfl, field_off a b z arm arm_ne]
    norm_num [wedge, lab, C19Pauli.Receiver.axial, c19Weight, LeanDirac.c19Weight,
      arm_ne, Ne.symm arm_ne]
    ring
  · intro n _ hn
    dsimp only
    rw [field_off a b z arm arm_ne, field_off a b z _ (mt (near_origin n).mp hn)]
    exact sub_self _
  · simp

theorem response (h a : ℝ) (b z : ℂ) (p : Field) :
    (next h p (lab a b z)).psi arm 0 - (next h p (lab a b 0)).psi arm 0 =
      4 * (h : ℂ) ^ 2 * z := by
  have e := lap_delta a b z
  have hk : (lab a b z).chi arm = C19Pauli.Receiver.axial := rfl
  have hk' : (lab a b 0).chi arm = C19Pauli.Receiver.axial := rfl
  simp only [next, advance, gradP, c3Add, LeanDirac.c3Add,
    c3ScaleReal, LeanDirac.c3ScaleReal, field_off a b z arm arm_ne,
    hk, hk', adj]
  rw [sub_eq_iff_eq_add.mp e]
  norm_num [C19Pauli.Receiver.axial, map_ofNat]
  ring

end C19Born
end
