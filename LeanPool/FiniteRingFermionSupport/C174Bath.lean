/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Abel

/-! The fixed-target stationarity and detailed balance of the balanced
loss/gain bath in C174 v0.3, equations (6), (7), and (19). -/

open scoped BigOperators Matrix

@[expose] public section

namespace C174Bath

/-- The operators on a finite complex Hilbert space in a chosen basis. -/
abbrev Op (ι : Type*) := Matrix ι ι ℂ

variable {ι κ : Type*} [Fintype ι]

/-- Half the anticommutator of the two operators. -/
noncomputable def anti (p x : Op ι) : Op ι :=
  (2 : ℝ)⁻¹ • (p * x + x * p)

/-- One Schrödinger-picture Lindblad dissipator. -/
noncomputable def schD (a ρ : Op ι) : Op ι :=
  a * ρ * aᴴ - anti (aᴴ * a) ρ

/-- The gain term in the Heisenberg dissipator of a jump. -/
noncomputable def heisJump (a x : Op ι) : Op ι := aᴴ * x * a

/-- One Heisenberg-picture Lindblad dissipator. -/
noncomputable def heisD (a x : Op ι) : Op ι :=
  heisJump a x - anti (aᴴ * a) x

/-- The weighted gain and loss terms for one mode in the Schrödinger picture. -/
noncomputable def modalSch (a : Op ι) (gain loss : ℝ) (ρ : Op ι) : Op ι :=
  loss • schD a ρ + gain • schD aᴴ ρ

/-- The weighted gain and loss terms for one mode in the Heisenberg picture. -/
noncomputable def modalHeis (a : Op ι) (gain loss : ℝ) (x : Op ι) : Op ι :=
  loss • heisD a x + gain • heisD aᴴ x

/-- The trace pairing with a weight on each side of the adjoint observable. -/
noncomputable def pairing (l r x y : Op ι) : ℂ := Matrix.trace (l * xᴴ * r * y)

variable [DecidableEq ι] in
/-- The GNS pairing with density on the left and identity on the right. -/
noncomputable def gns (ρ x y : Op ι) : ℂ := pairing ρ 1 x y

/-- The KMS pairing with the half-density as both weights. -/
noncomputable def kms (s x y : Op ι) : ℂ := pairing s s x y

private theorem pairing_add_left (l r x y z : Op ι) :
    pairing l r (x + y) z = pairing l r x z + pairing l r y z := by
  classical
  simp only [pairing, Matrix.conjTranspose_add, mul_add, add_mul, Matrix.trace_add]

private theorem pairing_add_right (l r x y z : Op ι) :
    pairing l r x (y + z) = pairing l r x y + pairing l r x z := by
  classical
  simp only [pairing, mul_add, Matrix.trace_add]

private theorem pairing_sub_left (l r x y z : Op ι) :
    pairing l r (x - y) z = pairing l r x z - pairing l r y z := by
  simp only [pairing, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem pairing_sub_right (l r x y z : Op ι) :
    pairing l r x (y - z) = pairing l r x y - pairing l r x z := by
  simp only [pairing, mul_sub, Matrix.trace_sub]

private theorem pairing_smul_left (l r x y : Op ι) (w : ℝ) :
    pairing l r (w • x) y = w • pairing l r x y := by
  classical
  simp only [pairing, Matrix.conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_smul]

private theorem pairing_smul_right (l r x y : Op ι) (w : ℝ) :
    pairing l r x (w • y) = w • pairing l r x y := by
  classical
  simp only [pairing, mul_smul_comm, Matrix.trace_smul]

private theorem adjoint_modular {a s : Op ι} {t : ℝ}
    (hs : sᴴ = s) (h : a * s = t • (s * a)) : s * aᴴ = t • (aᴴ * s) := by
  simpa [hs] using congrArg Matrix.conjTranspose h

private theorem commutes_number {a s : Op ι} {t : ℝ}
    (hs : sᴴ = s) (h : a * s = t • (s * a)) :
    s * (aᴴ * a) = (aᴴ * a) * s := by
  classical
  calc
    s * (aᴴ * a) = (s * aᴴ) * a := (mul_assoc _ _ _).symm
    _ = t • (aᴴ * s * a) := by rw [adjoint_modular hs h, smul_mul_assoc]
    _ = aᴴ * (a * s) := by rw [h, mul_smul_comm, mul_assoc]
    _ = (aᴴ * a) * s := (mul_assoc _ _ _).symm

private theorem commutes_hole {a s : Op ι} {t : ℝ}
    (hs : sᴴ = s) (ht : t ≠ 0) (h : a * s = t • (s * a)) :
    s * (a * aᴴ) = (a * aᴴ) * s := by
  classical
  have hscaled : t • (s * (a * aᴴ)) = t • ((a * aᴴ) * s) := by
    calc
      t • (s * (a * aᴴ)) = (a * s) * aᴴ := by rw [h, smul_mul_assoc, mul_assoc]
      _ = a * (s * aᴴ) := mul_assoc _ _ _
      _ = t • ((a * aᴴ) * s) := by rw [adjoint_modular hs h, mul_smul_comm, mul_assoc]
  simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
    congrArg (fun X : Op ι => t⁻¹ • X) hscaled

private theorem anti_of_commute {p s : Op ι} (h : s * p = p * s) :
    anti p s = s * p := by
  rw [anti, ← h, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_smul]

/-- The full finite matrix is fixed by the balanced modal pair. -/
theorem modal_stationary {a ρ : Op ι} {η gain loss : ℝ}
    (hρ : ρᴴ = ρ) (hη : η ≠ 0) (hmod : a * ρ = η • (ρ * a))
    (hbalance : gain = η * loss) : modalSch a gain loss ρ = 0 := by
  classical
  have hn := commutes_number hρ hmod
  have hq := commutes_hole hρ hη hmod
  have hfirst : a * ρ * aᴴ = η • (ρ * (a * aᴴ)) := by
    rw [hmod, smul_mul_assoc, mul_assoc]
  have hsecond : η • (aᴴ * ρ * a) = ρ * (aᴴ * a) := by
    rw [← smul_mul_assoc, ← adjoint_modular hρ hmod, mul_assoc]
  rw [modalSch, hbalance, mul_comm η loss, ← smul_smul, ← smul_add]
  simp only [schD, Matrix.conjTranspose_conjTranspose, anti_of_commute hn,
    anti_of_commute hq, hfirst, smul_sub, hsecond]
  rw [show η • (ρ * (a * aᴴ)) - ρ * (aᴴ * a) +
    (ρ * (aᴴ * a) - η • (ρ * (a * aᴴ))) = 0 by abel, smul_zero]

private theorem pairing_anti {l r p x y : Op ι} (hp : pᴴ = p)
    (hl : l * p = p * l) (hr : r * p = p * r) :
    pairing l r x (anti p y) = pairing l r (anti p x) y := by
  classical
  have left : pairing l r x (p * y) = pairing l r (p * x) y := by
    simp only [pairing, Matrix.conjTranspose_mul, hp]
    calc
      _ = Matrix.trace (l * xᴴ * (r * p) * y) := by simp only [mul_assoc]
      _ = _ := by rw [hr]; simp only [mul_assoc]
  have right : pairing l r x (y * p) = pairing l r (x * p) y := by
    simp only [pairing, Matrix.conjTranspose_mul, hp]
    calc
      _ = Matrix.trace ((l * xᴴ * r * y) * p) := by simp only [mul_assoc]
      _ = Matrix.trace (p * (l * xᴴ * r * y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((p * l) * xᴴ * r * y) := by simp only [mul_assoc]
      _ = _ := by rw [← hl]; simp only [mul_assoc]
  simp only [anti, pairing_smul_left, pairing_smul_right, pairing_add_left,
    pairing_add_right, left, right]

private theorem pairing_jump_right {l r a x y : Op ι} {u v : ℝ}
    (hl : a * l = u • (l * a)) (hr : r * aᴴ = v • (aᴴ * r)) :
    pairing l r x (heisJump a y) = (u * v) • pairing l r (heisJump aᴴ x) y := by
  classical
  calc
    _ = Matrix.trace ((l * xᴴ * r * aᴴ * y) * a) := by simp only [pairing, heisJump, mul_assoc]
    _ = Matrix.trace (a * (l * xᴴ * r * aᴴ * y)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (a * l * xᴴ * (r * aᴴ) * y) := by simp only [mul_assoc]
    _ = _ := by
      rw [hl, hr]
      simp only [pairing, heisJump, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_smul, mul_assoc]
      rw [mul_comm v u]

private theorem pairing_jump_left {l r a x y : Op ι} {u v : ℝ}
    (hl : l * aᴴ = u • (aᴴ * l)) (hr : a * r = v • (r * a)) :
    pairing l r (heisJump a x) y = (u * v) • pairing l r x (heisJump aᴴ y) := by
  classical
  calc
    _ = Matrix.trace ((l * aᴴ) * xᴴ * (a * r) * y) := by
      simp only [pairing, heisJump, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        mul_assoc]
    _ = (u * v) • Matrix.trace (aᴴ * (l * xᴴ * r * a * y)) := by
      rw [hl, hr]
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_smul, mul_assoc]
      rw [mul_comm v u]
    _ = (u * v) • Matrix.trace ((l * xᴴ * r * a * y) * aᴴ) := by
      rw [Matrix.trace_mul_comm aᴴ (l * xᴴ * r * a * y)]
    _ = _ := by simp only [pairing, heisJump, Matrix.conjTranspose_conjTranspose, mul_assoc]

private theorem modal_pairing_symmetric {l r a : Op ι} {u v gain loss : ℝ}
    (hl : lᴴ = l) (hr : rᴴ = r) (hu : u ≠ 0) (hv : v ≠ 0)
    (hml : a * l = u • (l * a)) (hmr : a * r = v • (r * a))
    (hbalance : gain = (u * v) * loss) (x y : Op ι) :
    pairing l r x (modalHeis a gain loss y) = pairing l r (modalHeis a gain loss x) y := by
  have jumpRight := pairing_jump_right (x := x) (y := y) hml (adjoint_modular hr hmr)
  have jumpLeft := pairing_jump_left (x := x) (y := y) (adjoint_modular hl hml) hmr
  have antiNumber := pairing_anti (x := x) (y := y) (by simp : (aᴴ * a)ᴴ = aᴴ * a)
    (commutes_number hl hml) (commutes_number hr hmr)
  have antiHole := pairing_anti (x := x) (y := y) (by simp : (a * aᴴ)ᴴ = a * aᴴ)
    (commutes_hole hl hu hml) (commutes_hole hr hv hmr)
  simp only [modalHeis, heisD, Matrix.conjTranspose_conjTranspose, pairing_add_left,
    pairing_add_right, pairing_smul_left, pairing_smul_right, pairing_sub_left, pairing_sub_right,
    jumpRight, jumpLeft, antiNumber, antiHole, hbalance, smul_sub, smul_smul]
  rw [mul_comm loss (u * v)]
  abel

variable [DecidableEq ι] in
/-- Equation (6) symmetry of one balanced gain/loss pair. -/
theorem modal_gns_symmetric {a ρ : Op ι} {η gain loss : ℝ}
    (hρ : ρᴴ = ρ) (hη : η ≠ 0) (hmod : a * ρ = η • (ρ * a))
    (hbalance : gain = η * loss) (x y : Op ι) :
    gns ρ x (modalHeis a gain loss y) = gns ρ (modalHeis a gain loss x) y := by
  exact modal_pairing_symmetric hρ (l := ρ) (r := 1) (v := 1) (by simp) hη
    one_ne_zero hmod (by simp) (by simpa using hbalance) x y

/-- Equation (7) symmetry of one balanced gain/loss pair. Here `s` is the
positive half-density of the target, with its own modular action. -/
theorem modal_kms_symmetric {a s : Op ι} {t gain loss : ℝ}
    (hs : sᴴ = s) (ht : t ≠ 0) (hmod : a * s = t • (s * a))
    (hbalance : gain = (t * t) * loss) (x y : Op ι) :
    kms s x (modalHeis a gain loss y) = kms s (modalHeis a gain loss x) y :=
  modal_pairing_symmetric hs hs ht ht hmod hmod hbalance x y

/-- The sum of the mode dissipators in the Schrödinger picture. -/
noncomputable def bathSch [Fintype κ] (a : κ → Op ι) (gain loss : κ → ℝ) (ρ : Op ι) : Op ι :=
  ∑ m, modalSch (a m) (gain m) (loss m) ρ

/-- The sum of the mode dissipators in the Heisenberg picture. -/
noncomputable def bathHeis [Fintype κ] (a : κ → Op ι) (gain loss : κ → ℝ) (x : Op ι) : Op ι :=
  ∑ m, modalHeis (a m) (gain m) (loss m) x

/-- Fixed-matrix stationarity of the complete modal loss/gain bath. -/
theorem bath_stationary [Fintype κ] {a : κ → Op ι} {ρ : Op ι} {η gain loss : κ → ℝ}
    (hρ : ρᴴ = ρ) (hη : ∀ m, η m ≠ 0) (hmod : ∀ m, a m * ρ = η m • (ρ * a m))
    (hbalance : ∀ m, gain m = η m * loss m) : bathSch a gain loss ρ = 0 := by
  unfold bathSch
  exact Finset.sum_eq_zero fun m _ => modal_stationary hρ (hη m) (hmod m) (hbalance m)

private theorem pairing_sum_left (l r y : Op ι) (f : κ → Op ι) (S : Finset κ) :
    pairing l r (∑ m ∈ S, f m) y = ∑ m ∈ S, pairing l r (f m) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairing]
  | @insert m S hm ih => simp [Finset.sum_insert hm, pairing_add_left, ih]

private theorem pairing_sum_right (l r x : Op ι) (f : κ → Op ι) (S : Finset κ) :
    pairing l r x (∑ m ∈ S, f m) = ∑ m ∈ S, pairing l r x (f m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairing]
  | @insert m S hm ih => simp [Finset.sum_insert hm, pairing_add_right, ih]

variable [DecidableEq ι] in
/-- GNS detailed balance of the complete modal bath. -/
theorem bath_gns_symmetric [Fintype κ] {a : κ → Op ι} {ρ : Op ι} {η gain loss : κ → ℝ}
    (hρ : ρᴴ = ρ) (hη : ∀ m, η m ≠ 0) (hmod : ∀ m, a m * ρ = η m • (ρ * a m))
    (hbalance : ∀ m, gain m = η m * loss m) (x y : Op ι) :
    gns ρ x (bathHeis a gain loss y) = gns ρ (bathHeis a gain loss x) y := by
  simp only [gns, bathHeis, pairing_sum_left, pairing_sum_right]
  exact Finset.sum_congr rfl fun m _ => modal_gns_symmetric hρ (hη m) (hmod m) (hbalance m) x y

/-- KMS detailed balance of the complete modal bath. -/
theorem bath_kms_symmetric [Fintype κ] {a : κ → Op ι} {s : Op ι} {t gain loss : κ → ℝ}
    (hs : sᴴ = s) (ht : ∀ m, t m ≠ 0) (hmod : ∀ m, a m * s = t m • (s * a m))
    (hbalance : ∀ m, gain m = (t m * t m) * loss m) (x y : Op ι) :
    kms s x (bathHeis a gain loss y) = kms s (bathHeis a gain loss x) y := by
  simp only [kms, bathHeis, pairing_sum_left, pairing_sum_right]
  exact Finset.sum_congr rfl fun m _ => modal_kms_symmetric hs (ht m) (hmod m) (hbalance m) x y

end C174Bath

end
