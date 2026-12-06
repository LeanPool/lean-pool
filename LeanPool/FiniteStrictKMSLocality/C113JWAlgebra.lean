/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-! Jordan–Wigner algebra and the nearest-neighbor Ising commutator. -/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace C113
namespace JW

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The Majorana canonical anticommutation relations in a complex algebra. -/
structure MajoranaCAR {ι : Type*} (c : ι → B) : Prop where
  square : ∀ i, c i * c i = 1
  anti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)

/-- The algebra commutator of two operators. -/
def commutator (x y : B) : B := x * y - y * x

theorem MajoranaCAR.anticommutator {ι : Type*} [DecidableEq ι] {c : ι → B}
    (hc : MajoranaCAR c) (i j : ι) :
    c i * c j + c j * c i = if i = j then (2 : ℂ) • (1 : B) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, hc.square]
    norm_num [two_smul]
  · rw [ite_eq_right h, hc.anti i j h, neg_add_cancel]

theorem MajoranaCAR.pair_commutator {ι : Type*} [DecidableEq ι] {c : ι → B}
    (hc : MajoranaCAR c) (a b j : ι) :
    commutator (c a * c b) (c j) =
      (if j = b then (2 : ℂ) • c a else 0) -
        (if j = a then (2 : ℂ) • c b else 0) := by
  have h : commutator (c a * c b) (c j) =
      c a * (c b * c j + c j * c b) - (c a * c j + c j * c a) * c b := by
    unfold commutator
    noncomm_ring
  rw [h, hc.anticommutator b j, hc.anticommutator a j]
  simp only [show (b = j) ↔ (j = b) from eq_comm,
    show (a = j) ↔ (j = a) from eq_comm]
  split_ifs <;> simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_zero, zero_mul]

/-- The quadratic Hamiltonian of Appendix A.1, with zero-based edge indices. -/
def quadraticHamiltonian {m : ℕ} (c : Fin (m + 1) → B) (γ : Fin m → ℝ) : B :=
  ∑ r, (Complex.I * (γ r : ℂ)) • (c r.castSucc * c r.succ)

/-- The Gibbs half-weight exponent for the quadratic Majorana Hamiltonian. -/
def gibbsExponent {m : ℕ} (c : Fin (m + 1) → B) (γ : Fin m → ℝ) (β : ℝ) : B :=
  (-(β : ℂ) / 2) • quadraticHamiltonian c γ

/-- The coefficient matrix of `[−β H / 2, ·]`, acting on columns. -/
def skewJacobi {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  ∑ r : Fin m,
    (Matrix.single r.succ r.castSucc (Complex.I * (β : ℂ) * (γ r : ℂ)) -
      Matrix.single r.castSucc r.succ (Complex.I * (β : ℂ) * (γ r : ℂ)))

/-- The real Jacobi matrix with zero diagonal and edges `β γ_r`. -/
def jacobi {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  ∑ r : Fin m, (Matrix.single r.succ r.castSucc (β * γ r) +
    Matrix.single r.castSucc r.succ (β * γ r))

theorem skewJacobi_transpose {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    (skewJacobi γ β)ᵀ = -skewJacobi γ β := by
  change Matrix.transposeAddEquiv _ _ _ (skewJacobi γ β) = _
  unfold skewJacobi
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  let z := Complex.I * (β : ℂ) * (γ r : ℂ)
  change (Matrix.single r.succ r.castSucc z - Matrix.single r.castSucc r.succ z)ᵀ =
    -(Matrix.single r.succ r.castSucc z - Matrix.single r.castSucc r.succ z)
  rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

private theorem weightedSingleColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → B) (a b j : ι) (z : ℂ) :
    ∑ i, Matrix.single a b z i j • c i = if j = b then z • c a else 0 := by
  by_cases hj : j = b
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro i hi hia
      simp [Matrix.single, Ne.symm hia]
    · simp
  · simp [Matrix.single, hj, Ne.symm hj]

theorem MajoranaCAR.gibbs_commutator {m : ℕ} {c : Fin (m + 1) → B}
    (hc : MajoranaCAR c) (γ : Fin m → ℝ) (β : ℝ) (j : Fin (m + 1)) :
    commutator (gibbsExponent c γ β) (c j) =
      ∑ i, skewJacobi γ β i j • c i := by
  unfold gibbsExponent quadraticHamiltonian skewJacobi commutator
  simp only [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Matrix.sum_apply, Matrix.sub_apply, Finset.sum_smul, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ) (f := fun i r =>
        (Matrix.single r.succ r.castSucc (Complex.I * (β : ℂ) * (γ r : ℂ)) i j -
          Matrix.single r.castSucc r.succ (Complex.I * (β : ℂ) * (γ r : ℂ)) i j) • c i)]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_assoc, smul_eq_mul,
    sub_smul, Finset.sum_sub_distrib, weightedSingleColumn]
  change (-(β : ℂ) / 2 * (Complex.I * (γ r : ℂ))) •
    commutator (c r.castSucc * c r.succ) (c j) = _
  rw [hc.pair_commutator]
  have hs : (-(β : ℂ) / 2 * (Complex.I * (γ r : ℂ))) * 2 =
      -(Complex.I * (β : ℂ) * (γ r : ℂ)) := by ring
  split_ifs <;> simp only [smul_sub, smul_smul, smul_zero, hs, neg_smul] <;> abel

end JW
end C113
