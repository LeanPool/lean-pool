/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Lift
public import LeanPool.OrdinaryChowla.LocalLift.Problem
public import LeanPool.OrdinaryChowla.Waves.System

/-! # Joint lift of a global test and a local orbit

This file connects the comparison problem to the phase and interval
conventions on sources. A single global test is fixed before the local
wave and its cut are chosen. Both projected orbits of any comparison
lift can be read from the joint point.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Wave LocalLift

variable {N m p : ℕ} {Q : Finset ℕ} {A : Source}
  {T : Set (Block N)} {ε δ : ℝ} {U : Set (ℤ → ℂ)}

/-- Extend an interval in the local index to the ambient coordinates. -/
def ambient (b : Fin p) (I : Set ℤ) : Set ℤ :=
  (fun n : ℤ => (n - b.val) / (p : ℤ)) ⁻¹' I

theorem ambient_interval (b : Fin p) {I : Set ℤ} (hI : I.OrdConnected) :
    (ambient b I).OrdConnected := by
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  exact hI.preimage_mono fun _ _ hxy => Int.ediv_le_ediv hp (sub_le_sub hxy le_rfl)

theorem ambient_mem (b : Fin p) (I : Set ℤ) (i : ℕ) :
    ((b.val + p * i : ℕ) : ℤ) ∈ ambient b I ↔ (i : ℤ) ∈ I := by
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  simp only [ambient, Set.mem_preimage, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ hp.ne']

open scoped Classical in
/-- Product of the two observables with a phase factor, restricted to the interval. -/
def jointTest {X : Type*} (φ ψ : X → ℂ) (z : ℂ) (I : Set ℤ) (n : ℕ) (x : X) : ℂ :=
  if (n : ℤ) ∈ I then z * ψ x * conj (φ x) else 0

open scoped Classical in
/-- The atoms whose uncut orbits come from a single original family. -/
def pieces (U : Set (ℤ → ℂ)) : Set Word :=
  {x | ∃ u ∈ U, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ i, x i = if (i : ℤ) ∈ I then z * u i else 0}

theorem pieces_cover {ι : Type*} (U : ι → Set (ℤ → ℂ))
    (h : ∀ u ∈ A.tests, ∃ i, u ∈ U i) :
    ∀ x ∈ A.system.atoms, ∃ i, x ∈ pieces (U i) := by
  classical
  rintro _ ⟨a, ⟨u, hu, z, hz, I, hI, he⟩, rfl⟩
  obtain ⟨j, hj⟩ := h u hu
  exact ⟨j, u, hj, z, hz, I, hI, fun i => he i⟩

theorem pair_range (x : Word) (g : Block N) :
    (pair (front N x) g).re = 𝔼 n ∈ range N, (x n * conj (pad g n)).re := by
  rw [pair_re, expect_eq_sum_div_card, card_range,
    ← Fin.sum_univ_eq_sum_range (fun n => (x n * conj (pad g n)).re) N]
  simp only [avg, uniformLaw, Fintype.card_fin, front, pad_apply, inv_mul_eq_div, ← sum_div]

universe u

/-- The two orbit identities on the joint model, and the family of tests
needed from the comparison theorem. This places no regularity requirements
on orbit coordinates beyond the admissibility of the displayed tests. -/
def Joint (D : Problem.{u}) (A : Source) (Q : Finset ℕ) (U : Set (ℤ → ℂ))
    (g : Block N) : Prop :=
  ∃ φ : D.X → ℂ, ∀ u ∈ U, ∃ ψ : D.X → ℂ,
    (∀ z : ℂ, ‖z‖ = 1 → ∀ I : Set ℤ, I.OrdConnected → D.allowed (jointTest φ ψ z I)) ∧
    (∀ p : Q, ∀ b : Fin p.val, ∃ h ∈ D.localLifts p.val b, ∀ i < length N b,
      φ (h i) = pad g (b.val + p.val * i) ∧ ψ (h i) = u i) ∧
    (∀ t ∈ D.globalLifts, ∃ y ∈ A.tests, ∀ n < N,
      φ (t n) = pad g n ∧ ψ (t n) = y n)

theorem joint_atomic
    (h : ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q U (blend f) ∧ D.Holds Q N ε δ) :
    AtomicLift A.system (pieces U) Q N T m ε δ := by
  classical
  intro f hf
  obtain ⟨D, ⟨φ, hφ⟩, E, hE, hgood⟩ := h f hf
  refine ⟨E, hE, ?_⟩
  rintro p b hb a ha x ⟨v, hv, z, hz, I, hI, hx⟩
  obtain ⟨ψ, hadm, hl, hg⟩ := hφ v hv
  obtain ⟨r, hr, hr'⟩ := hl p b
  have hbound := hgood p b hb _ (hadm z hz _ (ambient_interval b hI)) r hr a
  have hpair : line b x (blend f) =
      𝔼 i ∈ range (length N b), (jointTest φ ψ z (ambient b I) (b.val + p.val * i) (r i)).re := by
    refine expect_congr rfl fun i hi => ?_
    obtain ⟨h₁, h₂⟩ := hr' i (mem_range.mp hi)
    rw [hx, jointTest, h₁, h₂, ambient_mem]
    split <;> simp
  rw [hpair]
  refine hbound fun t ht => ?_
  obtain ⟨y, hy, hy'⟩ := hg t ht
  let a' := fun n : ℤ => if n ∈ ambient b I then z * y n else 0
  have hat := ha _ (A.mem_system (a := a') ⟨y, hy, z, hz, _, ambient_interval b hI, fun _ => rfl⟩)
  rw [pair_range] at hat
  refine Eq.trans_le (expect_congr rfl fun n hn => ?_) hat
  obtain ⟨h₁, h₂⟩ := hy' n (mem_range.mp hn)
  dsimp only [jointTest, a']
  rw [h₁, h₂]
  split <;> simp

/-- Use a different simultaneous comparison problem for each original
manifold. The same sparse mixture is fixed throughout. -/
theorem joint_lift {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, ∃ i, u ∈ U i) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, ∀ f : Fin m → Block N, (∀ j, f j ∈ rotations T) →
      ∃ D : Problem.{u}, Joint D A Q (U i) (blend f) ∧ D.Holds Q N ε (d i)) :
    LiftPairing A.system Q N T m ε δ := by
  intro f hf
  obtain ⟨E, hE, hg⟩ := lift_union (fun i => pieces (U i)) (pieces_cover U hcover)
    (fun i => joint_atomic (h i)) f hf
  exact ⟨E, hE.trans hd, hg⟩

end Chowla.Minimax
