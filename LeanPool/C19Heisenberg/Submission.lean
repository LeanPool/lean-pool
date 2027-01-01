/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Spin
public import LeanPool.C19Heisenberg.TauCetiComparison
meta import LeanPoolLinters.Challenge

/-! # Sharp C19 uncertainty -/

challenge_pair

open C19Heisenberg LeanDirac Filter Topology

public theorem problem_unique_gain :
    ∀ (a : Axis) (P : C19Heisenberg.Field → C19Heisenberg.Field) (g : ℝ),
      ((∀ (f : C19Heisenberg.Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
        P (fun x => 1 + Complex.I * (x a : ℂ)) 0 = 1 ∧
        ∀ f x, flux a f x = g * (star (f x) * P f x).re) ↔
      g = 12 ∧ P = momentum a :=
  _root_.C19Heisenberg.unique_gain

public theorem problem_four_component :
    ∀ (s : Finset Site) (F : SpinField) (_hoff : ∀ x ∉ s, F x = 0)
      (_hh : ∀ x ∉ s, ∀ d, F (shift d x) = 0) (_hn : 0 < intensity s F) (a : Axis),
      |1 - spinChange s F a / 24| / 2 ≤ width s F (position a) * width s F (momentum a) :=
  _root_.C19Heisenberg.four_component

public theorem problem_optimal :
    ∀ (a : Axis) (c : ℝ),
      (∀ p : ℕ → Packet, LongWave p → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, c - ε ≤ (p n).product a) ↔ c ≤ 1/2 :=
  _root_.C19Heisenberg.optimal

public theorem problem_dirac_sharp :
    ∀ (q : UniformCell2) (_hq : 0 < uniformCell2Density q) (a : ℕ → Axis),
      (∀ n, 0 < intensity (bells n).s (restPacket (bells n) q)) ∧
      Tendsto (fun n => |1 - spinChange (bells n).s (restPacket (bells n) q) (a n) / 24| / 2)
        atTop (𝓝 (1/2)) ∧
      Tendsto (fun n =>
        width (bells n).s (restPacket (bells n) q) (position (a n)) *
          width (bells n).s (restPacket (bells n) q) (momentum (a n))) atTop (𝓝 (1/2)) :=
  _root_.C19Heisenberg.dirac_sharp

open C19Heisenberg LeanDirac Filter Topology
open Complex (I)
open scoped ComplexConjugate InnerProductSpace

public theorem problem_compressed_formalAdjoint :
    ∀ (p : Packet) (a : Axis) (b : Bool),
      (C19Heisenberg.TauCetiComparison.compressed p a b).IsFormalAdjoint
        (C19Heisenberg.TauCetiComparison.compressed p a b) :=
  _root_.C19Heisenberg.TauCetiComparison.compressed_formalAdjoint

public theorem problem_composed_image :
    ∀ (p : Packet) (a : Axis) (b c : Bool),
      C19Heisenberg.TauCetiComparison.compressed p a b ⟨C19Heisenberg.TauCetiComparison.compressed
        p a c (C19Heisenberg.TauCetiComparison.state p a c), Submodule.mem_top⟩ =
      C19Heisenberg.TauCetiComparison.read p (C19Heisenberg.TauCetiComparison.observable a b
        (C19Heisenberg.TauCetiComparison.observable a c p.f)) :=
  _root_.C19Heisenberg.TauCetiComparison.composed_image

public theorem problem_commutator_expectation :
    ∀ (p : Packet) (a : Axis),
      ⟪C19Heisenberg.TauCetiComparison.read p p.f,
      C19Heisenberg.TauCetiComparison.compressed p a false
        ⟨C19Heisenberg.TauCetiComparison.compressed p a true
        (C19Heisenberg.TauCetiComparison.state p a true), Submodule.mem_top⟩ -
      C19Heisenberg.TauCetiComparison.compressed p a true
        ⟨C19Heisenberg.TauCetiComparison.compressed p a false
        (C19Heisenberg.TauCetiComparison.state p a false), Submodule.mem_top⟩⟫_ℂ =
        I * ((1 - p.directional a / 24 : ℝ) : ℂ) :=
  _root_.C19Heisenberg.TauCetiComparison.commutator_expectation

public theorem problem_centered_commutator_from_products :
    ∀ (p : Packet) (a : Axis),
      ⟪C19Heisenberg.TauCetiComparison.compressed p a false (C19Heisenberg.TauCetiComparison.state
        p a false) - (p.mean (position a) : ℂ) • C19Heisenberg.TauCetiComparison.read p p.f,
      C19Heisenberg.TauCetiComparison.compressed p a true (C19Heisenberg.TauCetiComparison.state p
        a true) - (p.mean (momentum a) : ℂ) • C19Heisenberg.TauCetiComparison.read p p.f⟫_ℂ -
    ⟪C19Heisenberg.TauCetiComparison.compressed p a true (C19Heisenberg.TauCetiComparison.state p
      a true) - (p.mean (momentum a) : ℂ) • C19Heisenberg.TauCetiComparison.read p p.f,
      C19Heisenberg.TauCetiComparison.compressed p a false (C19Heisenberg.TauCetiComparison.state
        p a false) - (p.mean (position a) : ℂ) • C19Heisenberg.TauCetiComparison.read p p.f⟫_ℂ =
    ⟪C19Heisenberg.TauCetiComparison.read p p.f,
      C19Heisenberg.TauCetiComparison.compressed p a false
        ⟨C19Heisenberg.TauCetiComparison.compressed p a true
        (C19Heisenberg.TauCetiComparison.state p a true), Submodule.mem_top⟩ -
      C19Heisenberg.TauCetiComparison.compressed p a true
        ⟨C19Heisenberg.TauCetiComparison.compressed p a false
        (C19Heisenberg.TauCetiComparison.state p a false), Submodule.mem_top⟩⟫_ℂ :=
  _root_.C19Heisenberg.TauCetiComparison.centered_commutator_from_products

public theorem problem_robertson_schrodinger :
    ∀ (p : Packet) (a : Axis),
      (p.dot (p.centered (position a)) (p.centered (momentum a))).re ^ 2 +
      ((1 - p.directional a / 24) / 2) ^ 2 ≤ (p.product a) ^ 2 :=
  _root_.C19Heisenberg.TauCetiComparison.robertson_schrodinger

public theorem problem_nontrivial_witness :
    ∀ (a : Axis),
      ∃ p : Packet, (1/4 : ℝ) < C19Heisenberg.TauCetiComparison.lowerBound p a ∧
        C19Heisenberg.TauCetiComparison.lowerBound p a ≤ p.product a :=
  _root_.C19Heisenberg.TauCetiComparison.nontrivial_witness
