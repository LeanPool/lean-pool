/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualLocalResolventAlgebra
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# C126 DRE1: local vanishing of actual full catalyst offblocks

Finite-dimensional injectivity is open. We use the equivalent finite-basis
form: the images of a basis remain linearly independent near the identity.
Only the genuine all-element physical intertwiner and ordinary continuous
representations are supplied. The source need not be invariant.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator Topology
open Matrix Filter

namespace C126ActualLocalResolvent

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

open C126ActualRecurrentPhysicalAssembly C126ActualCentralWeightsNecessity
open C126RecurrentInclusionTransport C126ActualLocalResolventAlgebra
open C126HaarOrbitDataDraft

/-- Pointwise continuity suffices for local injectivity of a linear family on
a finite-dimensional complex space. This is the finite-basis form of openness
of the invertible operators. -/
theorem eventually_injective_of_pointwise_continuous
    {G V : Type*} [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (L : G → V →ₗ[ℂ] V) (g0 : G)
    (hcont : ∀ X, Continuous (fun g => L g X))
    (hinj : Function.Injective (L g0)) :
    ∀ᶠ g in 𝓝 g0, Function.Injective (L g) := by
  let b := Module.finBasis ℂ V
  have hli : LinearIndependent ℂ (L g0 ∘ b) :=
    b.linearIndependent.map' (L g0) (LinearMap.ker_eq_bot.mpr hinj)
  have hcontinuous : Continuous (fun g i => L g (b i)) :=
    continuous_pi fun i => hcont (b i)
  have hevent := (hcontinuous.tendsto g0).eventually hli.eventually
  filter_upwards [hevent] with g hg
  exact LinearMap.injective_of_linearIndependent b.span_eq hg

variable {G C A B : Type} [Group G] [TopologicalSpace G]
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- The actual central-corner resolvent is pointwise continuous; its only
varying operator coefficients are the original source and output actions. -/
theorem continuous_actual_cornerResolvent_apply
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p q : Op d.RecurrentIndex) (UA : Rep G A) (UB : Rep G B)
    (X : Op d.RecurrentIndex) :
    Continuous (fun g => cornerResolvent d.restrictedW p q
      (UB.matrix g ⊗ₖ (1 : Op A)) (Matrix.trace (d.eta * UA.matrix g)) X) := by
  have hscalar : Continuous (fun g => Matrix.trace (d.eta * UA.matrix g)) :=
    (continuous_const.matrix_mul UA.continuous).matrix_trace
  have hT : Continuous (fun g => X ⊗ₖ (UB.matrix g ⊗ₖ (1 : Op A))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g => X i.1 j.1 *
      (UB.matrix g i.2.1 j.2.1 * (1 : Op A) i.2.2 j.2.2))
    exact continuous_const.mul ((UB.continuous.matrix_elem _ _).mul continuous_const)
  change Continuous (fun g =>
    Matrix.trace (d.eta * UA.matrix g) • X -
      p * (d.restrictedWᴴ *
        (X ⊗ₖ (UB.matrix g ⊗ₖ (1 : Op A))) * d.restrictedW) * q)
  exact (hscalar.smul continuous_const).sub
    ((continuous_const.matrix_mul
      ((continuous_const.matrix_mul hT).matrix_mul continuous_const)).matrix_mul continuous_const)

/-- The actual resolvent is injective throughout some identity neighborhood.
No source-stabilizer, charge, homomorphism of compressed actions, or offblock
conclusion is assumed. -/
theorem actual_cornerResolvent_eventually_injective
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d) (hpq : p ≠ q)
    (UA : Rep G A) (UB : Rep G B) :
    ∀ᶠ g in 𝓝 (1 : G), Function.Injective
      (cornerResolvent d.restrictedW p q
        (UB.matrix g ⊗ₖ (1 : Op A)) (Matrix.trace (d.eta * UA.matrix g))) := by
  apply eventually_injective_of_pointwise_continuous
  · exact continuous_actual_cornerResolvent_apply d p q UA UB
  · simpa only [UA.one, UB.one, Matrix.one_kronecker_one, Matrix.mul_one,
      d.source_trace_one] using actual_cornerResolvent_identity_injective d p hp q hq hpq

/-- Exact DRE1 local statement for the SAME actual family. The entire UC(g)
is evaluated on the full catalyst before the sector sandwiches, retaining
possible excursions through the transient complement. -/
theorem actual_central_full_offblock_eventually_zero
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Rep G C) (UA : Rep G A) (UB : Rep G B)
    (hint : ∀ g, (UC.matrix g ⊗ₖ UB.matrix g) * d.V =
      d.V * (UC.matrix g ⊗ₖ UA.matrix g))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d) (hpq : p ≠ q) :
    ∀ᶠ g in 𝓝 (1 : G),
      extend d.inclusion p * UC.matrix g * extend d.inclusion q = 0 := by
  filter_upwards [actual_cornerResolvent_eventually_injective d p hp q hq hpq UA UB]
    with g hginj
  have hkernel := actual_cornerResolvent_coefficient_eq_zero d p hp q hq
    (UC.matrix g) (UA.matrix g) (UB.matrix g) (hint g)
  have hx : p * compress d.inclusion (UC.matrix g) * q = 0 :=
    hginj (hkernel.trans (map_zero _).symm)
  calc
    _ = d.inclusion * (p * compress d.inclusion (UC.matrix g) * q) * d.inclusionᴴ := by
      simp only [extend, compress, Matrix.mul_assoc]
    _ = 0 := by rw [hx]; simp only [Matrix.mul_zero, Matrix.zero_mul]

end C126ActualLocalResolvent
