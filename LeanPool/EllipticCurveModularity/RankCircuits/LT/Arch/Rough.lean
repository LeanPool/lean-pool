/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Basic
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Group

/-!
# One derivative bound for local convolution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open Set Filter Topology
open scoped Pointwise
open XL.Auto GL2

namespace Amp

variable {F : Type*} [NormedField F] {G : Type*} [TopologicalSpace G] [Group G]
  [IsTopologicalGroup G] {A B : Amp G} {t : GL2 F → G}

/-- The sum of the norms of the entries of `g - 1`, measuring the distance from `g` to the identity.
-/
def fluct (g : GL2 F) : ℝ := ‖g.a - 1‖ + ‖g.b‖ + ‖g.c‖ + ‖g.d - 1‖

lemma fluct_nonneg (g : GL2 F) : 0 ≤ fluct g := by unfold fluct; positivity

/-- Left translates have bounded variation at most linear in the matrix entries. -/
def Rough (A : Amp G) (t : GL2 F → G) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (K : Set G), IsCompact K ∧
    ∀ᶠ h in 𝓝 (1:GL2 F), (point (t h) * A - A).Bound (C * fluct h) K

lemma Rough.mul (h : A.Rough t) (B : Amp G) : (A * B).Rough t := by
  obtain ⟨C,hC,K,hK,H⟩ := h
  obtain ⟨D,U,hU,d⟩ := B.bounded
  refine ⟨C * D, mul_nonneg hC d.nonneg, K * U, hK.mul hU, ?_⟩
  filter_upwards [H] with g hg
  rw [← mul_assoc, ← sub_mul, mul_right_comm]
  exact hg.mul d

lemma Rough.push {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : Type*} [FunLike M G H] [MonoidHomClass M G H] {p : M} (h : A.Rough t)
    (hp : Continuous p) : (A.push p).Rough (fun g ↦ p (t g)) := by
  obtain ⟨C,hC,K,hK,r⟩ := h
  refine ⟨C,hC,_,hK.image hp,?_⟩
  filter_upwards [r] with g hg
  rw [← push_point hp, ← push_mul _ _ hp, ← push_sub]
  exact hg.push _

omit [IsTopologicalGroup G] in
lemma Rough.zero (t : GL2 F → G) : (0 : Amp G).Rough t :=
  ⟨0, le_rfl, ∅, isCompact_empty, Eventually.of_forall fun _ ↦ by simpa using bound_zero _⟩

lemma Rough.smul (h : A.Rough t) (c : ℂ) : (c • A).Rough t := by
  simpa using h.mul (c • 1)

omit [IsTopologicalGroup G] in
lemma Rough.add (h : A.Rough t) (h' : B.Rough t) : (A + B).Rough t := by
  obtain ⟨C,hC,K,hK,r⟩ := h
  obtain ⟨D,hD,U,hU,r'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, _, hK.union hU, ?_⟩
  filter_upwards [r, r'] with g hg hg'
  rw [mul_add, add_sub_add_comm, add_mul]
  exact (hg.mono le_rfl subset_union_left).add (hg'.mono le_rfl subset_union_right)

end Amp
end OAI.NumberTheory.RankCircuits.LT
