/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.SimpleRing.Principal
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Groups.ValuationPair

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Elementary identities for the Heisenberg bicharacter and the vacuum function. Heisenberg
representation twisted by a group element preserving the cocycle. Shortcut instance: a complex
subspace of a normed space is normed. -/

@[expose] public section

namespace GRH

attribute [simp] Heisenberg.norm_eq_one Heisenberg.self_eq_one Heisenberg.Rep.norm_map
  Heisenberg.Rep.mul Heisenberg.MultiplierAction.Δ_one Heisenberg.MultiplierAction.Δ_inv

attribute [fun_prop] Heisenberg.cont Heisenberg.Rep.cont

variable {W} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} {X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] (R : H.Rep X) (x y w) {_ : MeasurableSpace W} {μ e}

namespace Heisenberg

@[simp] lemma β_ne_zero : H.β x y ≠ 0 := by simp [← norm_pos_iff]

@[simp] lemma β_zero_left : H.β 0 y = 1 := by simpa using H.add_left 0 0 y

@[simp] lemma β_mul_β : H.β x y * H.β y x = 1 := by simpa [↓H.add_left,
    H.add_right] using H.self_eq_one (x + y)

@[simp] lemma β_zero_right : H.β y 0 = 1 := by simpa using H.add_right y 0 0

@[simp] lemma β_neg_left : H.β (-x) y = H.β y x := inv_unique (by simp [← H.add_left]) (β_mul_β ..)

@[simp] lemma β_neg_right : H.β x (-y) = H.β y x := by rw [← β_neg_left, neg_neg]

@[simp] lemma conj_β : starRingEnd ℂ (H.β x y) = H.β y x := by simp [← Complex.inv_eq_conj, field]

@[simp] lemma Rep.rho_zero_apply : R.ρ 0 w = w := eq_of_norm_sub_eq_zero (by simp [← R.norm_map 0])

lemma IsVacuum.integral_norm_sq_eq_one (he :
  H.IsVacuum μ e) : ∫ x, ‖e x‖ ^ 2 ∂μ = 1 := by simpa [he.apply_zero, he.apply_neg, he.conj_apply,
  ← Complex.ofReal_inj, ← integral_complex_ofReal, ← Complex.mul_conj'] using he.twisted_conv 0 0

lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by simpa [he.apply_neg, ← sq,
  he.integral_norm_sq_eq_one] using (he.twisted_conv x x ▸
      MeasureTheory.norm_integral_le_integral_norm _ :)

end Heisenberg

variable {W : _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W] {μ e
  X : _} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X) {G} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c} (A : H.MultiplierAction μ e G c)

/-- For a Heisenberg representation ρ, an action A of G on W preserving β, and g in G, the
Heisenberg representation x ↦ ρ(gx) on the same space. -/
@[simps] def Heisenberg.Rep.moveBy (g : G) : H.Rep X :=
  ⟨(R.ρ <| g • ·), by simp [A.beta_smul], by simp, by fun_prop⟩

@[simp] lemma Heisenberg.Rep.moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

noncomputable instance {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup := V.normedSpace

end GRH
