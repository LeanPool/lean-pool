/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.Defs
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.UnitCutoff
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestBound
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Normed.Operator.Extend
public import LeanPool.SolaUnique.Library.Common.TestPairs

/-!
# The dual element of a measure of finite Wolff energy

For `1 < p < n`, `exists_unique_dual_of_wolffEnergy` gives `C = C(n, p) > 0` such that every
finite measure `σ` on an open `D` with `E(p, σ, ρ) < ∞` for some `ρ > 0` acts on `W^{1,p}_0(D)` by
a unique continuous linear functional `L` with `L w = ∫ φ dσ` whenever `w` is the graph class of a
smooth test `φ` compactly supported in `D`, and `‖L‖ ≤ C E(p, σ, 1)^{1/p'}`.

The constant is that of `abs_integral_le_wolffEnergy_rpow_mul_norm`, and monotonicity of the Wolff
energy in the cutoff radius
`wolffEnergy_one_lt_top` passes from the cutoff `ρ` to the cutoff `1`. The pairs `(φ, w)` of a
smooth test and its graph class form a submodule `F3b_pairs D p` of
`((Fin n → ℝ) → ℝ) × W^{1,p}_0(D)`, on which `(φ, w) ↦ ∫ φ dσ` is linear (`F3b_integralMap`) and
the projection `(φ, w) ↦ w` has dense range by `F3b_denseRange_proj`. The Wolff energy estimate
controls the integral
by `A ‖w‖` with `A = (C E(p, σ, 1)^{1/p'}).toReal` (`F3b_norm_le`), and `LinearMap.extendOfNorm`
along the projection gives `L`. Its values on tests come from `LinearMap.extendOfNorm_eq`; the
bound `‖L‖ ≤ A` from `LinearMap.norm_extendOfNorm_apply_le` and the operator-norm bound
`F3b_ofReal_opNorm_le`; uniqueness from density and continuity (`DenseRange.equalizer`, with
`F3b_apply_proj_eq`). The compact carrier `K` is not used.

Two instances are passed explicitly, because synthesizing them through the transported structure of
the frozen Sobolev space exceeds the heartbeat limit: the additive group of the test pairs
`F3b_addCommGroup` and the normed-space structure of `W^{1,p}_0(D)` in `F3b_ofReal_opNorm_le`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section F3bHelpers

variable {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]

/-- The submodule of pairs `(φ, w)` of a smooth test and its graph class. -/
@[expose] def F3b_pairs : Submodule ℝ (((Fin n → ℝ) → ℝ) × zeroTraceSubspace D p) :=
  PLaplace.smoothTestPairs D p


/-- Integration `(φ, w) ↦ ∫ φ dσ` on the test pairs. -/
@[expose] noncomputable def F3b_integralMap (σ : Measure D) [IsFiniteMeasure σ] :
    F3b_pairs D p →ₗ[ℝ] ℝ :=
  PLaplace.smoothTestPairIntegral D p σ

/-- The projection `(φ, w) ↦ w` on the test pairs. -/
@[expose] noncomputable def F3b_proj : F3b_pairs D p →ₗ[ℝ] zeroTraceSubspace D p :=
  PLaplace.smoothTestPairProj D p

theorem F3b_denseRange_proj : DenseRange (F3b_proj D p) := by
  intro w
  obtain ⟨φ, z, hz, hzw⟩ := exists_tendsto_smoothTest D p w
  refine mem_closure_of_tendsto hzw (Eventually.of_forall fun j => ?_)
  exact ⟨⟨(φ j, z j), hz j⟩, rfl⟩

theorem F3b_norm_le {a : ℝ} {X : ENNReal} {w : zeroTraceSubspace D p} (hX : X ≠ ⊤)
    (h : ENNReal.ofReal |a| ≤ X * ENNReal.ofReal ‖w‖) : ‖a‖ ≤ X.toReal * ‖w‖ := by
  have h' : ENNReal.ofReal |a| ≤ ENNReal.ofReal (X.toReal * ‖w‖) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]
    exact h
  rw [Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).1 h'

theorem F3b_ofReal_le {a : ℝ} {X : ENNReal} (hX : X ≠ ⊤) (h : a ≤ X.toReal) :
    ENNReal.ofReal a ≤ X :=
  (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_toReal hX).le

theorem F3b_ofReal_opNorm_le (L : zeroTraceSubspace D p →L[ℝ] ℝ) {X : ENNReal} (hX : X ≠ ⊤)
    (h : ∀ y, ‖L y‖ ≤ X.toReal * ‖y‖) : ENNReal.ofReal ‖L‖ ≤ X :=
  F3b_ofReal_le hX (@ContinuousLinearMap.opNorm_le_bound ℝ ℝ _ ℝ _ _ _ _
    (zeroTraceSubspace D p).normedSpace _ (RingHom.id ℝ) L _ ENNReal.toReal_nonneg h)

/-- The additive group structure of the test pairs, supplied explicitly: synthesizing it inside
`LinearMap.extendOfNorm` goes through the transported structure of the frozen Sobolev space and
exceeds the heartbeat limit. -/
noncomputable abbrev F3b_addCommGroup : AddCommGroup (F3b_pairs D p) :=
  (F3b_pairs D p).addCommGroup

/-- A functional representing `σ` on smooth tests agrees with integration on the test pairs. -/
theorem F3b_apply_proj_eq (σ : Measure D) [IsFiniteMeasure σ]
    (L' : zeroTraceSubspace D p →L[ℝ] ℝ) (hL' : RepresentsOnTests D p σ L')
    (x : F3b_pairs D p) : L' (F3b_proj D p x) = F3b_integralMap D p σ x :=
  PLaplace.representsOnTests_apply_smoothTestPairProj D p σ L' hL' x

end F3bHelpers

/-- For `1 < p < n`, a finite positive measure `σ` on the open `D`, carried by a compact `K ⊆ D`,
with finite Wolff energy at some cutoff `ρ > 0`, acts on `W^{1,p}_0(D)` by a unique continuous
linear functional extending `φ ↦ ∫ φ dσ` from smooth tests, with operator norm (for the full
graph norm) at most `C(n, p) E(p, σ, 1)^{1/p'}`, `p' = p/(p - 1)`. -/
theorem exists_unique_dual_of_wolffEnergy {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)) (K : Set (Fin n → ℝ)),
      IsCompact K → K ⊆ (D : Set (Fin n → ℝ)) →
      ∀ (σ : Measure D) [IsFiniteMeasure σ], σ.map Subtype.val Kᶜ = 0 →
      ∀ ρ : ℝ, 0 < ρ → wolffEnergy p hp (σ.map Subtype.val) ρ < ⊤ →
      ∃ L : zeroTraceSubspace D p →L[ℝ] ℝ, RepresentsOnTests D p σ L ∧
        (∀ L' : zeroTraceSubspace D p →L[ℝ] ℝ, RepresentsOnTests D p σ L' → L' = L) ∧
        ENNReal.ofReal ‖L‖ ≤
          ENNReal.ofReal C * wolffEnergy p hp (σ.map Subtype.val) 1 ^ (1 / (p / (p - 1))) := by
  obtain ⟨C, hC, hbound⟩ := abs_integral_le_wolffEnergy_rpow_mul_norm (n := n) p hp hpn
  refine ⟨C, hC, fun D K _ _ σ _ _ ρ hρ hE => ?_⟩
  have hE1 : wolffEnergy p hp (σ.map Subtype.val) 1 < ⊤ :=
    wolffEnergy_one_lt_top p hp hpn (σ.map Subtype.val) ρ hρ hE
  have hexp : (0 : ℝ) ≤ 1 / (p / (p - 1)) := by
    have : 0 < p - 1 := by linarith
    positivity
  have hBtop : ENNReal.ofReal C * wolffEnergy p hp (σ.map Subtype.val) 1 ^ (1 / (p / (p - 1)))
      ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_lt_top_of_nonneg hexp hE1.ne).ne
  let _ : AddCommGroup (F3b_pairs D p) := F3b_addCommGroup D p
  have hdense : DenseRange (F3b_proj D p) := F3b_denseRange_proj D p
  have hnorm : ∀ x, ‖F3b_integralMap D p σ x‖ ≤
      (ENNReal.ofReal C * wolffEnergy p hp (σ.map Subtype.val) 1 ^ (1 / (p / (p - 1)))).toReal *
        ‖F3b_proj D p x‖ := by
    intro x
    obtain ⟨hφ, hφc, hφs, hφv, hφg⟩ := (PLaplace.mem_smoothTestPairs D p).1 x.2
    have h := F3b_norm_le D p hBtop (hbound D σ hE1 _ _ hφ hφc hφs hφv hφg)
    exact (congrArg norm (PLaplace.smoothTestPairIntegral_apply D p σ x)).trans_le
      (h.trans_eq (congrArg (fun t => _ * ‖t‖) (PLaplace.smoothTestPairProj_apply D p x)).symm)
  refine ⟨LinearMap.extendOfNorm (E := F3b_pairs D p) (F3b_integralMap D p σ) (F3b_proj D p),
    ?_, ?_, ?_⟩
  · intro φ w hφ hφc hφs hφv hφg
    let y : F3b_pairs D p := ⟨(φ, w), (PLaplace.mem_smoothTestPairs D p).2 ⟨hφ, hφc, hφs, hφv, hφg⟩⟩
    have h := LinearMap.extendOfNorm_eq (E := F3b_pairs D p) (f := F3b_integralMap D p σ)
      (e := F3b_proj D p) hdense ⟨_, hnorm⟩ y
    exact (congrArg (LinearMap.extendOfNorm (E := F3b_pairs D p) (F3b_integralMap D p σ)
      (F3b_proj D p)) (PLaplace.smoothTestPairProj_apply D p y)).symm.trans (h.trans
          (PLaplace.smoothTestPairIntegral_apply D p σ y))
  · intro L' hL'
    have hL : ∀ x, LinearMap.extendOfNorm (E := F3b_pairs D p) (F3b_integralMap D p σ)
        (F3b_proj D p) (F3b_proj D p x) = F3b_integralMap D p σ x := fun x =>
      LinearMap.extendOfNorm_eq (E := F3b_pairs D p) (f := F3b_integralMap D p σ)
        (e := F3b_proj D p) hdense ⟨_, hnorm⟩ x
    refine DFunLike.coe_injective (hdense.equalizer L'.continuous
      (LinearMap.extendOfNorm (E := F3b_pairs D p) (F3b_integralMap D p σ)
        (F3b_proj D p)).continuous (funext fun x => ?_))
    exact (F3b_apply_proj_eq D p σ L' hL' x).trans (hL x).symm
  · exact F3b_ofReal_opNorm_le D p _ hBtop fun y =>
      LinearMap.norm_extendOfNorm_apply_le (E := F3b_pairs D p) (f := F3b_integralMap D p σ)
        (e := F3b_proj D p) hdense _ hnorm y

end PLaplace

end
