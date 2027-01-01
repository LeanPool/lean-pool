/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Basic

/-! # The test space for the graph norm of a diffusion symbol -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}

/-- The submodule of smooth compactly supported tests for the diffusion form. -/
def tests (_A : DiffusionSymbol I X) (_μ : Measure X) : Submodule ℝ (X → ℝ) where
  carrier := {u | CMDiff ∞ u ∧ HasCompactSupport u}
  zero_mem' := ⟨contMDiff_const,HasCompactSupport.zero⟩
  add_mem' := fun a b => ⟨a.1.add b.1,a.2.add b.2⟩
  smul_mem' := fun _ _ a => ⟨contMDiff_const.mul a.1,a.2.mul_left⟩

variable {A}
/-- The type of smooth compactly supported tests for the indicated symbol and measure. -/
def Test (A : DiffusionSymbol I X) (μ : Measure X) := ↥(A.tests μ)
namespace Test
instance : AddCommGroup (A.Test μ) := inferInstanceAs (AddCommGroup ↥(A.tests μ))
instance : Module ℝ (A.Test μ) := inferInstanceAs (Module ℝ ↥(A.tests μ))
/-- The underlying smooth real-valued function of a diffusion test. -/
def val (u : A.Test μ) : X → ℝ := Subtype.val (p:=fun f => f ∈ A.tests μ) u
variable (u v : A.Test μ)

theorem smooth : CMDiff ∞ u.val :=
  (show CMDiff ∞ u.val ∧ HasCompactSupport u.val from
    Subtype.property (p := fun f => f ∈ A.tests μ) u).1
theorem compact : HasCompactSupport u.val :=
  (show CMDiff ∞ u.val ∧ HasCompactSupport u.val from
    Subtype.property (p := fun f => f ∈ A.tests μ) u).2

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

theorem integrable : Integrable (A.pair u.val v.val) μ :=
  (A.pair_continuous u.smooth v.smooth).integrable_of_hasCompactSupport
    (A.pair_support _ u.compact)

theorem mass : MemLp u.val 2 μ :=
  u.smooth.continuous.memLp_of_hasCompactSupport u.compact

/-- The map sending a diffusion test to its square-integrable equivalence class. -/
def value : A.Test μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun w := w.mass.toLp w.val
  map_add' a b := by
    apply Lp.ext
    refine (a+b).mass.coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_add (a.mass.toLp _) (b.mass.toLp _),
      a.mass.coeFn_toLp,b.mass.coeFn_toLp] with x hx ha hb
    rw [hx,Pi.add_apply,ha,hb]
    rfl
  map_smul' r a := by
    apply Lp.ext
    refine (r • a).mass.coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_smul r (a.mass.toLp _),a.mass.coeFn_toLp] with x hx ha
    rw [RingHom.id_apply,hx,Pi.smul_apply,ha]
    rfl

theorem value_ae : ⇑(value u) =ᵐ[μ] u.val := u.mass.coeFn_toLp

end Test
end DiffusionSymbol
end
end LiYau
