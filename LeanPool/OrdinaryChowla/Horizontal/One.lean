/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Component
public import LeanPool.OrdinaryChowla.Horizontal.Piece

/-! # Horizontal elimination for an individual significant block -/

@[expose] public noncomputable section

open OAI.Erdos3 Module Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal
open Direct Terminal Levels

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d e A a u : ℕ} {p q : ℝ}
  {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ} {hc : Subdirect.Horizontal χ}
  {E : RationalFilteredNilmanifold (kernel hc) s e}
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

/-- Geometry on the kernel equipped with its slowed filtration. -/
def lowerGeometry (E : RationalFilteredNilmanifold (kernel hc) s e) (A : ℕ) :
    Geometry (step s A) e :=
  { L := kernel hc
    model := slowModel E (s * (s + A + 1)) }

/-- All geometry used to descend is fixed before selecting the test
or choosing its rational polynomial. -/
theorem one {D : Scene} {f : Word} {T : Nil G}
    (hE : Common G.model p hc E) (hp : 0 ≤ p) (hq : cost a (s + A) p ≤ q)
    (hL : PullBound G.model p a)
    {U : G.L} {k : ℕ} (hU : χ U = 1) (hk : 0 < k) (hk' : (k : ℝ) ≤ exp (p + 1))
    (hu : ∀ i, RationalHeightLE (G.model.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => G.model.basis.repr U i) ∈ denominatorGrid k)
    (hf : Native G D.h p u f T) (hl : D.Large (exp p) u f)
    (ha : Approx χ T A u D.h (exp p)) :
    ∃ g, NativeTest (lowerGeometry (G := G) E A) D.h q u g ∧ D.Large (exp q) u g := by
  obtain ⟨R, m, hm, hmp, hR⟩ := ha
  obtain ⟨P, hP, he, hv⟩ := residual hU T.orbit R hm hR
  have hM := period_bound hf.complexity.1 hk' hmp
  obtain ⟨_, hperiod, hsize⟩ := price hp hq hM
  choose S hs hn hem using component hE hp hq hL T hf.complexity hU hu hg hk hm hM R hP he hv
  have hm' := Nat.mul_pos (Nat.mul_pos G.model.grid_pos hk) hm
  exact piece_select (E := lowerGeometry (G := G) E A)
    (parts_pos _ _) hm' hf hl (exp_pos p).le (exp_pos _).le
    (err_bound hp) hperiod hsize S hs (fun i => (hn i).trans_le hf.norm) hem

end Chowla.Horizontal
