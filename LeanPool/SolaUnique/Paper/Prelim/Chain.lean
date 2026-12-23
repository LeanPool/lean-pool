/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Chain
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.VectorChain.Chain
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local

/-!
# Chain rule, truncation and products (`lem:chain`)

The statement `lem:chain`, proved from `PLaplace.Paper.lem_chain_of_inputs` and the
library results `PLaplace.grad_zero_on_null_preimage`, `PLaplace.lipschitz_comp_locJet`,
`PLaplace.trunc_locJet`, `PLaplace.contDiffOn_comp_locJet` and `PLaplace.bounded_mul_locJet`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:chain`: the four clauses (c1)–(c4) on an open set `Q`. -/
theorem lem_chain {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    -- (c1)
    (∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q 1 le_rfl v G → ∀ Z : Set ℝ, volume Z = 0 →
        ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), v x ∈ Z → G x = 0) ∧
    -- (c2)
    (∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q 1 le_rfl v G →
        (∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
          MemSobolevLoc Q 1 le_rfl (F ∘ v) (fun x => deriv F (v x) • G x)) ∧
        ∀ (k : ℝ) (hk : 0 < k),
          MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x))
            (fun x => if |v x| < k then G x else 0)) ∧
    -- (c3)
    (∀ (r : ℝ) (hr : 1 ≤ r) (m : ℕ), 1 ≤ m →
      ∀ (v : (Fin n → ℝ) → (Fin m → ℝ)) (g : Fin m → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ j, MemSobolevLoc Q r hr (fun x => v x j) (g j)) →
        ∀ U : TopologicalSpace.Opens (Fin m → ℝ), Convex ℝ (U : Set (Fin m → ℝ)) →
          (∀ z : Fin m → ℝ,
            (∀ ε : ℝ, 0 < ε →
              volume.restrict (Q : Set (Fin n → ℝ)) (v ⁻¹' {y | len (y - z) < ε}) ≠ 0) →
            z ∈ (U : Set (Fin m → ℝ))) →
          ∀ F : (Fin m → ℝ) → ℝ, ContDiffOn ℝ 1 F (U : Set (Fin m → ℝ)) →
            (∃ M : NNReal, ∀ z ∈ (U : Set (Fin m → ℝ)), ∀ b : Fin m → ℝ,
              |fderiv ℝ F z b| ≤ (M : ℝ) * len b) →
            MemSobolevLoc Q r hr (F ∘ v)
              (fun x => ∑ j : Fin m, fderiv ℝ F (v x) (Pi.single j 1) • g j x)) ∧
    (∀ (r : ℝ) (hr : 1 ≤ r) (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q r hr v G → ∀ (K : NNReal) (F : ℝ → ℝ), LipschitzWith K F →
        MemSobolevLoc Q r hr (F ∘ v) (fun x => deriv F (v x) • G x)) ∧
    -- (c4)
    (∀ (u v : (Fin n → ℝ) → ℝ) (G H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (by linarith) u G → MemSobolevLoc Q p (by linarith) v H →
      (∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
        MemLp u ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
      (∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
        MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) →
      MemSobolevLoc Q p (by linarith) (fun x => u x * v x) (fun x => u x • H x + v x • G x) ∧
        ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
          IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
          MemLp (fun x => u x * v x) ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) := by
  exact lem_chain_of_inputs PLaplace.grad_zero_on_null_preimage PLaplace.lipschitz_comp_locJet
    PLaplace.trunc_locJet PLaplace.contDiffOn_comp_locJet PLaplace.bounded_mul_locJet Q p hp hpn

end PLaplace.Paper

end
