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

/-!
# Chain rule, truncation and products, conditional on the library (`lem:chain`)

This file proves `PLaplace.Paper.lem_chain_of_inputs`, the conditional version of the paper's
Lemma `lem:chain`. The
chain rules and the Poincaré inequality used in the proof are explicit premises.
The unconditional `lem_chain` supplies these premises.

Library premises and their uses:

* `h_null_preimage` — `PLaplace.grad_zero_on_null_preimage`: conjunct (c1), at `r = 1`.
* `h_lipschitz_comp` — `PLaplace.lipschitz_comp_locJet`: the Lipschitz part of (c2), at `r = 1`,
and the second
  clause of (c3), at general `r`.
* `h_trunc` — `PLaplace.trunc_locJet`: the
  truncation part of (c2), at `r = 1`.
* `h_vector_chain` — `PLaplace.contDiffOn_comp_locJet`: the first clause of (c3), after unpacking
the paper's
  `∃ M`.
* `h_bounded_mul` — `PLaplace.bounded_mul_locJet`: conjunct (c4), at `r = p`; the proof `1 ≤ p` in
the paper
  statement agrees with the premise's `hr` by proof irrelevance.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- Conditional version of `lem:chain`: the statement, from the library statements on
the scalar chain rule, the vector chain rule and Sobolev products taken as premises. -/
theorem lem_chain_of_inputs
    (h_null_preimage : ∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
      (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
      (_h : MemSobolevLoc Ω r hr u G) {Z : Set ℝ} (_hZ : volume Z = 0),
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x ∈ Z → G x = 0)
    (h_lipschitz_comp : ∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
      (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
      (_h : MemSobolevLoc Ω r hr u G) {K : NNReal} {F : ℝ → ℝ} (_hF : LipschitzWith K F),
      MemSobolevLoc Ω r hr (F ∘ u) (fun x => deriv F (u x) • G x))
    (h_trunc : ∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
      (hr : 1 ≤ r) (k : ℝ) (hk : 0 < k) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
      (_h : MemSobolevLoc Ω r hr u G),
      MemSobolevLoc Ω r hr (fun x => trunc k hk (u x))
        (fun x => if |u x| < k then G x else 0))
    (h_vector_chain : ∀ {n m : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
      (hr : 1 ≤ r) (_hm : 1 ≤ m) {v : (Fin n → ℝ) → (Fin m → ℝ)}
      {g : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
      (_hv : ∀ j, MemSobolevLoc Ω r hr (fun x => v x j) (g j))
      (U : TopologicalSpace.Opens (Fin m → ℝ)) (_hconv : Convex ℝ (U : Set (Fin m → ℝ)))
      (_hrange : ∀ z : Fin m → ℝ,
        (∀ ε : ℝ, 0 < ε →
          volume.restrict (Ω : Set (Fin n → ℝ)) (v ⁻¹' {y | len (y - z) < ε}) ≠ 0) →
        z ∈ (U : Set (Fin m → ℝ)))
      (F : (Fin m → ℝ) → ℝ) (_hF : ContDiffOn ℝ 1 F (U : Set (Fin m → ℝ)))
      (M : NNReal) (_hM : ∀ z ∈ (U : Set (Fin m → ℝ)), ∀ b : Fin m → ℝ,
        |fderiv ℝ F z b| ≤ (M : ℝ) * len b),
      MemSobolevLoc Ω r hr (F ∘ v)
        (fun x => ∑ j : Fin m, fderiv ℝ F (v x) (Pi.single j 1) • g j x))
    (h_bounded_mul : ∀ {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
      (hr : 1 ≤ r) {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
      (_hu : MemSobolevLoc Ω r hr u G) (_hv : MemSobolevLoc Ω r hr v H)
      (_bu : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
        MemLp u ⊤ (volume.restrict (V : Set (Fin n → ℝ))))
      (_bv : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
        MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))),
      MemSobolevLoc Ω r hr (fun x => u x * v x) (fun x => u x • H x + v x • G x) ∧
        ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
          IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
          MemLp (fun x => u x * v x) ⊤ (volume.restrict (V : Set (Fin n → ℝ))))
    {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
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
  -- `p < n` is part of the paper statement but no conjunct needs it
  have _ : p < n := hpn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (c1): vanishing of the weak gradient on null preimages at `r = 1`
    intro v G h Z hZ
    exact h_null_preimage le_rfl h hZ
  · -- (c2): the Lipschitz chain rule and the interior truncation gradient formula at `r = 1`
    intro v G h
    exact ⟨fun K F hF => h_lipschitz_comp le_rfl h hF, fun k hk => h_trunc le_rfl k hk h⟩
  · -- (c3), first clause: the vector chain rule with the bound `M` unpacked
    intro r hr m hm v g hv U hconv hrange F hF hM
    obtain ⟨M, hM⟩ := hM
    exact h_vector_chain hr hm hv U hconv hrange F hF M hM
  · -- (c3), second clause: the Lipschitz chain rule at `r`
    intro r hr v G h K F hF
    exact h_lipschitz_comp hr h hF
  · -- (c4): the bounded Sobolev product rule at `r = p`
    intro u v G H hu hv bu bv
    exact h_bounded_mul _ hu hv bu bv

end PLaplace.Paper

end
