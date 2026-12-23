/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Data.EReal.Basic

import LeanPool.SolaUnique.Paper.Prelim.Finite.Consistent
import LeanPool.SolaUnique.Paper.Prelim.Finite.Vanishing
import LeanPool.SolaUnique.Paper.Prelim.Finite.Local

/-!
# Consistency and finiteness (`lem:finite`)

The standing assumptions on `Ω`
are hypotheses of the statement on `closure Ω` only. `ũ` is extended-real
valued; its truncation `T_k(ũ)` is the clip `max (-k) (min k ũ)` in `EReal`, read back in `ℝ`
(it is finite). "`T_k u ∈ W^{1,p}(Ω)`" is the
existence of a class whose value is `T_k u` a.e. in `Ω`, and "`(T_k u)~ = T_k(ũ)` q.e. on
`closure Ω`" says that `T_k(ũ)` is the quasi continuous representative of that class on
`closure Ω` (`IsQuasiRepOn` with the carrier `closure Ω` of `Problem.neumann`), as in condition
(R2) of `SatisfiesAbsoluteRenormalizedConditions`. The energy `∫_Ω |DT_k u|^p` is the integral of
the norm of the gradient of that class. The limit `T_k u / k → 0` is along real `k → ∞`, for every
choice of the classes. In the local statement a quasi continuous representative on `Q` of
`T_k u ∈ W^{1,p}_loc(Q)` is a function quasi continuous on `Q` and equal to `T_k u` a.e. in `Q`.
The consistency there needs no growth bound; the convergence `T_k u / k → 0` in
`W^{1,p}_loc(Q)` (of the functions and of the gradients in `L^p(V)` for every open `V` with
compact closure in `Q`, along real `k → ∞`, for every choice of the gradients) and finiteness
assume it, as in the local statement of Lemma `lem:finite`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:finite`: an extended-real `ũ`, defined q.e. on `closure Ω`, with
`(T_k u)~ = T_k(ũ)` for every `k > 0`; under (eq:linear-growth), `T_k u / k → 0` in `W^{1,p}(Ω)`
and `ũ` is finite q.e. on `closure Ω`; and the local statements on an open set `Q`. -/
theorem lem_finite {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- the statement on `closure Ω`
    (∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ u : (Fin n → ℝ) → ℝ, Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) →
      ∃ ut : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w
            (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)) ∧
        ((∃ C₁ : ℝ, ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ w : SobolevSpace Ω p,
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
            ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ C₁ * (1 + k)) →
          (∀ W : ℝ → SobolevSpace Ω p,
            (∀ (k : ℝ) (hk : 0 < k),
              (W k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                (fun x => trunc k hk (u x))) →
            Tendsto (fun k : ℝ => k⁻¹ • W k) atTop (𝓝 0)) ∧
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥))) ∧
    -- the local statement on an open set `Q`
    (∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ),
      MemLpLoc Q 1 le_rfl u →
      (∀ (k : ℝ) (hk : 0 < k), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (fun x => trunc k hk (u x)) G) →
      ∃ ut : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k),
          IsQuasiContinuousOn p (Q : Set (Fin n → ℝ))
            (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal) ∧
          (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)
            =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) ∧
        ((∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
            ∃ C_K : ℝ, ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ G : (Fin n → ℝ) → (Fin n → ℝ),
              MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp))
                (fun x => trunc k hk (u x)) G →
              ∫ x in K, len (G x) ^ p ≤ C_K * (1 + k)) →
          (∀ G : ℝ → (Fin n → ℝ) → (Fin n → ℝ),
            (∀ (k : ℝ) (hk : 0 < k),
              MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp))
                (fun x => trunc k hk (u x)) (G k)) →
            ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
              closure (V : Set (Fin n → ℝ)) ⊆ Q →
              Tendsto (fun k : Set.Ioi (0 : ℝ) =>
                  eLpNorm (fun x => (k : ℝ)⁻¹ * trunc k k.2 (u x)) (ENNReal.ofReal p)
                    (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
              Tendsto (fun k : Set.Ioi (0 : ℝ) =>
                  eLpNorm ((k : ℝ)⁻¹ • G k) (ENNReal.ofReal p)
                    (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0)) ∧
          QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥))) := by
  refine ⟨?_, lem_finite.local p hp hpn⟩
  intro Ω hΩb hΩc hΩL u hu hT
  obtain ⟨ut, hut⟩ := lem_finite.consistent p hp hpn Ω hΩb hΩc hΩL u hu hT
  exact ⟨ut, hut, lem_finite.vanishing p hp hpn Ω hΩb hΩc hΩL u hu hT ut hut⟩

end PLaplace.Paper

end
