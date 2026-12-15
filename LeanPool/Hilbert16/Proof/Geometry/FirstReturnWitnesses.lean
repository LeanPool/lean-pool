/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage

/-!
# First-return witnesses for admissible cyclic prefixes

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G11_FirstReturnWitnesses`.

The geometric first-hit assertion remains an explicit premise, supplied by
`firstReturnTube` for its chosen transitions. This module turns that local assertion
into total path witnesses and smooth total flight times at every admissible input.
It does not identify independently chosen systems of local transitions.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostCyclicPassage

open Set HostSourceFamily Filter
open Hilbert16Target (Plane)
open scoped Topology

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
  {D : HostSectionGaps.Data d T} {N : Neighborhoods D}

/-- The actual prefix recursion is a matching chain whenever all its inputs are
admissible. Source: §2.4, composition of the corner/edge transitions. For corner
`k<S`, the modulo index in the total recursion equals `k`. Substitute this equality
in `R.realizes` at the admissible input. This also covers the last transition.
-/
theorem admissible_transitionChain (R : TransitionMaps D N) (p : Parameters s)
    (x : ℝ) (hx : IsAdmissible R p x) :
    IsTransitionChain D N p (prefixValue R p x)
      (fun k ↦ R.flight k p (prefixValue R p x k.val))
      (fun k ↦ R.path k p (prefixValue R p x k.val)) := by
  intro k
  have hk : cornerIndex s k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simpa only [prefixValue, hk] using R.realizes k _ (hx k)

/-- A geometric local-return theorem gives paths and smooth total times on the
entire admissible set. Source: §2.4, first-return construction, and the local-return
clause of `G11_FirstReturnTube`.

Proof: the preceding lemma supplies the chain of actual prefix passages. The domain
inclusion places every incoming coordinate in the positive strip and puts the frozen
parameter in the allowed neighborhood. Apply the local-return premise to that chain.
At its initial point, the map and time identities turn `L.realizes` into precisely
the first return of `oneTurn`, with time the sum of the actual flight times. On the
open domain of `L` that same sum equals `L.flight`, so smoothness transfers locally
to the sum. Choose a path at each admissible point; extend it by zero elsewhere.
No smoothness of this arbitrary path selection in the initial point is claimed.
-/
theorem firstReturnWitnesses (R : TransitionMaps D N) (ε : ℝ)
    (hdom : ∀ k, R.domain k ⊆ D.parameters ×ˢ Ioo 0 ε)
    (hlocal : ∀ p ∈ D.parameters, ∀ (coordinate : ℕ → ℝ)
      (flight : Edge s → ℝ) (path : Edge s → ℝ → Plane),
      IsTransitionChain D N p coordinate flight path →
      (∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) →
      ∃ L : LocalReturn D p (last s) (coordinate 0),
        (∀ y ∈ L.domain, L.map y = oneTurn R p y ∧
          L.flight y = chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) ∧
        ContDiffOn ℝ 1 L.flight L.domain) :
    ∃ returnPath : Parameters s → ℝ → ℝ → Plane,
      ∀ p x, IsAdmissible R p x →
        IsFirstReturn D p (last s) x (oneTurn R p x)
          (chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val)))
          (returnPath p x) ∧
        ContDiffAt ℝ 1
          (fun y ↦ chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) x := by
  classical
  have hex (p : Parameters s) (x : ℝ) (hx : IsAdmissible R p x) :
      ∃ path : ℝ → Plane,
        IsFirstReturn D p (last s) x (oneTurn R p x)
          (chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) path ∧
        ContDiffAt ℝ 1
          (fun y ↦ chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) x := by
    obtain ⟨L, hL, hLc⟩ := hlocal p (hdom (last s) (hx (last s))).1
      (prefixValue R p x) _ _ (admissible_transitionChain R p x hx)
      (fun k ↦ (hdom k (hx k)).2)
    refine ⟨L.path x, ?_, ?_⟩
    · simpa only [(hL x L.initial_mem).1, (hL x L.initial_mem).2] using
        L.realizes x L.initial_mem
    · apply (hLc.contDiffAt (L.domain_open.mem_nhds L.initial_mem)).congr_of_eventuallyEq
      filter_upwards [L.domain_open.mem_nhds L.initial_mem] with y hy
      exact (hL y hy).2.symm
  let path := fun p x ↦ if hx : IsAdmissible R p x then (hex p x hx).choose else fun _ ↦ 0
  refine ⟨path, fun p x hx ↦ ?_⟩
  simpa only [path, dite_eq_left hx] using (hex p x hx).choose_spec

/-- Rescaling inputs preserves the smooth return time and uses the same physical
first-return paths. Source: §2.4, the coordinate `t₀=σx₀`.

Proof: use `firstReturnWitnesses` once for the chosen transition system. For each
frozen sigma, evaluate its paths at `sigma*x`; its time is explicitly the finite
sum of the prefix-evaluated flights. The sum is C¹ at every admissible physical
input by that theorem. Compose its local C¹ statement with multiplication by the
fixed sigma and restrict to the given input set. Neither parameter regularity in
sigma nor a common bound on flight times is needed.
-/
theorem rescaledFirstReturnWitnesses (R : TransitionMaps D N) (ε : ℝ)
    (hdom : ∀ k, R.domain k ⊆ D.parameters ×ˢ Ioo 0 ε)
    (hlocal : ∀ p ∈ D.parameters, ∀ (coordinate : ℕ → ℝ)
      (flight : Edge s → ℝ) (path : Edge s → ℝ → Plane),
      IsTransitionChain D N p coordinate flight path →
      (∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) →
      ∃ L : LocalReturn D p (last s) (coordinate 0),
        (∀ y ∈ L.domain, L.map y = oneTurn R p y ∧
          L.flight y = chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) ∧
        ContDiffOn ℝ 1 L.flight L.domain)
    (p : ℝ → Parameters s) (A U : Set ℝ)
    (hadmissible : ∀ σ ∈ A, ∀ x ∈ U, IsAdmissible R (p σ) (σ * x)) :
    ∃ (returnTime : ℝ → ℝ → ℝ) (returnPath : ℝ → ℝ → ℝ → Plane),
      (∀ σ ∈ A, ContDiffOn ℝ 1 (returnTime σ) U) ∧
      (∀ σ x, returnTime σ x =
        ∑ k : Edge s, R.flight k (p σ) (prefixValue R (p σ) (σ * x) k.val)) ∧
      ∀ σ ∈ A, ∀ x ∈ U,
        IsFirstReturn D (p σ) (last s) (σ * x) (oneTurn R (p σ) (σ * x))
          (returnTime σ x) (returnPath σ x) := by
  obtain ⟨path, hpath⟩ := firstReturnWitnesses R ε hdom hlocal
  refine ⟨fun σ x ↦ chainDuration
    (fun k ↦ R.flight k (p σ) (prefixValue R (p σ) (σ * x) k.val)),
    fun σ x ↦ path (p σ) (σ * x), ?_, fun _ _ ↦ rfl, ?_⟩
  · intro σ hσ x hx
    exact (((hpath (p σ) (σ * x) (hadmissible σ hσ x hx)).2).comp x
      (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro σ hσ x hx
    exact (hpath (p σ) (σ * x) (hadmissible σ hσ x hx)).1

end Hilbert16.HostCyclicPassage
