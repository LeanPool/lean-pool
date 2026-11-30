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
# Identify supported chains with the prefix recursion

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2, item 5.
This is the finite-domain bookkeeping for the existing host passages. Geometric
first-hit and local crossing uniqueness remain explicit hypotheses when needed.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostCyclicPassage

open Set HostSourceFamily
open Hilbert16Target (Plane)
open scoped ContDiff

variable {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
  {D : HostSectionGaps.Data d T} {N : Neighborhoods D}

/-- Local crossing uniqueness identifies an arbitrary supported chain with the
prefix recursion, so its initial input is admissible.
Source: §2.4, composition of the actual local passages.
Proof: induct on the corner index. The preceding chain coordinate equals the
corresponding prefix; the local uniqueness premise then identifies the next output.
The strip condition and the specified passage domains give admissibility. Only
output uniqueness is needed, not a bound or an equality for the supplied times.
-/
theorem transitionChain_admissible (R : TransitionMaps D N) (ε : ℝ)
    (hdom : ∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε)
    (hunique : ∀ p ∈ D.parameters, ∀ k x y duration path,
      IsTransition D N p k x y duration path → x ∈ Ioo 0 ε → y = R.passage k p x)
    (p : Parameters s) (hp : p ∈ D.parameters)
    (coordinate : ℕ → ℝ) (flight : Edge s → ℝ) (path : Edge s → ℝ → Plane)
    (hchain : IsTransitionChain D N p coordinate flight path)
    (hstrip : ∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) :
    IsAdmissible R p (coordinate 0) := by
  have heq (n : ℕ) (hn : n ≤ ChebyshevGeometry.size s) :
      prefixValue R p (coordinate 0) n = coordinate n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < ChebyshevGeometry.size s := by omega
      let k : Edge s := ⟨n, hn'⟩
      have hk : cornerIndex s n = k := Fin.ext (Nat.mod_eq_of_lt hn')
      rw [prefixValue, hk, ih (by omega)]
      exact (hunique p hp k _ _ _ _ (hchain k) (hstrip k)).symm
  intro k
  rw [hdom, heq k.val k.isLt.le]
  exact ⟨hp, hstrip k⟩

end Hilbert16.HostCyclicPassage
