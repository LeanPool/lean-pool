/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SmoothAdmissiblePassages

/-!
# Local return from pointwise physical first returns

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

/-- Pointwise physical first returns and smooth passages yield a local return on
the full open admissible domain, with the exact finite-sum flight function.
Source: §2.4, final first-return construction.
Proof: use `smoothAdmissiblePassages` for openness and smoothness of the flight
sum. At each admissible point select the supplied first-return trajectory, and
extend this selection by zero elsewhere. The definition of `LocalReturn` requires
no smooth dependence of this arbitrary selection. Its map and flight are defined
to be the prefix composition and sum, hence their identities are literal. No
nonempty full-circuit domain is assumed except for the given initial input.
-/
theorem localReturnOfPointwise (R : TransitionMaps D N)
    (hsmooth : ∀ k,
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2) (R.domain k) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k))
    (p : Parameters s)
    (hreturn : ∀ x, IsAdmissible R p x → ∃ path : ℝ → Plane,
      IsFirstReturn D p (last s) x (oneTurn R p x)
        (chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) path)
    (x : ℝ) (hx : IsAdmissible R p x) :
    ∃ L : LocalReturn D p (last s) x,
      (∀ y ∈ L.domain, L.map y = oneTurn R p y ∧
        L.flight y = chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))) ∧
      ContDiffOn ℝ 1 L.flight L.domain := by
  classical
  obtain ⟨hopen, _, hs⟩ := smoothAdmissiblePassages R hsmooth p
  let paths := fun y ↦ if hy : IsAdmissible R p y then (hreturn y hy).choose else fun _ ↦ 0
  let L : LocalReturn D p (last s) x :=
    { domain := {y | IsAdmissible R p y}
      domain_open := hopen
      initial_mem := hx
      map := oneTurn R p
      flight := fun y ↦ chainDuration (fun k ↦ R.flight k p (prefixValue R p y k.val))
      path := paths
      realizes := fun y hy ↦ by
        change IsAdmissible R p y at hy
        simpa only [paths, dite_eq_left hy] using (hreturn y hy).choose_spec }
  exact ⟨L, fun _ _ ↦ ⟨rfl, rfl⟩, hs.of_le (by simp)⟩

end Hilbert16.HostCyclicPassage
