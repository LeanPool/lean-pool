/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Paths
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Finish

/-!
# Grid coefficients, contract and hardware
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

namespace Splice

-- large instance terms with `Hidden`

variable {c : Scale} (π : c.Partition) {s : Stage c} {r : Rep s.src}
  (e : Cell s r)

open scoped Classical in
/-- Grid coefficient: cell coefficients wired via segment variables,
checking at terminals. -/
def coeff (d : s.Descriptor) (y : s.GridInput r) : ℚ :=
  ∑ h : Hidden s, check π y h * ∏ a, e.coeff (d a) (image π y h a)

open scoped Classical in
lemma contract (y : s.GridInput r) :
    Contract c s.gridMass aggregate (fun d => coeff π e d y) (∏ a, r.block (y a)) := by
  rw [← collapse π y]
  exact Contract.sum (fun h =>
    (Contract.pi (fun a => e.contract (image π y h a))).sign _)
    (by oom [Bus.card (Hidden s)])

open scoped Classical in
/-- The hidden trails together with a bank element of `e` for every position. -/
@[oom_inline] abbrev Guess := Hidden s × (s.Pos → e.bank.α)

-- Shortcuts for the large composite instance on `Guess`.
instance readyBundle : Ready s.Bundle := inferInstance

instance readyTrail : Ready (Trail s) := inferInstance

instance readyHidden : Ready (Hidden s) := inferInstance

instance readyBanks : Ready (s.Pos → e.bank.α) := inferInstance

open scoped Classical in
lemma small : width (Guess e) ≤ s.gridMass := by oom

open scoped Classical in
/-- Include segment variables in guesses -/
def run (p : s.Descriptor × s.GridInput r × Guess e) :
    Finish s.focus.b s.focus.w s.GridWire :=
  combine (check π p.2.1 p.2.2.1)
    (fun a => e.run (p.1 a, image π p.2.1 p.2.2.1 a, p.2.2.2 a))

open scoped Classical in
lemma gates : Gates (run π e) s.gridCost := by
  wire [run, check]
  oom

open scoped Classical in
lemma spec (d : s.Descriptor) (y : s.GridInput r) :
    coeff π e d y = ∑ g, weight (run π e (d, y, g)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [e.spec]
  exact (sum_weight_combine _ (fun a u => e.run (d a, image π y h a, u))).symm

open scoped Classical in
lemma visited (d : s.Descriptor) (y : s.GridInput r) (g : Guess e)
    (nz : weight (run π e (d, y, g)) ≠ 0) :
    visits (run π e (d, y, g)) ≤ (aggregate d).room.val :=
  visits_combine_le _ _ (fun a => (d a).room.val)
    (fun _ => e.visited _ _ _) nz

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
