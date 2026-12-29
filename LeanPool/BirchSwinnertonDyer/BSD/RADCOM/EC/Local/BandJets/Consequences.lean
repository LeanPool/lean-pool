/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.BandJets
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.BandStack
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band.Consequences

/-! # Consequences of `BandStack` -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Matrix

variable (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  (P : E.Proj A) (n k : ℕ)

namespace Curve

variable {n k : ℕ}

theorem bandJets_surjective (hk : k < n) :
    Function.Surjective (E.bandJets P n k).mulVec := by
  intro y
  obtain ⟨x,hx⟩ := BandStack.surj E (fun _ : Unit => P)
    (Function.injective_of_subsingleton _) (fun _ => k) (by simpa using hk) (fun _ => y)
  exact ⟨x, hx ()⟩

theorem bandJets_stack_surjective {ι : Type*} [Fintype ι]
    (P : ι → E.Proj A)
    (hP : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
    (k : ι → ℕ) (hk : ∑ i, k i < n)
    (y : ∀ i, Fin (k i) → A) :
    ∃ x, ∀ i, E.bandJets (P i) n (k i) *ᵥ x = y i := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨x,hx⟩ := BandStack.surj E (P ∘ e) (hP.comp e.injective)
    (fun j => k (e j)) ((e.sum_comp _).trans_lt hk) (fun j => y (e j))
  exact ⟨x, fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact hx j⟩

end Curve
end OAI.NumberTheory.BSD.RADCOM
