/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Replica
public import LeanPool.C185WholeSquare.C185Collar.SmallSites

/-!
# Replica splice

Exchange the coordinates in a specified set between two replicas.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {I : Type*} [Fintype I]
/-- A pair of real-valued configurations on the same site index set. -/
abbrev Pair (I : Type*) := (I → ℝ) × (I → ℝ)
/-- Swap the two replicas on the specified sites and keep their other sites fixed. -/
def splice (D : I → Prop) [DecidablePred D] (z : Pair I) : Pair I :=
  (fun i => if D i then z.2 i else z.1 i, fun i => if D i then z.1 i else z.2 i)
omit [Fintype I] in
theorem splice_invol (D : I → Prop) [DecidablePred D] (z : Pair I) :
    splice D (splice D z) = z := by
  ext i <;> by_cases h : D i <;> simp [splice,h]
theorem splice_prior (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : I → Prop) [DecidablePred D] :
    MeasurePreserving (splice D) ((C185Collar.iid μ I).prod (C185Collar.iid μ I))
      ((C185Collar.iid μ I).prod (C185Collar.iid μ I)) := by
  let g : I ⊕ I → I ⊕ I := Sum.elim (fun i => if D i then .inr i else .inl i)
    (fun i => if D i then .inl i else .inr i)
  have gg (i) : g (g i) = i := by cases i with
    | inl i => by_cases h : D i <;> simp [g,h]
    | inr i => by_cases h : D i <;> simp [g,h]
  have pm := measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => μ)
  have h := pm.comp ((C185Square.sampled_pi μ g (Function.Involutive.injective gg)).comp pm.symm)
  convert h using 1
  funext z
  ext i <;> by_cases hd : D i <;> simp [splice,g,hd, Function.comp_def,
    MeasurableEquiv.sumPiEquivProdPi,Equiv.sumPiEquivProdPi]

end C185Screen
