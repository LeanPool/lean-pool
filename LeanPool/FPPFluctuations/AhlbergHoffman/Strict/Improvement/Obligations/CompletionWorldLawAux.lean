/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLawAux
public import Mathlib.Probability.Independence.Process.Basic

/-! # Product marginals used by completions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CompletionWorldLawAux

/-- An injective selection of coordinates, separated into one coordinate and a family. -/
theorem select_law {α β Λ : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (j : Option α → Λ)
    (hj : Function.Injective j) :
    MeasurePreserving (fun x : Λ → β => (x (j none), fun a => x (j (some a))))
      (Measure.infinitePi fun _ : Λ => ν)
      (ν.prod (Measure.infinitePi fun _ : α => ν)) := by
  classical
  let Q := Measure.infinitePi (fun _ : Λ => ν)
  have hi : iIndepFun (fun i x => x (j i)) Q :=
    (iIndepFun_infinitePi (P := fun _ : Λ => ν) (X := fun _ x => x)
      (fun _ => measurable_id)).precomp hj
  have hind : IndepFun (fun x : Λ → β => x (j none))
      (fun x a => x (j (some a))) Q := by
    apply IndepFun.indepFun_process (by fun_prop) (fun _ => by fun_prop)
    intro I
    have hd : Disjoint ({none} : Finset (Option α)) (I.image some) := by simp
    have h := hi.indepFun_finset {none} (I.image some) hd (fun _ => by fun_prop)
    exact h.comp (measurable_pi_apply ⟨none, by simp⟩)
      (measurable_pi_iff.mpr fun (a : I) => measurable_pi_apply
        ⟨some a.val, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩)
  refine ⟨by fun_prop, ?_⟩
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply (j none)).aemeasurable
    (measurable_pi_iff.mpr fun a => measurable_pi_apply (j (some a))).aemeasurable]
  rw [Measure.infinitePi_map_eval]
  exact congrArg (ν.prod) (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Λ => ν) (hj.comp (Option.some_injective α)))

/-- The fresh label and the selected grid labels are distinct. -/
theorem completion_index_injective (κ : Completion) :
    Function.Injective (fun a : Option (Bool × ℤ) =>
      match a with
      | none => (κ, none)
      | some ℓ => completionLabel κ ℓ) := by
  have hs (a : Option (Bool × ℤ)) :
      (match a with
      | none => (κ, none)
      | some ℓ => completionLabel κ ℓ).2 = a := by
    cases a with
    | none => rfl
    | some ℓ =>
      cases κ with
      | primary => rfl
      | offer m p =>
        simp only [completionLabel]
        split_ifs <;> simp_all
  intro a b hab
  simpa only [hs] using congrArg Prod.snd hab

/-- A completion preserves the product law of physical and private inputs. -/
theorem completion_law {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}
    (π : RoadPair P g n) (L : ℕ) (κ : Completion) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    MeasurePreserving (completionWorld π L κ) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)) := by
  let := π.U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  let A := Measure.infinitePi π.U.law
  let ν := A.prod P
  let R := Measure.infinitePi (fun _ : Bool × ℤ => ν)
  let j : Option (Bool × ℤ) → BlockLabel := fun a =>
    match a with
    | none => (κ, none)
    | some ℓ => completionLabel κ ℓ
  have hsel := select_law ν j (completion_index_injective κ)
  have hsnd : MeasurePreserving (Prod.snd : LabelInput π.U → Config) ν P :=
    measurePreserving_snd
  have hswap : MeasurePreserving
      (fun q : LabelInput π.U × ((Bool × ℤ) → LabelInput π.U) => (q.2, q.1.2))
      (ν.prod R) (R.prod P) :=
    ((MeasurePreserving.id R).prod hsnd).comp Measure.measurePreserving_swap
  have hmarg : MeasurePreserving
      (fun x : BlockLabel → LabelInput π.U =>
        ((fun ℓ => x (completionLabel κ ℓ)), (x (κ, none)).2))
      (Measure.infinitePi fun _ : BlockLabel => ν) (R.prod P) :=
    hswap.comp hsel
  exact (measurePreserving_mixConfig_prod hPF (retainedEdges g n L κ) R).comp
    ((MeasurePreserving.id P).prod hmarg)

end AhlbergHoffman.Strict.Improvement.CompletionWorldLawAux
