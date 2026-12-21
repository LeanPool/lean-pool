/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.List.OfFn

/-! # Skorokhod prefix law -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws

/-- Finite binary prefix masses determine a finite law, the uniqueness ingredient
for the Skorokhod representation used in DOV Lemma L:Sn-tight. -/
theorem binary_code_measure_ext_prefix
    (μ ν : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (p : List Bool),
      μ {v | List.ofFn (fun i : Fin p.length => v i.val) = p} =
        ν {v | List.ofFn (fun i : Fin p.length => v i.val) = p}) :
    μ = ν := by
  classical
  -- Prefix masses determine each finite initial-segment marginal.
  have hpref (k : ℕ) :
      μ.map (fun v : ℕ → Bool => fun i : Fin k => v i.val) =
        ν.map (fun v : ℕ → Bool => fun i : Fin k => v i.val) := by
    apply Measure.ext_of_singleton
    intro a
    have hm : Measurable (fun v : ℕ → Bool => fun i : Fin k => v i.val) :=
      .of_eval fun i => measurable_pi_apply i.val
    rw [Measure.map_apply hm (MeasurableSet.singleton a),
      Measure.map_apply hm (MeasurableSet.singleton a)]
    change μ {v | (fun i : Fin k => v i.val) = a} =
      ν {v | (fun i : Fin k => v i.val) = a}
    simpa only [List.length_ofFn, List.ofFn_inj, Fin.val_cast] using h (List.ofFn a)
  -- Every finite set of coordinates factors through a sufficiently long prefix.
  let P : (I : Finset ℕ) → Measure (I → Bool) := fun I => μ.map I.restrict
  have hμ : IsProjectiveLimit μ P := fun _ => rfl
  have hν : IsProjectiveLimit ν P := by
    intro I
    let k := I.sup id + 1
    let f : (Fin k → Bool) → (I → Bool) :=
      fun v i => v ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    have hf : Measurable f := .of_eval fun i => measurable_pi_apply _
    have hg : Measurable (fun v : ℕ → Bool => fun i : Fin k => v i.val) :=
      .of_eval fun i => measurable_pi_apply i.val
    have heq := congrArg (fun m => Measure.map f m) (hpref k)
    rw [Measure.map_map hf hg, Measure.map_map hf hg] at heq
    exact heq.symm
  exact hμ.unique hν

end PathLaws
