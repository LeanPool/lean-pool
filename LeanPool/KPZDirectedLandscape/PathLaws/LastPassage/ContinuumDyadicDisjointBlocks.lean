/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicFixedGridFields
public import Mathlib.Probability.Independence.InfinitePi

/-! # Continuum dyadic disjoint blocks -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The fixed-grid independence step left implicit at DOV `L:landscape-S`,
line 2677. Lines 2669–2676 sample each interval from its consecutive adjacent
sheets, and line 2677 cites `P:geod-eqn` for their composition law. Lean proves
that disjoint interiors give disjoint sheet blocks, hence independent blocks
under the shared product law, and that independence is preserved by the
measurable whole-field fold. -/
theorem continuumGridField_iIndepFun
    (ν : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure ν]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (k : ℕ) (I : Fin k → ContinuumGridInterval)
    (hsep : ∀ i j, i ≠ j → (I i).val.2 ≤ (I j).val.1 ∨ (I j).val.2 ≤ (I i).val.1) :
    iIndepFun (fun i ω => continuumGridField comp ω (I i))
      (Measure.infinitePi (fun _ : ℤ => ν)) := by
  classical
  let S : Fin k → Type := fun i => Fin (continuumGridSeams (I i) + 1)
  let label : (Σ i : Fin k, S i) → ℤ :=
    fun p => (I p.1).val.1 + (p.2.val : ℤ)
  -- Each coordinate label lies in the half-open interval of its block.
  have hbounds (p : Σ i : Fin k, S i) :
      (I p.1).val.1 ≤ label p ∧ label p < (I p.1).val.2 := by
    have hsize := continuumGridSeams_add_one (I p.1)
    have hpos : 0 < ((I p.1).val.2 - (I p.1).val.1).toNat := by
      have := (I p.1).property
      omega
    constructor
    · simp only [label]
      have := p.2.isLt
      omega
    · have := p.2.isLt
      have hcast : (((I p.1).val.2 - (I p.1).val.1).toNat : ℤ) =
          (I p.1).val.2 - (I p.1).val.1 := by omega
      simp only [label]
      omega
  -- Disjoint interiors give distinct labels, even for touching intervals.
  have hinj : Function.Injective label := by
    intro ⟨i, a⟩ ⟨j, b⟩ hab
    by_cases hij : i = j
    · subst j
      have hab' : a.val = b.val := by
        dsimp [label] at hab
        omega
      have : a = b := Fin.ext hab'
      subst b
      rfl
    · have hl : (I i).val.1 ≤ label ⟨i, a⟩ := by
        simpa only [label] using (hbounds ⟨i, a⟩).1
      have hr : label ⟨i, a⟩ < (I i).val.2 := by
        simpa only [label] using (hbounds ⟨i, a⟩).2
      have hl' : (I j).val.1 ≤ label ⟨j, b⟩ := by
        simpa only [label] using (hbounds ⟨j, b⟩).1
      have hr' : label ⟨j, b⟩ < (I j).val.2 := by
        simpa only [label] using (hbounds ⟨j, b⟩).2
      rcases hsep i j hij with hsepij | hsepji
      · have : (I i).val.2 ≤ (I j).val.1 := hsepij
        omega
      · have : (I j).val.2 ≤ (I i).val.1 := hsepji
        omega
  let X : (Σ i : Fin k, S i) → (ℤ → C(ℝ × ℝ, ℝ)) → C(ℝ × ℝ, ℝ) :=
    fun p ω => ω (label p)
  have hmeas : ∀ i, Measurable (fun ω (a : S i) => X ⟨i, a⟩ ω) :=
    fun i => measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hsmeas : Measurable (fun ω (p : Σ i : Fin k, S i) => X p ω) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply _
  -- Injective restriction gives the flattened product law used for currying.
  have hflat :
      Measure.map (fun ω (p : Σ i : Fin k, S i) => X p ω)
        (Measure.infinitePi (fun _ : ℤ => ν)) =
      Measure.infinitePi (fun p : Σ i : Fin k, S i => ν) := by
    simpa only [X] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) hinj)
  -- Each individual block has the product law on its own finite coordinates.
  have hblock (i : Fin k) :
      Measure.map (fun ω (a : S i) => X ⟨i, a⟩ ω)
        (Measure.infinitePi (fun _ : ℤ => ν)) =
      Measure.infinitePi (fun _ : S i => ν) := by
    have hidx : Function.Injective (fun a : S i => label ⟨i, a⟩) := by
      intro a b hab
      apply Fin.ext
      dsimp [label] at hab
      omega
    simpa only [X] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) hidx)
  -- Curry the sigma product law into the dependent array of blocks.
  let curry := MeasurableEquiv.piCurry (fun (i : Fin k) (a : S i) => C(ℝ × ℝ, ℝ))
  have hcurry :
      Measure.map (fun ω i (a : S i) => X ⟨i, a⟩ ω)
        (Measure.infinitePi (fun _ : ℤ => ν)) =
      Measure.infinitePi (fun i : Fin k => Measure.infinitePi (fun _ : S i => ν)) := by
    have heq : curry ∘ (fun ω p => X p ω) = (fun ω i a => X ⟨i, a⟩ ω) := by
      funext ω i a
      rfl
    rw [← heq]
    rw [← Measure.map_map curry.measurable hsmeas, hflat,
      Measure.infinitePi_map_piCurry (fun (_ : Fin k) (_ : S _) => ν)]
  -- The joint block-array law agrees with the product of its block marginals.
  have harray :
      iIndepFun (fun i ω (a : S i) => X ⟨i, a⟩ ω)
        (Measure.infinitePi (fun _ : ℤ => ν)) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).2
    rw [hcurry]
    congr 1
    funext i
    exact (hblock i).symm
  -- Fold each finite array with its measurable composer.
  have hfold := harray.comp
    (fun i v => continuumFiniteBlockFold comp (continuumGridSeams (I i)) v)
    (fun i => measurable_continuumFiniteBlockFold comp hc (continuumGridSeams (I i)))
  convert hfold using 1
  funext i ω
  rfl

end PathLaws.DL
