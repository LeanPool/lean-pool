/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedFormGraph
public import LeanPool.C187.C187AmbientFormReindex

/-! # Ambient form linear -/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff

namespace C187

noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "X" => EuclideanSpace ℝ ι
local notation "State" => Lp ℝ 2 (volume : Measure X)

/-- The native energy conditions before imposing a permutation character. -/
def AmbientEnergy (U V : X → ℝ) (u : State) : Prop :=
  HasL2WeakPartials u ∧ WeightFinite U (⇑u) ∧ WeightFinite V (⇑u)

theorem formPartials_spec {u : State} (hu : HasL2WeakPartials u) :
    HasWeakPartials (⇑u) (formPartials u) := by
  classical
  simpa only [formPartials, dite_eq_left hu] using hu.choose_spec.1

private theorem weakPartials_add_chart {f h : X → ℝ} {D G : ι → X → ℝ}
    (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (hD : HasWeakPartials f D) (hG : HasWeakPartials h G)
    (hD₂ : ∀ i, MemLp (D i) 2 volume) (hG₂ : ∀ i, MemLp (G i) 2 volume) :
    HasWeakPartials (f + h) (D + G) := by
  intro i φ hφ hc
  let dφ (x : X) : ℝ := fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)
  have hm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdm : MemLp dφ 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  change (∫ x, (f x + h x) * dφ x) = -(∫ x, (D i x + G i x) * φ x)
  simp only [add_mul]
  have hfi : Integrable (fun x : X ↦ f x * dφ x) volume := hf.integrable_mul hdm
  have hhi : Integrable (fun x : X ↦ h x * dφ x) volume := hh.integrable_mul hdm
  have hDi : Integrable (fun x : X ↦ D i x * φ x) volume := (hD₂ i).integrable_mul hm
  have hGi : Integrable (fun x : X ↦ G i x * φ x) volume := (hG₂ i).integrable_mul hm
  have h1 : (∫ x, f x * dφ x) = -(∫ x, D i x * φ x) := hD i φ hφ hc
  have h2 : (∫ x, h x * dφ x) = -(∫ x, G i x * φ x) := hG i φ hφ hc
  rw [integral_add hfi hhi, integral_add hDi hGi, h1, h2]
  ring

private theorem weakPartials_smul_chart {f : X → ℝ} {D : ι → X → ℝ}
    (hD : HasWeakPartials f D) (c : ℝ) : HasWeakPartials (c • f) (c • D) := by
  intro i φ hφ hc
  change (∫ x, (c * f x) * fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) =
    -(∫ x, (c * D i x) * φ x)
  simp only [mul_assoc, integral_const_mul, hD i φ hφ hc, mul_neg]

theorem formPartials_add_ae {u v : State} (hu : HasL2WeakPartials u) (hv : HasL2WeakPartials v) :
    HasL2WeakPartials (u + v) ∧ ∀ i, formPartials (u + v) i =ᵐ[volume]
      (formPartials u + formPartials v) i := by
  have hD := weakPartials_add_chart (Lp.memLp u) (Lp.memLp v) (formPartials_spec hu)
    (formPartials_spec hv) (formPartials_memLp hu) (formPartials_memLp hv)
  have hm (i : ι) : MemLp ((formPartials u + formPartials v) i) 2 volume :=
    (formPartials_memLp hu i).add (formPartials_memLp hv i)
  have ha := Lp.coeFn_add u v
  exact ⟨⟨_, hD.congr ha, hm⟩, fun i ↦ formPartials_ae_eq ha hD hm i⟩

theorem formPartials_smul_ae {u : State} (hu : HasL2WeakPartials u) (c : ℝ) :
    HasL2WeakPartials (c • u) ∧ ∀ i, formPartials (c • u) i =ᵐ[volume]
      (c • formPartials u) i := by
  have hD := weakPartials_smul_chart (formPartials_spec hu) c
  have hm (i : ι) : MemLp ((c • formPartials u) i) 2 volume :=
    (formPartials_memLp hu i).const_smul c
  have ha := Lp.coeFn_smul c u
  exact ⟨⟨_, hD.congr ha, hm⟩, fun i ↦ formPartials_ae_eq ha hD hm i⟩

theorem weight_add {W : X → ℝ} {u v : State} (hW : AEMeasurable W volume)
    (hu : WeightFinite W (⇑u)) (hv : WeightFinite W (⇑v)) : WeightFinite W (⇑(u + v)) := by
  have h1 := (weightFinite_iff_memLp_sqrt_mul hW (Lp.aestronglyMeasurable u)).1 hu
  have h2 := (weightFinite_iff_memLp_sqrt_mul hW (Lp.aestronglyMeasurable v)).1 hv
  apply (weightFinite_iff_memLp_sqrt_mul hW (Lp.aestronglyMeasurable (u + v))).2
  apply (h1.add h2).ae_eq
  filter_upwards [Lp.coeFn_add u v] with x hx
  change Real.sqrt |W x| * u x + Real.sqrt |W x| * v x = Real.sqrt |W x| * (u + v) x
  rw [hx]
  change _ = Real.sqrt |W x| * (u x + v x)
  ring

theorem weight_smul {W : X → ℝ} {u : State}
    (hu : WeightFinite W (⇑u)) (c : ℝ) : WeightFinite W (⇑(c • u)) := by
  have h : Integrable (fun x ↦ |W x| * u x ^ 2) volume := hu
  refine (h.const_mul (c ^ 2)).congr ?_
  filter_upwards [Lp.coeFn_smul c u] with x hx
  rw [hx]
  change _ = |W x| * (c * u x) ^ 2
  ring

/-- The submodule of states with finite energy for the two given weights. -/
def ambientEnergySubmodule (U V : X → ℝ)
    (hU : AEMeasurable U volume) (hV : AEMeasurable V volume) : Submodule ℝ State where
  carrier := {u | AmbientEnergy U V u}
  zero_mem' := by
    have hz := Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure X))
    refine ⟨⟨0, ?_, fun _ ↦ by simp⟩, ?_, ?_⟩
    · apply HasWeakPartials.congr _ hz
      intro i φ hφ hc
      simp
    · exact (show WeightFinite U (0 : X → ℝ) by simp [WeightFinite]).congr hz
    · exact (show WeightFinite V (0 : X → ℝ) by simp [WeightFinite]).congr hz
  add_mem' := fun {u v} hu hv ↦
    ⟨(formPartials_add_ae hu.1 hv.1).1, weight_add hU hu.2.1 hv.2.1, weight_add hV hu.2.2 hv.2.2⟩
  smul_mem' := fun c {u} hu ↦
    ⟨(formPartials_smul_ae hu.1 c).1, weight_smul hu.2.1 c, weight_smul hu.2.2 c⟩

theorem ambientEnergy_reindex (e : Equiv.Perm ι) {U V : X → ℝ}
    (hU : ∀ x, U ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) = U x)
    (hV : ∀ x, V ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x) = V x)
    {u : State} (hu : AmbientEnergy U V u) : AmbientEnergy U V (reindexState e u) :=
  ⟨reindexState_weak e hu.1, reindexState_weight e hU hu.2.1, reindexState_weight e hV hu.2.2⟩

end
end C187
