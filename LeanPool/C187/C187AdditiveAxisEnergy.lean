/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditivePhysicalFormSplit
public import LeanPool.C187.C187PhysicalKatoAdapter
public import LeanPool.C187.C187ClosedPhysicalForm

/-! # Additive axis energy -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M

/-- The harmonic trap weight along one coordinate axis, summed over all labels. -/
def physicalAxisOscillatorWeight (i : Fin 2) (ω : ℝ) (x : X) : ℝ :=
  ∑ j : Fin (N+M), ω^2 * (trapAxis i x j)^2 / 2

theorem oscillatorWeight_axis_sum (ωx ωy : ℝ) (x : X) :
    oscillatorWeight ωx ωy x =
      physicalAxisOscillatorWeight 0 ωx x + physicalAxisOscillatorWeight 1 ωy x := by
  unfold oscillatorWeight physicalAxisOscillatorWeight trapAxis
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem nonneg_physicalAxisOscillatorWeight (i : Fin 2) (ω : ℝ) (x : X) :
    0 ≤ physicalAxisOscillatorWeight i ω x := by
  unfold physicalAxisOscillatorWeight
  positivity

private theorem measurable_physicalAxisOscillatorWeight (i : Fin 2) (ω : ℝ) :
    Measurable (physicalAxisOscillatorWeight (N := N) (M := M) i ω) := by
  unfold physicalAxisOscillatorWeight
  apply Finset.measurable_sum
  intro j _
  have h : Continuous (fun x : X => trapAxis i x j) := PiLp.continuous_apply 2 _ (j,i)
  fun_prop

/-- The axis energy on native configurations. Each integral in this definition
is the corresponding part of the original physical bilinear pairing. -/
def physicalAxisForm (i : Fin 2) (ω g : ℝ) (f : ℝ → ℝ) (u v : State) : ℝ :=
  (1/2) * (∑ j : Fin (N+M), ∫ x, formPartials u (j,i) x * formPartials v (j,i) x) +
    (∫ x, physicalAxisOscillatorWeight i ω x * u x * v x) +
    g * (∫ x, physicalAxisPairWeight i f x * u x * v x)

/-- The two split potentials are tested on exactly the same native oscillator
form domain when their axis lifts satisfy the Kato hypotheses. The sum is the
full physical form, including the correct kinetic and trap axes. -/
theorem physicalForm_eq_axisForm_sum {ωx ωy g : ℝ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKw : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hKf : Tendsto (planarKato fun z => f z.1) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hKh : Tendsto (planarKato fun z => h z.2) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    {u v : State} (hu : u ∈ physicalFormDomain ωx ωy w)
    (hv : v ∈ physicalFormDomain ωx ωy w) :
    physicalForm ωx ωy g w u v =
      physicalAxisForm 0 ωx g f u v + physicalAxisForm 1 ωy g h u v := by
  let fx (z : KatoPlane) := f z.1
  let hy (z : KatoPlane) := h z.2
  have hfx : Measurable fx := hf.comp measurable_fst
  have hhy : Measurable hy := hh.comp measurable_snd
  have hdom (q : KatoPlane → ℝ) (hq : Measurable q)
      (hK : Tendsto (planarKato q) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
      @physicalFormDomain N M ωx ωy q = physicalFormDomain ωx ωy w := by
    rw [physicalFormDomain_eq_oscillatorFormDomain (physicalRelativePairBound_of_kato hq hK),
      physicalFormDomain_eq_oscillatorFormDomain (physicalRelativePairBound_of_kato hw hKw)]
  have hIx : Integrable (fun x : X => physicalAxisPairWeight 0 f x * u x * v x) :=
    (physicalForm_integrable hfx ((hdom fx hfx hKf).symm ▸ hu)
      ((hdom fx hfx hKf).symm ▸ hv)).2.2
  have hIy : Integrable (fun x : X => physicalAxisPairWeight 1 h x * u x * v x) :=
    (physicalForm_integrable hhy ((hdom hy hhy hKh).symm ▸ hu)
      ((hdom hy hhy hKh).symm ▸ hv)).2.2
  have htrap {i : Fin 2} {ω : ℝ} (hB : ∀ x : X, physicalAxisOscillatorWeight i ω x ≤
      oscillatorWeight ωx ωy x) :
      Integrable (fun x : X => physicalAxisOscillatorWeight i ω x * u x * v x) := by
    have hMeas : AEStronglyMeasurable (fun x : X => physicalAxisOscillatorWeight i ω x * u x *
        v x) volume :=
      ((measurable_physicalAxisOscillatorWeight i ω).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)).mul (Lp.aestronglyMeasurable v)
    refine (physicalForm_integrable hw hu hv).2.1.mono hMeas ?_
    refine ae_of_all _ fun x => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oscillatorWeight_nonneg ωx ωy x),
      abs_of_nonneg (nonneg_physicalAxisOscillatorWeight i ω x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
        (abs_nonneg _)
  have hUx := htrap (i := 0) (ω := ωx) fun x => by
    rw [oscillatorWeight_axis_sum]
    exact le_add_of_nonneg_right (nonneg_physicalAxisOscillatorWeight 1 ωy x)
  have hUy := htrap (i := 1) (ω := ωy) fun x => by
    rw [oscillatorWeight_axis_sum]
    exact le_add_of_nonneg_left (nonneg_physicalAxisOscillatorWeight 0 ωx x)
  have hU : (∫ x : X, oscillatorWeight ωx ωy x * u x * v x) =
      (∫ x : X, physicalAxisOscillatorWeight 0 ωx x * u x * v x) +
      (∫ x : X, physicalAxisOscillatorWeight 1 ωy x * u x * v x) := by
    simp_rw [oscillatorWeight_axis_sum, add_mul]
    exact integral_add hUx hUy
  have hV : (∫ x : X, configurationPairWeight w x * u x * v x) =
      (∫ x : X, physicalAxisPairWeight 0 f x * u x * v x) +
      (∫ x : X, physicalAxisPairWeight 1 h x * u x * v x) := by
    rw [← integral_add hIx hIy]
    apply integral_congr_ae
    filter_upwards [configurationPairWeight_ae_additive_axis_sum (N := N) (M := M) ha] with x hx
    rw [hx, add_mul, add_mul]
  unfold physicalForm physicalAxisForm weightedSchrodingerForm
  rw [Fintype.sum_prod_type, hU, hV]
  simp_rw [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  ring

end

end C187.PassB
