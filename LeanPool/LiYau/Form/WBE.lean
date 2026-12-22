/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GeneratorFlow
public import LeanPool.LiYau.Form.Dominated

/-! # Weak Bakry–Émery estimates on all bounded L² data -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}

/-- The weak Bakry–Émery heat-gradient bound for bounded compactly supported functions. -/
def HasWBE (p : ℝ → X → X → ℝ) (R C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ R^2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
    (∀ y, |g y| ≤ M) → HasCompactSupport g →
    ∀ᵐ x ∂μ, √(h.localGamma d (fun x => ∫ y, p t x y * g y ∂μ) x) ≤ C/√t*M

variable [ProperSpace X] [Nonempty X]
omit [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular]
  [SigmaFinite μ] in
theorem bounded_L2_approx (b : ∀ᵐ x ∂μ, |u x| ≤ M) (m : 0 ≤ M) :
    ∃ (v : ℕ → Lp ℝ 2 μ) (g : ℕ → X → ℝ), Tendsto v atTop (𝓝 u) ∧
      ∀ n, ⇑(v n) =ᵐ[μ] g n ∧ Measurable (g n) ∧ (∀ x, |g n x| ≤ M) ∧ HasCompactSupport (g n) := by
  obtain ⟨o⟩ := ‹Nonempty X›
  let S := fun n : ℕ => closedBall o (n:ℝ)
  let f := fun x => max (-M) (min M (u x))
  have c : Measurable f := measurable_const.max
    (measurable_const.min (Lp.stronglyMeasurable _).measurable)
  have e : f =ᵐ[μ] ⇑u := by
    filter_upwards [b] with x hx
    unfold f
    rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have i (n : ℕ) : MemLp ((S n).indicator f) 2 μ :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (((Lp.memLp u).ae_eq e.symm).restrict _)
  let v (n : ℕ) := (i n).toLp _
  have j (n) : ⇑(v n) =ᵐ[μ] (S n).indicator f := (i n).coeFn_toLp
  have y (n) : ∀ᵐ x ∂μ, ‖v n x‖ ≤ |u x| := by
    filter_upwards [e,j n] with x hx hy
    by_cases q : x ∈ S n <;> simp [hy,q,hx]
  have z : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    filter_upwards [e,ae_all_iff.mpr j] with x hx hy
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x o))]
      with n hn
    rw [hy,indicator_of_mem (show x ∈ S n from mem_closedBall.mpr hn),hx]
  obtain ⟨w,hw,l⟩ := dominated_L2 (Lp.memLp u).abs y z
  rw [show w = u from Lp.ext hw] at l
  refine ⟨v,fun n => (S n).indicator f,l,fun n => ⟨j n,c.indicator measurableSet_closedBall,
    ?_,HasCompactSupport.intro (isCompact_closedBall o n) (fun _ hx => indicator_of_notMem hx _)⟩⟩
  intro x
  change |(S n).indicator f x| ≤ M
  by_cases q : x ∈ S n
  · rw [indicator_of_mem q]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  rwa [indicator_of_notMem q,abs_zero]

namespace Kernel
variable {h} (K : h.Kernel p) (d : h.EnergyDominant)
include K

theorem wbe_L2 (W : h.HasWBE d p R C) (ht : 0 < t) (j : t ≤ R ^ 2)
    (b : ∀ᵐ x ∂μ, |u x| ≤ M) (m : 0 ≤ M) :
    ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift u t) x) ≤ C/√t*M := by
  obtain ⟨v,g,l,i⟩ := bounded_L2_approx b m
  have a (n) : ∀ᵐ x ∂μ, √(h.formGamma d (h.heatLift (v n) t) x) ≤ C/√t*M := by
    obtain ⟨e,k,r,s⟩ := i n
    filter_upwards [W t ht j (g n) k M r s,
      h.localGamma_global d (K.lift_version e ht)] with x hx hy
    rwa [← hy]
  obtain ⟨k,_,q⟩ := h.formGamma_subseq d (((h.heatLift_continuous ht).tendsto u).comp l)
  filter_upwards [q,ae_all_iff.mpr a] with x hx hy
  exact le_of_tendsto hx.sqrt (Eventually.of_forall fun n => hy (k n))

end Kernel
end
end LiYau.FormData.IsDirichlet
