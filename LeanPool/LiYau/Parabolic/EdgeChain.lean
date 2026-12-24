/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.EdgeLower

/-! # Iteration of the local lower bound over equal time steps -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [ν.IsAddHaarMeasure]
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν
variable {p : ℝ → X → X → ℝ}
variable {x : X} {t a r R : ℝ} {U : Set X} {f : X → ℝ}
local notation "A" => euclideanCorrection Y

omit [MeasurableSpace X] [BorelSpace X] in
theorem shift (c : Caloric Y A w O) (r : ℝ) {G : Set (ℝ × X)}
    (i : ∀ z ∈ G, (z.1 + r, z.2) ∈ O) : Caloric Y A (fun s => w (s+r)) G := by
  let L : ℝ × X → ℝ × X := fun z => (z.1+r,z.2)
  have l : ContMDiff Q Q ∞ L :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  intro q j
  filter_upwards [(l.continuous.tendsto q).eventually (c _ (i _ j)).eventually_nhds]
    with ⟨s,z⟩ h
  have b : Joint J w (s+r) z := h.mono fun _ hz => hz.1
  have a : ContMDiffAt Q S ∞ w.uncurry (L (s,z)) := b.self_of_nhds
  refine ⟨a.comp (s,z) (l (s,z)),?_⟩
  have e := (b.time.comp s ((hasDerivAt_id' s).add_const r)).deriv
  rw [mul_one] at e
  exact e.trans h.self_of_nhds.2

variable {B : Set X} {d : ℝ}
theorem LowerMass.add (u : IsCompact B) (i : B ⊆ U) {s D₀ : ℝ}
    (j : 0 < s) (k : 0 < t) (p : 0 < d)
    (a : LowerMass ν Y U B D₀ s) (b : LowerMass ν Y U B d t) :
    LowerMass ν Y U B (d * ν.real B * D₀) (s+t) := by
  intro w c n x m
  have l : Icc (0:ℝ) s ×ˢ U ⊆ Icc (0:ℝ) (s+t) ×ˢ U :=
    Set.prod_mono (Icc_subset_Icc_right (by linarith)) Subset.rfl
  have r : ∀ z ∈ Icc (0:ℝ) t ×ˢ U, (z.1+s,z.2) ∈ Icc (0:ℝ) (s+t) ×ˢ U := by
    intro z h
    exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
  have e := b _ (shift c s r) (fun z hz => n _ (r z hz)) x m
  simp only [zero_add,add_comm t s] at e
  have C : ContinuousOn (w s) B := fun y hy =>
    (c.joint (t:=s) (x:=y) (l ⟨right_mem_Icc.mpr j.le,i hy⟩)).space.continuousAt.continuousWithinAt
  have g := setIntegral_mono_on (μ:=ν) (integrableOn_const u.measure_lt_top.ne)
    (C.integrableOn_compact u) u.measurableSet
    (a w (c.mono l) (fun z hz => n _ (l hz)))
  rw [setIntegral_const,smul_eq_mul] at g
  exact le_trans (by convert mul_le_mul_of_nonneg_left g p.le using 1; ring) e

end
end LiYau.VectorForm.Parabolic
