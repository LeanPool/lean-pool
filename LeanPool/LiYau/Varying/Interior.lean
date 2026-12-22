/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Recover
public import LeanPool.LiYau.Subelliptic.Interior

/-! # Uniform interior estimates on compact subsets for normalized solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)


variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

variable {S : Type*} [Fintype ι] {T : S → VF E} {X : S → ι → VF E}
  {q : S → ι → Coeff E} {w : S → E → ℝ} {φ χ ψ : E → ℝ} {δ : ℝ}
open VectorForm (Word)

open scoped Manifold
variable {O U : Set E}

theorem normalized (o : IsOpen O) (u : IsCompact U) (v : U ⊆ O)
    (b : ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O → CommonRank T X L)
    (t : ∀ a : ℝ → S, Family (fun r => (T (a r)).val))
    (x : ∀ a : ℝ → S, ∀ k, Family (fun r => (X (a r) k).val))
    (a : ∀ a : ℝ → S, ∀ k, Family (fun r => (q (a r) k).val))
    (i : ∀ s, IntegrableOn (w s) O λ₀) (c : ∀ s, ContinuousOn (w s) O)
    (m : ∀ s, (∫ y in O, |w s y| ∂λ₀) ≤ 1)
    (p : ∀ s, ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
      Weak L λ₀ (w s) (T s) (X s) (q s)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s y, y ∈ U → ‖iteratedFDeriv ℝ n (w s) y‖ ≤ B := by
  obtain ⟨φ,d,k,h,_,l⟩ := VectorForm.bump 𝓘(ℝ,E) u o v
  obtain ⟨ψ,g,k₁,h₁,p₁,y⟩ := VectorForm.bump 𝓘(ℝ,E) (isCompact_singleton (x := (0 : E)))
    (isOpen_ball (x := (0 : E)) (ε := 1)) (singleton_subset_iff.mpr (mem_ball_self one_pos))
  have g₀ : IsCompact (tsupport φ) := k
  obtain ⟨χ,f,k₂,h₂,_,r⟩ := VectorForm.bump 𝓘(ℝ,E) g₀ o h
  have t₀ : tsupport φ ⊆ interior {x | χ x = 1} :=
    fun z j => mem_interior_iff_mem_nhds.mpr (r z j)
  obtain ⟨δ,v₀,h₀⟩ := g₀.exists_cthickening_subset_open isOpen_interior t₀
  let L : TopologicalSpace.Compacts E := ⟨tsupport φ ∪ tsupport χ,g₀.union k₂⟩
  have vl : (L : Set E) ⊆ O := union_subset h h₂
  have il (s : S) := (i s).mono_set vl
  have ml (s : S) : (∫ z in L, |w s z| ∂λ₀) ≤ 1 :=
    (setIntegral_mono_set (i s).abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ j => vl j)).trans (m s)
  have w₁ : Function.support ψ ⊆ closedBall 0 1 :=
    (subset_tsupport _).trans (h₁.trans ball_subset_closedBall)
  have w₂ : Function.support φ ⊆ L := (subset_tsupport _).trans subset_union_left
  have w₃ : Function.support χ ⊆ L := (subset_tsupport _).trans subset_union_right
  have E₀ : Decay (fun s => 𝓕 (pull e (w s * φ))) :=
    uniform_rapid e il ml (fun s => p s L vl) (b L vl) t x a
      (seed g.contDiff d.contDiff f.contDiff w₁ w₂ w₃) w₁ (fun _ z => interior_subset (h₀ z))
      v₀ d.continuous w₂ (Localizer.pull_int e g.continuous k₁)
      (Localizer.mass e g.continuous k₁ (fun z => (p₁ z).1)
        (by rw [show ψ 0 = 1 from (y 0 rfl).self_of_nhds]; exact one_ne_zero))
  have D₀ (s : S) : Continuous (w s * φ) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact ((c s).continuousAt (o.mem_nhds (h hz))).mul d.continuous.continuousAt
    apply (show ContinuousAt (fun _ : E => (0:ℝ)) z from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [show φ y = 0 from hy]
  obtain ⟨C,j,G⟩ := recover e (w:=fun s => w s * φ) E₀
    (fun s => Localizer.local_int e (il s) d.continuous w₂) D₀ n
  refine ⟨C,j,fun s z hz => ?_⟩
  have m₀ : w s =ᶠ[𝓝 z] w s * φ := by
    filter_upwards [l z hz] with y hy
    simp [hy]
  rw [(m₀.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
  exact G s z

end
end LiYau.Varying
