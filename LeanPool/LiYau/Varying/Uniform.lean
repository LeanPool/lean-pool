/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Mass

/-! # Uniform rapid decay for families with common quantitative rank -/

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

/-- Uniform detection of unit covectors for all members of the indexed family. -/
def CommonRank (T : S → VF E) (X : S → ι → VF E) (K : TopologicalSpace.Compacts E) :=
  ∃ (D₀ : Finset (Option (Word ι))) (c : ℝ), 0 < c ∧
    ∀ s, ∀ x ∈ K, ∀ l : E →L[ℝ] ℝ,
      c * ‖l‖^2 ≤ ∑ i : D₀, (l ((Subelliptic.frame (T s) (X s) i).val x))^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem frame_eval (T : Fields E) (X : ι → Fields E) (r : ℝ) (i : Option (Word ι)) :
    (frame T X i).val r = Subelliptic.frame (T.val r) (fun j => (X j).val r) i := by
  cases i with
  | none => rfl
  | some u =>
    change (word X u).val r = Subelliptic.word (fun j => (X j).val r) u
    induction u with
    | leaf => rfl
    | bracket a b g h => simp only [word,commutator,g,h,Subelliptic.word]

theorem uniform_rapid (i : ∀ s, IntegrableOn (w s) K λ₀)
    (m : ∀ s, (∫ y in K, |w s y| ∂λ₀) ≤ 1) (p : ∀ s, Weak K λ₀ (w s) (T s) (X s) (q s))
    (b : CommonRank T X K)
    (t : ∀ u : ℝ → S, Family (fun r => (T (u r)).val))
    (x : ∀ u : ℝ → S, ∀ k, Family (fun r => (X (u r) k).val))
    (a : ∀ u : ℝ → S, ∀ k, Family (fun r => (q (u r) k).val))
    (h : Controlled K (fun _ => Localizer.seed ψ φ χ))
    (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (l : 0 < δ)
    (g : Continuous φ) (v : Function.support φ ⊆ K)
    (d : Integrable (pull e ψ)) (y : 𝓕 (pull e ψ) 0 ≠ 0) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ξ, (1+‖ξ‖)^n * ‖𝓕 (pull e (w s * φ)) ξ‖ ≤ B := by
  obtain ⟨c,L,o,f,z⟩ := near_origin d y
  obtain ⟨N,r⟩ := K.isCompact.exists_bound_of_continuousOn g.continuousOn
  have H₀ (s : S) := mass_bound e (i s) (m s) g v (abs_nonneg N)
    (fun y hy => (r y hy).trans (le_abs_self _))
  apply select_bound (G:=fun s => 𝓕 (pull e (w s * φ))) (I:=|N|)
    (show 0 < max L δ⁻¹ from lt_of_lt_of_le (by linarith) (le_max_left _ _))
    (fun s ξ => (Real.norm_fourier_le_integral_norm (pull e (w s * φ)) ξ).trans (H₀ s)) _ n
  intro u
  let T₁ : Fields E := ⟨fun r => T (u r),t u⟩
  let X₁ : ι → Fields E := fun k => ⟨fun r => X (u r) k,x u k⟩
  let q₁ : ι → Coefficients E := fun k => ⟨fun r => q (u r) k,a u k⟩
  have b₁ : Rank T₁ X₁ K := by
    obtain ⟨D₀,C,c₀,g₀⟩ := b
    refine ⟨D₀,C,c₀,fun r y hy v => ?_⟩
    simp only [frame_eval]
    exact g₀ (u r) y hy v
  exact rapid e (T:=T₁) (X:=X₁) (w:=w ∘ u) (q:=q₁) (fun r => i (u r)) (fun r => p (u r)) b₁
    (fun r => m (u r)) h k j l (fun r => Localizer.local_int e (w:=w (u r)) (i (u r)) g v) d
    (fun r => H₀ (u r)) o f z

end
end LiYau.Varying
