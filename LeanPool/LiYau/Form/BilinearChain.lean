/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BilinearRules
public import LeanPool.LiYau.Form.GammaChain

/-! # Exact chain rule by linear approximation inside the energy inequality -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {f g : X → ℝ} {φ φ' : ℝ → ℝ} {S : Set ℝ}

theorem localBilin_linear (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    {v : X → ℝ} (hv : D.LocalDomain univ v) (a b : ℝ) :
    ∀ᵐ x ∂μ, h.localBilin d f (fun y => a*g y + b*v y) x =
      a*h.localBilin d f g x + b*h.localBilin d f v x := by
  filter_upwards [h.localBilin_add d hf (h.localGamma_smul d hg a).1
    (h.localGamma_smul d hv b).1,h.localBilin_smul d hf hg a,h.localBilin_smul d hf hv b]
    with x hx he hi
  rw [he,hi] at hx
  exact hx

theorem localBilin_remainder (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (o : IsOpen S) (i : ∀ x, g x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : Continuous g) (r : ℝ) :
    ∀ᵐ x ∂μ, |h.localBilin d f (φ ∘ g) x - r * h.localBilin d f g x| ≤
      Real.sqrt (h.localGamma d f x) *
        (|φ' (g x) - r| * Real.sqrt (h.localGamma d g x)) := by
  let ψ := fun z => φ z - r*z
  have t (z) (hz : z ∈ S) : HasDerivAt ψ (φ' z - r) z := by
    simpa [ψ,Pi.sub_def] using (a z hz).sub ((hasDerivAt_id' z).const_mul r)
  have k := (h.localGamma_chain d o i t (b.sub continuousOn_const) c hg).2
  have p := (h.localGamma_chain d o i a b c hg).1
  have j := h.localBilin_linear d hf p hg 1 (-r)
  simp only [one_mul,neg_mul,← sub_eq_add_neg,Function.comp_def] at j
  filter_upwards [h.localBilin_cs d f (ψ ∘ g),k,j] with x hx he hi
  have y := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at y
  have z := hx.trans (mul_le_mul_of_nonneg_left y (Real.sqrt_nonneg _))
  simp only [Function.comp_def,ψ] at z
  rw [hi] at z
  exact z

theorem localBilin_chain (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (o : IsOpen S) (i : ∀ x, g x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (c : Continuous g) :
    ∀ᵐ x ∂μ, h.localBilin d f (φ ∘ g) x = φ' (g x) * h.localBilin d f g x := by
  let s := TopologicalSpace.denseSeq ℝ
  filter_upwards [ae_all_iff.mpr (fun n => h.localBilin_remainder d hf hg o i a b c (s n))]
    with x hx
  let V := {r : ℝ | |h.localBilin d f (φ ∘ g) x - r * h.localBilin d f g x| ≤
    Real.sqrt (h.localGamma d f x) * (|φ' (g x) - r| * Real.sqrt (h.localGamma d g x))}
  have j : IsClosed V := isClosed_le (by fun_prop) (by fun_prop)
  have q : φ' (g x) ∈ V := closure_minimal (show range s ⊆ V by
    rintro _ ⟨n,rfl⟩; exact hx n) j (TopologicalSpace.denseRange_denseSeq ℝ _)
  simpa [V,sub_eq_zero] using q

end
end LiYau.FormData.IsDirichlet
