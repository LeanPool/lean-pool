/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BilinearChain

/-! # Exact Leibniz rule on the continuous local domain -/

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

variable {f g v : X → ℝ}

theorem localBilin_square (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (c : Continuous g) :
    D.LocalDomain univ (fun y => (g y)^2) ∧
      ∀ᵐ x ∂μ, h.localBilin d f (fun y => (g y)^2) x = 2*g x * h.localBilin d f g x := by
  have a (x : ℝ) (_ : x ∈ univ) : HasDerivAt (fun z => z^2) (2*x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  have b : ContinuousOn (fun x : ℝ => 2*x) univ := by fun_prop
  have t := (h.localGamma_chain d isOpen_univ (fun _ => mem_univ _) a b c hg).1
  have s := h.localBilin_chain d hf hg isOpen_univ (fun _ => mem_univ _) a b c
  simp only [Function.comp_def] at t s
  exact ⟨t,s⟩

theorem localBilin_product (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (hv : D.LocalDomain univ v) (cg : Continuous g) (cv : Continuous v) :
    D.LocalDomain univ (fun y => g y * v y) ∧
      ∀ᵐ x ∂μ, h.localBilin d f (fun y => g y * v y) x =
        g x * h.localBilin d f v x + v x * h.localBilin d f g x := by
  let A := fun y => 1*g y + 1*v y
  let B := fun y => 1*g y + (-1)*v y
  have t : D.LocalDomain univ A := hg.linear hv 1 1
  have s : D.LocalDomain univ B := hg.linear hv 1 (-1)
  obtain ⟨p,q⟩ := h.localBilin_square d hf t (by unfold A; fun_prop)
  obtain ⟨r,j⟩ := h.localBilin_square d hf s (by unfold B; fun_prop)
  have e : (fun y => g y * v y) = (fun y => (1/4:ℝ)*(A y)^2 + (-(1/4:ℝ))*(B y)^2) := by
    ext y
    unfold A B
    ring
  rw [e]
  refine ⟨p.linear r _ _,?_⟩
  filter_upwards [h.localBilin_linear d hf p r (1/4) (-(1/4)),q,j,
    h.localBilin_linear d hf hg hv 1 1,h.localBilin_linear d hf hg hv 1 (-1)]
    with x h1 h2 h3 h4 h5
  rw [h1,h2,h3]
  unfold A B
  rw [h4,h5]
  ring

theorem localBilin_prod_chain (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    {φ φ' : ℝ → ℝ} {S : Set ℝ} (o : IsOpen S) (i : ∀ x, g x ∈ S)
    (a : ∀ r ∈ S, HasDerivAt φ (φ' r) r) (b : ContinuousOn φ' S)
    (cf : Continuous f) (cg : Continuous g) :
    ∀ᵐ x ∂μ, h.localBilin d (fun y => f y * φ (g y)) g x =
      φ (g x) * h.localBilin d f g x + f x * φ' (g x) * h.localGamma d g x := by
  have t := (h.localGamma_chain d o i a b cg hg).1
  have k : Continuous (φ ∘ g) := continuous_iff_continuousAt.mpr fun x =>
    (a _ (i x)).continuousAt.comp cg.continuousAt
  have v := (h.localBilin_product d hg hf t cf k).2
  rw [h.localBilin_symm d _ g,h.localBilin_symm d f g]
  filter_upwards [v,h.localBilin_chain d hg hg o i a b cg,h.localBilin_self d hg]
    with x hx he hi
  rw [he,hi] at hx
  exact hx.trans (by simp only [Function.comp_apply]; ring)

end
end LiYau.FormData.IsDirichlet
