/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Truncation

/-! # Bounded global extensions agreeing on a compact patch -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

omit [SigmaFinite μ] in
include h in
theorem bounded_extension (hf : D.LocalDomain U f) (b : ∀ y, |f y| ≤ M) (p : 0 ≤ M)
    {K : Set X} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ (g : X → ℝ) (u : F), ⇑(D.j u) =ᵐ[μ] g ∧ (∀ x, |g x| ≤ M) ∧ EqOn g f K := by
  classical
  obtain ⟨v,e⟩ := h.lift_compact hf b hk hi
  obtain ⟨w,i,_⟩ := h.bounded_clip v p
  let g := fun x => if x ∈ K then f x else if |D.j w x| ≤ M then D.j w x else 0
  refine ⟨g,w,?_,?_,fun x hx => ite_eq_left hx⟩
  · filter_upwards [e,i] with x he hq
    unfold g
    split_ifs with hx hy
    · exact (hq.2 (by rw [he hx]; exact b x)).trans (he hx)
    · rfl
    · exact False.elim (hy hq.1)
  intro x
  unfold g
  split_ifs with hx hy
  · exact b x
  · exact hy
  · simpa using p

omit [SigmaFinite μ] in
include h in
theorem bounded_support_lift (hf : D.LocalDomain univ f) (b : ∃ M, ∀ y, |f y| ≤ M)
    (k : HasCompactSupport f) : ∃ u : F, ⇑(D.j u) =ᵐ[μ] f := by
  obtain ⟨M,b⟩ := b
  obtain ⟨v,ψ,_,s,e,i,q,_⟩ := h.cutoff k.isCompact isOpen_univ (subset_univ _)
  obtain ⟨g,u,r,l,a⟩ := h.bounded_extension hf (fun x => (b x).trans (le_abs_self _))
    (abs_nonneg _) s.isCompact (subset_univ _)
  have j : ∀ᵐ x ∂μ, |D.j v x| ≤ 1 := by
    filter_upwards [e] with x hx
    rw [hx,abs_of_nonneg (i x).1]
    exact (i x).2
  obtain ⟨w,y⟩ := h.bounded_product v u j (r.mono fun x hx => hx.symm ▸ l x)
  refine ⟨w,?_⟩
  filter_upwards [y,e,r] with x hx hv hu
  rw [hx,hv,hu]
  by_cases hx : x ∈ tsupport f
  · have eq : ψ x = 1 := q hx
    rw [eq,one_mul,a (subset_tsupport _ (show ψ x ≠ 0 by simp [eq]))]
  by_cases hz : x ∈ tsupport ψ
  · rw [a hz,image_eq_zero_of_notMem_tsupport hx,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,image_eq_zero_of_notMem_tsupport hx]

end
end LiYau.FormData.IsDirichlet
