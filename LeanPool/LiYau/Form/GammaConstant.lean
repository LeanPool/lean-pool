/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaTest

/-! # Vanishing of energy density on open sets of constancy -/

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

variable {O : Set X} {u : F} {M c : ℝ}

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [BorelSpace X]
    [SigmaFinite μ] in
theorem patch_ae {p : X → Prop}
    (l : ∀ x ∈ O, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂μ.restrict V, p y) :
    ∀ᵐ y ∂μ.restrict O, p y := by
  choose V ho hx hp using (fun x : O => l x x.property)
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have i : O ⊆ ⋃ x ∈ s, V x := by
    rw [he]
    exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
  exact ae_restrict_of_ae_restrict_of_subset i
    ((ae_restrict_biUnion_iff V hs p).mpr fun x _ => hp x)

theorem formGamma_const_bounded (ho : IsOpen O) (b : ∀ᵐ x ∂μ, |D.j u x| ≤ M)
    (e : ∀ᵐ x ∂μ, x ∈ O → D.j u x = c) : ∀ᵐ x ∂μ.restrict O, h.formGamma d u x = 0 := by
  obtain ⟨w,hw,_⟩ := h.bounded_square u (show 0 < |M|+1 by positivity)
    (b.mono fun _ hx => hx.trans (by linarith [le_abs_self M]))
  apply patch_ae
  intro x hx
  obtain ⟨V,o,i,j,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨a,ψ,p,s,r,m,q,t⟩ := h.cutoff k ho j
  let f : D.coreSpace := ⟨⟨⟨ψ,p⟩,s⟩,a,r⟩
  have hf : ⇑(D.j (h.coreLift f)) =ᵐ[μ] ψ := h.coreLift_ae f
  have tf : D.Test O (h.coreLift f) := by
    refine ⟨_,s.isCompact,t,?_⟩
    filter_upwards [hf] with y hy hn
    rw [hy,image_eq_zero_of_notMem_tsupport hn]
  have z : ∀ᵐ y ∂μ, D.j (c • h.coreLift f) y = D.j u y * D.j (h.coreLift f) y := by
    filter_upwards [rep_smul hf c,hf,e] with y hy he h'
    rw [hy,he]
    by_cases hn : y ∈ tsupport ψ
    · rw [h' (t hn)]
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero,mul_zero]
  have g : (∫ y, h.formGamma d u y * f.val y ∂μ) = 0 := by
    rw [h.formGamma_test d b hw f z,map_smul,smul_eq_mul,h.stronglyLocal O ho _ tf u c e,
      h.stronglyLocal O ho _ tf w (c^2) (by
        filter_upwards [hw,e] with y hy he hi
        rw [hy,he hi])]
    ring
  have l := (integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (h.formGamma_nonneg d u y) (m y).1)
    (test_integrable (h.formGamma_integrable d u) f)).mp g
  refine ⟨V,o,i (mem_singleton x),?_⟩
  filter_upwards [ae_restrict_mem o.measurableSet,ae_restrict_of_ae l] with y hy he
  change h.formGamma d u y * ψ y = 0 at he
  rwa [show ψ y = 1 from q (subset_closure hy),mul_one] at he

end
end LiYau.FormData.IsDirichlet
