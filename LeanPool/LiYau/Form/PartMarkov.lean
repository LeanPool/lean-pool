/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartSpace
public import LeanPool.LiYau.Form.ConvexLimit
public import LeanPool.LiYau.Form.Truncation

/-! # The zero-trace domain is stable under normal contractions -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}

namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)

include h in
theorem part_limit {v : ℕ → F} (i : ∀ n, v n ∈ D.partSpace U)
    (j : Tendsto (fun n => D.j (v n)) atTop (𝓝 (D.j a)))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (v n) (v n) ≤ C) : a ∈ D.partSpace U :=
  h.closed_convex_limit (D.partSpace U).convex (D.partCore U).isClosed_topologicalClosure i j e

variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
include h in
theorem part_contraction {φ : ℝ → ℝ} (l : LipschitzWith 1 φ) (p : φ 0 = 0)
    (ha : a ∈ D.partSpace U) :
    ∃ b ∈ D.partSpace U, ⇑(D.j b) =ᵐ[μ] φ ∘ ⇑(D.j a) ∧ D.energy b b ≤ D.energy a a := by
  obtain ⟨v,i,j⟩ := part_seq ha
  obtain ⟨b,e,k⟩ := h.normal_contraction φ p l a
  choose w hw r using fun n => h.normal_contraction φ p l (v n)
  refine ⟨b,h.part_limit (v := w) ?_ ?_ ?_,e,k⟩
  · intro n
    obtain ⟨f,c,q,K,t,s,z⟩ := i n
    apply partCore_le
    refine ⟨φ ∘ f,l.continuous.comp c,(hw n).trans ?_,K,t,s,?_⟩
    · filter_upwards [q] with x hx
      simp only [Function.comp_apply,hx]
    intro x hx
    simp [z x hx,p]
  · have c := (l.continuous_compLp p).comp D.j.continuous
    rw [show D.j b = l.compLp p (D.j a) from Lp.ext (e.trans (l.coeFn_compLp p _).symm)]
    exact ((c.tendsto a).comp j).congr fun n =>
      Lp.ext ((l.coeFn_compLp p (D.j (v n))).trans (hw n).symm)
  have c : Continuous (fun x => D.energy x x) := by fun_prop
  refine ⟨D.energy a a + 1,?_⟩
  filter_upwards [((c.tendsto a).comp j).eventually (gt_mem_nhds (lt_add_one _))] with n hn
  exact (r n).trans (le_of_lt hn)

include h in
theorem part_markov (i : MeasurableSet U) (v : D.partSpace U) :
    ∃ w : D.partSpace U, (∀ᵐ x ∂subMeasure μ U,
      (D.part i).j w x = min 1 (max 0 ((D.part i).j v x))) ∧
        (D.part i).energy w w ≤ (D.part i).energy v v := by
  obtain ⟨b,j,e,k⟩ := h.part_contraction (trunc_lip 1) (by norm_num) v.property
  let w : D.partSpace U := ⟨b,j⟩
  refine ⟨w,?_,k⟩
  have r := (ae_restrict_iff_subtype i).mp (ae_restrict_of_ae (s := U) e)
  filter_upwards [part_ae i w,part_ae i v,r] with x hx hy hz
  rw [hx,hy,max_comm]
  exact hz

end IsDirichlet
end
end LiYau.FormData
