/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Cover

/-! # Compact sets of certified upper bounds for the conjugation-invariant cost -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

/-- Elements whose whole conjugacy class stays in the control set with the specified cost
budget. -/
def budget (S : Set X) (f : X → ℝ) (δ : ℝ) : Set (X × ℝ) :=
  {p | p.2 ∈ Icc 0 δ ∧ ∀ g : X, g*p.1*g⁻¹ ∈ S ∧ f (g*p.1*g⁻¹) ≤ p.2}

variable {S : Set X} {f : X → ℝ} {δ : ℝ}

theorem budget_compact (k : IsCompact S) (c : ContinuousOn f S) (δ : ℝ) :
    IsCompact (budget S f δ) := by
  let T := {p : X × ℝ | p.1 ∈ S ∧ f p.1 ≤ p.2}
  have o : IsClosed T :=
    (k.isClosed.preimage (continuous_fst (Y:=ℝ))).isClosed_le
      (c.comp continuous_fst.continuousOn Subset.rfl) continuous_snd.continuousOn
  have e : budget S f δ = (S ×ˢ Icc 0 δ) ∩ ⋂ g : X,
      (fun p : X × ℝ => (g*p.1*g⁻¹,p.2)) ⁻¹' T := by
    ext p
    simp only [budget,T,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_iInter,mem_preimage]
    exact ⟨fun h => ⟨⟨by simpa using (h.2 1).1,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [e]
  exact (k.prod isCompact_Icc).inter_right (isClosed_iInter fun _ => o.preimage (by fun_prop))

omit [IsTopologicalGroup X] in
theorem budget_nhds (a : UniformConjugation X) (s : S ∈ 𝓝 (1 : X))
    (c : ContinuousOn f S) (e : f 1 = 0) (p : 0 < δ) :
    Prod.fst '' budget S f δ ∈ 𝓝 (1:X) := by
  have o : {x | f x < δ} ∈ 𝓝 (1:X) :=
    (c.continuousAt s).preimage_mem_nhds (gt_mem_nhds (by rwa [e]))
  filter_upwards [a _ (inter_mem s o)] with x h
  exact ⟨(x,δ),⟨⟨p.le,le_rfl⟩,fun g => ⟨(h g).1,le_of_lt (h g).2⟩⟩,rfl⟩

omit [IsTopologicalGroup X] in
theorem separate (a : UniformConjugation X) {x z : X} (h : x ≠ z) :
    ∃ U ∈ 𝓝 (1:X), IsOpen U ∧ ∀ g : X, (g*x*g⁻¹)⁻¹*(g*z*g⁻¹) ∉ U := by
  have q : {x⁻¹*z}ᶜ ∈ 𝓝 (1:X) := isClosed_singleton.isOpen_compl.mem_nhds
    (show (1:X) ≠ x⁻¹*z from fun e => h (inv_mul_eq_one.mp e.symm))
  obtain ⟨U,l,o,i⟩ := _root_.mem_nhds_iff.mp (a _ q)
  refine ⟨U,o.mem_nhds i,o,fun g r => ?_⟩
  have k := l r g⁻¹
  apply k
  rw [mem_singleton_iff]
  group

end Balanced
end
end LiYau
