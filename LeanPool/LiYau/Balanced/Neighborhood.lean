/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Improve

/-! # Conjugation-invariant neighborhoods with strict factor improvement -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

/-- A local nonnegative cost near the identity with the strict midpoint inequality. -/
def LocalCost (X : Type*) [MetricSpace X] [Group X] : Prop :=
  ∃ f : X → ℝ, f 1 = 0 ∧ (∀ᶠ x in 𝓝 (1:X), ContinuousAt f x ∧ (x ≠ 1 → 0 < f x)) ∧
    ∀ᶠ p : X × X in 𝓝 (1,1), p.1 ≠ p.2 →
      f p.2 + f p.2 < f p.1 + f (p.2*p.1⁻¹*p.2)

variable [LocallyCompactSpace X]

theorem neighborhood (a : UniformConjugation X)
    (s : ∀ U ∈ 𝓝 (1 : X), (fun z => z * z) '' U ∈ 𝓝 (1 : X)) (l : LocalCost X) :
    ∃ K : Set (X × ℝ), IsCompact K ∧ Improves K ∧ Prod.fst '' K ∈ 𝓝 (1:X) := by
  obtain ⟨f,e,c,b⟩ := l
  rw [nhds_prod_eq] at b
  obtain ⟨U,u,V,v,w⟩ := Filter.mem_prod_iff.mp b
  obtain ⟨S,k,h₀,j₀⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem c (inter_mem u v)))
  have h := mem_interior_iff_mem_nhds.mp h₀
  have j := j₀.trans interior_subset
  have g : ContinuousOn f S := fun x hx => (j hx).1.1.continuousWithinAt
  have n (x) (hx : x ∈ S) : 0 ≤ f x := by
    rcases eq_or_ne x 1 with rfl|r
    · exact e.ge
    exact ((j hx).1.2 r).le
  have y := s _ (a S h)
  have o : ContinuousAt (fun p : X × X => p.1*p.2) (1,1) := by fun_prop
  have i := o.preimage_mem_nhds (show _ ∈ 𝓝 ((1:X)*1) from
    (by rw [one_mul]; exact y : (fun z => z*z) '' {x | ∀ g : X, g*x*g⁻¹ ∈ S} ∈ 𝓝 ((1:X)*1)))
  rw [nhds_prod_eq] at i
  obtain ⟨P,p,Q,q,t⟩ := Filter.mem_prod_iff.mp i
  obtain ⟨W,d,m,r⟩ := _root_.mem_nhds_iff.mp (inter_mem p q)
  have z : ∃ δ > 0, ∀ x ∈ S, f x ≤ δ → x ∈ W := by
    by_cases H : (S ∩ Wᶜ).Nonempty
    · obtain ⟨x,⟨hx,lx⟩,b₀⟩ := (k.inter_right m.isClosed_compl).exists_isMinOn H
        (g.mono inter_subset_left)
      have x₀ : x ≠ 1 := fun e => lx (e.symm ▸ r)
      have x₁ := (j hx).1.2 x₀
      refine ⟨f x/2,half_pos x₁,fun z hz h₀ => ?_⟩
      by_contra z₀
      exact (half_lt_self x₁).not_ge ((b₀ (show z ∈ S ∩ Wᶜ from ⟨hz,z₀⟩)).trans h₀)
    exact ⟨1,one_pos,fun x hx _ => by by_contra l;exact H ⟨x,hx,l⟩⟩
  obtain ⟨δ,pδ,jδ⟩ := z
  have F : Prod.fst '' budget S f δ ⊆ W := by
    rintro _ ⟨⟨x,r⟩,hr,rfl⟩
    have H : x ∈ S ∧ f x ≤ r := by simpa using hr.2 1
    exact jδ x H.1 (H.2.trans hr.1.2)
  refine ⟨_,budget_compact k g δ,improves a k g n ?_ ?_,budget_nhds a h g e pδ⟩
  · intro x hx z hz
    exact w (show (x,z) ∈ U ×ˢ V from ⟨(j hx).2.1,(j hz).2.2⟩)
  intro x hx z hz
  obtain ⟨a,b,c⟩ := t (show (x,z) ∈ P ×ˢ Q from ⟨(d (F hx)).1,(d (F hz)).2⟩)
  exact ⟨a,c,b⟩

end Balanced
end
end LiYau
