/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PartRestriction
public import LeanPool.LiYau.Form.Core

/-! # The zero-trace domain as the closure of the continuous part core -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}

/-- The form-domain elements represented by continuous functions compactly supported in U. -/
def partCore (D : FormData μ F) (U : Set X) : Submodule ℝ F where
  carrier := {a | ∃ f : X → ℝ, Continuous f ∧ ⇑(D.j a) =ᵐ[μ] f ∧
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, f x = 0}
  zero_mem' := ⟨fun _ => 0,continuous_const,by rw [map_zero]; exact Lp.coeFn_zero _ _ _,
    ∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,c,i,K,k,l,p⟩ ⟨g,b,j,L,r,s,q⟩
    refine ⟨_,c.add b,rep_add i j,K ∪ L,k.union r,union_subset l s,?_⟩
    intro x hx
    simp [p x (mt Or.inl hx),q x (mt Or.inr hx)]
  smul_mem' := by
    rintro r u ⟨f,c,i,K,k,l,p⟩
    refine ⟨_,continuous_const.mul c,rep_smul i r,K,k,l,?_⟩
    intro x hx
    simp [p x hx]

/-- The closure of the localized core in the form domain. -/
def partSpace (D : FormData μ F) (U : Set X) := (D.partCore U).topologicalClosure

instance [CompleteSpace F] : CompleteSpace (D.partSpace U) :=
  (D.partCore U).isClosed_topologicalClosure.completeSpace_coe

theorem partCore_le (D : FormData μ F) (U : Set X) : D.partCore U ≤ D.partSpace U :=
  subset_closure

theorem part_seq (ha : a ∈ D.partSpace U) :
    ∃ v : ℕ → F, (∀ n, v n ∈ D.partCore U) ∧ Tendsto v atTop (𝓝 a) :=
  mem_closure_iff_seq_limit.mp ha

theorem part_zero (ha : a ∈ D.partSpace U) : ∀ᵐ x ∂μ, x ∉ U → D.j a x = 0 := by
  obtain ⟨v,i,j⟩ := part_seq ha
  have e (n : ℕ) : ∀ᵐ x ∂μ, x ∉ U → D.j (v n) x = 0 := by
    obtain ⟨_,_,p,K,_,l,r⟩ := i n
    filter_upwards [p] with x hx h'
    exact hx.trans (r x (mt (@l x) h'))
  obtain ⟨k,_,q⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((D.j.continuous.tendsto a).comp j)).exists_seq_tendsto_ae
  filter_upwards [q,ae_all_iff.mpr e] with x hx hy h'
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr (fun n => (hy (k n) h').symm))

/-- The part form on the subspace over U, with the inherited energy pairing. -/
def part (D : FormData μ F) (i : MeasurableSet U) :
    FormData (subMeasure μ U) (D.partSpace U) where
  j := (cutL2 i).comp (D.j.comp (D.partSpace U).subtypeL)
  energy := D.energy.bilinearComp (D.partSpace U).subtypeL (D.partSpace U).subtypeL

theorem part_ae (i : MeasurableSet U) (v : D.partSpace U) :
    ⇑((D.part i).j v) =ᵐ[subMeasure μ U] fun x => D.j v.val x.val := cutL2_ae i _

theorem part_norm (i : MeasurableSet U) (v : D.partSpace U) :
    ‖(D.part i).j v‖ = ‖D.j v.val‖ := cutL2_norm i _ (part_zero v.property)

end
end LiYau.FormData
