/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Algebra

/-! # The common continuous core as a space of test functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

omit [MetricSpace X] in
theorem rep_add {a b : F} {f g : X → ℝ} (ha : ⇑(D.j a) =ᵐ[μ] f) (hb : ⇑(D.j b) =ᵐ[μ] g) :
    ⇑(D.j (a+b)) =ᵐ[μ] fun x => f x + g x := by
  rw [map_add]
  filter_upwards [ha,hb,Lp.coeFn_add (D.j a) (D.j b)] with x he hf hg
  rw [hg,Pi.add_apply,he,hf]

omit [MetricSpace X] in
theorem rep_smul {a : F} {f : X → ℝ} (ha : ⇑(D.j a) =ᵐ[μ] f) (r : ℝ) :
    ⇑(D.j (r • a)) =ᵐ[μ] fun x => r * f x := by
  rw [map_smul]
  filter_upwards [ha,Lp.coeFn_smul r (D.j a)] with x he hf
  rw [hf,Pi.smul_apply,smul_eq_mul,he]

/-- Compactly supported continuous functions represented by elements of the form domain. -/
def coreSpace (D : FormData μ F) : Submodule ℝ C_c(X, ℝ) where
  carrier := {f | ∃ a : F, ⇑(D.j a) =ᵐ[μ] f}
  zero_mem' := ⟨0,by rw [map_zero]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,rep_add ha hb⟩
  smul_mem' := by
    rintro r f ⟨a,ha⟩
    exact ⟨r • a,rep_smul ha r⟩

namespace IsDirichlet
variable (h : D.IsDirichlet)

include h in
theorem rep_unique {a b : F} {f : X → ℝ} (ha : ⇑(D.j a) =ᵐ[μ] f)
    (hb : ⇑(D.j b) =ᵐ[μ] f) : a = b :=
  h.injective (Lp.ext (ha.trans hb.symm))

/-- The unique lift from a core representative to the form domain. -/
def coreLift : D.coreSpace →ₗ[ℝ] F where
  toFun f := Classical.choose f.property
  map_add' f g := h.rep_unique (Classical.choose_spec (f+g).property)
    (rep_add (Classical.choose_spec f.property) (Classical.choose_spec g.property))
  map_smul' r f := h.rep_unique (Classical.choose_spec (r • f).property)
    (rep_smul (Classical.choose_spec f.property) r)

theorem coreLift_ae (f : D.coreSpace) : ⇑(D.j (h.coreLift f)) =ᵐ[μ] ⇑f.val :=
  Classical.choose_spec f.property

theorem core_bound (f : D.coreSpace) : ∃ M, ∀ᵐ x ∂μ, |D.j (h.coreLift f) x| ≤ M := by
  obtain ⟨M,hM⟩ := f.val.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    f.val.continuous.continuousOn
  refine ⟨|M|,?_⟩
  filter_upwards [h.coreLift_ae f] with x hx
  rw [hx]
  by_cases i : x ∈ tsupport f.val
  · exact (hM x i).trans (le_abs_self _)
  rw [image_eq_zero_of_notMem_tsupport i,abs_zero]
  exact abs_nonneg _

variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] {u : F} {M : ℝ} (bu : ∀ᵐ x ∂μ, |D.j u x| ≤ M)

include h bu in
theorem core_product_exists (f : D.coreSpace) :
    ∃ b : F, ∀ᵐ x ∂μ, D.j b x = D.j u x * f.val x := by
  obtain ⟨_,bf⟩ := h.core_bound f
  obtain ⟨b,hb⟩ := h.bounded_product u _ bu bf
  refine ⟨b,?_⟩
  filter_upwards [hb,h.coreLift_ae f] with x hx he
  rw [hx,he]

/-- Lift the product of a bounded form-domain element with each core function. -/
def coreMul (h : D.IsDirichlet) (bu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) :
    D.coreSpace →ₗ[ℝ] F where
  toFun f := (h.core_product_exists bu f).choose
  map_add' f g := by
    apply h.rep_unique (h.core_product_exists bu (f+g)).choose_spec
    apply (rep_add (h.core_product_exists bu f).choose_spec
      (h.core_product_exists bu g).choose_spec).trans
    exact Eventually.of_forall fun _ => (mul_add _ _ _).symm
  map_smul' r f := by
    apply h.rep_unique (h.core_product_exists bu (r • f)).choose_spec
    apply (rep_smul (h.core_product_exists bu f).choose_spec r).trans
    exact Eventually.of_forall fun _ => mul_left_comm _ _ _

theorem coreMul_ae (f : D.coreSpace) :
    ∀ᵐ x ∂μ, D.j (h.coreMul bu f) x = D.j u x * D.j (h.coreLift f) x := by
  filter_upwards [(h.core_product_exists bu f).choose_spec,h.coreLift_ae f] with x hx he
  rw [he]
  exact hx

end IsDirichlet
end
end LiYau.FormData
