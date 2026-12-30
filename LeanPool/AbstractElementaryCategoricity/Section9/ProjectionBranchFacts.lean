/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionBranchChain
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProjMixed
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWitnessUnique

/-!
Facts about the branch chains of Proposition 9.1: each mark realizes its prescribed type over the
base, is a tied free lift over its stage, and the projected chain is a `D`-witnessing chain of
the projected marks.
-/

@[expose] public section

namespace AEC.SchemeProjection
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

theorem arr_congr {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    (X : C.Object μ hμ) (Y : C.Object ν hν)
    {f g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y)}
    (hf : C.permitted (X := X) (Y := Y) f) (hg : C.permitted (X := X) (Y := Y) g) (h : f = g) :
    P.arr X Y f hf = P.arr X Y g hg := by
  subst h; rfl

theorem tiedFree_incl_congr {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ ρ : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {i1 i2 : SystemArrow K S (W.asSystem hν A) (W.asSystem hρ H)}
    (h1 : W.permitted (X := A) (Y := H) i1) (h2 : W.permitted (X := A) (Y := H) i2)
    {idx : Type u} (val : idx → Occurrence K S (W.asSystem hρ H)) (r : TupleOver K S W hμ B)
    (e : idx ≃ r.idx) (hi : i1 = i2)
    (h : General.IsTiedFreeMixed f ⟨ρ, hρ, H, i1, h1, idx, val⟩ r e) :
    General.IsTiedFreeMixed f ⟨ρ, hρ, H, i2, h2, idx, val⟩ r e := by
  subst hi; exact h

namespace BrRec

theorem lmap2_spec {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible}
    {N : C.Object l hl} {s t r : Over hμ N} (h1 : Le s t) (h2 : Le t r) :
    SystemArrow.comp (SystemArrow.comp (lmap h1) (lmap h2)) r.2.val = s.2.val := by
  rw [General.WtRec.comp_assoc', lmap_spec, lmap_spec]

section Facts

variable {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible} {N : C.Object l hl}
  {X : C.Object μ hμ} {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {T : I → P.RetainedOver hμ X} {α : Type u} {E : ∀ i, (T i).idx ≃ α}
  (hC : IsWorkingPackage C) (hμl : μ ≤ l) (hI : #(WithTop I) ≤ μ)
  (x0 : SystemArrow K S (C.asSystem hμ X) (C.asSystem hl N)) (hx0 : C.permitted (X :=
    X) (Y := N) x0)
  (hS : SuccHyp P T E N)

/-- The `i`-th mark in the last stage, over a stage `(c i)`. -/
abbrev markOver (i : I) : P.RetainedOver hμ (c P hC hμl x0 hx0 hS i).1 :=
  ⟨μ, hμ, (c P hC hμl x0 hx0 hS ⊤).1, lmap (c_le P hC hμl hI x0 hx0 hS i ⊤ le_top),
    lmap_arrow _, α, mark P hC hμl hI x0 hx0 hS i ⊤ (WithTop.coe_lt_top i)⟩

include hI in
/-- Each mark realizes its prescribed type over the base (any inclusion over the ambient). -/
theorem type_mark (hap : General.AmalgamationAt C hμ) (i : I) (hTi : (T i).ν ≤ μ)
    (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ (c P hC hμl x0 hx0 hS ⊤).1))
    (hg : C.permitted (X := X) (Y := (c P hC hμl x0 hx0 hS ⊤).1) g)
    (hgeq : SystemArrow.comp g (c P hC hμl x0 hx0 hS ⊤).2.val = x0) :
    SameGaloisType (T i).toFull
      ⟨μ, hμ, (c P hC hμl x0 hx0 hS ⊤).1, g, hg, α,
        P.full (mark P hC hμl hI x0 hx0 hS i ⊤ (WithTop.coe_lt_top i))⟩ (E i) (Equiv.refl _) := by
  obtain ⟨j, hcov, -⟩ := exists_covBy (I := I) i
  have G := (good_succ P hC hμl hI x0 hx0 hS i j hcov).1
  have hjt : j ≤ ⊤ := le_top
  have harr : SystemArrow.comp (SystemArrow.comp (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap (c_le P hC hμl hI x0 hx0 hS i j hcov.le)))
      (lmap (c_le P hC hμl hI x0 hx0 hS j ⊤ hjt)) = g :=
    arrow_eq (c P hC hμl x0 hx0 hS ⊤) _ _ (by
      simp only [General.WtRec.comp_assoc', lmap_spec]; exact hgeq.symm)
  have A := sameGalois_of_arrow
    (⟨μ, hμ, (c P hC hμl x0 hx0 hS j).1, SystemArrow.comp (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap (c_le P hC hμl hI x0 hx0 hS i j hcov.le)),
        C.comp _ _ (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap_arrow (c_le P hC hμl hI x0 hx0 hS i j hcov.le)), α,
      P.full (mark P hC hμl hI x0 hx0 hS i j hcov.lt)⟩ : TupleOver K S C hμ X)
    ⟨μ, hμ, (c P hC hμl x0 hx0 hS ⊤).1, g, hg, α,
        P.full (mark P hC hμl hI x0 hx0 hS i ⊤ (WithTop.coe_lt_top i))⟩
    (lmap (c_le P hC hμl hI x0 hx0 hS j ⊤ hjt)) (lmap_arrow _)
    (fun v => congrArg (fun F => SystemArrow.onVertex F v) harr) (Equiv.refl α) (fun k => by
      rw [← mark_step P hC hμl hI x0 hx0 hS i hcov.lt hjt]
      rfl)
  exact infra_79s_trans_at hC hap rfl hTi le_rfl G A

include hI in
/-- Each mark is a tied free lift over its own stage of its type over the base. -/
theorem free_mark (hap : General.AmalgamationAt C hμ) (i : I) (hTi : (T i).ν ≤ μ)
    (hTidx : #(T i).idx < μ) :
    General.IsTiedFreeMixed (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (RetainedOver.restrict P (lmap (s0_le P hC hμl hI x0 hx0 hS i))
        (lmap_arrow _) (markOver P hC hμl hI x0 hx0 hS i)).toFull
      (markOver P hC hμl hI x0 hx0 hS i).toFull (Equiv.refl _) := by
  obtain ⟨j, hcov, -⟩ := exists_covBy (I := I) i
  have G := (good_succ P hC hμl hI x0 hx0 hS i j hcov).2
  have hjt : j ≤ ⊤ := le_top
  have harr := lmap_trans (c_le P hC hμl hI x0 hx0 hS i j hcov.le)
    (c_le P hC hμl hI x0 hx0 hS j ⊤ hjt) (c_le P hC hμl hI x0 hx0 hS i ⊤ le_top)
  have hS1 := sameGalois_of_arrow
    (⟨μ, hμ, (c P hC hμl x0 hx0 hS j).1, lmap (c_le P hC hμl hI x0 hx0 hS i j hcov.le),
      lmap_arrow _, α, P.full (mark P hC hμl hI x0 hx0 hS i j hcov.lt)⟩ :
        TupleOver K S C hμ (c P hC hμl x0 hx0 hS i).1)
    (markOver P hC hμl hI x0 hx0 hS i).toFull
    (lmap (c_le P hC hμl hI x0 hx0 hS j ⊤ hjt)) (lmap_arrow _)
    (fun v => congrArg (fun F => SystemArrow.onVertex F v) harr) (Equiv.refl α) (fun k => by
      change (lmap (c_le P hC hμl hI x0 hx0 hS j ⊤ hjt)).mapOcc
          (P.full (mark P hC hμl hI x0 hx0 hS i j hcov.lt) k) =
        P.full (mark P hC hμl hI x0 hx0 hS i ⊤ (WithTop.coe_lt_top i)) k
      rw [← mark_step P hC hμl hI x0 hx0 hS i hcov.lt hjt]
      rfl)
  have R := infra_79s_tiedFreeMixed_right_congr (lmap (s0_le P hC hμl hI x0 hx0 hS i))
    (q := (T i).toFull) (qB := ⟨μ, hμ, (c P hC hμl x0 hx0 hS j).1,
      lmap (c_le P hC hμl hI x0 hx0 hS i j hcov.le),
      lmap_arrow _, α, P.full (mark P hC hμl hI x0 hx0 hS i j hcov.lt)⟩)
    (qB' := (markOver P hC hμl hI x0 hx0 hS i).toFull) (E i) (Equiv.refl α) G hS1 hTidx
    (le_refl μ) (le_refl μ)
  have hT := type_mark P hC hμl hI x0 hx0 hS hap i hTi
    (SystemArrow.comp (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap (c_le P hC hμl hI x0 hx0 hS i ⊤ le_top)))
    (C.comp _ _ (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap_arrow (c_le P hC hμl hI x0 hx0 hS i ⊤ le_top)))
    (lmap2_spec _ _)
  have L := infra_713s_tiedFree_base_sameGalois_mixed (lmap (s0_le P hC hμl hI x0 hx0 hS i))
    (T i).toFull (RetainedOver.restrict P (lmap (s0_le P hC hμl hI x0 hx0 hS i)) (lmap_arrow _)
      (markOver P hC hμl hI x0 hx0 hS i)).toFull hTidx (E i).symm
    hT.swap_refl.symm _ _ R
  have he : (E i).symm.trans ((E i).trans (Equiv.refl α)) = Equiv.refl α := by
    ext x
    change (E i) ((E i).symm x) = x
    exact (E i).apply_symm_apply x
  exact he ▸ L

/-- The projected marks, as a list over `P X`. -/
abbrev projList : TupleList D (P.levels hμ) (P.obj X) where
  δ := I
  host := P.obj (c P hC hμl x0 hx0 hS ⊤).1
  incl := P.arr X _ (lmap (s0_le P hC hμl hI x0 hx0 hS ⊤))
    (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS ⊤))
  incl_arrow := P.arr_permitted X _ _ _
  indexAt := fun _ => α
  val := fun i => P.proj (mark P hC hμl hI x0 hx0 hS i ⊤ (WithTop.coe_lt_top i))


/-- The projected branch chain is a `D`-witnessing chain of the projected marks. -/
def projChain (hap : General.AmalgamationAt C hμ) (hTi : ∀ i, (T i).ν ≤ μ)
    (hTidx : ∀ i, #(T i).idx < μ) (hα : #α < μ)
    (htp : ∀ (Y Z : C.Object μ hμ) (f : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hμ Z))
      (hf : C.permitted (X := Y) (Y := Z) f) (p : P.RetainedOver hμ Y) (q : P.RetainedOver hμ Z)
      (e : p.idx ≃ q.idx), p.ν = μ → q.ν = μ → #p.idx < μ →
      General.IsTiedFreeMixed f p.toFull q.toFull e →
      General.IsTiedFreeMixed (P.arr Y Z f hf) p.toProj q.toProj e) :
    General.TiedListWitnessingChain (projList P hC hμl hI x0 hx0 hS) where
  stage j := P.obj (c P hC hμl x0 hx0 hS j).1
  into j := P.arr X _ (lmap (s0_le P hC hμl hI x0 hx0 hS j))
    (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS j))
  into_arrow j := P.arr_permitted X _ _ _
  step h := P.arr _ _ (lmap (c_le P hC hμl hI x0 hx0 hS _ _ h))
    (lmap_arrow (c_le P hC hμl hI x0 hx0 hS _ _ h))
  step_arrow h := P.arr_permitted _ _ _ _
  step_comp hij hjk v := by
    have h := (P.arr_comp _ _ _ _ _ (lmap_arrow _) (lmap_arrow _)).symm.trans
      (P.arr_congr _ _ _ (lmap_arrow (c_le P hC hμl hI x0 hx0 hS _ _ (hij.trans hjk)))
        (lmap_trans (c_le P hC hμl hI x0 hx0 hS _ _ hij) (c_le P hC hμl hI x0 hx0 hS _ _ hjk)
          (c_le P hC hμl hI x0 hx0 hS _ _ (hij.trans hjk))))
    exact congrArg (fun F => SystemArrow.onVertex F v) h
  into_step h v := by
    have h := (P.arr_comp _ _ _ _ _ (lmap_arrow _) (lmap_arrow _)).symm.trans
      (P.arr_congr _ _ _ (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS _))
        (lmap_trans (s0_le P hC hμl hI x0 hx0 hS _) (c_le P hC hμl hI x0 hx0 hS _ _ h)
          (s0_le P hC hμl hI x0 hx0 hS _)))
    exact congrArg (fun F => SystemArrow.onVertex F v) h
  first i hi v := by
    have hb := first P hC hμl hI x0 hx0 hS i hi (P.vmap v)
    have hf : ((P.arr X _ (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))).onVertex v :
        _ → _) = (P.iso _ v) ∘ ((lmap (s0_le P hC hμl hI x0 hx0 hS i)).onVertex (P.vmap v)) ∘
          (P.iso X v).symm := funext fun y => P.arr_apply _ _ _ _ v y
    rw [hf]
    exact (P.iso _ v).bijective.comp (hb.comp (P.iso X v).symm.bijective)
  continuous j hno hex v x := by
    obtain ⟨i, hij, y, hy⟩ := continuous P hC hμl hI x0 hx0 hS j hno hex (P.vmap v)
      ((P.iso _ v).symm x)
    refine ⟨i, hij, P.iso _ v y, ?_⟩
    rw [P.arr_comm, hy]
    exact (P.iso _ v).apply_symm_apply x
  top := P.obj (c P hC hμl x0 hx0 hS ⊤).1
  toTop := SystemArrow.refl _
  toTop_arrow := D.structural_iso _ _ _ (D.isStructIso_refl _)
  listToTop := SystemArrow.refl _
  listToTop_arrow := D.structural_iso _ _ _ (D.isStructIso_refl _)
  comm_A v := rfl
  mark i j h := P.proj (mark P hC hμl hI x0 hx0 hS i j h)
  mark_step i j k hj hjk a := by
    rw [← mark_step P hC hμl hI x0 hx0 hS i hj hjk]
    exact Sigma.ext rfl (heq_of_eq (P.arr_comm _ _ _ _ _ _))
  mark_spec i a := rfl
  free i := by
    have H := htp X _ (lmap (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
      (RetainedOver.restrict P (lmap (s0_le P hC hμl hI x0 hx0 hS i))
        (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
        (markOver P hC hμl hI x0 hx0 hS i)) (markOver P hC hμl hI x0 hx0 hS i) (Equiv.refl _)
      rfl rfl hα (free_mark P hC hμl hI x0 hx0 hS hap i (hTi i) (hTidx i))
    exact tiedFree_incl_congr _ _ _ _ _ _
      (P.arr_comp X _ _ _ _ (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
        (lmap_arrow (c_le P hC hμl hI x0 hx0 hS i ⊤ le_top))) H

end Facts

end BrRec

end
end AEC.SchemeProjection
