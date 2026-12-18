/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionBranchFacts
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionBranchSucc
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionOrbit
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionTiedLift
public import LeanPool.AbstractElementaryCategoricity.Section9.BoundedWitnessUnique
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Forward
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10StrongPart

/-!
Proposition 9.1, injectivity at the base level. The binary branches of the orbit-counting
argument are continuous chains of free lifts of the prescribed full types (successor steps:
free extension and amalgamation; limit steps: the chain axiom). Their projections are
`D`-witnessing chains with equal marginals, so the whole projected lists have the same type by
the uniqueness of Lemma 7.12.
-/

@[expose] public section

namespace AEC.SchemeProjection
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

namespace BrRec

variable {μ : Cardinal.{u}} {hμ : μ ∈ C.eligible} {X : C.Object μ hμ}

/-- The prescribed retained tuple of a bit. -/
def pick (p q : P.RetainedOver hμ X) : Bool → P.RetainedOver hμ X
  | true => q
  | false => p

/-- Its coordinates, read in those of `q`. -/
def pickE (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx) :
    ∀ b, (pick P p q b).idx ≃ q.idx
  | true => Equiv.refl _
  | false => e

theorem pick_nu (p q : P.RetainedOver hμ X) (hp : p.ν = μ) (hq : q.ν = μ) (b : Bool) :
    (pick P p q b).ν = μ := by
  cases b
  exacts [hp, hq]

theorem pick_idx (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx) (hi : #q.idx < μ) (b : Bool) :
    #(pick P p q b).idx < μ := by
  cases b
  exacts [(mk_congr e).trans_lt hi, hi]

theorem pick_proj (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx)
    (h : SameGaloisType p.toProj q.toProj e (Equiv.refl _)) (b : Bool) :
    SameGaloisType (pick P p q b).toProj q.toProj (pickE P p q e b) (Equiv.refl _) := by
  cases b
  exacts [h, SameGaloisType.refl _]

theorem pick_bit (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx) (b : Bool) {Y : C.Object μ hμ}
    (a : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ Y)) (ha : C.permitted (X := X) (Y := Y) a)
    (val : q.idx → Occurrence K S (C.asSystem hμ Y))
    (h : SameGaloisType (pick P p q b).toFull (asTuple a ha val) (pickE P p q e b) (Equiv.refl _)) :
    if b then SameGaloisType q.toFull (asTuple a ha val) (Equiv.refl _) (Equiv.refl _)
    else SameGaloisType p.toFull (asTuple a ha val) e (Equiv.refl _) := by
  cases b
  exacts [h, h]

section Branch

variable {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible} {N : C.Object l hl}
  {X : C.Object μ hμ}

/-- The binary branches of the orbit-counting argument: for each bit pattern, a chain of free
lifts of the prescribed full types, with all whole projected lists of the same type. -/
theorem branches_of (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (hP : P.Comparison)
    (hμl : μ ≤ l) (x0 : SystemArrow K S (C.asSystem hμ X) (C.asSystem hl N))
    (hx0 : C.permitted (X := X) (Y := N) x0)
    (p q : P.RetainedOver hμ X) (e : p.idx ≃ q.idx) (hp : p.ν = μ) (hq : q.ν = μ)
    (hi : #q.idx < μ) (hproj : SameGaloisType p.toProj q.toProj e (Equiv.refl _))
    (hapC : General.AmalgamationAt C hμ) (hapD : General.AmalgamationAt D (P.levels hμ))
    (htp : ∀ (Y Z : C.Object μ hμ) (f : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hμ Z))
      (hf : C.permitted (X := Y) (Y := Z) f) (p : P.RetainedOver hμ Y) (q : P.RetainedOver hμ Z)
      (e : p.idx ≃ q.idx), p.ν = μ → q.ν = μ → #p.idx < μ →
      General.IsTiedFreeMixed f p.toFull q.toFull e →
      General.IsTiedFreeMixed (P.arr Y Z f hf) p.toProj q.toProj e)
    (huniq : ∀ (L L' : TupleList D (P.levels hμ) (P.obj X)) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        SameGaloisType C.marksWhole C'.marksWhole (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _))
    {I : Type u} [LinearOrder I] [WellFoundedLT I] (hI : #(WithTop I) ≤ μ)
    (hsz : #(Σ _ : I, q.idx) < μ)
    (hS : ∀ η : I → Bool,
      SuccHyp P (fun i => pick P p q (η i)) (fun i => pickE P p q e (η i)) N) :
    ∃ (Y : (I → Bool) → C.Object μ hμ)
      (a : ∀ η, SystemArrow K S (C.asSystem _ X) (C.asSystem _ (Y η)))
      (ha : ∀ η, C.permitted X (Y η) (a η)) (marks : ∀ η, P.Retained (Y η) (I × q.idx)),
      (∀ η, D.DiagramEq (P.obj (Y η)) (P.obj (Y fun _ => false))
        (P.proj (marks η)) (P.proj (marks fun _ => false))) ∧
      ∀ η i, let t := asTuple (a η) (ha η) (fun k => P.full (marks η) (i,k))
        if η i then SameGaloisType q.toFull t (Equiv.refl _) (Equiv.refl _)
        else SameGaloisType p.toFull t e (Equiv.refl _) := by
  have hTi (η : I → Bool) (i : I) : (pick P p q (η i)).ν ≤ μ := (pick_nu P p q hp hq _).le
  have hTidx (η : I → Bool) (i : I) : #(pick P p q (η i)).idx < μ := pick_idx P p q e hi _
  have tm (η : I → Bool) (i : I) := type_mark P hC hμl hI x0 hx0 (hS η) hapC i (hTi η i)
    (lmap (s0_le P hC hμl hI x0 hx0 (hS η) ⊤)) (lmap_arrow (s0_le P hC hμl hI x0 hx0 (hS η) ⊤))
    (lmap_spec (s0_le P hC hμl hI x0 hx0 (hS η) ⊤))
  refine ⟨fun η => (c P hC hμl x0 hx0 (hS η) ⊤).1,
    fun η => lmap (s0_le P hC hμl hI x0 hx0 (hS η) ⊤),
    fun η => lmap_arrow (s0_le P hC hμl hI x0 hx0 (hS η) ⊤),
    fun η ik => mark P hC hμl hI x0 hx0 (hS η) ik.1 ⊤ (WithTop.coe_lt_top ik.1) ik.2, ?_, ?_⟩
  · intro η
    have hone (η : I → Bool) (i : I) :
        SameGaloisType ((projList P hC hμl hI x0 hx0 (hS η)).one i) q.toProj
          (Equiv.refl _) (Equiv.refl _) := by
      have h1 := sameGaloisType_toProj P hP (pick P p q (η i))
        ⟨μ, hμ, (c P hC hμl x0 hx0 (hS η) ⊤).1, lmap (s0_le P hC hμl hI x0 hx0 (hS η) ⊤),
          lmap_arrow (s0_le P hC hμl hI x0 hx0 (hS η) ⊤), q.idx,
          mark P hC hμl hI x0 hx0 (hS η) i ⊤ (WithTop.coe_lt_top i)⟩ _ _ (tm η i)
      exact infra_79s_trans_at hD hapD (pick_nu P p q hp hq _) le_rfl hq.le h1.symm
        (pick_proj P p q e hproj _)
    have U := huniq (projList P hC hμl hI x0 hx0 (hS η))
      (projList P hC hμl hI x0 hx0 (hS fun _ => false)) (OrderIso.refl I) (fun _ => Equiv.refl _)
      hsz (projChain P hC hμl hI x0 hx0 (hS η) hapC (hTi η) (hTidx η) hi htp)
      (projChain P hC hμl hI x0 hx0 (hS fun _ => false) hapC (hTi _) (hTidx _) hi htp)
      (fun i => infra_79s_trans_at hD hapD hq le_rfl le_rfl (hone η i) (hone _ i).symm)
    have d := infra_612s_dEq_of_sameGalois U
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S' (D.asSystem (P.levels hμ) (P.obj X))) hsz
      (by rw [mk_eq_zero]; exact zero_le.trans_lt hi)
    have d2 := WorkingScheme.diagramEq_precomp _ _ _ _
      (fun ik : I × q.idx => (Sum.inl ⟨ik.1, ik.2⟩ : (Σ _ : I, q.idx) ⊕ PEmpty.{u+1}))
      (by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
        simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl) d
    exact d2
  · intro η i
    refine pick_bit P p q e (η i) _ _ _ ?_
    exact tm η i

end Branch

end BrRec

open BrRec in
/-- **Proposition 9.1, injectivity at the base level.** -/
theorem reflects_sameLevel [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ U, EligibleSubclass T5 U ∧ ∀ μ ∈ U, P.ReflectsTypesAt μ := by
  classical
  have hT5D : EligibleSubclass D.eligible T5 := ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨tail⟩ := infra_72_testing_tail C hC T5 hT5
  obtain ⟨pd⟩ := hC.presentations.exists_data
  obtain ⟨A1, h1, succ⟩ := succHyp_exists P hC T5 hT5
  obtain ⟨A2, h2, apC⟩ := infra_79s_amalgam_subclass C hC T5 hT5
  obtain ⟨A3, h3, apD⟩ := infra_79s_amalgam_subclass D hD T5 hT5D
  obtain ⟨A4, h4, tp⟩ := P.tiedFree_toProj hC hP T5 hT5
  obtain ⟨A5, h5, uq⟩ := infra_713s_witness_unique_bounded D hD T5 hT5D
  have h0 := tail.subclass.inter (h1.inter (h2.inter (h3.inter (h4.inter h5))))
  have hT := h0.tail (Order.succ #(Σ v, pd.fs.Lab v))
  refine ⟨_, (infra_11_10_strong_part hT).trans hT, ?_⟩
  rintro μ ⟨⟨⟨mt, m1, m2, m3, m4, m5⟩, hlab⟩, hsl⟩ hμ X p q e hp hq hi hproj
  obtain ⟨l, hlμ, ml⟩ := h0.2.1 (Order.succ μ)
  have hμl : μ < l := (Order.lt_succ μ).trans_le hlμ
  have hl : l ∈ C.eligible := hT5.1 (h0.1 ml)
  obtain ⟨N, x0, hx0⟩ := C.liftBase hC hμ hl hμl X
  refine P.sameLevel_of_binaryBranches hC hP tail pd mt hsl (Order.succ_le_iff.mp hlab)
    p q e hp hq hi ?_
  intro χ hχ hqχ h2χ I
  have hχμ : χ < μ := (cantor χ).trans h2χ
  have hIχ : #I = χ := mk_ord_toType χ
  have hI : #(WithTop I) ≤ μ := by
    change #(Option I) ≤ μ
    rw [mk_option, hIχ, add_one_of_aleph0_le hχ]
    exact hχμ.le
  have hsz : #(Σ _ : I, q.idx) < μ := by
    rw [mk_congr (Equiv.sigmaEquivProd I q.idx), mk_prod, lift_id, lift_id, hIχ]
    exact mul_lt_of_lt (hχ.trans hχμ.le) hχμ hi
  exact branches_of P hC hD hP hμl.le x0 hx0 p q e hp hq hi hproj (apC μ m2 hμ)
    (apD μ m3 (P.levels hμ))
    (fun Y Z f hf p' q' e' => tp μ m4 hμ hμ le_rfl Y Z f hf p' q' e')
    (uq μ m5 (P.levels hμ) (P.obj X)) hI hsz
    (fun η => succ μ l m1 ml.2.1 hμl hμ hl N X (fun i => pick P p q (η i))
      (fun i => pickE P p q e (η i)) (fun i => pick_nu P p q hp hq _)
      (fun i => pick_idx P p q e hi _))

end
end AEC.SchemeProjection
