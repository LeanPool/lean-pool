/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProj
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sUnique
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: A tied-free lift of the whole type is determined by its finite projections (witnessed
  uniqueness at the receiving base).
- excerpt: aec.tex 3075 "Applying witnessed uniqueness at the receiving base proves the first
  assertion"
- note: piece of `infra_713s_lift`. Any-scheme port of `infra_713_lift_det_permitted`
  (`AEC/Section7/Theorem713.lean`): the coordinates of `q` and of `q'` form lists over `B` indexed
  like `L`; the first is product-independent by `infra_713s_lift_proj`, the second by
  `infra_713s_pi_core` (its finite projections have the types of those of `q`, hence are tied free
  lifts too, `infra_79s_tiedFreeMixed_right_congr`); Theorem 7.13(1a) at `B`
  (`infra_713s_unique`, "witnessed uniqueness at the receiving base") gives equal whole types.
  Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A tied-free lift of the whole type is determined by its finite projections (witnessed
  uniqueness at the receiving base). -/
theorem infra_713s_lift_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          ∀ (q' : TupleOver K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core W hW T5 hT5
  obtain ⟨T3, h3, Hlp⟩ := infra_713s_lift_proj W hW T5 hT5
  obtain ⟨T4, h4, Huq⟩ := infra_713s_unique W hW T5 hT5 Cl
  refine ⟨((T1 ∩ T2) ∩ T3) ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro μ ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ hμ X L _ _ _ hPI hS B f hf q eq hq hqν q' eq' hq'ν hfin
  have hpi := Hlp μ m3 hμ X L hPI hS B f hf q eq hq hqν
  have h0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- tied free projections of `q'`
  have hT' : ∀ {ι : Type u} [Finite ι] (ρ : ι → L.whole.idx), Function.Injective ρ →
      General.IsTiedFree f (L.whole.reindex ρ) (q'.reindex (fun j => eq' (eq (ρ j))))
        (Equiv.refl ι) := by
    intro ι _ ρ hρ
    have h1 := Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν hq ρ hρ
    have h2 := hfin ι (fun j => eq (ρ j)) (eq.injective.comp hρ)
    have hlt : #(L.whole.reindex ρ).idx < μ := (Cardinal.lt_aleph0_of_finite ι).trans_le h0
    have hM : General.IsTiedFreeMixed f (L.whole.reindex ρ) (q.reindex (fun j => eq (ρ j)))
        (Equiv.refl ι) := h1
    exact infra_79s_tiedFreeMixed_right_congr (q := L.whole.reindex ρ)
      (qB := q.reindex (fun j => eq (ρ j))) (qB' := q'.reindex (fun j => eq' (eq (ρ j)))) f
      (Equiv.refl ι) (Equiv.refl ι) hM h2 hlt (le_of_eq hqν.symm) (le_of_eq hq'ν.symm)
  obtain ⟨ν1, hν1, host1, incl1, hincl1, idx1, val1⟩ := q
  obtain ⟨ν2, hν2, host2, incl2, hincl2, idx2, val2⟩ := q'
  dsimp only at hqν hq'ν
  subst ν1 ν2
  let LB : TupleList W hμ B :=
    { δ := L.δ, host := host1, incl := incl1, incl_arrow := hincl1, indexAt := L.indexAt,
      val := fun i a => val1 (eq ⟨i, a⟩) }
  let LB' : TupleList W hμ B :=
    { δ := L.δ, host := host2, incl := incl2, incl_arrow := hincl2, indexAt := L.indexAt,
      val := fun i a => val2 (eq' (eq ⟨i, a⟩)) }
  let _ : LinearOrder LB.δ := inferInstanceAs (LinearOrder L.δ)
  have _ : WellFoundedLT LB.δ := inferInstanceAs (WellFoundedLT L.δ)
  have _ : LB.FiniteEach := ⟨fun i => L.finite_each i⟩
  have _ : LB'.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPIB : General.ProductIndependentTied LB := fun n ix hinj => hpi n ix hinj
  have hPIB' : General.ProductIndependentTied LB' := by
    intro n ix hinj
    have _ : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
    exact ⟨LB'.subConcat n ix, _,
      Hpi μ m2 hμ X L hPI B f hf n ix hinj (fun s => LB'.one (ix s))
        (fun s => Equiv.refl _) (fun s => rfl)
        (fun s => hT' (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i))
          sigma_mk_injective)
        (LB'.subConcat n ix) (Equiv.refl _) rfl (hT' _ (infra_713s_sel_injective ix hinj)),
      infra_713s_sg_congr (SameGaloisType.refl _) (Equiv.ext fun t => rfl) rfl⟩
  have hm : ∀ i, SameGaloisType (LB.one i) (LB'.one ((Equiv.refl L.δ) i)) (Equiv.refl _)
      (Equiv.refl _) := fun i => have _ := L.finite_each i
    hfin (L.indexAt i) (fun a => eq ⟨i, a⟩) (eq.injective.comp sigma_mk_injective)
  have H := Huq μ m4 hμ B LB hPIB hS LB' (Equiv.refl _) (fun i => Equiv.refl _) hPIB' hm
  have H' := infra_713s_sg_congr H (f' := Equiv.refl _) (Equiv.ext fun t => rfl) rfl
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := H'
  refine ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, fun k => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = eq' (eq i) := ⟨eq.symm (eq'.symm k), by simp⟩
  have hk : eq'.symm (eq' (eq i)) = eq i := eq'.symm_apply_apply _
  rw [hk]
  exact hv i

end
end AEC
