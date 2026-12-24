/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sLocal

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:788-791
- step: Proposition 6.13 at the limit of an ω-witnessing chain: a finite tuple over the top stage
  V_ω is tied free from some stage V_n.
- excerpt: aec.tex 4476 "The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω
  makes the actual type tp(d/V_ω; U) free from some V_n."
- note: proved (Dec 15): the stages C.stage (eω.symm n) form a General.SameLevelChain of length ω
  with union C.stage ⊤ (the top stage is no successor in WithTop L.δ, so continuity covers it), and
  infra_613s_local applies since a finite tuple has |p| < ℵ₀ = cof ω. REPAIR OF STUB DECOMPOSITION:
  split of `infra_11_12_fb_product` along aec.tex 4470-4478. The stages of a witnessing chain
  indexed by ω form a same-level chain whose union is the top stage (continuity of Definition
  7.10), and `infra_613s_local` applies.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Proposition 6.13 on the stages of a witnessing chain for an ω-list (aec.tex 4476). -/
theorem infra_11_12_fb_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (L : TupleList W hμ X)
        [LinearOrder L.δ] (_eω : L.δ ≃o ℕ) (C : General.TiedListWitnessingChain L)
        (p : TupleOver K S W hμ (C.stage ⊤)), p.ν = μ → Finite p.idx →
        ∃ i : L.δ, General.IsTiedFree (C.step (le_top : (i : WithTop L.δ) ≤ ⊤))
          (p.restrict (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow le_top)) p
          (Equiv.refl _) := by
  obtain ⟨T, hT, H⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ eω C p hpν hfin
  classical
  have hn : ∀ i : Ordinal.{u}, i < Ordinal.omega0 → ∃ n : ℕ, i = n :=
    fun i hi => Ordinal.lt_omega0.1 hi
  let toN : (i : Ordinal.{u}) → i < Ordinal.omega0 → ℕ := fun i hi => Classical.choose (hn i hi)
  have toN_spec : ∀ i hi, i = (toN i hi : Ordinal.{u}) := fun i hi =>
    Classical.choose_spec (hn i hi)
  let st : (i : Ordinal.{u}) → i < Ordinal.omega0 → WithTop L.δ :=
    fun i hi => ((eω.symm (toN i hi) : L.δ) : WithTop L.δ)
  have st_mono : ∀ {i j : Ordinal.{u}} (hi : i < Ordinal.omega0) (hj : j < Ordinal.omega0),
      i ≤ j → st i hi ≤ st j hj := by
    intro i j hi hj hij
    have h : toN i hi ≤ toN j hj := by
      have h' := hij
      rw [toN_spec i hi, toN_spec j hj] at h'
      exact_mod_cast h'
    exact WithTop.coe_le_coe.2 (eω.symm.monotone h)
  have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < Ordinal.omega0 := fun n => Ordinal.lt_omega0.2 ⟨n, rfl⟩
  -- the top stage is the union of the stages below it (continuity of Definition 7.10)
  have hjoint : ∀ x : Occurrence K S (W.asSystem hμ (C.stage ⊤)),
      ∃ (i : Ordinal.{u}) (hi : i < Ordinal.omega0)
        (y : Occurrence K S (W.asSystem hμ (C.stage (st i hi)))),
        (C.step (le_top : st i hi ≤ ⊤)).mapOcc y = x := by
    rintro ⟨v, x⟩
    have hnc : ∀ i : WithTop L.δ, ¬ i ⋖ ⊤ := by
      intro i hi
      induction i using WithTop.recTopCoe with
      | top => exact lt_irrefl _ hi.lt
      | coe a =>
        have h1 : (a : WithTop L.δ) < ((eω.symm (eω a + 1) : L.δ) : WithTop L.δ) := by
          refine WithTop.coe_lt_coe.2 ?_
          rw [← eω.lt_iff_lt, OrderIso.apply_symm_apply]
          exact Nat.lt_succ_self _
        exact hi.2 h1 (WithTop.coe_lt_top _)
    have hne : ∃ i : WithTop L.δ, i < ⊤ := ⟨((eω.symm 0 : L.δ) : WithTop L.δ), WithTop.coe_lt_top _⟩
    obtain ⟨i, hi, y, hy⟩ := C.continuous ⊤ hnc hne v x
    induction i using WithTop.recTopCoe with
    | top => exact absurd hi (lt_irrefl _)
    | coe a =>
      refine ⟨(eω a : Ordinal.{u}), hnat _, ?_⟩
      have hle : (a : WithTop L.δ) ≤ st (eω a) (hnat _) := by
        have h := toN_spec (eω a : Ordinal.{u}) (hnat _)
        have h' : toN (eω a) (hnat _) = eω a := by exact_mod_cast h.symm
        refine WithTop.coe_le_coe.2 (le_of_eq ?_)
        rw [h', OrderIso.symm_apply_apply]
      refine ⟨⟨v, (C.step hle).onVertex v y⟩, ?_⟩
      have hc := DFunLike.congr_fun (C.step_comp hle (le_top : st (eω a) (hnat _) ≤ ⊤) v) y
      simp only [Language.Embedding.comp_apply] at hc
      change (⟨v, (C.step (le_top : st (eω a) (hnat _) ≤ ⊤)).onVertex v
        ((C.step hle).onVertex v y)⟩ : Occurrence K S (W.asSystem hμ (C.stage ⊤))) = ⟨v, x⟩
      rw [hc, hy]
  let Ch : General.SameLevelChain W hμ :=
    { δ := Ordinal.omega0
      hlim := ⟨Ordinal.omega0_pos, Ordinal.isSuccLimit_omega0⟩
      obj := fun i hi => C.stage (st i hi)
      le := fun hi hj hij => C.step (st_mono hi hj hij)
      le_arrow := fun hi hj hij => C.step_arrow _
      le_comp := fun hi hj hk hij hjk => SystemArrow.ext fun v => C.step_comp _ _ v
      unionObj := C.stage ⊤
      toUnion := fun i hi => C.step (le_top : st i hi ≤ ⊤)
      toUnion_arrow := fun i hi => C.step_arrow _
      toUnion_comp := fun hi hj hij => SystemArrow.ext fun v => C.step_comp _ _ v
      joint := hjoint }
  have hfinlt : #p.idx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hcof : #p.idx < Ch.δ.cof := by
    change #p.idx < (Ordinal.omega0).cof
    rw [Ordinal.cof_omega0]; exact hfinlt
  obtain ⟨i, hi, hfree⟩ := H μ hμT hμ Ch p hpν (hfinlt.trans_le (W.eligible_infinite μ hμ)) hcof
  exact ⟨eω.symm (toN i hi), hfree⟩

end
end AEC
