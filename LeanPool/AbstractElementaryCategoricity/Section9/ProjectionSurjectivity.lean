/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Projection
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftBase

/-! # Projection surjectivity -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- If a section contains every occurrence of `B` in retained vertices, its projection
receives the arrow from `B`, over the original projected base. -/
theorem sectionContaining {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible}
    {hl : l ∈ C.eligible} (hC : IsWorkingPackage C) (hμl : μ ≤ l)
    {X : C.Object μ hμ} {L : C.Object l hl} {B : D.Object μ (P.levels hμ)}
    (i : SystemArrow K S (C.asSystem _ X) (C.asSystem _ L)) (hi : C.permitted X L i)
    (b : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ B))
    (k : SystemArrow K S' (D.asSystem _ B) (D.asSystem _ (P.obj L)))
      (hk : D.permitted B (P.obj L) k)
    (hbk : b.comp k = P.arr X L i hi) :
    ∃ (Y : C.Object μ hμ) (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
      (hf : C.permitted X Y f) (j : SystemArrow K S' (D.asSystem _ B) (D.asSystem _ (P.obj Y))),
      D.permitted B (P.obj Y) j ∧ b.comp j = P.arr X Y f hf := by
  let xs := P.unproj (X := L) k.mapOcc
  obtain ⟨Y, s, f, ys, hs, hf, hfs, hys⟩ :=
    infra_79s_tuple_section hC L i hi (P.full xs) hμl (General.cardOcc B)
  let s' := P.arr Y L s hs
  have hs' := P.arr_permitted Y L s hs
  obtain ⟨j, hj, hjs⟩ := infra_79s_factorImage k s' hk hs' (by
    rintro ⟨v, x⟩
    have he := hys ⟨v, x⟩
    rcases hy : ys ⟨v, x⟩ with ⟨w, y⟩
    rw [hy] at he
    change (⟨w, s.onVertex w y⟩ : Occurrence K S _) =
      ⟨P.vmap v, (P.iso L v).symm (k.onVertex v x)⟩ at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    refine ⟨⟨v, P.iso Y v y⟩, ?_⟩
    change (⟨v, k.onVertex v x⟩ : Occurrence K S' _) = ⟨v, (P.arr Y L s hs).onVertex v _⟩
    rw [P.arr_comm, eq_of_heq he, Language.Equiv.apply_symm_apply])
  refine ⟨Y, f, hf, j, hj, SystemArrow.ext (fun v => ?_)⟩
  ext x
  apply (s'.onVertex v).injective
  have he : (b.comp j).comp s' = (P.arr X Y f hf).comp s' := by
    rw [SystemArrow.comp_assoc, hjs, hbk]
    subst i
    exact P.arr_comp X Y L f s hf hs
  exact DFunLike.congr_fun (congrArg (fun z => z.onVertex v) he) x

/-- Bounded projected types have same-level retained representatives. Corollary 6.7
performs the compact placement in a larger object. Cutting down there in `C` keeps the
whole small `D`-section, not just the requested entries. A second use of 6.7 returns the
projection of that section to a host of the original type, fixing the section pointwise. -/
theorem surjectiveOnTypes [CategoricalUnbounded K] (hC : IsWorkingPackage C)
    (hD : IsWorkingPackage D) (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ C.eligible) (X : C.Object μ hμ)
      (q : TupleOver K S' D (P.levels hμ) (P.obj X)), #q.idx < μ →
      ∃ (p : P.RetainedOver hμ X) (e : p.idx ≃ q.idx), p.ν = μ ∧
        SameGaloisType p.toProj q e (Equiv.refl _) := by
  classical
  have hT5D : EligibleSubclass D.eligible T5 := ⟨fun _ h => P.levels (hT5.1 h), hT5.2⟩
  obtain ⟨T, hT, extend⟩ := infra_67s_realize_larger D hD T5 hT5D
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X q hq
  obtain ⟨l, hlbig, hlT⟩ := hT.2.1 (Order.succ (max μ q.ν))
  have hbig := (Order.lt_succ (max μ q.ν)).trans_le hlbig
  have hμl := (le_max_left μ q.ν).trans_lt hbig
  have hl := hT5.1 (hT.1 hlT)
  obtain ⟨L, i, hi⟩ := C.liftBase hC hμ hl hμl X
  obtain ⟨Q, g, hg⟩ := D.liftBase hD q.hν (P.levels hl) ((le_max_right μ q.ν).trans_lt hbig) q.host
  obtain ⟨B, t, b, z, ht, hb, hbt, hz⟩ := infra_79s_tuple_section hD Q (q.incl.comp g)
    (D.comp _ _ q.incl_arrow hg) (fun a => g.mapOcc (q.val a)) hμl.le hq.le
  obtain ⟨k, hk, hbk⟩ := extend μ l hμT hlT _ _ hμl _ B (P.obj L) b (P.arr X L i hi)
    hb (P.arr_permitted X L i hi)
  obtain ⟨Y, f, hf, j, hj, hbj⟩ := P.sectionContaining hC hμl.le i hi b k hk hbk
  obtain ⟨a, ha, hja⟩ := extend μ l hμT hlT _ _ hμl B (P.obj Y) Q j t hj ht
  let val := fun n => j.mapOcc (z n)
  let p : P.RetainedOver hμ X := ⟨μ, hμ, Y, f, hf, q.idx, P.unproj val⟩
  refine ⟨p, Equiv.refl _, rfl, l, P.levels hl, Q, a, g, ha, hg, ?_, ?_⟩
  · intro v
    have he : (P.arr X Y f hf).comp a = q.incl.comp g := by
      rw [← hbj, SystemArrow.comp_assoc, hja, hbt]
    exact congrArg (fun F => F.onVertex v) he
  · intro n
    change a.mapOcc (P.proj (P.unproj val) n) = g.mapOcc (q.val n)
    rw [P.proj_unproj]
    change (j.comp a).mapOcc (z n) = _
    rw [hja, hz]

end AEC.SchemeProjection

end
