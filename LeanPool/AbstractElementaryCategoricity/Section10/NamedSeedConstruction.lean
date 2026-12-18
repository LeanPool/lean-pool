/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.NamedChainSeed
public import LeanPool.AbstractElementaryCategoricity.Section10.NamedMajority
public import LeanPool.AbstractElementaryCategoricity.Section9.NamedZero

/-! # Named seed construction -/

@[expose] public section

namespace AEC.NamedChain

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}

/-- Construct the named zero stage before choosing a common level. A matching pair
supplies its own target for primeness, via the named isomorphism onto its base. -/
theorem exists_seed (L : Levels D) (d : Descriptor D L.κ) (hd : Anchored L d)
    (hD0 : D.LamClosed) : Nonempty (Seed L d) := by
  obtain ⟨F, hw, fixed⟩ := exists_template L d
  let C : NamedMajority.Frame K :=
    ⟨L.κ, L.hκ.mem_eligible, d.G, d.S ⊕ D.M0.carrier, d.names, L.T, L.eligible,
      names_lt L d, L.tail, L.closed, F⟩
  let ix : d.S → C.η := Sum.inl
  have supply : C.Supply D L.τ ix := by
    intro μ hμ X
    obtain ⟨N, g, b, hm, hc, hg, ha, hp⟩ := (provides (F := F) X hd).exists_realization
    exact ⟨N, g, b, hm, hc.trans X.base.card, hg, ha, hp⟩
  have unique : C.Unique D L.τ ix := by
    intro μ hμ X N₁ N₂ g₁ g₂ b₁ b₂ hm₁ hm₂ hc₁ hc₂ hg₁ hg₂ hp₁ hp₂
    obtain ⟨N, j₁, j₂, hm, hj₁, hj₂, hc, hb, hx⟩ := (provides (F := F) X hd).amalgam
      N₁ N₂ g₁ g₂ b₁ b₂ hm₁ hm₂ (hc₁.trans X.base.card.symm) (hc₂.trans X.base.card.symm)
      hg₁ hg₂ hp₁ hp₂
    exact ⟨N, j₁, j₂, hm, hj₁, hj₂, hc.trans X.base.card, hb, hx⟩
  let R := C.build hw hD0 L.above.le supply unique
  let DD := marks L d F
  have copyMap {μ : Cardinal.{u}} {hμ : μ ∈ L.T} (X Y : (W L d F).Object μ hμ)
      (g : SystemArrow K oneVertexShape X.base.system Y.base.system)
      (hg : (W L d F).permitted X Y g) :
      (g.onVertex PUnit.unit).comp (copy (F := F) X) = copy (F := F) Y := by
    ext m
    change g.onVertex PUnit.unit (copy (F := F) X m) = copy (F := F) Y m
    rw [copy_eq, copy_eq]
    exact congrArg Y.base.val (hg.2 (.inr m)).symm
  refine ⟨{
    W := C.W, r := R.p, C := NamedZero.cube DD, p := NamedZero.prescription R.p
    marked := NamedZero.isMarked DD hw (object_nonempty (F := F))
      (fun μ h => (L.closed μ h).mem_eligible.1.working) (arrows L d F) (iso L d F)
      ⟨Set.Subset.rfl, L.eligible.2⟩ fixed
    iter := NamedZero.iterated DD R.p R.tied
    nameLabel := Sum.inr, copy := fun {_ hμ} X => copy (F := F) (hμ := hμ) X
    copy_strong := fun {_ hμ} X => copy_strong (F := F) (hμ := hμ) X
    copy_mark := fun {_ hμ} X m =>
      ⟨Sum.inr m, rfl, congrArg (Sigma.mk _) (copy_eq (F := F) (hμ := hμ) X m).symm⟩
    copy_arrow := fun {_ hμ} X Y g hg => copyMap (hμ := hμ) X Y (ZeroCube.dropArr g) hg
    singleton := R.one, newEntry := R.fresh, target := ?_ }⟩
  intro A B f a matchA hf hc hP μ hμ hA hB X
  obtain ⟨e, he, hp⟩ := match_iso (F := F) (hμ := hμ) matchA hA X
  let k := f.comp e.toEmbedding
  have hk : K.Strong k := K.strong_trans _ _ (strong_of_equiv K e X.base.mem) hf
  have hBmem := K.strong_mem_cod _ B.copy_strong
  let t := C.tuple hμ X B.M hBmem hB k hk a
  let ix' : (R.p.assign hμ X).idx ≃ t.idx :=
    (R.p.arity hμ X).trans ((finCongr R.one).trans Equiv.ulift.symm)
  have ht : SameGaloisType (R.p.assign hμ X) t ix' (Equiv.refl _) :=
    R.compare μ hμ X B.M hBmem hB k hk a hp
  have hr : SameGaloisType (R.p.assign hμ X) (t.reindex ix') (Equiv.refl _) (Equiv.refl _) :=
    ht.symm.unswap_refl.symm
  let v := NamedZero.liftTuple (t.reindex ix')
  refine ⟨v.host, v.incl, v.incl_arrow, v.val, NamedZero.lift_same hr, ?_⟩
  intro y hy
  let w := SMObject.ofModelEquiv B.M hBmem hB
  have mapCopy := copyMap (hμ := hμ) X t.host t.incl t.incl_arrow
  have hcopy : w.symm.toEmbedding.comp (copy (F := F) (hμ := hμ) t.host) = B.copy := by
    ext m
    have h₁ := DFunLike.congr_fun mapCopy m
    change w (f (e (copy (F := F) (hμ := hμ) X m))) = copy (F := F) (hμ := hμ) t.host m at h₁
    change w.symm (copy (F := F) (hμ := hμ) t.host m) = _
    rw [← h₁, Language.Equiv.symm_apply_apply]
    exact (congrArg f (DFunLike.congr_fun he m)).trans (DFunLike.congr_fun hc m)
  have hyB := inPointSet_map D w.symm.toEmbedding (strong_of_equiv K w.symm t.host.base.mem)
    hcopy hy
  obtain ⟨x, _, hx⟩ := (hP _).mp hyB
  refine ⟨e.symm x, w.symm.injective ?_⟩
  change w.symm (w (f (e (e.symm x)))) = w.symm y
  rwa [Language.Equiv.symm_apply_apply, Language.Equiv.apply_symm_apply]

end AEC.NamedChain
