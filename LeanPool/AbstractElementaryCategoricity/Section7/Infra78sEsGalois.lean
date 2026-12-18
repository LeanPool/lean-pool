/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sToLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sAmalgamAtMu

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed's mark realizes p — a tuple over `X` hosted at the larger level `κ` whose bounded
  diagrams over `X` are those of `p` has the Galois type of `p`
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p." and 2710 (Theorem 6.10) "There is a
  specified actual type p_B over B, called its free lift, extending p."
- proof: a level-`λ` copy of the tuple (Definition 5.2(2), mixed downward closure,
  `infra_713s_level_copy`) has the bounded diagrams of `p`, hence its type (the testing theorem,
  `infra_72_differing_test`, aec.tex 2643); the witness of that identification is compressed to
  level `λ` (`infra_79s_compress`) and amalgamated with the large host over the copy at `κ`
  (Corollary 6.7 placement, `infra_67s_amalgam_at_mu`).
- note: piece of `infra_78s_en_seed`. Interpretation (not a repair): "a realization b of the free
  lift of p" is read as `tp(b/X) = p` (the free lift extends p) with `b` hosted at level κ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Cross-level realization.** At levels `λ < κ` of an eligible subclass, a tuple `r` over a
level-`λ` object `X`, hosted at level `κ`, whose diagrams over queries of size `< λ` agree with
those of `p` (hosted at `λ`), has the Galois type of `p`. -/
theorem infra_78s_es_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) {X : W.Object μ hμ}
        (p r : TupleOver K S W hμ X) (e : p.idx ≃ r.idx), p.ν = μ → r.ν = κ → #p.idx < μ →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ X)), #β < μ →
          W.DiagramEq (X := p.host) (Y := r.host) (typeJoint (p := p) Z)
            (alignJoint e.symm (typeJoint (p := r) Z))) →
        SameGaloisType p r e (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Ham⟩ := infra_67s_amalgam_at_mu W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro μ κ ⟨hμT, hμ1⟩ ⟨hκT, hκ1⟩ hμκ hμ X p r e hpν hrν hidx hD
  have hμinf := W.eligible_infinite μ hμ
  have hridx : #r.idx < μ := (Cardinal.mk_congr e).symm.trans_lt hidx
  -- a level-`λ` copy `t'` of `r`, with an arrow back to the host of `r`
  obtain ⟨t', e', rr, ht'ν, hrr, hR⟩ := infra_713s_level_copy hW r hridx.le
  -- the testing theorem at `λ`: `p` and the copy have the same type
  have hS1 : SameGaloisType p t' e e' := by
    by_contra hne
    obtain ⟨β, Z, hβ, hnot⟩ :=
      infra_72_differing_test hW tail hμT p t' e e' hpν ht'ν hridx hne
    have hβμ : #β < μ := hβ.trans_lt
      ((tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hridx (tail.mem hμT).2.1))
    have hs : #(r.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hμinf hridx hβμ
    apply hnot
    -- `p` against `r`
    have d1 : W.DiagramEq (X := p.host) (Y := r.host) (alignJoint e (typeJoint (p := p) Z))
        (typeJoint (p := r) Z) := by
      refine infra_79s_dEq_transport (hD Z hβμ) (Equiv.sumCongr e.symm (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · change r.val k = r.val (e.symm.symm (e.symm k))
          rw [Equiv.symm_symm, Equiv.apply_symm_apply]
        · rfl
    -- the copy against `r`, along `rr`
    have d2 := W.diagram_preserved t'.host r.host rr hrr (alignJoint e' (typeJoint (p := t') Z))
      (infra_79s_lt_host t' (alignJoint e' (typeJoint (p := t') Z)) hs)
      (infra_79s_lt_host r (typeJoint (p := r) Z) hs)
    have d2' : W.DiagramEq (X := t'.host) (Y := r.host) (alignJoint e' (typeJoint (p := t') Z))
        (typeJoint (p := r) Z) := by
      refine infra_79s_dEq_transport d2 (Equiv.refl _) (fun _ => rfl) ?_
      rintro (k | x)
      · change r.val k = rr.mapOcc (t'.val (e'.symm k))
        rw [← hR.2 (e'.symm k), Equiv.apply_symm_apply]
      · change (⟨(Z x).1, r.incl.onVertex (Z x).1 (Z x).2⟩ : Occurrence K S _) =
          ⟨(Z x).1, rr.onVertex (Z x).1 (t'.incl.onVertex (Z x).1 (Z x).2)⟩
        rw [hR.1]
    exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')
  -- compress the witness to level `λ` and amalgamate with the host of `r` over the copy
  obtain ⟨ρ, hρ, H, f1, f2, hf1, hf2, hc, hv⟩ := hS1
  obtain ⟨D, j, f', g', hf', hg', hfj, hgj⟩ :=
    infra_79s_compress hW f1 f2 hf1 hf2 (by rw [hpν, ht'ν])
  subst hfj hgj
  have ht'T : t'.ν ∈ T1 := by rw [ht'ν]; exact hμ1
  have hrT : r.ν ∈ T1 := by rw [hrν]; exact hκ1
  obtain ⟨Z, k, c, hk, hc', hcomm⟩ :=
    Ham t'.ν r.ν ht'T hrT t'.hν r.hν (by rw [ht'ν, hrν]; exact hμκ) t'.host D r.host g' rr hg' hrr
  refine ⟨r.ν, r.hν, Z, f'.comp k, c, W.comp _ _ hf' hk, hc', ?_, ?_⟩
  · intro v
    ext x
    have e1 : (j.onVertex v) (f'.onVertex v (p.incl.onVertex v x)) =
        (j.onVertex v) (g'.onVertex v (t'.incl.onVertex v x)) := DFunLike.congr_fun (hc v) x
    have e3 : k.onVertex v (g'.onVertex v (t'.incl.onVertex v x)) =
        c.onVertex v (rr.onVertex v (t'.incl.onVertex v x)) :=
      DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hcomm) (t'.incl.onVertex v x)
    change k.onVertex v (f'.onVertex v (p.incl.onVertex v x)) = c.onVertex v (r.incl.onVertex v x)
    rw [(j.onVertex v).injective e1, e3, hR.1]
  · intro t
    have v1 : j.mapOcc (f'.mapOcc (p.val (e.symm t))) = j.mapOcc (g'.mapOcc (t'.val (e'.symm t))) :=
      hv t
    have v3 : k.mapOcc (g'.mapOcc (t'.val (e'.symm t))) =
      c.mapOcc (rr.mapOcc (t'.val (e'.symm t))) :=
      congrArg (fun z => z.mapOcc (t'.val (e'.symm t))) hcomm
    have v4 : rr.mapOcc (t'.val (e'.symm t)) = r.val t := by
      rw [← hR.2 (e'.symm t), Equiv.apply_symm_apply]
    change k.mapOcc (f'.mapOcc (p.val (e.symm t))) = c.mapOcc (r.val t)
    rw [j.mapOcc_injective v1, v3, v4]

end
end AEC
