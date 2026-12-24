/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sLiftProj
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sTypeAmalgam
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the successor step of the common objects `N_i`
- excerpt: aec.tex 3058 "At a successor, take the free lift over N_i of the next common marginal
  type over A, with realization c. Its restriction to either image of M_i^r is the prescribed type
  of b, by transitivity. Amalgamate the next stage M_{i+1}^0 with this realization over its old
  stage, identifying b_i^0 with c. Then amalgamate M_{i+1}^1 in the same way, identifying its mark
  with the same c. The first amalgamation preserves the type of c over the other old-stage image,
  so the second identification is legitimate. Retain the old common object throughout."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_succ`.
  Old stages `M`, `M'` sit compatibly over `A` in `N`; the next marks `q`, `q'` are tied free
  from marginals of the same type. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Restriction of tied freeness (any scheme).** If `q` over `B` is tied free along
`X → A → B` from `p`, its restriction to `A` is tied free along `X → A` from `p`
(port of `infra_712u_tiedFree_restrict`): a move along `g` pushes along the arrow `f` to a move
along `g ≫ f` (`diagram_preserved`). -/
theorem infra_713s_wu_tiedFree_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ X) (hidx : #p.idx < μ)
    (q : TupleOver K S W hμ B) (eB : p.idx ≃ q.idx)
    (h : General.IsTiedFree (SystemArrow.comp g f) p q eB) :
    General.IsTiedFree g p (q.restrict f hf) eB := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hsum : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hμ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra73IsMove (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hμ A))) Z
    have h2 := W.diagram_preserved A B f hf ys hsum hsum
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

/-- **Lemma 7.12(2), successor of the common objects (arbitrary scheme).** -/
theorem infra_713s_wu_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A M M' N : W.Object μ hμ}
        (a : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M))
        (a' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M'))
        (g : SystemArrow K S (W.asSystem hμ M) (W.asSystem hμ N))
        (g' : SystemArrow K S (W.asSystem hμ M') (W.asSystem hμ N))
        (ha : W.permitted (X := A) (Y := M) a) (ha' : W.permitted (X := A) (Y := M') a')
        (_hg : W.permitted (X := M) (Y := N) g) (_hg' : W.permitted (X := M') (Y := N) g'),
        SystemArrow.comp a g = SystemArrow.comp a' g' →
        ∀ (q : TupleOver K S W hμ M) (q' : TupleOver K S W hμ M'),
          q.ν = μ → q'.ν = μ → #q.idx < μ →
          General.IsTiedFree a (q.restrict a ha) q (Equiv.refl _) →
          General.IsTiedFree a' (q'.restrict a' ha') q' (Equiv.refl _) →
          ∀ e : q'.idx ≃ q.idx,
          SameGaloisType (q'.restrict a' ha') (q.restrict a ha) e (Equiv.refl _) →
          ∃ (N₁ : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ N₁))
            (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ N₁))
            (k' : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ N₁)),
            W.permitted (X := N) (Y := N₁) h ∧ W.permitted (X := q.host) (Y := N₁) k ∧
            W.permitted (X := q'.host) (Y := N₁) k' ∧
            SystemArrow.comp q.incl k = SystemArrow.comp g h ∧
            SystemArrow.comp q'.incl k' = SystemArrow.comp g' h ∧
            ∀ x : q.idx, k.mapOcc (q.val x) = k'.mapOcc (q'.val (e.symm x)) := by
  classical
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tu, hu, Hun⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨Ta, ha5, Ham⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨Te ∩ Tu ∩ Ta, (he.inter hu).inter ha5, ?_⟩
  rintro μ ⟨⟨me, mu⟩, ma⟩ hμ A M M' N a a' g g' ha ha' hg hg' hcomm q q' hqν hqν' hidx hq hq'
    e hS
  have hap := Ham μ ma hμ
  have hidx' : #q'.idx < μ := (Cardinal.mk_congr e).trans_lt hidx
  -- the free lift `c` of the common marginal over `N` (Theorem 6.10, aec.tex 3058)
  obtain ⟨r, er, hrν, -, hrM⟩ := Hex μ μ me me hμ hμ le_rfl (SystemArrow.comp a g)
    (W.comp a g ha hg) (q.restrict a ha) hqν hidx
  rcases r with ⟨ν1, hν1, R, ri, hri, ridx, rv⟩
  dsimp only at hrν er hrM
  subst ν1
  let r : TupleOver K S W hμ N := ⟨μ, hν1, R, ri, hri, ridx, rv⟩
  have hr : General.IsTiedFree (SystemArrow.comp a g) (q.restrict a ha) r er := hrM
  -- its restriction to either old stage is the prescribed type (transitivity + uniqueness)
  have hr1 := infra_713s_wu_tiedFree_restrict a g hg (q.restrict a ha) hidx r er hr
  have S1 := Hun μ μ mu mu hμ hμ le_rfl a ha (q.restrict a ha) q (r.restrict g hg)
    (Equiv.refl _) er hqν hidx hqν rfl hq hr1
  have hr' : General.IsTiedFree (SystemArrow.comp a' g') (q'.restrict a' ha') r (e.trans er) := by
    rw [← hcomm]
    exact infra_713s_tiedFree_base_sameGalois _ (q.restrict a ha) (q'.restrict a' ha') hidx e hS
      r er hr
  have hr2 := infra_713s_wu_tiedFree_restrict a' g' hg' (q'.restrict a' ha') hidx' r _ hr'
  have S2 := Hun μ μ mu mu hμ hμ le_rfl a' ha' (q'.restrict a' ha') q' (r.restrict g' hg')
    (Equiv.refl _) (e.trans er) hqν' hidx' hqν' rfl hq' hr2
  -- the two amalgamations identifying the marks with `c` (aec.tex 3058)
  obtain ⟨T1, f1, f2, hf1, hf2, hc1, hv1⟩ := infra_75s_type_amalgam hW q (r.restrict g hg)
    _ _ hqν rfl S1
  obtain ⟨T2, f1', f2', hf1', hf2', hc2, hv2⟩ := infra_75s_type_amalgam hW q' (r.restrict g' hg')
    _ _ hqν' rfl S2
  -- retain the common object: amalgamate the two over the host of `c`
  obtain ⟨H, b1, b2, hb1, hb2, hmid⟩ := hap R T1 T2 f2 f2' hf2 hf2'
  have hmid' : ∀ v y, b1.onVertex v (f2.onVertex v y) = b2.onVertex v (f2'.onVertex v y) :=
    fun v y => by
      have := congrArg (fun F => SystemArrow.onVertex F v y) hmid
      exact this
  refine ⟨H, SystemArrow.comp ri (SystemArrow.comp f2 b1), SystemArrow.comp f1 b1,
    SystemArrow.comp f1' b2, W.comp _ _ hri (W.comp _ _ hf2 hb1), W.comp _ _ hf1 hb1,
    W.comp _ _ hf1' hb2, ?_, ?_, fun x => ?_⟩
  · refine SystemArrow.ext fun v => ?_
    refine DFunLike.ext _ _ fun y => ?_
    have q1 := DFunLike.congr_fun (hc1 v) y
    exact congrArg (b1.onVertex v) q1
  · refine SystemArrow.ext fun v => ?_
    refine DFunLike.ext _ _ fun y => ?_
    have q2 := DFunLike.congr_fun (hc2 v) y
    exact (congrArg (b2.onVertex v) q2).trans (hmid' v _).symm
  · have E1 := congrArg (SystemArrow.mapOcc b1) (hv1 x)
    have E2 := congrArg (SystemArrow.mapOcc b2) (hv2 (e.symm x))
    have i2 : (e.trans er) (e.symm x) = er x := congrArg er (e.apply_symm_apply x)
    have hm : b1.mapOcc (f2.mapOcc (rv (er x))) = b2.mapOcc (f2'.mapOcc (rv (er x))) := by
      change (⟨(rv (er x)).1, _⟩ : Occurrence K S (W.asSystem hμ H)) = ⟨_, _⟩
      exact Sigma.ext rfl (heq_of_eq (hmid' _ _))
    have E2' : b2.mapOcc (f1'.mapOcc (q'.val (e.symm x))) = b2.mapOcc (f2'.mapOcc (rv (er x))) := by
      rw [← i2]; exact E2
    exact E1.trans (hm.trans E2'.symm)

end
end AEC
