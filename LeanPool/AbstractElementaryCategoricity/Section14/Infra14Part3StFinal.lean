/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:329-336
- step: Finally take the unions over i < δ.
- excerpt: Finally take the unions over i < δ. The requested enumeration segments are cofinal, so
  these unions are the two original systems. The union of the $ f_{i} $ is an onto isomorphism of
  the tops with every prescribed restriction.

Final union (aec.tex 5284): a directed family of stages whose subsystems cover every vertex of both
systems ("these unions are the two original systems") gives the top isomorphism as the union of the
stage maps. REPAIR OF STUB DECOMPOSITION (Dec 15): the covering hypotheses were for the tops only,
which does not give the proper-face restrictions (a point of a proper vertex need not come from a
stage's vertex there); restated to every vertex, as the paper says.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_final {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}
    (I : Type u) [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hdir : ∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k))
    (hcovX : ∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x)
    (hcovY : ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y) :
    BoundaryExtendsToTop PX PY h := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  -- finitely many top points lie in one stage
  have hfin : ∀ (m : ℕ) (xs : Fin m → (X.vertex Finset.univ).carrier), ∃ k, ∀ l,
      xs l ∈ Set.range ((S k).intoX.onVertex Finset.univ) := by
    intro m
    induction m with
    | zero => intro xs; exact ⟨i0, fun l => l.elim0⟩
    | succ m ih =>
      intro xs
      obtain ⟨k1, hk1⟩ := ih (fun l => xs l.succ)
      obtain ⟨i, y, hy⟩ := hcovX Finset.univ (xs 0)
      obtain ⟨k, hk1k, hik⟩ := hdir k1 i
      refine ⟨k, fun l => Fin.cases ?_ (fun l => ?_) l⟩
      · exact hik.1 Finset.univ ⟨y, hy⟩
      · exact hk1k.1 Finset.univ (hk1 l)
  -- the union of the stage maps is well defined
  have hval : ∀ i j (y : ((S i).UX.vertex Finset.univ).carrier)
      (y' : ((S j).UX.vertex Finset.univ).carrier),
      (S i).intoX.onVertex Finset.univ y = (S j).intoX.onVertex Finset.univ y' →
      (S i).intoY.onVertex Finset.univ ((S i).top y) =
        (S j).intoY.onVertex Finset.univ ((S j).top y') := by
    intro i j y y' hyy
    obtain ⟨k, hik, hjk⟩ := hdir i j
    obtain ⟨x1, h11, h12⟩ := hik.2.2 y
    obtain ⟨x2, h21, h22⟩ := hjk.2.2 y'
    have hx : x1 = x2 :=
      ((S k).intoX.onVertex Finset.univ).injective (h11.trans (hyy.trans h21.symm))
    rw [← h12, ← h22, hx]
  choose ix yx hyx using hcovX Finset.univ
  let F : (X.vertex Finset.univ).carrier → (Y.vertex Finset.univ).carrier := fun x =>
    (S (ix x)).intoY.onVertex Finset.univ ((S (ix x)).top (yx x))
  have hF : ∀ i y, F ((S i).intoX.onVertex Finset.univ y) =
      (S i).intoY.onVertex Finset.univ ((S i).top y) :=
    fun i y => hval _ _ _ _ (hyx _)
  have hinj : Function.Injective F := by
    intro a b hab
    obtain ⟨i, ya, rfl⟩ := hcovX _ a
    obtain ⟨j, yb, rfl⟩ := hcovX _ b
    rw [hF, hF] at hab
    obtain ⟨k, hik, hjk⟩ := hdir i j
    obtain ⟨x1, h11, h12⟩ := hik.2.2 ya
    obtain ⟨x2, h21, h22⟩ := hjk.2.2 yb
    rw [← h11, ← h21]
    congr 1
    apply (S k).top.injective
    apply ((S k).intoY.onVertex Finset.univ).injective
    rw [h12, h22]
    exact hab
  let E : Language.Embedding K.τ (X.vertex Finset.univ).carrier (Y.vertex Finset.univ).carrier :=
    { toFun := F
      inj' := hinj
      map_fun' := fun {m} f xs => by
        obtain ⟨k, hk⟩ := hfin m xs
        choose ys hys using hk
        have hxs : xs = (S k).intoX.onVertex Finset.univ ∘ ys := funext fun l => (hys l).symm
        subst hxs
        refine (congrArg F (((S k).intoX.onVertex Finset.univ).map_fun f ys).symm).trans ?_
        rw [hF, Language.Equiv.map_fun, Language.Embedding.map_fun]
        exact congrArg (Language.Structure.funMap f) (funext fun l => (hF k (ys l)).symm)
      map_rel' := fun {m} r xs => by
        obtain ⟨k, hk⟩ := hfin m xs
        choose ys hys using hk
        have hxs : xs = (S k).intoX.onVertex Finset.univ ∘ ys := funext fun l => (hys l).symm
        subst hxs
        have hc : F ∘ ((S k).intoX.onVertex Finset.univ ∘ ys) =
            (S k).intoY.onVertex Finset.univ ∘ ((S k).top ∘ ys) := funext fun l => hF k (ys l)
        refine (iff_of_eq (congrArg (Language.Structure.RelMap r) hc)).trans ?_
        exact ((((S k).intoY.onVertex Finset.univ).map_rel r _).trans ((S k).top.map_rel r
          ys)).trans
          (((S k).intoX.onVertex Finset.univ).map_rel r ys).symm }
  have hsurj : Function.Surjective E := by
    intro y
    obtain ⟨i, z, rfl⟩ := hcovY _ y
    refine ⟨(S i).intoX.onVertex Finset.univ ((S i).top.symm z), ?_⟩
    change F _ = _
    rw [hF, Language.Equiv.apply_symm_apply]
  let e := embeddingEquivOfSurjective E hsurj
  refine ⟨e, strong_of_equiv K e (X.inK _), fun a => ?_, fun s hs x => ?_⟩
  · change F (PX.copy Finset.univ a) = PY.copy Finset.univ a
    rw [← show (S i0).intoX.onVertex Finset.univ ((S i0).PUX.copy Finset.univ a) =
        PX.copy Finset.univ a from DFunLike.congr_fun ((S i0).ptX _) a, hF, (S i0).top_pt]
    exact DFunLike.congr_fun ((S i0).ptY _) a
  · change F (X.le (Finset.subset_univ s) x) = Y.le (Finset.subset_univ s) (h.onFace s hs x)
    obtain ⟨i, z, rfl⟩ := hcovX s x
    have hc := DFunLike.congr_fun ((S i).intoX.comm (Finset.subset_univ s)) z
    simp only [Language.Embedding.comp_apply] at hc
    rw [show X.le (Finset.subset_univ s) ((S i).intoX.onVertex s z) =
        (S i).intoX.onVertex Finset.univ ((S i).UX.le (Finset.subset_univ s) z) from hc.symm,
      hF, (S i).top_face s hs z]

end
end AEC
