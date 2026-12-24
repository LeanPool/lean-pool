/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbReturnIso
public import LeanPool.AbstractElementaryCategoricity.Section11.GLSchemeBase
public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c1) the return isomorphism: over a pointed uniform C receiving a pointed arrow g from X, a
  pointed isomorphism C ≃ X (vertexwise bijective) taking g(f) back to f, from bounded-tuple
  homogeneity of the working scheme G_L.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η.
  Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in
  the working scheme is implemented by an isomorphism. Transport the minus and plus extensions
  along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1}
  over C_η, with opposite comparisons to f_η and with the given identification between their proper
  upper vertices."
- note: proved (Dec 15): X and C are realized as objects of G_L (`Gb.realize`); the map induced by
  g is a scheme arrow (`Gb.arrow_exists`, `Gb.permitted_iff`); `infra_11_10_tb_return_iso`
  (bounded-tuple homogeneity) gives a structural isomorphism back fixing the occurrences of f at
  the top vertex; read back as a pointed bijective system map (as in `infra_11_10_tb_transport`).
  Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_return` (split into the
  return isomorphism and the transport of the children along it); no hypothesis beyond
  `infra_12_3_up_return`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_ret_iso {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} (_hD : D.ProductAxioms) (_hls0 : ls K ≤ D.lam0) {m : ℕ}
    {L : Set (Finset (Fin m))} (W : WorkingScheme K (glShape m)) (Gb : GLSchemeBase W D m L)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) {α : Type u} {X C : GeometricSystem K m L}
    (PX : X.IsPointed D) (PC : C.IsPointed D) (hX : X.UniformAt μ) (hC : C.UniformAt μ)
    (g : GeometricArrow K X C) (hg : g.IsPointed PX PC)
    (f : α → (X.vertex Finset.univ).carrier) (hα : #α < μ) :
    ∃ ψ : PointedSystemEmb PC PX, (∀ t, Function.Bijective (ψ.onVertex t)) ∧
      ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a := by
  classical
  -- realize X and C as objects of the working scheme (aec.tex 4332, 4428)
  obtain ⟨Xh, φX, hφXp, hφXb, hφXpc⟩ := Gb.realize μ hμ X PX hX
  obtain ⟨Ch, φC, hφCp, hφCb, hφCpc⟩ := Gb.realize μ hμ C PC hC
  obtain ⟨ψX, hψXb, hψXpc, hψφ, hφψ⟩ := GeometricArrow.exists_inverse φX hφXb hφXpc
  have hψXp : ∀ t a, ψX.onVertex t ((Gb.P Xh).copy t a) = PX.copy t a := fun t a => by
    rw [← show φX.onVertex t (PX.copy t a) = (Gb.P Xh).copy t a from
      DFunLike.congr_fun (hφXp t) a, hψφ]
  -- the pointed map Xh → Ch induced by g
  let m1 : PointedSystemMap (Gb.P Xh) (Gb.P Ch) :=
    { onVertex := fun t => (φC.onVertex t).comp ((g.onVertex t).comp (ψX.onVertex t))
      onVertex_strong := fun t => K.strong_trans _ _
        (K.strong_trans _ _ (ψX.onVertex_strong t) (g.onVertex_strong t)) (φC.onVertex_strong t)
      comm := fun {s t} hst => by
        ext x
        change φC.onVertex t (g.onVertex t (ψX.onVertex t ((Gb.G Xh).le hst x))) =
          (Gb.G Ch).le hst (φC.onVertex s (g.onVertex s (ψX.onVertex s x)))
        rw [show ψX.onVertex t ((Gb.G Xh).le hst x) = X.le hst (ψX.onVertex s x) from
            DFunLike.congr_fun (ψX.comm hst) x,
          show g.onVertex t (X.le hst (ψX.onVertex s x)) = C.le hst (g.onVertex s (ψX.onVertex s x))
            from DFunLike.congr_fun (g.comm hst) _]
        exact DFunLike.congr_fun (φC.comm hst) _
      pointed := fun t => by
        ext a
        change φC.onVertex t (g.onVertex t (ψX.onVertex t ((Gb.P Xh).copy t a))) =
          (Gb.P Ch).copy t a
        rw [hψXp, show g.onVertex t (PX.copy t a) = PC.copy t a from DFunLike.congr_fun (hg t) a]
        exact DFunLike.congr_fun (hφCp t) a
      extends_witness := ⟨(Gb.G Xh).piece, (Gb.G Ch).piece, (Gb.P Xh).piece_witnessing,
        (Gb.P Ch).piece_witnessing, fun s hs => by
          rintro _ ⟨x, hx, rfl⟩
          rw [← hφCpc s hs]
          refine ⟨g.onVertex s (ψX.onVertex s x), g.extends_piece s hs ⟨_, ?_, rfl⟩, rfl⟩
          rw [← hψXpc s hs]; exact ⟨x, hx, rfl⟩⟩ }
  obtain ⟨sf, hag⟩ := Gb.arrow_exists μ μ hμ hμ Xh Ch m1
  have hsf : W.permitted (X := Xh) (Y := Ch) sf := (Gb.permitted_iff μ μ hμ hμ Xh Ch sf).2 ⟨m1, hag⟩
  -- the list f as occurrences at the top vertex of Xh
  let v0 := (Gb.F Xh).vertex.symm Finset.univ
  have hv0 : (Gb.F Xh).vertex v0 = Finset.univ := (Gb.F Xh).vertex.apply_symm_apply _
  let f' : α → Occurrence K (glShape m) (W.asSystem hμ Xh) := fun a =>
    ⟨v0, ((Gb.F Xh).carrier v0).symm (castCarrier hv0.symm (φX.onVertex Finset.univ (f a)))⟩
  -- the return isomorphism (aec.tex 4708; Claim 11.10's bounded-tuple homogeneity)
  obtain ⟨d, hdi, hdf⟩ := infra_11_10_tb_return_iso W sf hsf f' hα
  have hdp : W.permitted (X := Ch) (Y := Xh) d := W.structural_iso Ch Xh d hdi
  have hdb := W.isStructIso_bijective Ch Xh d hdi
  obtain ⟨dP, hdag⟩ := (Gb.permitted_iff μ μ hμ hμ Ch Xh d).1 hdp
  have hcb : ∀ {Z : GeometricSystem K m L} {s t : Finset (Fin m)} (h : s = t),
      Function.Bijective (castCarrier (Y := Z) h) := by
    intro Z s t h; subst h; exact ⟨fun a b hab => hab, fun y => ⟨y, rfl⟩⟩
  have hdPb : ∀ t, Function.Bijective (dP.onVertex t) := by
    intro t
    obtain ⟨v, rfl⟩ := (Gb.F Ch).vertex.surjective t
    obtain ⟨h1, e1⟩ := hdag v
    have hcomp : (castCarrier h1 ∘ dP.onVertex ((Gb.F Ch).vertex v)) ∘ ((Gb.F Ch).carrier v) =
        ((Gb.F Xh).carrier v) ∘ d.onVertex v := by
      funext x; exact (e1 x).symm
    have hb : Function.Bijective (((Gb.F Xh).carrier v) ∘ d.onVertex v) :=
      ((Gb.F Xh).carrier v).bijective.comp (hdb v)
    rw [← hcomp, Function.Bijective.of_comp_iff _ ((Gb.F Ch).carrier v).bijective,
      Function.Bijective.of_comp_iff' (hcb h1)] at hb
    exact hb
  -- dP undoes m1 on the list
  have hret : ∀ a, dP.onVertex Finset.univ (m1.onVertex Finset.univ
      (φX.onVertex Finset.univ (f a))) = φX.onVertex Finset.univ (f a) := by
    intro a
    obtain ⟨h1, e1⟩ := hag v0
    obtain ⟨h2, e2⟩ := hdag v0
    have hd := hdf a
    simp only [SystemArrow.mapOcc, f', Sigma.mk.inj_iff, heq_eq_eq, true_and] at hd
    have hx0 := congrArg ((Gb.F Xh).carrier v0) hd
    have hx := (congrArg (fun z => castCarrier h2 (dP.onVertex _ z)) (e1 _)).symm.trans
      ((e2 _).symm.trans hx0)
    have key : ∀ (a' b : Finset (Fin m)) (k1 : Finset.univ = a') (k2 : a' = b) (k3 : b = a')
        (y : ((Gb.G Xh).vertex Finset.univ).carrier) (z : ((Gb.G Xh).vertex a').carrier),
        z = castCarrier k1 y →
        castCarrier k3 (dP.onVertex b (castCarrier k2 (m1.onVertex a' z))) = z →
          dP.onVertex Finset.univ (m1.onVertex Finset.univ y) = y := by
      intro a' b k1 k2 k3 y z hz hy
      subst hz; subst k1; subst k2
      exact hy
    exact key _ _ hv0.symm h1 h2 _ _ (Equiv.apply_symm_apply _ _) hx
  let ψE : PointedSystemEmb PC PX :=
    { onVertex := fun t => (ψX.onVertex t).comp ((dP.onVertex t).comp (φC.onVertex t))
      onVertex_strong := fun t => K.strong_trans _ _
        (K.strong_trans _ _ (φC.onVertex_strong t) (dP.onVertex_strong t)) (ψX.onVertex_strong t)
      comm := fun {s t} hst => by
        ext x
        change ψX.onVertex t (dP.onVertex t (φC.onVertex t (C.le hst x))) =
          X.le hst (ψX.onVertex s (dP.onVertex s (φC.onVertex s x)))
        rw [show φC.onVertex t (C.le hst x) = (Gb.G Ch).le hst (φC.onVertex s x) from
            DFunLike.congr_fun (φC.comm hst) x,
          show dP.onVertex t ((Gb.G Ch).le hst (φC.onVertex s x)) =
            (Gb.G Xh).le hst (dP.onVertex s (φC.onVertex s x)) from
            DFunLike.congr_fun (dP.comm hst) _]
        exact DFunLike.congr_fun (ψX.comm hst) _
      pointed := fun t => by
        ext a
        change ψX.onVertex t (dP.onVertex t (φC.onVertex t (PC.copy t a))) = PX.copy t a
        rw [show φC.onVertex t (PC.copy t a) = (Gb.P Ch).copy t a from
            DFunLike.congr_fun (hφCp t) a,
          show dP.onVertex t ((Gb.P Ch).copy t a) = (Gb.P Xh).copy t a from
            DFunLike.congr_fun (dP.pointed t) a]
        exact hψXp t a }
  refine ⟨ψE, fun t => (hψXb t).comp ((hdPb t).comp (hφCb t)), fun a => ?_⟩
  change ψX.onVertex _ (dP.onVertex _ (φC.onVertex _ (g.onVertex _ (f a)))) = f a
  have hm : m1.onVertex Finset.univ (φX.onVertex Finset.univ (f a)) =
      φC.onVertex _ (g.onVertex _ (f a)) := by
    change φC.onVertex _ (g.onVertex _ (ψX.onVertex _ (φX.onVertex _ (f a)))) = _
    rw [hψφ]
  rw [← hm, hret, hψφ]

end
end AEC
