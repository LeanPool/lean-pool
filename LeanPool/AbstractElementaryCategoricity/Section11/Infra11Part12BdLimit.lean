/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionUpper
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos

/-!
- result: Claim 11.12, second assertion, in `G_L`: the limit step
- source: source/openai-tex/build/sections/11-geometric-systems.tex:164-166
- step: "and take unions at limit stages" (4536); "Same-level chains of total size the level have
  unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level"
  (4362); "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take
  their unions at limit stages ... so all pieces still have size µ" (4368); "If each stage maps by
  an arrow into Z ... the union map is an arrow" (4370).
- The union of the chain of stages, with the union of their pieces as pieces, mapped into `Y` by
  the common-upper-bound clause.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem PointedSystemMap.onVertex_castCarrier {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    {s t : Finset (Fin n)} (e : s = t) (w : (X.vertex s).carrier) :
    g.onVertex t (castCarrier e w) = castCarrier e (g.onVertex s w) := by
  subst e; rfl

/-- A map of `G_L` carrying the named pieces into the named pieces is a piece-preserving arrow:
independence is the point independence of the vertices (Definition 11.1), preserved and reflected
by strong pointed maps of models of size at least `λ₀` (Theorem 10.5). -/
theorem PointedSystemMap.exists_geometricArrow {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    (hX : X.LargeVertices D)
    (hpiece : ∀ s hs, g.onVertex s '' X.piece s hs ⊆ Y.piece s hs) :
    ∃ G : GeometricArrow K X Y, G.IsPointed PX PY ∧ ∀ t, G.onVertex t = g.onVertex t :=
  ⟨{ onVertex := g.onVertex
     onVertex_strong := g.onVertex_strong
     comm := g.comm
     extends_piece := hpiece
     indep_image := fun t S => by
       rw [PX.indep_eq, PY.indep_eq]
       exact pointIndep_map_iff K D hD _ _ (PX.copy t) (PY.copy t) (g.onVertex t) (X.inK t)
         (Y.inK t) (PX.copy_strong t) (g.onVertex_strong t) (g.pointed t) (hX t) hls0 S },
    g.pointed, fun _ => rfl⟩

/-- Unions of chains of stages (at the levels where Lemma 11.5's union clause holds). -/
theorem infra_11_12_bd_limit (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (_hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedLimitStep K S W Gd T' hT' := by
  classical
  have hTT : EligibleSubclass T T := ⟨subset_rfl, hTe.2.1, hTe.2.2⟩
  refine ⟨eligibleTail T D.lam0, EligibleSubclass.tail hTT _,
    ⟨fun μ hμ => hT.1 hμ.1, (EligibleSubclass.tail hTT D.lam0).2.1⟩, ?_⟩
  intro μ hμ X Y sf hsf f hfa J _ _ _ hJ c hc
  have hlam0 : D.lam0 ≤ μ := hμ.2
  have hL : Admissible n L := (Gd.G X).admissible
  have hW : μ ∈ W.eligible := hT.1 hμ.1
  -- the chain maps (unique over `Y`)
  choose k hk hke using hc
  have hinj : ∀ (j : J) t, Function.Injective ((c j).h.onVertex t) := fun j t =>
    ((c j).h.onVertex t).injective
  have hpt : ∀ i j (hij : i ≤ j), (k i j hij).IsPointed (Gd.P (c i).U) (Gd.P (c j).U) := by
    intro i j hij t
    ext x
    apply hinj j t
    have e1 := DFunLike.congr_fun (hk i j hij t) ((Gd.P (c i).U).copy t x)
    have e2 := DFunLike.congr_fun ((c i).h.pointed t) x
    have e3 := DFunLike.congr_fun ((c j).h.pointed t) x
    simp only [Language.Embedding.comp_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3]
  let F : ∀ {i j : J}, i ≤ j → PointedSystemMap (Gd.P (c i).U) (Gd.P (c j).U) :=
    fun {i j} hij => (k i j hij).toPointedSystemMap (hpt i j hij)
  have hF : ∀ {i j l : J} (hij : i ≤ j) (hjl : j ≤ l) t,
      (F (hij.trans hjl)).onVertex t = ((F hjl).onVertex t).comp ((F hij).onVertex t) := by
    intro i j l hij hjl t
    ext x
    apply hinj l t
    have e1 := DFunLike.congr_fun (hk i l (hij.trans hjl) t) x
    have e2 := DFunLike.congr_fun (hk j l hjl t) ((k i j hij).onVertex t x)
    have e3 := DFunLike.congr_fun (hk i j hij t) x
    simp only [Language.Embedding.comp_apply] at e1 e2 e3 ⊢
    change (c l).h.onVertex t ((k i l (hij.trans hjl)).onVertex t x) =
      (c l).h.onVertex t ((k j l hjl).onVertex t ((k i j hij).onVertex t x))
    rw [e1, e2, e3]
  have hRf : ∀ {i j : J} (hij : i ≤ j) s (hs : s ∈ L),
      (F hij).onVertex s '' (Gd.G (c i).U).piece s hs ⊆ (Gd.G (c j).U).piece s hs :=
    fun {i j} hij s hs => (k i j hij).extends_piece s hs
  have hunif : ∀ j, (Gd.G (c j).U).UniformAt μ := fun j => Gd.uniform μ hW (c j).U
  -- the union, with the union of the pieces (Lemma 11.5, aec.tex 4376)
  obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ := infra_11_5_union_system K D hD hls0 hL μ hlam0
    J (fun j => Gd.G (c j).U) (fun j => Gd.P (c j).U) hunif F hF (Or.inl hJ)
    (fun j => (Gd.G (c j).U).piece) (fun j => (Gd.P (c j).U).piece_witnessing) hRf
  -- the union maps into `Y` (common upper bound, aec.tex 4378)
  obtain ⟨v0, hv0⟩ := infra_11_5_union_upper K D hD hls0 hL μ hlam0 J
    (fun j => Gd.G (c j).U) (fun j => Gd.P (c j).U) hunif F hF
    (fun j => (Gd.G (c j).U).piece) (fun j => (Gd.P (c j).U).piece_witnessing) hRf
    U PU g0 hU hg0 hcov0 hpiece0 μ le_rfl (Gd.G Y) (Gd.P Y) (Gd.uniform μ hW Y)
    (fun j => (c j).h) (fun {i j} hij t => hk i j hij t)
  -- the union is isomorphic to the face of an object of `G_L` (aec.tex 4332; 4428 "every object at
  -- an input level is isomorphic to its presentation"); transport the union maps along it
  obtain ⟨Ub, φ, hφp, hφb, hφo⟩ := Gd.realize μ hW U PU hU
  obtain ⟨ψ, ψb, ψo, hψφ, -⟩ := φ.exists_inverse hφb hφo
  choose g hg using fun j => PointedSystemMap.exists_comp_iso (g0 j) φ hφp hφb hφo
  obtain ⟨v, hvψ⟩ := PointedSystemMap.exists_iso_comp ψ
    (GeometricArrow.isPointed_of_leftInverse hφp hψφ) ψb ψo v0
  have hpiece : ∀ s (hs : s ∈ L),
      (Gd.G Ub).piece s hs = ⋃ i, (g i).onVertex s '' (Gd.G (c i).U).piece s hs := by
    intro s hs
    rw [← hφo s hs, hpiece0 s hs, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [Set.image_image, hg]
    rfl
  have hv : ∀ j t, (v.onVertex t).comp ((g j).onVertex t) = (c j).h.onVertex t := by
    intro j t
    ext x
    rw [Language.Embedding.comp_apply, hvψ, hg, Language.Embedding.comp_apply,
      Language.Embedding.comp_apply, hψφ, ← hv0 j t, Language.Embedding.comp_apply]
  -- the stage maps into the union are piece-preserving arrows
  have hgeo : ∀ j, ∃ G : GeometricArrow K (Gd.G (c j).U) (Gd.G Ub),
      G.IsPointed (Gd.P (c j).U) (Gd.P Ub) ∧ ∀ t, G.onVertex t = (g j).onVertex t := fun j =>
    (g j).exists_geometricArrow hD hls0 ((hunif j).largeVertices hlam0) (fun s hs => by
      rw [hpiece s hs]
      exact Set.subset_iUnion (fun i => (g i).onVertex s '' (Gd.G (c i).U).piece s hs) j)
  choose G hGpt hGv using hgeo
  have hvinj : ∀ t, Function.Injective (v.onVertex t) := fun t => (v.onVertex t).injective
  have hvG : ∀ j t x, v.onVertex t ((G j).onVertex t x) = (c j).h.onVertex t x := by
    intro j t x
    rw [hGv j t]
    exact DFunLike.congr_fun (hv j t) x
  obtain ⟨j0⟩ := (inferInstance : Nonempty J)
  let gX : GeometricArrow K (Gd.G X) (Gd.G Ub) := (c j0).g.compArrow (G j0)
  have hgX : ∀ j t x, (G j).onVertex t ((c j).g.onVertex t x) = gX.onVertex t x := by
    intro j t x
    apply hvinj t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply, hvG, hvG]
    have e1 := DFunLike.congr_fun ((c j).sub.2.2.2.2.1 t) x
    have e2 := DFunLike.congr_fun ((c j0).sub.2.2.2.2.1 t) x
    simp only [Language.Embedding.comp_apply] at e1 e2
    rw [e1, e2]
  have hgXpt : gX.IsPointed (Gd.P X) (Gd.P Ub) := by
    intro t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc,
      (c j0).sub.2.2.2.1 t, hGpt j0 t]
  have hvgX : ∀ t, (v.onVertex t).comp (gX.onVertex t) = f.onVertex t := by
    intro t
    ext x
    rw [Language.Embedding.comp_apply, ← hgX j0, hvG]
    exact DFunLike.congr_fun ((c j0).sub.2.2.2.2.1 t) x
  -- scheme arrows (aec.tex 4338)
  obtain ⟨sg, hsgA⟩ := Gd.arrow_exists μ μ hW hW X Ub (gX.toPointedSystemMap hgXpt)
  obtain ⟨sh, hshA⟩ := Gd.arrow_exists μ μ hW hW Ub Y v
  have hsg := (Gd.permitted_iff μ μ hW hW X Ub sg).2 ⟨_, hsgA⟩
  have hsh := (Gd.permitted_iff μ μ hW hW Ub Y sh).2 ⟨_, hshA⟩
  have hcomp : SystemArrow.comp sg sh = sf := by
    apply SystemArrow.ext
    intro w
    ext x
    apply ((Gd.F Y).carrier w).injective
    obtain ⟨e1, h1⟩ := hsgA w
    obtain ⟨e2, h2⟩ := hshA w
    obtain ⟨e3, h3⟩ := hfa w
    change (Gd.F Y).carrier w (sh.onVertex w (sg.onVertex w x)) = (Gd.F Y).carrier w (sf.onVertex
      w x)
    rw [h2, h1, h3, PointedSystemMap.onVertex_castCarrier, castCarrier_trans]
    congr 1
    exact DFunLike.congr_fun (hvgX _) _
  -- the complementary pieces: the union of the stages' pieces
  let extra : ∀ s, s ∈ L → Set ((Gd.G Ub).vertex s).carrier := fun s hs =>
    ⋃ j, (G j).onVertex s '' (c j).extra s hs
  have hpe : IsPieceExtension gX extra := by
    intro s hs
    have himg : ∀ j, (G j).onVertex s '' ((c j).g.onVertex s '' (Gd.G X).piece s hs) =
        gX.onVertex s '' (Gd.G X).piece s hs := by
      intro j
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hgX j s x)
    refine ⟨Set.disjoint_iUnion_right.2 fun j => ?_, ?_⟩
    · rw [← himg j]
      exact (Set.disjoint_image_iff ((G j).onVertex s).injective).mpr ((c j).sub.2.2.2.2.2 s hs).1
    · change gX.onVertex s '' (Gd.G X).piece s hs ∪ ⋃ j, (G j).onVertex s '' (c j).extra s hs =
        (Gd.G Ub).piece s hs
      rw [hpiece s hs]
      ext y
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hy | ⟨j, hy⟩)
        · refine ⟨j0, ?_⟩
          rw [← himg j0] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨z, ?_, (hGv j0 s ▸ rfl)⟩
          rw [← ((c j0).sub.2.2.2.2.2 s hs).2]
          exact Or.inl hz
        · obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨j, z, ?_, (hGv j s ▸ rfl)⟩
          rw [← ((c j).sub.2.2.2.2.2 s hs).2]
          exact Or.inr hz
      · rintro ⟨j, z, hz, rfl⟩
        rw [← ((c j).sub.2.2.2.2.2 s hs).2] at hz
        rcases hz with hz | hz
        · left
          rw [← himg j, ← hGv j s]
          exact Set.mem_image_of_mem _ hz
        · right
          exact ⟨j, z, hz, (hGv j s ▸ rfl)⟩
  let b : GLSubext Gd sf f := ⟨Ub, sg, hsg, sh, hsh, gX, v, extra,
    ⟨hcomp, hsgA, hshA, hgXpt, hvgX, hpe⟩⟩
  refine ⟨b, fun j => ⟨G j, fun t => ?_, fun s hs => Set.subset_iUnion
    (fun i => (G i).onVertex s '' (c i).extra s hs) j⟩, ?_⟩
  · ext x
    exact hvG j t x
  · intro s hs y hy
    obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨j, G j, fun t => by ext x; exact hvG j t x, z, hz, rfl⟩

end
end AEC
