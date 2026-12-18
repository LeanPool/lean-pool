/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionSystemInf
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:164-165
- step: the limit step: the union of a chain of stages along the branch.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch. ... The total size along a
  branch is µ, so all unions are allowed."; Lemma 11.5 (4362) "Same-level chains of total size the
  level have unions in G_L".
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem unionPieceExtension {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X U : GeometricSystem K n L} {I : Type u} (i0 : I)
    (world : I → GeometricSystem K n L)
    (base : ∀ i, GeometricArrow K X (world i))
    (G : ∀ i, GeometricArrow K (world i) U)
    (gX : GeometricArrow K X U)
    (extra : ∀ i s, s ∈ L → Set ((world i).vertex s).carrier)
    (hExtra : ∀ i, IsPieceExtension (base i) (extra i))
    (hgX : ∀ i s x, (G i).onVertex s ((base i).onVertex s x) = gX.onVertex s x)
    (hpieceUb : ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (G i).onVertex s '' (world i).piece s hs) :
    IsPieceExtension gX (fun s hs => ⋃ i, (G i).onVertex s '' extra i s hs) := by
  intro s hs
  have himg : ∀ j, (G j).onVertex s '' ((base j).onVertex s '' X.piece s hs) =
      gX.onVertex s '' X.piece s hs := by
    intro j
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => hgX j s x)
  refine ⟨Set.disjoint_iUnion_right.2 fun j => ?_, ?_⟩
  · rw [← himg j]
    exact (Set.disjoint_image_iff ((G j).onVertex s).injective).mpr (hExtra j s hs).1
  · change gX.onVertex s '' X.piece s hs ∪ ⋃ j, (G j).onVertex s '' extra j s hs =
      U.piece s hs
    rw [hpieceUb s hs]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hy | ⟨j, hy⟩)
      · refine ⟨i0, ?_⟩
        rw [← himg i0] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        refine ⟨z, ?_, rfl⟩
        rw [← (hExtra i0 s hs).2]
        exact Or.inl hz
      · obtain ⟨z, hz, rfl⟩ := hy
        refine ⟨j, z, ?_, rfl⟩
        rw [← (hExtra j s hs).2]
        exact Or.inr hz
    · rintro ⟨j, z, hz, rfl⟩
      rw [← (hExtra j s hs).2] at hz
      rcases hz with hz | hz
      · left
        rw [← himg j]
        exact Set.mem_image_of_mem _ hz
      · right
        exact ⟨j, z, hz, rfl⟩

/-- Limit step (aec.tex 4494): a coherent chain of stages, of length below `μ`, has a stage
above it, with coherent arrows. -/
theorem infra_11_10_tb_limit {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I < μ)
    (cf : I → TbStage w f b)
    (kg : ∀ i j, i ≤ j → GeometricArrow K (Gb.G (cf i).V) (Gb.G (cf j).V))
    (hle : ∀ i j (h : i ≤ j), TbLe (cf i) (cf j) (kg i j h))
    (hcoh : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) t, (kg i l (hij.trans hjl)).onVertex t =
      ((kg j l hjl).onVertex t).comp ((kg i j hij).onVertex t)) :
    ∃ (a : TbStage w f b) (G : ∀ i, GeometricArrow K (Gb.G (cf i).V) (Gb.G a.V)),
      (∀ i, TbLe (cf i) a (G i)) ∧
        ∀ i j (h : i ≤ j) t, ((G j).onVertex t).comp ((kg i j h).onVertex t) =
          (G i).onVertex t := by
  -- aec.tex 4494: "At limit nodes take unions along the branch. ... all unions are allowed";
  -- the union of the chain (Lemma 11.5), realized as an object of G_L, as in infra_11_12_bd_limit.
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  have hcard : ∀ (Z : W.Object μ hμ), (Gb.G Z).LargeVertices D := fun Z t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gb.P Z).copy t).injective
  have hkp : ∀ i j (h : i ≤ j), (kg i j h).IsPointed (Gb.P (cf i).V) (Gb.P (cf j).V) := by
    intro i j h
    obtain ⟨_, _, hp, _⟩ := hle i j h
    exact hp
  let F : ∀ {i j : I}, i ≤ j → PointedSystemMap (Gb.P (cf i).V) (Gb.P (cf j).V) :=
    fun {i j} h => (kg i j h).toPointedSystemMap (hkp i j h)
  have hunif : ∀ i, (Gb.G (cf i).V).UniformAt μ := fun i => Gb.uniform μ hμ (cf i).V
  obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ :=
    infra_11_5_union_system_inf K D hD hls0 (Gb.G X).admissible μ
    hμinf I (fun i => Gb.G (cf i).V) (fun i => Gb.P (cf i).V) hunif F
    (fun hij hjl t => hcoh _ _ _ hij hjl t) (Or.inl hI.le)
    (fun i => (Gb.G (cf i).V).piece) (fun i => (Gb.P (cf i).V).piece_witnessing)
    (fun {i j} hij s hs => (kg i j hij).extends_piece s hs)
  obtain ⟨Ub, φ, hφp, hφb, hφo⟩ := Gb.realize μ hμ U PU hU
  let GE : ∀ i, PointedSystemEmb (Gb.P (cf i).V) (Gb.P Ub) := fun i =>
    { onVertex := fun t => (φ.onVertex t).comp ((g0 i).onVertex t)
      onVertex_strong := fun t => K.strong_trans _ _ ((g0 i).onVertex_strong t)
        (φ.onVertex_strong t)
      comm := by
        intro s t h
        ext x
        have hf : (g0 i).onVertex t ((Gb.G (cf i).V).le h x) = U.le h ((g0 i).onVertex s x) :=
          DFunLike.congr_fun ((g0 i).comm h) x
        have hg : φ.onVertex t (U.le h ((g0 i).onVertex s x)) =
            (Gb.G Ub).le h (φ.onVertex s ((g0 i).onVertex s x)) :=
          DFunLike.congr_fun (φ.comm h) _
        change φ.onVertex t ((g0 i).onVertex t ((Gb.G (cf i).V).le h x)) = _
        rw [hf]
        exact hg
      pointed := fun t => by
        ext x
        change φ.onVertex t ((g0 i).onVertex t ((Gb.P (cf i).V).copy t x)) = (Gb.P Ub).copy t x
        rw [show (g0 i).onVertex t ((Gb.P (cf i).V).copy t x) = PU.copy t x from
          DFunLike.congr_fun ((g0 i).pointed t) x]
        exact DFunLike.congr_fun (hφp t) x }
  let G : ∀ i, GeometricArrow K (Gb.G (cf i).V) (Gb.G Ub) := fun i =>
    (GE i).toGeometricArrow hD hls0 (hcard _) (fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      rw [← hφo s hs, hpiece0 s hs]
      exact ⟨(g0 i).onVertex s x, Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩, rfl⟩)
  have hGp : ∀ i, (G i).IsPointed (Gb.P (cf i).V) (Gb.P Ub) := fun i => (GE i).pointed
  have hGcoh : ∀ i j (h : i ≤ j) t,
      ((G j).onVertex t).comp ((kg i j h).onVertex t) = (G i).onVertex t := by
    intro i j h t
    ext x
    change φ.onVertex t ((g0 j).onVertex t ((kg i j h).onVertex t x)) =
      φ.onVertex t ((g0 i).onVertex t x)
    congr 1
    exact DFunLike.congr_fun (hg0 h t) x
  have hGapp : ∀ i j (h : i ≤ j) t x,
      (G j).onVertex t ((kg i j h).onVertex t x) = (G i).onVertex t x := fun i j h t x =>
    DFunLike.congr_fun (hGcoh i j h t) x
  have hpieceUb : ∀ s (hs : s ∈ L),
      (Gb.G Ub).piece s hs = ⋃ i, (G i).onVertex s '' (Gb.G (cf i).V).piece s hs := by
    intro s hs
    rw [← hφo s hs, hpiece0 s hs, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [Set.image_image]
    rfl
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  let gX : GeometricArrow K (Gb.G X) (Gb.G Ub) := (cf i0).g.compArrow (G i0)
  have hGg : ∀ i j (h : i ≤ j) t x, (G i).onVertex t ((cf i).g.onVertex t x) =
      (G j).onVertex t ((cf j).g.onVertex t x) := by
    intro i j h t x
    obtain ⟨_, _, _, _, h4, _⟩ := hle i j h
    rw [← hGapp i j h t ((cf i).g.onVertex t x)]
    rw [show (kg i j h).onVertex t ((cf i).g.onVertex t x) = (cf j).g.onVertex t x from
      DFunLike.congr_fun (h4 t) x]
  have hgX : ∀ i t x, (G i).onVertex t ((cf i).g.onVertex t x) = gX.onVertex t x := by
    intro i t x
    rw [hGg i (max i i0) (le_max_left _ _) t x, ← hGg i0 (max i i0) (le_max_right _ _) t x,
      GeometricArrow.compArrow_onVertex]
    rfl
  have hgXp : gX.IsPointed (Gb.P X) (Gb.P Ub) := by
    intro t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, (cf i0).hg t, hGp i0 t]
  -- scheme arrows of the stage maps (aec.tex 4338)
  choose sk hskA using fun i => Gb.arrow_exists μ μ hμ hμ (cf i).V Ub
    ((G i).toPointedSystemMap (hGp i))
  have hsk : ∀ i, W.permitted (X := (cf i).V) (Y := Ub) (sk i) := fun i =>
    (Gb.permitted_iff μ μ hμ hμ (cf i).V Ub (sk i)).2 ⟨_, hskA i⟩
  have hagr : ∀ i, ∀ v, ∃ h : (Gb.F X).vertex v = (Gb.F Ub).vertex v, ∀ x,
      (Gb.F Ub).carrier v ((sk i).onVertex v ((cf i).sf.onVertex v x)) =
        castCarrier h (gX.onVertex ((Gb.F X).vertex v) ((Gb.F X).carrier v x)) := by
    intro i v
    obtain ⟨h1, e1⟩ := (cf i).hface v
    obtain ⟨h2, e2⟩ := hskA i v
    refine ⟨h1.trans h2, fun x => ?_⟩
    rw [e2]
    change castCarrier h2 ((G i).onVertex _ ((Gb.F (cf i).V).carrier v ((cf i).sf.onVertex v x)))
      = _
    rw [e1, GeometricArrow.onVertex_castCarrier, castCarrier_trans, hgX]
  have hsfeq : ∀ i, SystemArrow.comp (cf i).sf (sk i) = SystemArrow.comp (cf i0).sf (sk i0) := by
    intro i
    apply SystemArrow.ext
    intro v
    ext x
    apply ((Gb.F Ub).carrier v).injective
    obtain ⟨h1, e1⟩ := hagr i v
    obtain ⟨h2, e2⟩ := hagr i0 v
    change (Gb.F Ub).carrier v ((sk i).onVertex v ((cf i).sf.onVertex v x)) =
      (Gb.F Ub).carrier v ((sk i0).onVertex v ((cf i0).sf.onVertex v x))
    rw [e1, e2]
  -- complementary pieces over X: the union of the stages' pieces
  let extra : ∀ s, s ∈ L → Set ((Gb.G Ub).vertex s).carrier := fun s hs =>
    ⋃ i, (G i).onVertex s '' (cf i).extra s hs
  have hpe : IsPieceExtension gX extra :=
    unionPieceExtension i0 (fun i => Gb.G (cf i).V) (fun i => (cf i).g) G gX
      (fun i => (cf i).extra) (fun i => (cf i).hextra) hgX hpieceUb
  -- marks: read at any stage where the level was passed
  have hmove : ∀ i j (h : i ≤ j) p, p.1 ∈ (cf i).done →
      (G i).onVertex _ ((cf i).m p) = (G j).onVertex _ ((cf j).m p) := by
    intro i j h p hp
    obtain ⟨_, _, _, _, _, _, _, h7, _⟩ := hle i j h
    rw [← hGapp i j h _ ((cf i).m p), h7 p hp]
  have hdmono : ∀ i j (h : i ≤ j), (cf i).done ⊆ (cf j).done := by
    intro i j h
    obtain ⟨_, _, _, _, _, _, h6, _⟩ := hle i j h
    exact h6
  let mm : ∀ p : J × ULift.{u} (Fin k), ((Gb.G Ub).vertex (labs p.2.down)).carrier :=
    fun p => if h : ∃ i, p.1 ∈ (cf i).done then (G h.choose).onVertex _ ((cf h.choose).m p)
      else (G i0).onVertex _ ((cf i0).m p)
  have hmG : ∀ i p, p.1 ∈ (cf i).done → mm p = (G i).onVertex _ ((cf i).m p) := by
    intro i p hp
    have h : ∃ i, p.1 ∈ (cf i).done := ⟨i, hp⟩
    change (if h : ∃ i, p.1 ∈ (cf i).done then (G h.choose).onVertex _ ((cf h.choose).m p)
      else (G i0).onVertex _ ((cf i0).m p)) = _
    rw [dite_eq_left h, hmove h.choose (max h.choose i) (le_max_left _ _) p h.choose_spec,
      ← hmove i (max h.choose i) (le_max_right _ _) p hp]
  have sig : ∀ l {s t : Finset (Fin n)} (x : ((Gb.G (cf l).V).vertex s).carrier)
      (y : ((Gb.G (cf l).V).vertex t).carrier),
      (⟨s, (G l).onVertex s x⟩ : Σ r, ((Gb.G Ub).vertex r).carrier) = ⟨t, (G l).onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G (cf l).V).vertex r).carrier) = ⟨t, y⟩ := by
    intro l s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [((G l).onVertex s).injective (eq_of_heq h2)]
  refine ⟨{
      V := Ub
      sf := SystemArrow.comp (cf i0).sf (sk i0)
      hsf := W.comp _ _ (cf i0).hsf (hsk i0)
      g := gX
      hg := hgXp
      hface := hagr i0
      extra := extra
      hextra := hpe
      done := ⋃ i, (cf i).done
      m := mm
      hm_extra := ?_
      hm_inj := ?_
      hdiag := ?_ }, G, fun i => ⟨sk i, hsk i, hGp i, hskA i, fun t => by ext x; exact hgX i t x,
      hsfeq i, fun η h => Set.mem_iUnion.2 ⟨i, h⟩, fun p hp => (hmG i p hp).symm,
      fun s hs => Set.subset_iUnion (fun j => (G j).onVertex s '' (cf j).extra s hs) i⟩, hGcoh⟩
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    rw [hmG i p hi]
    exact Set.mem_iUnion.2 ⟨i, _, (cf i).hm_extra p hi, rfl⟩
  · intro p q hp hq hpq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq
    have hpq' : (⟨labs p.2.down, mm p⟩ : Σ t : Finset (Fin n), ((Gb.G Ub).vertex t).carrier) =
        ⟨labs q.2.down, mm q⟩ := hpq
    rw [hmG i p hi, hmG j q hj, hmove i (max i j) (le_max_left _ _) p hi,
      hmove j (max i j) (le_max_right _ _) q hj] at hpq'
    exact (cf (max i j)).hm_inj p q (hdmono i _ (le_max_left _ _) hi)
      (hdmono j _ (le_max_right _ _) hj)
      (sig _ _ _ hpq')
  · intro η hη c hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hη
    have hm : (fun i' => mm (η, i')) = fun i' => (G i).onVertex _ ((cf i).m (η, i')) :=
      funext fun i' => hmG i (η, i') hi
    change TbDiag w f c Ub (SystemArrow.comp (cf i0).sf (sk i0)) (fun i' => mm (η, i'))
    rw [hm, ← hsfeq i]
    have hd := (cf i).hdiag η hi c hc
    have hpres := W.diagram_preserved (cf i).V Ub (sk i) (hsk i)
      (Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j))) hlen hlen
    have heq : (fun t => (⟨(Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j)) t).1, (sk i).onVertex _ (Sum.elim
        (fun i' : ULift.{u} (Fin k) => (Gb.F (cf i).V).toOccurrence
        (⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩ : Coordinate (Gb.G (cf i).V)))
        (fun j => (cf i).sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ Ub))) =
        Sum.elim (fun i' : ULift.{u} (Fin k) => (Gb.F Ub).toOccurrence
          (⟨labs i'.down, hlabs i'.down, (G i).onVertex _ ((cf i).m (η, i'))⟩ :
            Coordinate (Gb.G Ub)))
          (fun j => (SystemArrow.comp (cf i).sf (sk i)).mapOcc (f j)) := by
      funext t
      rcases t with i' | j
      · exact infra_11_11_occ_map (Gb.F (cf i).V) (Gb.F Ub) (sk i) (fun t => (G i).onVertex t)
          (hskA i) ⟨labs i'.down, hlabs i'.down, (cf i).m (η, i')⟩
      · rfl
    rw [heq] at hpres
    exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd

end
end AEC
