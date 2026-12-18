/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralXY
public import LeanPool.AbstractElementaryCategoricity.Section8.TemplateColim83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports exist and are determined by the representations.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

section Level

variable (Hc : Hulls83G SL)

/-- The relation of `ι` at one finite level `k` (on the hull chart orders). -/
def RJZk (k : ℕ) (v : S.Vertex) (ρ : ((W.template.present (G Hc 0 k)).obj v).carrier)
    (ρ' : ((W.template.present (G Hc 1 k)).obj v).carrier) : Prop :=
  ∃ (l : SL.fs.Lab v) (g : Fin (SL.fs.arity v l) → G Hc 0 k) (hg : StrictMono g)
    (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
    SL.fs.realize v ⟨l, g, hg⟩ = ρ ∧ SL.fs.realize v ⟨l', g', hg'⟩ = ρ' ∧
    Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a)) =
      Language.Structure.funMap (SL.evalFn 0 v l) (fun a => hv Hc (g a))

/-- The positions of `J + W` in the hull of level `k`. -/
abbrev GLk (k : ℕ) : Type u := G Hc 0 k ⊕ₗ G Hc 2 k

/-- The hull element of a position of `J + W`. -/
def qv {k : ℕ} (x : GLk Hc k) : HullK Hc k := Sum.elim (fun y => y.1) (fun y => y.1) (ofLex x)

theorem hvL_eq {k : ℕ} (x : GLk Hc k) : hvL Hc x = Hull83.hullVal (wit Hc k).v (qv Hc x) := by
  induction x using Lex.rec with | _ x => ?_
  rcases x with x | x <;> rfl

/-- The relation of `λ` at one finite level `k`. -/
def RZLk (k : ℕ) (v : S.Vertex) (ρ' : ((W.template.present (G Hc 1 k)).obj v).carrier)
    (σ : ((W.template.present (GLk Hc k)).obj v).carrier) : Prop :=
  ∃ (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g')
    (l'' : SL.fs.Lab v) (q : Fin (SL.fs.arity v l'') → GLk Hc k) (hq : StrictMono q),
    SL.fs.realize v ⟨l', g', hg'⟩ = ρ' ∧ SL.fs.realize v ⟨l'', q, hq⟩ = σ ∧
    Language.Structure.RelMap (SL.repTag 2 v l'')
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] ∧
    ∀ a : Fin (SL.fs.arity v l''), Language.Structure.funMap (SL.coord 2 a)
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] = hvL Hc (q a)

private theorem strongEmbOfTotalRelation {A B C : Model K.τ}
    (left : A.carrier ↪[K.τ] C.carrier) (right : B.carrier ↪[K.τ] C.carrier)
    (leftStrong : K.Strong left) (rightStrong : K.Strong right)
    (rel : A.carrier → B.carrier → Prop)
    (total : ∀ a, ∃ b, rel a b) (commutes : ∀ a b, rel a b → right b = left a) :
    ∃ θ : A.carrier ↪[K.τ] B.carrier, K.Strong θ ∧ (∀ a, rel a (θ a)) ∧
      (∀ a b, rel a b → θ a = b) ∧ ∀ a, right (θ a) = left a := by
  obtain ⟨θ, hθ⟩ := OCol83.emb_factor left right fun a => by
    obtain ⟨b, hab⟩ := total a
    exact ⟨b, commutes a b hab⟩
  have unique a b (hab : rel a b) := right.injective ((hθ a).trans (commutes a b hab).symm)
  refine ⟨θ, K.coherence θ left right leftStrong rightStrong (Language.Embedding.ext hθ),
    fun a => ?_, unique, hθ⟩
  obtain ⟨b, hab⟩ := total a
  rwa [unique a b hab]

private theorem hullVal_funMap {k n : ℕ} (f : SL.L.Functions n) (xs : Fin n → HullK Hc k) :
    Hull83.hullVal (wit Hc k).v (Language.Structure.funMap f xs) =
      Language.Structure.funMap f (fun a => Hull83.hullVal (wit Hc k).v (xs a)) :=
  (Hull83.hullEmb (wit Hc k).v).map_fun f xs

private theorem hullValCoord {k : ℕ} (t : Fin 3) (a : ℕ) (x : HullK Hc k)
    (y : (wit Hc k).M) (hxy : Hull83.hullVal (wit Hc k).v x = y) :
    Hull83.hullVal (wit Hc k).v (Language.Structure.funMap (SL.coord t a) ![x]) =
      Language.Structure.funMap (SL.coord t a) ![y] := by
  rw [hullVal_funMap]
  congr 1
  funext i
  fin_cases i
  exact hxy

private theorem chartArrowComm {A B : SystemObject K S} (f : SystemArrow K S A B)
    {i j : S.Vertex} (h : S.specified i j) (x : (A.obj i).carrier) :
    f.onVertex j (A.edge h x) = B.edge h (f.onVertex i x) :=
  congrFun (congrArg DFunLike.coe (f.comm h)) x

private theorem lexSumEmb_comm {A B C D : Type u} [LinearOrder A] [LinearOrder B]
    [LinearOrder C] [LinearOrder D] {E : Type u} (left : A ↪o C) (right : B ↪o D)
    (f : C ⊕ₗ D → E) (g : A ⊕ₗ B → E)
    (hl : ∀ a, f (Sum.inlₗ (left a)) = g (Sum.inlₗ a))
    (hr : ∀ b, f (Sum.inrₗ (right b)) = g (Sum.inrₗ b)) :
    ∀ x, f (lexSumEmb83 left right x) = g x := by
  intro x
  induction x using Lex.rec with | _ x => ?_
  rcases x with a | b
  · exact hl a
  · exact hr b

/-- **One witness sample computes both levels** (3365 "Representation equalities concern fixed
finite tuples of terms and therefore hold in actual homogeneous samples"): in the expanded witness
sample of level `k`, `ι_k` and `λ_k` are the factorizations of `X → Y` and `Y → L` through the
charts. -/
theorem level_emb2 (k : ℕ) :
    ∃ (θ0 : ∀ v, ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier)
      (θ1 : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier),
      ((∀ v, K.Strong (θ0 v)) ∧ (∀ v ρ, RJZk Hc k v ρ (θ0 v ρ)) ∧
        (∀ v ρ ρ', RJZk Hc k v ρ ρ' → θ0 v ρ = ρ') ∧
        ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
          θ0 j ((W.template.present (G Hc 0 k)).edge h ρ) =
            (W.template.present (G Hc 1 k)).edge h (θ0 i ρ)) ∧
      ((∀ v, K.Strong (θ1 v)) ∧ (∀ v ρ, RZLk Hc k v ρ (θ1 v ρ)) ∧
        (∀ v ρ σ, RZLk Hc k v ρ σ → θ1 v ρ = σ) ∧
        ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
          θ1 j ((W.template.present (G Hc 1 k)).edge h ρ) =
            (W.template.present (GLk Hc k)).edge h (θ1 i ρ)) ∧
      ∀ v ρ, θ1 v (θ0 v ρ) =
        (W.template.onOrder (sumLexEmbedLeftIncl (G Hc 0 k) (G Hc 2 k))).onVertex v ρ := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0,
    l1, l2,
    ev0, ev1, -, -, rZ, rL⟩, -⟩ := SL.expands _ (wit Hc k).mem
  -- the chart orders of the hull sit in the sample orders
  have hj : ∀ g : G Hc 0 k, ∃ j, cJ j = hv Hc g := fun g => (c0 _).1 g.2.1
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.2.1
  have hw : ∀ g : G Hc 2 k, ∃ w, cL (toLex (Sum.inr w)) = hv Hc g := by
    intro g
    obtain ⟨z, hz⟩ := (c2 _).1 g.2.1
    induction z using Lex.rec with | _ z => ?_
    rcases z with j | w
    · exact absurd ((c0 _).2 ⟨j, (hLJ j).symm.trans hz⟩) (g.2.2 rfl)
    · exact ⟨w, hz⟩
  choose j hj using hj
  choose z hz using hz
  choose w hw using hw
  let e0 : G Hc 0 k ↪o Sm.J.α := OrderEmbedding.ofStrictMono j (fun a b hab => (l0 _ _).1 (by
    rw [hj, hj]; exact hab))
  let e1 : G Hc 1 k ↪o Sm.Z.α := OrderEmbedding.ofStrictMono z (fun a b hab => (l1 _ _).1 (by
    rw [hz, hz]; exact hab))
  let e2 : G Hc 2 k ↪o Sm.Wo.α := OrderEmbedding.ofStrictMono w (fun a b hab =>
    Sum.Lex.inr_lt_inr_iff.1 ((l2 _ _).1 (by rw [hw, hw]; exact hab)))
  let e02 : GLk Hc k ↪o Sm.J.α ⊕ₗ Sm.Wo.α := lexSumEmb83 e0 e2
  have he02 : ∀ x, cL (e02 x) = hvL Hc x :=
    lexSumEmb_comm e0 e2 cL (hvL Hc) (fun x => (hLJ _).trans (hj x)) hw
  let F := W.template
  let φv := fun v => ((Sm.M.incl.onVertex v).comp ((Sm.eJ v).toEmbedding.comp
    ((F.onOrder e0).onVertex v)) :
      ((F.present (G Hc 0 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  let ψv := fun v => ((Sm.eZ v).toEmbedding.comp ((F.onOrder e1).onVertex v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  let ψLv := fun v => ((Sm.eL v).toEmbedding.comp ((F.onOrder e02).onVertex v) :
      ((F.present (GLk Hc k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.L).obj v).carrier)
  let φLv := fun v => ((Sm.toL.onVertex v).comp (ψv v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.L).obj v).carrier)
  have eφ : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      φv j ((F.present (G Hc 0 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.M.Y).edge h (φv i ρ) := by
    intro i j h ρ
    change Sm.M.incl.onVertex j (Sm.eJ j ((F.onOrder e0).onVertex j _)) = _
    rw [chartArrowComm, ← Sm.eJ_edge, chartArrowComm]
    rfl
  have eψ : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      ψv j ((F.present (G Hc 1 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.M.Y).edge h (ψv i ρ) := by
    intro i j h ρ
    change Sm.eZ j ((F.onOrder e1).onVertex j _) = _
    rw [chartArrowComm, ← Sm.eZ_edge]
    rfl
  have eψL : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      ψLv j ((F.present (GLk Hc k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.L).edge h (ψLv i ρ) := by
    intro i j h ρ
    change Sm.eL j ((F.onOrder e02).onVertex j _) = _
    rw [chartArrowComm, ← Sm.eL_edge]
    rfl
  have eφL : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      φLv j ((F.present (G Hc 1 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.L).edge h (φLv i ρ) := by
    intro i j h ρ
    change Sm.toL.onVertex j (ψv j _) = _
    rw [eψ, chartArrowComm]
    rfl
  have perv : ∀ v, (∃ θ : ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier,
      K.Strong θ ∧ (∀ ρ, RJZk Hc k v ρ (θ ρ)) ∧ (∀ ρ ρ', RJZk Hc k v ρ ρ' → θ ρ = ρ') ∧
        ∀ ρ, ψv v (θ ρ) = φv v ρ) ∧
    (∃ θ : ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier,
      K.Strong θ ∧ (∀ ρ, RZLk Hc k v ρ (θ ρ)) ∧ (∀ ρ σ, RZLk Hc k v ρ σ → θ ρ = σ) ∧
        ∀ ρ, ψLv v (θ ρ) = φLv v ρ) := by
   intro v
   let φ := φv v
   let ψ := ψv v
   let ψL := ψLv v
   let φL := φLv v
   have F0 : ∀ l (g : Fin (SL.fs.arity v l) → G Hc 0 k) (hg : StrictMono g),
       Language.Structure.funMap (SL.evalFn 0 v l) (fun a => hv Hc (g a)) =
         occ ⟨v, φ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
     intro l g hg
     have e : (fun a => hv Hc (g a)) = cJ ∘ (e0 ∘ g) := funext fun a => (hj (g a)).symm
     rw [e, ev0 v l _ (e0.strictMono.comp hg)]
     change _ = occ ⟨v, Sm.M.incl.onVertex v (Sm.eJ v ((F.onOrder e0).onVertex v _))⟩
     rw [SL.fs.realize_map]
   have F1 : ∀ l (g : Fin (SL.fs.arity v l) → G Hc 1 k) (hg : StrictMono g),
       Language.Structure.funMap (SL.evalFn 1 v l) (fun a => hv Hc (g a)) =
         occ ⟨v, ψ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
     intro l g hg
     have e : (fun a => hv Hc (g a)) = cZ ∘ (e1 ∘ g) := funext fun a => (hz (g a)).symm
     rw [e, ev1 v l _ (e1.strictMono.comp hg)]
     change _ = occ ⟨v, Sm.eZ v ((F.onOrder e1).onVertex v _)⟩
     rw [SL.fs.realize_map]
   have occv : ∀ {a b}, occ ⟨v, a⟩ = occ ⟨v, b⟩ → a = b := fun h => by
     have := hocc h
     simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
     exact this
   refine ⟨?_, ?_⟩
   · -- `ι_k`
     have hchar : ∀ ρ ρ', RJZk Hc k v ρ ρ' → ψ ρ' = φ ρ := by
       rintro _ _ ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩
       rw [F0 l g hg, F1 l' g' hg'] at he
       exact occv he
     have hex : ∀ ρ, ∃ ρ', RJZk Hc k v ρ ρ' := by
       intro ρ
       obtain ⟨⟨l, g, hg⟩, rfl⟩ := SL.fs.realize_surjective v ρ
       obtain ⟨t, -, hco, -, hreal⟩ := rZ v (φ (SL.fs.realize v ⟨l, g, hg⟩))
       let Th : HullK Hc k := Language.Structure.funMap (SL.evalFn 0 v l) (fun a => (g a).1)
       have hTh : Hull83.hullVal (wit Hc k).v Th = occ ⟨v, φ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
         rw [hullVal_funMap, ← F0]
       have hd : ∀ a : Fin (SL.fs.arity v t.label), Hull83.hullVal (wit Hc k).v
           (Language.Structure.funMap (SL.coord 1 a) ![Th]) = cZ (t.pos a) := by
         intro a
         exact (hullValCoord Hc 1 a Th _ hTh).trans (hco a)
       let c : Fin (SL.fs.arity v t.label) → G Hc 1 k := fun a =>
         ⟨Language.Structure.funMap (SL.coord 1 a) ![Th],
           ⟨(c1 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
       have hec : ∀ a, e1 (c a) = t.pos a := fun a => iZ ((hz (c a)).trans (hd a))
       have hc : StrictMono c := fun a b hab => e1.lt_iff_lt.1 (by
         rw [hec, hec]; exact t.increasing hab)
       refine ⟨SL.fs.realize v ⟨t.label, c, hc⟩, l, g, hg, t.label, c, hc, rfl, rfl, ?_⟩
       rw [F0 l g hg, F1 t.label c hc]
       congr 2
       change Sm.eZ v ((F.onOrder e1).onVertex v _) = _
       rw [SL.fs.realize_map]
       have : (⟨t.label, e1 ∘ c, e1.strictMono.comp hc⟩ :
           SupportTerm (SL.fs.Lab v) (SL.fs.arity v) Sm.Z.α) = t :=
         SupportTerm.ext rfl (heq_of_eq (funext hec))
       rw [this, hreal]
       exact (Sm.eZ v).apply_symm_apply _
     have hφs : K.Strong φ := K.strong_trans _ _ (K.transport_strong _ _
       ((F.onOrder e0).onVertex_strong v)) (Sm.M.incl.onVertex_strong v)
     have hψs : K.Strong ψ := K.transport_strong _ _ ((F.onOrder e1).onVertex_strong v)
     exact strongEmbOfTotalRelation φ ψ hφs hψs _ hex hchar
   · -- `λ_k`
     have hchar : ∀ ρ σ, RZLk Hc k v ρ σ → ψL σ = φL ρ := by
       rintro _ _ ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩
       rw [F1 l' g' hg'] at htag hco
       obtain ⟨t, -, huniq, hco', -, hreal⟩ := rL v (ψ (SL.fs.realize v ⟨l', g', hg'⟩))
       obtain rfl := huniq l'' htag
       have hq' : ∀ a, e02 (q a) = t.pos a := fun a =>
         iL ((he02 _).trans ((hco a).symm.trans (hco' a)))
       change Sm.eL v ((F.onOrder e02).onVertex v _) = Sm.toL.onVertex v (ψ _)
       rw [SL.fs.realize_map]
       have : (⟨t.label, e02 ∘ q, e02.strictMono.comp hq⟩ :
           SupportTerm (SL.fs.Lab v) (SL.fs.arity v) (Sm.J.α ⊕ₗ Sm.Wo.α)) = t :=
         SupportTerm.ext rfl (heq_of_eq (funext hq'))
       rw [this, hreal]
       exact (Sm.eL v).apply_symm_apply _
     have hex : ∀ ρ, ∃ σ, RZLk Hc k v ρ σ := by
       intro ρ
       obtain ⟨⟨l', g', hg'⟩, rfl⟩ := SL.fs.realize_surjective v ρ
       obtain ⟨t, htag, -, hco, -, -⟩ := rL v (ψ (SL.fs.realize v ⟨l', g', hg'⟩))
       let Th : HullK Hc k := Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).1)
       have hTh : Hull83.hullVal (wit Hc k).v Th = occ ⟨v, ψ (SL.fs.realize v ⟨l', g', hg'⟩)⟩ := by
         rw [hullVal_funMap, ← F1]
       let d : Fin (SL.fs.arity v t.label) → HullK Hc k := fun a =>
         Language.Structure.funMap (SL.coord 2 a) ![Th]
       have hd : ∀ a, Hull83.hullVal (wit Hc k).v (d a) = cL (t.pos a) := by
         intro a
         exact (hullValCoord Hc 2 a Th _ hTh).trans (hco a)
       have hd2 : ∀ a, Language.Structure.RelMap (SL.isChart 2) ![Hull83.hullVal (wit Hc k).v (d
         a)] :=
         fun a => (c2 _).2 ⟨t.pos a, (hd a).symm⟩
       let q : Fin (SL.fs.arity v t.label) → GLk Hc k := fun a =>
         if h : Language.Structure.RelMap (SL.isChart 0) ![Hull83.hullVal (wit Hc k).v (d a)] then
           toLex (Sum.inl ⟨d a, ⟨h, fun h' => absurd h' (by decide)⟩⟩)
         else toLex (Sum.inr ⟨d a, ⟨hd2 a, fun _ => h⟩⟩)
       have hqv : ∀ a, hvL Hc (q a) = Hull83.hullVal (wit Hc k).v (d a) := by
         intro a
         simp only [q]
         split_ifs <;> rfl
       have hq' : ∀ a, e02 (q a) = t.pos a := fun a => iL (((he02 _).trans (hqv a)).trans (hd a))
       have hq : StrictMono q := fun a b hab => e02.lt_iff_lt.1 (by
         rw [hq', hq']; exact t.increasing hab)
       refine ⟨SL.fs.realize v ⟨t.label, q, hq⟩, l', g', hg', t.label, q, hq, rfl, rfl, ?_, ?_⟩
       · rw [F1 l' g' hg']; exact htag
       · intro a
         rw [F1 l' g' hg', hco a, ← hd a, ← hqv a]
     have hψs : K.Strong ψ := K.transport_strong _ _ ((F.onOrder e1).onVertex_strong v)
     have hφs : K.Strong φL := K.strong_trans _ _ hψs (Sm.toL.onVertex_strong v)
     have hψLs : K.Strong ψL := K.transport_strong _ _ ((F.onOrder e02).onVertex_strong v)
     exact strongEmbOfTotalRelation φL ψL hφs hψLs _ hex hchar
  choose θ0 hθ0 using fun v => (perv v).1
  choose θ1 hθ1 using fun v => (perv v).2
  refine ⟨θ0, θ1, ⟨fun v => (hθ0 v).1, fun v => (hθ0 v).2.1, fun v => (hθ0 v).2.2.1, ?_⟩,
    ⟨fun v => (hθ1 v).1, fun v => (hθ1 v).2.1, fun v => (hθ1 v).2.2.1, ?_⟩, ?_⟩
  rotate_left 2
  · intro v ρ
    apply (ψLv v).injective
    rw [(hθ1 v).2.2.2]
    change Sm.toL.onVertex v (ψv v (θ0 v ρ)) = _
    rw [(hθ0 v).2.2.2]
    change Sm.toL.onVertex v (Sm.M.incl.onVertex v (Sm.eJ v ((F.onOrder e0).onVertex v ρ))) =
      Sm.eL v ((F.onOrder e02).onVertex v _)
    rw [Sm.overX, ← F.onOrder_comp, ← F.onOrder_comp]
    rfl
  · intro i j h ρ
    apply (ψv j).injective
    rw [(hθ0 j).2.2.2, eφ, eψ, (hθ0 i).2.2.2]
  · intro i j h ρ
    apply (ψLv j).injective
    rw [(hθ1 j).2.2.2, eφL, eψL, (hθ1 i).2.2.2]

theorem level_emb (k : ℕ) :
    (∃ θ : ∀ v, ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier,
      (∀ v, K.Strong (θ v)) ∧ (∀ v ρ, RJZk Hc k v ρ (θ v ρ)) ∧
      (∀ v ρ ρ', RJZk Hc k v ρ ρ' → θ v ρ = ρ') ∧
      ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
        θ j ((W.template.present (G Hc 0 k)).edge h ρ) =
          (W.template.present (G Hc 1 k)).edge h (θ i ρ)) ∧
    (∃ θ : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier,
      (∀ v, K.Strong (θ v)) ∧ (∀ v ρ, RZLk Hc k v ρ (θ v ρ)) ∧
      (∀ v ρ σ, RZLk Hc k v ρ σ → θ v ρ = σ) ∧
      ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
        θ j ((W.template.present (G Hc 1 k)).edge h ρ) =
          (W.template.present (GLk Hc k)).edge h (θ i ρ)) := by
  obtain ⟨θ0, θ1, h0, h1, -⟩ := level_emb2 Hc k
  exact ⟨⟨θ0, h0⟩, ⟨θ1, h1⟩⟩

theorem hv_hG {t : Fin 3} {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (x : G Hc t k) :
    hv Hc (hG Hc t e x) = hm Hc e x.1 := rfl

theorem fun_hm {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) {n : ℕ} (f : SL.L.Functions n)
    (xs : Fin n → HullK Hc k) :
    Language.Structure.funMap f (fun a =>
      hm Hc e (xs a)) = hm Hc e (Language.Structure.funMap f xs) :=
  ((hm Hc e).map_fun f xs).symm

theorem fun_hv {k : ℕ} {n : ℕ} (f : SL.L.Functions n) (xs : Fin n → HullK Hc k) :
    Language.Structure.funMap f (fun a => Hull83.hullVal (wit Hc k).v (xs a)) =
      Hull83.hullVal (wit Hc k).v (Language.Structure.funMap f xs) :=
  ((Hull83.hullEmb (wit Hc k).v).map_fun f xs).symm

theorem fun1 {M : Type u} {N : Type u} [SL.L.Structure M] [SL.L.Structure N] (φ : M ↪[SL.L] N)
    (f : SL.L.Functions 1) (x : M) :
    Language.Structure.funMap f ![φ x] = φ (Language.Structure.funMap f ![x]) := by
  rw [φ.map_fun]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The relation of `ι` is carried by the hull maps (3360 coherence: the hulls of a sample are
compatible along inclusions of index sets). -/
theorem RJZk_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ ρ'
    (h : RJZk Hc k v ρ ρ') :
    RJZk Hc l v ((W.template.onOrder (hG Hc 0 e)).onVertex v ρ)
      ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ') := by
  obtain ⟨l0, g, hg, l', g', hg', rfl, rfl, he⟩ := h
  refine ⟨l0, hG Hc 0 e ∘ g, (hG Hc 0 e).strictMono.comp hg, l', hG Hc 1 e ∘ g',
    (hG Hc 1 e).strictMono.comp hg', (SL.fs.realize_map (hG Hc 0 e) v ⟨l0, g, hg⟩).symm,
    (SL.fs.realize_map (hG Hc 1 e) v ⟨l', g', hg'⟩).symm, ?_⟩
  simp only [Function.comp_apply, hv_hG]
  rw [fun_hm, fun_hm]
  congr 1
  apply Hull83.hullVal_injective (wit Hc k).v
  rw [← fun_hv, ← fun_hv]
  exact he

/-- The transitions of the positions of `J + W`. -/
noncomputable def hGL {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) : GLk Hc k ↪o GLk Hc l :=
  lexSumEmb83 (hG Hc 0 e) (hG Hc 2 e)

theorem qv_hGL {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (x : GLk Hc k) :
    hvL Hc (hGL Hc e x) = hm Hc e (qv Hc x) := by
  induction x using Lex.rec with | _ x => ?_
  rcases x with x | x <;> rfl

/-- The relation of `λ` is carried by the hull maps. -/
theorem RZLk_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ σ
    (h : RZLk Hc k v ρ σ) :
    RZLk Hc l v ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ)
      ((W.template.onOrder (hGL Hc e)).onVertex v σ) := by
  obtain ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := h
  refine ⟨l', hG Hc 1 e ∘ g', (hG Hc 1 e).strictMono.comp hg', l'', hGL Hc e ∘ q,
    (hGL Hc e).strictMono.comp hq, (SL.fs.realize_map (hG Hc 1 e) v ⟨l', g', hg'⟩).symm,
    (SL.fs.realize_map (hGL Hc e) v ⟨l'', q, hq⟩).symm, ?_, ?_⟩
  · simp only [Function.comp_apply, hv_hG]
    rw [fun_hm]
    refine (emb_rel1 (hm Hc e) _ _).2 ?_
    refine (emb_rel1 (Hull83.hullEmb (wit Hc k).v) _ _).1 ?_
    rw [Hull83.hullEmb_apply, ← fun_hv]
    exact htag
  · intro a
    simp only [Function.comp_apply, hv_hG]
    rw [fun_hm, fun1, qv_hGL]
    congr 1
    apply Hull83.hullVal_injective (wit Hc k).v
    refine ((fun1 (Hull83.hullEmb (L := SL.L) (wit Hc k).v) _ _).symm.trans ?_)
    rw [Hull83.hullEmb_apply, ← fun_hv, ← hvL_eq]
    exact hco a

end Level

/-- **The glued transports** (3364-3370): the finite-level factorizations glue over the chart
colimits (`OCol83.template_glue`) to embeddings determined by `RelJZ`/`RelZL`, every point has a
related image, and the glued maps are strong (`OCol83.template_glue_strong`: "the full component
map is a directed union of these strong maps"). -/
theorem xy_glued (Hc : Hulls83G SL) :
    ∃ (ι : XYιT Hc) (lam : XYlamT Hc), IsXYι Hc ι ∧ IsXYlam Hc lam ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v)) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v x, ∃ y, RelJZ Hc I v x y) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v y, ∃ w, RelZL Hc I v y w) := by
  classical
  let F := W.template
  choose θ0' hθ0' using fun k => (level_emb Hc k).1
  choose θ1' hθ1' using fun k => (level_emb Hc k).2
  let θ0 := fun k v => θ0' k v
  let θ1 := fun k v => θ1' k v
  have hθ0 : ∀ k v, K.Strong (θ0 k v) ∧ (∀ ρ, RJZk Hc k v ρ (θ0 k v ρ)) ∧
      ∀ ρ ρ', RJZk Hc k v ρ ρ' → θ0 k v ρ = ρ' :=
    fun k v => ⟨(hθ0' k).1 v, (hθ0' k).2.1 v, (hθ0' k).2.2.1 v⟩
  have hθ1 : ∀ k v, K.Strong (θ1 k v) ∧ (∀ ρ, RZLk Hc k v ρ (θ1 k v ρ)) ∧
      ∀ ρ σ, RZLk Hc k v ρ σ → θ1 k v ρ = σ :=
    fun k v => ⟨(hθ1' k).1 v, (hθ1' k).2.1 v, (hθ1' k).2.2.1 v⟩
  have c0 : ∀ v {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      θ0 l v ((F.onOrder (hG Hc 0 e)).onVertex v x) = (F.onOrder (hG Hc 1 e)).onVertex v (θ0 k v
        x) :=
    fun v k l e x => (hθ0 l v).2.2 _ _ (RJZk_map Hc e v _ _ ((hθ0 k v).2.1 x))
  have c1 : ∀ v {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      θ1 l v ((F.onOrder (hG Hc 1 e)).onVertex v x) = (F.onOrder (hGL Hc e)).onVertex v (θ1 k v
        x) :=
    fun v k l e x => (hθ1 l v).2.2 _ _ (RZLk_map Hc e v _ _ ((hθ1 k v).2.1 x))
  have g0 := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_glue F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v (hG Hc 1) (Ch Hc 1 I)
      (chι Hc 1 I) (fun {s t} hst => OCol83.iota_compat (OCol83.phiH (hG Hc 1) I)
        (OCol83.phiH_comp (hG Hc 1) (hG_comp Hc 1) I) (OCol83.phiH_id (hG Hc 1) (hG_id Hc 1) I) hst)
      (θ0 · v) (c0 v)
  have g1 := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_glue F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v (hGL Hc)
      (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (fun s => lexSumEmb83 (chι Hc 0 I s) (chι Hc 2 I s))
      (fun {s t} hst => by
        ext x
        induction x using Lex.rec with | _ x => ?_
        rcases x with x | x
        · exact congrArg (fun y => toLex (Sum.inl y)) (OCol83.iota_comp (OCol83.phiH (hG Hc 0) I)
          (OCol83.phiH_comp (hG Hc 0) (hG_comp Hc 0) I) (OCol83.phiH_id (hG Hc 0) (hG_id Hc 0) I)
          hst x)
        · exact congrArg (fun y => toLex (Sum.inr y)) (OCol83.iota_comp (OCol83.phiH (hG Hc 2) I)
          (OCol83.phiH_comp (hG Hc 2) (hG_comp Hc 2) I) (OCol83.phiH_id (hG Hc 2) (hG_id Hc 2) I)
          hst x))
      (θ1 · v) (c1 v)
  refine ⟨fun I _ _ v => (g0 I v).choose, fun I _ _ v => (g1 I v).choose, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · intro I _ _ v
    exact OCol83.template_glue_strong F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v
      (Ch Hc 1 I) (chι Hc 1 I) (θ0 · v) _ (g0 I v).choose_spec (fun k => (hθ0 k v).1)
  · intro I _ _ v
    exact OCol83.template_glue_strong F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (fun s => lexSumEmb83 (chι Hc 0 I s) (chι Hc 2 I s)) (θ1 · v) _
      (g1 I v).choose_spec (fun k => (hθ1 k v).1)
  · intro I _ _ v x
    obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v x
    obtain ⟨l, g, hg, l', g', hg', rfl, -, he⟩ := (hθ0 _ v).2.1 ρ
    exact ⟨_, u, l, g, hg, l', g', hg', (SL.fs.realize_map (chι Hc 0 I u) v ⟨l, g, hg⟩).symm,
      rfl, he⟩
  · intro I _ _ v y
    obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v y
    obtain ⟨l', g', hg', l'', q, hq, rfl, -, htag, hco⟩ := (hθ1 _ v).2.1 ρ
    exact ⟨_, u, l', g', hg', l'', q, hq, (SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩).symm,
      rfl, htag, hco⟩
  · intro I _ _ v x y ⟨u, l, g, hg, l', g', hg', hx, hy, he⟩
    subst hx hy
    have e1 := (SL.fs.realize_map (chι Hc 0 I u) v ⟨l, g, hg⟩).symm
    have e2 := SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩
    refine (congrArg _ e1).trans (((g0 I v).choose_spec u _).trans ?_)
    refine Eq.trans ?_ e2
    congr 1
    exact (hθ0 _ v).2.2 _ _ ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩
  · intro I _ _ v y w ⟨u, l', g', hg', l'', q, hq, hy, hw, htag, hco⟩
    subst hy hw
    have e1 := (SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩).symm
    have e2 := SL.fs.realize_map (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u)) v ⟨l'', q, hq⟩
    refine (congrArg _ e1).trans (((g1 I v).choose_spec u _).trans ?_)
    refine Eq.trans ?_ e2
    congr 1
    exact (hθ1 _ v).2.2 _ _ ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩

/-- English (Lemma 8.3 proof, 3364-3366): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples." Every point
has a related image (`RelJZ`, `RelZL`: the representations exist in the witness samples), and the
related images form `τ`-embeddings (the atomic diagram of finitely many points is computed in one
witness sample, where `X → Y → L` are embeddings).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_embed_general (Hc : Hulls83G SL) :
    ∃ (ι : XYιT Hc) (lam : XYlamT Hc), IsXYι Hc ι ∧ IsXYlam Hc lam := by
  obtain ⟨ι, lam, hι, hlam, -⟩ := xy_glued Hc
  exact ⟨ι, lam, hι, hlam⟩

end Charts83G
end AEC
