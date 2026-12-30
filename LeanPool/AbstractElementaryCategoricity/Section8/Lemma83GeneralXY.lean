/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralCharts

/-!
# Lemma 8.3, any scheme: the term-level transports `X_H → Y_H → L_H` (definitions)

aec.tex 3364-3366: "The evaluation and representation functions give both directions of
generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities concern fixed
finite tuples of terms and therefore hold in actual homogeneous samples."
A point of `F(J_I)` is a label on chart positions `ι_u g` (`g` in the hull of a finite support
`u`); its chart evaluation is a hull element of sort `X`, whose `Z`-representation (the chart
evaluation of `Y` on chart positions of `Z`) gives its image in `F(Z_I)` (`RelJZ`). Likewise the
`J + W`-representation (representation tag and coordinates of chart `2`) of a point of `Y` gives
its image in `F(J_I + W_I)` (`RelZL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the split of
`infra_83_XY_transport_general` into (a) `infra_83_XY_embed_general`, (b)
`infra_83_XY_strong_general`, (c) `infra_83_XY_natural_general`, (d) `infra_83_XY_lam_general`.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u


open FirstOrder Cardinal

/-- The lexicographic sum of two order embeddings (model-independent). -/
def lexSumEmb83 {A A' B B' : Type u} [LinearOrder A] [LinearOrder A'] [LinearOrder B]
    [LinearOrder B'] (f : A ↪o A') (g : B ↪o B') : A ⊕ₗ B ↪o A' ⊕ₗ B' :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.map f g (ofLex x))) (by
    intro a b h
    induction a using Lex.rec with | _ a => ?_
    induction b using Lex.rec with | _ b => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact Sum.Lex.inl_lt_inl_iff.2 (f.strictMono (Sum.Lex.inl_lt_inl_iff.1 h))
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd h (Sum.Lex.not_inr_lt_inl)
    · exact Sum.Lex.inr_lt_inr_iff.2 (g.strictMono (Sum.Lex.inr_lt_inr_iff.1 h)))

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- The colimit injection of the chart order of kind `t` at a finite support `u` of `I`. -/
noncomputable abbrev chι (t : Fin 3) (I : Type u) [LinearOrder I] (u : OCol83.Idx I) :
    G Hc t u.val.card.pred ↪o Ch Hc t I :=
  OCol83.iota (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)
    (OCol83.phiH_id (hG Hc t) (hG_id Hc t) I) u

/-- The value in the witness structure of a hull chart element. -/
noncomputable abbrev hv {t : Fin 3} {k : ℕ} (x : G Hc t k) : (wit Hc k).M :=
  Hull83.hullVal (wit Hc k).v x.val

/-- The value of a hull position of `J + W` (3346 "sorts for the orders and charts"). -/
noncomputable def hvL {k : ℕ} (x : G Hc 0 k ⊕ₗ G Hc 2 k) : (wit Hc k).M :=
  Sum.elim (fun y => hv Hc y) (fun y => hv Hc y) (ofLex x)

/-- **The relation of `ι`** (3364-3366): a point `x` of `F(J_I)` and `y` of `F(Z_I)` are related
when, over one finite support `u`, the chart evaluations of `X` on the `J`-positions of `x` and of
`Y` on the `Z`-positions of `y` agree in the witness structure. -/
def RelJZ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex)
    (x : ((W.template.present (Ch Hc 0 I)).obj v).carrier)
    (y : ((W.template.present (Ch Hc 1 I)).obj v).carrier) : Prop :=
  ∃ (u : OCol83.Idx I) (l : SL.fs.Lab v) (g : Fin (SL.fs.arity v l) → G Hc 0 u.val.card.pred)
    (hg : StrictMono g) (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 u.val.card.pred)
    (hg' : StrictMono g'),
    SL.fs.realize v ⟨l, chι Hc 0 I u ∘ g, (chι Hc 0 I u).strictMono.comp hg⟩ = x ∧
    SL.fs.realize v ⟨l', chι Hc 1 I u ∘ g', (chι Hc 1 I u).strictMono.comp hg'⟩ = y ∧
    Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a)) =
      Language.Structure.funMap (SL.evalFn 0 v l) (fun a => hv Hc (g a))

/-- **The relation of `λ`** (3347 "For each element of a chart choose a representing label and its
finite list of positions"): `y` of `F(Z_I)` and `w` of `F(J_I + W_I)` are related when, over one
finite support, the representation tag and coordinates of chart `J + W` at the chart evaluation of
`y` are the label and positions of `w`. -/
def RelZL (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex)
    (y : ((W.template.present (Ch Hc 1 I)).obj v).carrier)
    (w : ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).obj v).carrier) : Prop :=
  ∃ (u : OCol83.Idx I) (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 u.val.card.pred)
    (hg' : StrictMono g') (l'' : SL.fs.Lab v)
    (q : Fin (SL.fs.arity v l'') → G Hc 0 u.val.card.pred ⊕ₗ G Hc 2 u.val.card.pred)
    (hq : StrictMono q),
    SL.fs.realize v ⟨l', chι Hc 1 I u ∘ g', (chι Hc 1 I u).strictMono.comp hg'⟩ = y ∧
    SL.fs.realize v ⟨l'', lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u) ∘ q,
      (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u)).strictMono.comp hq⟩ = w ∧
    Language.Structure.RelMap (SL.repTag 2 v l'')
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] ∧
    ∀ a : Fin (SL.fs.arity v l''), Language.Structure.funMap (SL.coord 2 a)
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] = hvL Hc (q a)

/-- The type of the transports `ι : F(J_I) → F(Z_I)`. -/
abbrev XYιT : Type (u + 1) := ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 0 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 1 I)).obj v).carrier

/-- The type of the transports `λ : F(Z_I) → F(J_I + W_I)`. -/
abbrev XYlamT : Type (u + 1) := ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 1 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).obj v).carrier

/-- The maps `ι` determined by `RelJZ`. -/
def IsXYι (ι : XYιT Hc) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x y, RelJZ Hc I v x y → ι I v x = y

/-- The maps `λ` determined by `RelZL`. -/
def IsXYlam (lam : XYlamT Hc) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [Nonempty I] v y w, RelZL Hc I v y w → lam I v y = w

end Charts83G
end AEC
