/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbBase
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbSucc
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLimit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLeRefl
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLeTrans
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbEngine

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the whole branch: transfinite recursion over the levels, from the root through successor
  and limit steps.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. ... At limit nodes take unions
  along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
  {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs}
  {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)} {J : Type u} {b : J → Bool}

/-- An arrow between stages of a branch, tagged with its end stages; none is the identity
(bookkeeping for the recursion of infra_11_10_tb_branch, aec.tex 4494). -/
abbrev TbTagged (w : TbWitness Gb hμ X labs hlabs) (f : β → Occurrence K S (W.asSystem hμ X))
    (b : J → Bool) : Type _ :=
  Option (Σ p : TbStage w f b × TbStage w f b, GeometricArrow K (Gb.G p.1.V) (Gb.G p.2.V))

open Classical in
/-- Composition of tagged arrows (meaningful on composable pairs). -/
noncomputable def TbTagged.comp : TbTagged w f b → TbTagged w f b → TbTagged w f b
  | none, y => y
  | some x, none => some x
  | some ⟨(a, a'), g1⟩, some ⟨(c, c'), g2⟩ =>
    if h : a' = c then some ⟨(a, c'), g1.compArrow
      (cast (congrArg (fun z : TbStage w f b => GeometricArrow K (Gb.G z.V) (Gb.G c'.V)) h.symm)
        g2)⟩
    else none

/-- A tagged arrow is an arrow of the branch from s to t. -/
def TbTagged.Arr (s t : TbStage w f b) : TbTagged w f b → Prop
  | none => s = t
  | some ⟨(a, a'), g⟩ => a = s ∧ a' = t ∧ TbLe a a' g

/-- The geometric arrow of a tagged arrow from s to t. -/
noncomputable def TbTagged.toArr (s t : TbStage w f b) :
    (m : TbTagged w f b) → TbTagged.Arr s t m → GeometricArrow K (Gb.G s.V) (Gb.G t.V)
  | none, h => cast (congrArg (fun z : TbStage w f b => GeometricArrow K (Gb.G s.V) (Gb.G z.V)) h)
      (GeometricArrow.idArrow _)
  | some ⟨(a, a'), g⟩, h => cast (by rw [h.1, h.2.1]) g


/-- The branch `b` (aec.tex 4494): a stage that has passed every level, for a well-ordered set
of fewer than `μ` levels. -/
theorem infra_11_10_tb_branch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ)
    [LinearOrder J] [WellFoundedLT J] (hJ : #J < μ) :
    ∃ a : TbStage w f b, a.done = Set.univ := by
  -- aec.tex 4494: "Build a tree of extensions of X at level µ. ... At limit nodes take unions
  -- along the branch." A coherent chain over WithTop J by well-founded recursion
  -- (infra_11_10_tb_engine): the root is tb_base, a successor passes the level by tb_succ, a
  -- limit is the union tb_limit.
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hGAext : ∀ {A B : W.Object μ hμ} (x y : GeometricArrow K (Gb.G A) (Gb.G B)),
      (∀ t, x.onVertex t = y.onVertex t) → x = y := by
    intro A B x y h
    obtain ⟨o1, _, _, _, _⟩ := x
    obtain ⟨o2, _, _, _, _⟩ := y
    have : o1 = o2 := funext h
    subst this
    rfl
  have hcassoc : ∀ {A B C E : W.Object μ hμ} (x : GeometricArrow K (Gb.G A) (Gb.G B))
      (y : GeometricArrow K (Gb.G B) (Gb.G C)) (z : GeometricArrow K (Gb.G C) (Gb.G E)),
      (x.compArrow y).compArrow z = x.compArrow (y.compArrow z) := by
    intro A B C E x y z
    apply hGAext
    intro t
    simp only [GeometricArrow.compArrow_onVertex]
    rfl
  have hcompE : ∀ (s t u : TbStage w f b) (g1 : GeometricArrow K (Gb.G s.V) (Gb.G t.V))
      (g2 : GeometricArrow K (Gb.G t.V) (Gb.G u.V)),
      TbTagged.comp (some ⟨(s, t), g1⟩) (some ⟨(t, u), g2⟩) = some ⟨(s, u), g1.compArrow g2⟩ := by
    intro s t u g1 g2
    simp [TbTagged.comp]
  have hle1 : ∀ s t (m : TbTagged w f b) (h : TbTagged.Arr s t m),
      TbLe s t (TbTagged.toArr s t m h) := by
    intro s t m h
    rcases m with _ | ⟨⟨a, a'⟩, g⟩
    · obtain rfl : s = t := h
      exact infra_11_10_tb_le_refl s
    · obtain ⟨rfl, rfl, hg⟩ := h
      exact hg
  have htoCongr : ∀ s t (m m' : TbTagged w f b) (e : m = m') (h : TbTagged.Arr s t m),
      TbTagged.toArr s t m h = TbTagged.toArr s t m' (e ▸ h) := by
    intro s t m m' e h
    subst e
    rfl
  have hcomp : ∀ (s t u : TbStage w f b) (fm gm : TbTagged w f b) (hf : TbTagged.Arr s t fm)
      (hg : TbTagged.Arr t u gm) (hfg : TbTagged.Arr s u (TbTagged.comp fm gm)) tt x,
      (TbTagged.toArr s u _ hfg).onVertex tt x =
        (TbTagged.toArr t u gm hg).onVertex tt ((TbTagged.toArr s t fm hf).onVertex tt x) := by
    intro s t u fm gm hf hg hfg tt x
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩
    · obtain rfl : s = t := hf
      obtain rfl : s = u := hg
      rfl
    · obtain rfl : s = t := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      rfl
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain rfl : _ = u := hg
      rfl
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      rw [htoCongr _ _ _ _ (hcompE _ _ _ g1 g2) hfg]
      change (g1.compArrow g2).onVertex tt x = g2.onVertex tt (g1.onVertex tt x)
      rw [GeometricArrow.compArrow_onVertex]
      rfl
  have hArrComp : ∀ {s t u : TbStage w f b} {fm gm : TbTagged w f b}, TbTagged.Arr s t fm →
      TbTagged.Arr t u gm → TbTagged.Arr s u (TbTagged.comp fm gm) := by
    intro s t u fm gm hf hg
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩
    · obtain rfl : s = t := hf
      exact hg
    · obtain rfl : s = t := hf
      exact hg
    · obtain ⟨rfl, rfl, h1⟩ := hf
      obtain rfl : _ = u := hg
      exact ⟨rfl, rfl, h1⟩
    · obtain ⟨rfl, rfl, h1⟩ := hf
      obtain ⟨rfl, rfl, h2⟩ := hg
      rw [hcompE]
      exact ⟨rfl, rfl, infra_11_10_tb_le_trans h1 h2⟩
  have hidr : ∀ fm : TbTagged w f b, TbTagged.comp fm none = fm := by
    intro fm
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rfl
  have hassoc : ∀ {s t u v : TbStage w f b} {fm gm hm : TbTagged w f b}, TbTagged.Arr s t fm →
      TbTagged.Arr t u gm → TbTagged.Arr u v hm →
      TbTagged.comp (TbTagged.comp fm gm) hm = TbTagged.comp fm (TbTagged.comp gm hm) := by
    intro s t u v fm gm hm hf hg hh
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩ <;>
      rcases hm with _ | ⟨⟨d, d'⟩, g3⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [hidr, hidr]
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      obtain ⟨rfl, rfl, -⟩ := hh
      rw [hcompE, hcompE, hcompE, hcompE, hcassoc]
  have hcompSome : ∀ (s t u : TbStage w f b) (fm : TbTagged w f b) (hf : TbTagged.Arr s t fm)
      (G1 : GeometricArrow K (Gb.G t.V) (Gb.G u.V)) (G0 : GeometricArrow K (Gb.G s.V) (Gb.G u.V)),
      (∀ tt x, G1.onVertex tt ((TbTagged.toArr s t fm hf).onVertex tt x) = G0.onVertex tt x) →
      TbTagged.comp fm (some ⟨(t, u), G1⟩ : TbTagged w f b) =
        (some ⟨(s, u), G0⟩ : TbTagged w f b) := by
    intro s t u fm hf G1 G0
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩
    · obtain rfl : s = t := hf
      intro H
      change (some ⟨(s, u), G1⟩ : TbTagged w f b) = some ⟨(s, u), G0⟩
      rw [hGAext G1 G0 (fun tt => by ext x; exact H tt x)]
    · obtain ⟨rfl, rfl, -⟩ := hf
      intro H
      rw [hcompE, hGAext (g1.compArrow G1) G0 (fun tt => by
        ext x; rw [GeometricArrow.compArrow_onVertex]; exact H tt x)]
  have hdone : ∀ s t (m : TbTagged w f b), TbTagged.Arr s t m → s.done ⊆ t.done := by
    intro s t m h
    obtain ⟨_, _, _, _, _, _, h6, _⟩ := hle1 s t m h
    exact h6
  have hIio : ∀ k : WithTop J, #(Set.Iio k) < μ := by
    intro k
    refine (mk_set_le _).trans_lt ?_
    change #(Option J) < μ
    rw [mk_option]
    exact add_lt_of_lt hμinf hJ (one_lt_aleph0.trans_le hμinf)
  have hsucc : ∀ (s : TbStage w f b) (η : J), ∃ (a' : TbStage w f b)
      (kg : GeometricArrow K (Gb.G s.V) (Gb.G a'.V)), TbLe s a' kg ∧ η ∈ a'.done :=
    fun s η => infra_11_10_tb_succ hD hls0 hβ s η
  have hbase := infra_11_10_tb_base w f b hls0
  let s0 : TbStage w f b := hbase.choose
  let sop : WithTop J → TbStage w f b → TbStage w f b × TbTagged w f b := fun β s =>
    if h : β = ⊤ then (s, none) else ((hsucc s (β.untop h)).choose,
      some ⟨(s, (hsucc s (β.untop h)).choose), (hsucc s (β.untop h)).choose_spec.choose⟩)
  let lop : (k : WithTop J) → (Set.Iio k → TbStage w f b) →
      (Set.Iio k → Set.Iio k → TbTagged w f b) → TbStage w f b × (Set.Iio k → TbTagged w f b) :=
    fun k cf mf => if h : ∃ (a : TbStage w f b) (Gs : Set.Iio k → TbTagged w f b),
        (∀ j, TbTagged.Arr (cf j) a (Gs j)) ∧
          ∀ i j, i ≤ j → TbTagged.comp (mf i j) (Gs j) = Gs i
      then (h.choose, h.choose_spec.choose) else (s0, fun _ => none)
  have hsop : ∀ β s, TbTagged.Arr s (sop β s).1 (sop β s).2 := by
    intro β s
    by_cases h : β = ⊤
    · rw [show sop β s = (s, none) from dite_eq_left h]
      exact (rfl : s = s)
    · rw [show sop β s = ((hsucc s (β.untop h)).choose,
          some ⟨(s, (hsucc s (β.untop h)).choose), (hsucc s (β.untop h)).choose_spec.choose⟩)
          from dite_eq_right h]
      exact ⟨rfl, rfl, (hsucc s (β.untop h)).choose_spec.choose_spec.1⟩
  have hlop : ∀ (k : WithTop J), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → TbStage w f b) (mf : Set.Iio k → Set.Iio k → TbTagged w f b),
      (∀ i j, i ≤ j → TbTagged.Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = none) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = TbTagged.comp (mf i j) (mf j l)) →
      (∀ j, TbTagged.Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → TbTagged.comp (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i) := by
    intro k hmin hs cf mf hA' hid hC'
    obtain ⟨j0, hj0⟩ := not_isMin_iff.1 hmin
    have : Nonempty (Set.Iio k) := ⟨⟨j0, hj0⟩⟩
    have hQ : ∃ (a : TbStage w f b) (Gs : Set.Iio k → TbTagged w f b),
        (∀ j, TbTagged.Arr (cf j) a (Gs j)) ∧
          ∀ i j, i ≤ j → TbTagged.comp (mf i j) (Gs j) = Gs i := by
      obtain ⟨a, G, hleG, hcohG⟩ := infra_11_10_tb_limit hD hls0 hβ (hIio k) cf
        (fun i j h => TbTagged.toArr _ _ (mf i j) (hA' i j h)) (fun i j h => hle1 _ _ _ _)
        (fun i j l hij hjl t => by
          ext x
          rw [htoCongr _ _ _ _ (hC' i j l hij hjl) (hA' i l (hij.trans hjl))]
          exact hcomp _ _ _ _ _ (hA' i j hij) (hA' j l hjl) _ t x)
      exact ⟨a, fun j => some ⟨(cf j, a), G j⟩, fun j => ⟨rfl, rfl, hleG j⟩,
        fun i j hij => hcompSome _ _ _ _ (hA' i j hij) (G j) (G i)
          (fun tt x => DFunLike.congr_fun (hcohG i j hij tt) x)⟩
    rw [show lop k cf mf = (hQ.choose, hQ.choose_spec.choose) from dite_eq_left hQ]
    exact hQ.choose_spec.choose_spec
  obtain ⟨hA, -, -⟩ := infra_11_10_tb_engine (ι := WithTop J) s0 none TbTagged.comp sop lop
    TbTagged.Arr (fun s => (rfl : s = s)) hArrComp hidr hassoc hsop hlop
  have key : ∀ k : WithTop J, ∀ η : J, (η : WithTop J) < k →
      η ∈ (infra78EngineObj s0 none TbTagged.comp sop lop k).done := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    intro η hη
    by_cases hc : ∃ j, (η : WithTop J) < j ∧ j < k
    · obtain ⟨j, h1, h2⟩ := hc
      exact hdone _ _ _ (hA j k h2.le) (IH j h2 η h1)
    · have hcov : (η : WithTop J) ⋖ k := ⟨hη, fun j h1 h2 => hc ⟨j, h1, h2⟩⟩
      obtain ⟨hck, -⟩ := infra_78_engine_succ_eq s0 none TbTagged.comp sop lop hcov
      rw [hck]
      have hne : (η : WithTop J) ≠ ⊤ := WithTop.coe_ne_top
      rw [show sop (η : WithTop J) (infra78EngineObj s0 none TbTagged.comp sop lop η) =
          ((hsucc _ ((η : WithTop J).untop hne)).choose,
            some ⟨(_, (hsucc _ ((η : WithTop J).untop hne)).choose),
              (hsucc _ ((η : WithTop J).untop hne)).choose_spec.choose⟩) from dite_eq_right hne]
      have := (hsucc (infra78EngineObj s0 none TbTagged.comp sop lop η)
        ((η : WithTop J).untop hne)).choose_spec.choose_spec.2
      rwa [WithTop.untop_coe] at this
  exact ⟨infra78EngineObj s0 none TbTagged.comp sop lop ⊤,
    Set.eq_univ_of_forall fun η => key ⊤ η (WithTop.coe_lt_top η)⟩

end
end AEC
