/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.InfraGeneralTailClosedUnderSubclass

/-!
- result: Lemma 7.2 (same-level), amalgamation and retractions
- source: source/openai-tex/build/sections/06-calculus.tex:249
- step: The retraction tail is an eligible subclass.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed
levels, C has amalgamation." `retAmalgamationTail` returns a `Tail`. Its set is the
`testingClosed` class of `general_tail_closed_under` for the testing function of
`general_proposition_6_15`, cut by `labelSup fs < μ` (`eligibleTail` at `succ (labelSup)`).
`infra_general_tail_closed_under_subclass` makes that closure an `EligibleSubclass`, and
`EligibleSubclass.tail` keeps the label cut. The levelwise amalgam and retraction clauses are
those of `retAmalgamationTail`, whose statement is unchanged. -/
theorem infra_72s_ret_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) ∧
        ∀ (A B : W.Object μ (hE.1 hμ))
          (incl : SystemArrow K S (W.asSystem (hE.1 hμ) A) (W.asSystem (hE.1 hμ) B)),
          W.permitted (X := A) (Y := B) incl →
            Nonempty (ApproximateRetraction K S W (hE.1 hμ) A B incl) := by
  classical
  obtain ⟨fs, ⟨G⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW.core C fs G
  obtain ⟨T0, hE0, hT0C, hTg⟩ :=
    General.infra_general_tail_closed_under_subclass hT5 C g
  let α := Order.succ (General.labelSup fs)
  let T := eligibleTail T0 α
  have hE : EligibleSubclass W.eligible T := hE0.tail α
  refine ⟨T, hE, fun μ hμ => (hT0C hμ.1).1, ?_⟩
  intro μ hμ
  have hμT0 : μ ∈ T0 := hμ.1
  have hlabLt : General.labelSup fs < μ := (Order.lt_succ _).trans_le hμ.2
  have hel : μ ∈ W.eligible := hE.1 hμ
  have hμinf := W.eligible_infinite μ hel
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabLt
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  let Pobj := G.pres hel (RetWell μ) hR
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  let cut (i : lvlOrder μ) := missedBlocks μ i
  let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
  have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
  have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
    mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
  have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
  have embed (i : lvlOrder μ) :
      ∀ (B : W.Object μ hel)
        (f : SystemArrow K S (W.asSystem hel (G.pres hel ↥(cut i) (hcut i)))
          (W.asSystem hel B)),
        W.permitted (X := G.pres hel ↥(cut i) (hcut i)) (Y := B) f →
        ∃ g0 : SystemArrow K S (W.asSystem hel B) (W.asSystem hel Pobj),
          W.permitted (X := B) (Y := Pobj) g0 ∧
          ∀ v x, g0.onVertex v (f.onVertex v (G.e hel ↥(cut i) (hcut i) v x)) =
            G.e hel (RetWell μ) hR v ((W.template.onOrder (inc i)).onVertex v x) := by
    intro B f hf
    have : Nonempty ↥(cut i) := ne i
    have : Fact (IsPadded ↥(cut i)) := pad i
    obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
    obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip ↥(cut i) (hcut i) (RetWell μ)
      (inc i) strip V hR hs hsc hV hd hc hds
    have : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
      ⟨G.adm_mono ↥(cut i) _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
    have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
      rw [hfr n]
      refine G.adm_mono ↥(∅ ∪ V n) ↥(V n) (ret_padded _) ?_ ?_
      · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.val, by simpa using x.property⟩)
          (fun _ _ h => h)
      · simp
    obtain ⟨g0, hg0, hcomm⟩ := General.general_615_tower_exhaust hW.core C (hT0C hμT0)
      (hTg μ hμT0).1 hlab G (hg hel) (hTg μ hμT0).2 Tw hfresh hR f hf
    refine ⟨g0, hg0, ?_⟩
    intro v x
    rw [hTw] at hcomm
    exact hcomm v x
  constructor
  · intro A B D f g hf hg
    let i := Classical.arbitrary (lvlOrder μ)
    let U := G.pres hel ↥(cut i) (hcut i)
    obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
    have hp := W.structural_iso U A φ hφ
    obtain ⟨l, hl, hlf⟩ := embed i B (φ.comp f) (W.comp _ _ hp hf)
    obtain ⟨r, hr, hrg⟩ := embed i D (φ.comp g) (W.comp _ _ hp hg)
    refine ⟨Pobj, l, r, hl, hr, SystemArrow.ext (fun v => ?_)⟩
    ext x
    obtain ⟨y, rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective x
    obtain ⟨z, rfl⟩ := (G.e hel ↥(cut i) (hcut i) v).surjective y
    exact (hlf v z).trans (hrg v z).symm
  intro A B incl hincl
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso Pobj A _ _ h0).1 (W.diagram_empty Pobj A)
  let val (v : S.Vertex) (t : SupportTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
    ψ.onVertex v (G.e hel (RetWell μ) hR v (fs.realize v t))
  have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hel B) (W.asSystem hel A),
      W.permitted (X := B) (Y := A) r ∧
      ∀ v t, termSupport t ⊆ missedBlocks μ i →
        r.onVertex v (incl.onVertex v (val v t)) = val v t := by
    let Cset := cut i
    let emb := inc i
    have hC := hcut i
    have : Nonempty ↥Cset := ne i
    have : Fact (IsPadded ↥Cset) := pad i
    obtain ⟨j, hj, hjv⟩ := G.arrow hel hel ↥Cset (RetWell μ) emb hC hR
    let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
    have hf := W.comp j (SystemArrow.comp ψ incl) hj
      (W.comp ψ incl (W.structural_iso Pobj A ψ hψ) hincl)
    obtain ⟨g0, hg0, hfix⟩ := embed i B f hf
    refine ⟨SystemArrow.comp g0 ψ, W.comp g0 ψ hg0 (W.structural_iso Pobj A ψ hψ), ?_⟩
    intro v t ht
    let y := fs.realize v (t.restrict Cset ht)
    have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
      unfold y
      rw [fs.realize_map]
      exact congrArg (fs.realize v) (t.along_restrict Cset ht)
    have hjy := hjv v y
    rw [hy] at hjy
    have h := hfix v y
    change g0.onVertex v (incl.onVertex v (ψ.onVertex v
      (j.onVertex v (G.e hel ↥Cset hC v y)))) = _ at h
    rw [hjy, hy] at h
    exact congrArg (ψ.onVertex v) h
  choose r hr hfix using one
  refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
  intro a
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective Pobj A ψ hψ a.1).surjective a.2
  obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((G.e hel (RetWell μ) hR a.1).symm x)
  have hva : val a.1 t = a.2 := by simp [val, ht, hx]
  change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
  apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
  intro i hi
  by_contra hmiss
  have hs : termSupport t ⊆ missedBlocks μ i := by
    rintro _ ⟨k, rfl⟩ hk
    exact hmiss ⟨k, hk⟩
  exact hi (by simpa only [hva] using hfix i a.1 t hs)

end
end AEC
