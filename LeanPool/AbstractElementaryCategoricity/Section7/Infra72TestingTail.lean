/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
The eligible subclass on which Lemma 7.2 can quote Theorem 6.6 and Corollary 6.16 together.
It is the part of the closure tail closed under the testing bound, above the label set.
Every permitted inclusion at such a level has an approximate retraction.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The common data and eligible tail for the testing results of Theorem 7.2. -/
structure Infra72TestingTail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (R : Set Cardinal.{u}) where
  /-- The closure data supplying subobjects and bounds on the eligible tail. -/
  C : General.LevelClosure W R
  /-- The finite-support realization of the template used for testing. -/
  fs : W.template.FiniteSupport
  /-- The natural presentation on padded orders used to place tests. -/
  N : General.NaturalPresentation W fs (fun J _ => IsPadded J)
  /-- The cardinal requirement for admitting tests of a given query size. -/
  g : Cardinal.{u} → Cardinal.{u}
  bound : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible),
    General.TestingBoundAt W fs C g (N.atLevel hμ)
  /-- The eligible levels on which the testing requirements have been imposed. -/
  T : Set Cardinal.{u}
  subclass : EligibleSubclass R T
  mem : ∀ {μ : Cardinal.{u}}, μ ∈ T → μ ∈ testingClosed C g
  lab : ∀ {μ : Cardinal.{u}}, μ ∈ T → General.labelSup fs < μ
  retract : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (_hT : μ ∈ T)
    (A B : W.Object μ hμ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (_hincl : W.permitted (X := A) (Y := B) incl),
    Nonempty (ApproximateRetraction K S W hμ A B incl)

theorem infra_72_testing_tail_of {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackageCore W) [CategoricalUnbounded K]
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (Q : ∀ fs' : W.template.FiniteSupport, General.NaturalPresentation W fs' (fun J _ =>
      IsPadded J) → Prop)
    (hQ : Q fs N) :
    ∃ TT : Infra72TestingTail W R, Q TT.fs TT.N := by
  classical
  let P := singleModelDataOfCategorical K
  let C : General.LevelClosure W R := ⟨P, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem P R hR.2.1 hR.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem P R hR.2.1 hR.2.2 κ).2⟩⟩
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW C fs N
  let Sclosed := testingClosed C g
  have hS : EligibleSubclass R Sclosed := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hR.2.2 g⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P R hR.2.1 hR.2.2 g κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  let levels := eligibleTail Sclosed (Order.succ (General.labelSup fs))
  have hE : EligibleSubclass R levels := hS.tail _
  have hret : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hTμ : μ ∈ levels)
      (A B : W.Object μ hμ)
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hincl : W.permitted (X := A) (Y := B) incl),
      Nonempty (ApproximateRetraction K S W hμ A B incl) := by
    intro μ hμ hTμ A B incl hincl
    have hSμ : μ ∈ Sclosed := hTμ.1
    have hlabμ : General.labelSup fs < μ := (Order.lt_succ _).trans_le hTμ.2
    have hμC : μ ∈ C.tail := hSμ.1
    have hμ0 : ℵ₀ < μ := hSμ.2.1
    have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := hSμ.2.2
    have hμinf := W.eligible_infinite μ hμ
    have := S.vertexFinite
    have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
      (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
    have hRcard := retWell_card hμinf
    have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
    let P := N.pres hμ (RetWell μ) hRcard
    have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
    let cut (i : lvlOrder μ) := missedBlocks μ i
    let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
    have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
    have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
      mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
    have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
    have embed (i : lvlOrder μ) :
        ∀ (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hμ (N.pres hμ ↥(cut i) (hcut i)))
            (W.asSystem hμ B)),
          W.permitted (X := N.pres hμ ↥(cut i) (hcut i)) (Y := B) f →
          ∃ g₀ : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ P),
            W.permitted (X := B) (Y := P) g₀ ∧
            ∀ v x, g₀.onVertex v (f.onVertex v (N.e hμ ↥(cut i) (hcut i) v x)) =
              N.e hμ (RetWell μ) hRcard v ((W.template.onOrder (inc i)).onVertex v x) := by
      intro B f hf
      have : Nonempty ↥(cut i) := ne i
      have : Fact (IsPadded ↥(cut i)) := pad i
      obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
      obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip ↥(cut i) (hcut i) (RetWell μ)
        (inc i) strip V hRcard hs hsc hV hd hc hds
      have : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
        ⟨N.adm_mono ↥(cut i) _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
      have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
        rw [hfr n]
        refine N.adm_mono ↥(∅ ∪ V n) ↥(V n) (ret_padded _) ?_ ?_
        · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.val, by simpa using x.property⟩)
            (fun _ _ h => h)
        · simp
      obtain ⟨g₀, hg₀, hcomm⟩ := General.general_615_tower_exhaust hW C hμC hμ0 hlab N (hg hμ)
        hclosed Tw hfresh hRcard f hf
      refine ⟨g₀, hg₀, fun v x => ?_⟩
      have hcomm' := hcomm v x
      rwa [hTw] at hcomm'
    obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
    let val (v : S.Vertex) (t : SupportTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
      ψ.onVertex v (N.e hμ (RetWell μ) hRcard v (fs.realize v t))
    have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ A),
        W.permitted (X := B) (Y := A) r ∧
        ∀ v t, termSupport t ⊆ missedBlocks μ i →
          r.onVertex v (incl.onVertex v (val v t)) = val v t := by
      let Cset := cut i
      let emb := inc i
      have hC := hcut i
      have : Nonempty ↥Cset := ne i
      have : Fact (IsPadded ↥Cset) := pad i
      obtain ⟨j, hj, hjv⟩ := N.arrow hμ hμ ↥Cset (RetWell μ) emb hC hRcard
      let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
      have hf := W.comp j (SystemArrow.comp ψ incl) hj
        (W.comp ψ incl (W.structural_iso P A ψ hψ) hincl)
      obtain ⟨g₀, hg₀, hfix⟩ := embed i B f hf
      refine ⟨SystemArrow.comp g₀ ψ, W.comp g₀ ψ hg₀ (W.structural_iso P A ψ hψ), ?_⟩
      intro v t ht
      let y := fs.realize v (t.restrict Cset ht)
      have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
        rw [show y = fs.realize v (t.restrict Cset ht) from rfl, fs.realize_map]
        exact congrArg (fs.realize v) (t.along_restrict Cset ht)
      have hjy := hjv v y
      rw [hy] at hjy
      have h := hfix v y
      change g₀.onVertex v (incl.onVertex v (ψ.onVertex v (j.onVertex v (N.e hμ ↥Cset hC v y))))
        = _ at h
      rw [hjy, hy] at h
      exact congrArg (ψ.onVertex v) h
    choose r hr hfix using one
    refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
    intro a
    obtain ⟨x, hx⟩ := (W.isStructIso_bijective P A ψ hψ a.1).surjective a.2
    obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((N.e hμ (RetWell μ) hRcard a.1).symm x)
    have hva : val a.1 t = a.2 := by simp [val, ht, hx]
    change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
    apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
    intro i hi
    by_contra hmiss
    have hs : termSupport t ⊆ missedBlocks μ i := by
      rintro _ ⟨k, rfl⟩ hk
      exact hmiss ⟨k, hk⟩
    exact hi (by simpa only [hva] using hfix i a.1 t hs)
  exact ⟨{
    C := C
    fs := fs
    N := N
    g := g
    bound := hg
    T := levels
    subclass := hE
    mem := fun {_} h => h.1
    lab := fun {_} h => (Order.lt_succ _).trans_le h.2
    retract := hret
  }, hQ⟩

/-- The testing tail for some presentation (`infra_72_testing_tail_of` with the presentation of
`general_presentationData_F`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): split so that Section 8 can fix the
presentation (Definition 5.2(2), aec.tex 2103 "Fixed distinguished data are included in this
request"; `DDFixedPres`). -/
theorem infra_72_testing_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Nonempty (Infra72TestingTail W R) := by
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨TT, -⟩ := infra_72_testing_tail_of W hW.core R hR fs N (fun _ _ => True) trivial
  exact ⟨TT⟩

end
end AEC
