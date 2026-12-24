/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: equality of types over X composes through a tuple whose host is at the larger level
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of
  level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to
  b over A." (Proposition 7.8 realizes the lifted type itself.)
- interpretation: the end hosts are at most the level of the middle one (`p.ν ≤ l`, `r2.ν ≤ l`).
  Interpretation, not a repair: the larger level λ (aec.tex 3010 "Choose a much larger eligible λ >
  ν") is chosen at least the level of the host of p, so that the Galois identifications are
  composed at λ, where Theorem 6.6 gives amalgamation (aec.tex 2643 "At sufficiently closed levels,
  C has amalgamation"; 2802 "All objects and extensions in a displayed type are at one eligible
  level, unless a change of level is stated").
- note: piece of `infra_79s_transport` and `infra_79s_identify`; only the middle host is required
  at the larger level (the last host may sit at the base level, as in the identification step).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Theorem 6.6, amalgamation, on an eligible subclass** (aec.tex 2643 "At sufficiently closed
levels, C has amalgamation"): the testing-closed tail of Convention 5.3 (`infra_72_testing_tail`);
same argument as `infra_82_amalgam_eligible`. -/
theorem infra_79s_amalgam_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ := by
  classical
  obtain ⟨D⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨D.T, D.subclass, fun μ hμT hμ => ?_⟩
  have hSμ := D.mem hμT
  have hμC : μ ∈ D.C.tail := hSμ.1
  have hμ0 : ℵ₀ < μ := hSμ.2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → D.g σ < μ := hSμ.2.2
  have hμinf := W.eligible_infinite μ hμ
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(D.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(D.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt
      (D.lab hμT)
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  have : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hR]; exact (aleph0_pos.trans_le hμinf).ne')
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  intro A B D' f g hf hg
  let P := (D.N.atLevel hμ).pres (RetWell μ) hR
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  have hp := W.structural_iso P A φ hφ
  obtain ⟨Z, i, j, hi, hj, hcomm⟩ := General.general_66_amalgamation hW D.C hμC hμ0 hlab
    D.N (D.bound hμ) hclosed hR (φ.comp f) (φ.comp g) (W.comp _ _ hp hf) (W.comp _ _ hp hg)
  refine ⟨Z, i, j, hi, hj, SystemArrow.ext (fun v => ?_)⟩
  ext x
  obtain ⟨y, rfl⟩ := (W.isStructIso_bijective P A φ hφ v).surjective x
  exact hcomm v y

/-- A factor through an arrow image is a scheme arrow (mixed-level form of
`General.factorImage`). -/
theorem infra_79s_factorImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {a μ ρ : Cardinal.{u}} {ha : a ∈ W.eligible}
    {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object a ha} {Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem ha X) (W.asSystem hρ H))
    (i : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hρ H))
    (hf : W.permitted (X := X) (Y := H) f) (hi : W.permitted (X := Y) (Y := H) i)
    (hr : ∀ x, ∃ y, f.mapOcc x = i.mapOcc y) :
    ∃ j : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y),
      W.permitted (X := X) (Y := Y) j ∧ j.comp i = f := by
  have hr' (v) (x : ((W.asSystem ha X).obj v).carrier) :
      ∃ y, i.onVertex v y = f.onVertex v x := by
    obtain ⟨⟨w, y⟩, he⟩ := hr ⟨v, x⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  let jv v := factorEmbedding (f.onVertex v) (i.onVertex v) (hr' v)
  have hj v x : i.onVertex v (jv v x) = f.onVertex v x := factorEmbedding_apply _ _ _ _
  let j : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y) := {
    onVertex := jv
    onVertex_strong := fun v =>
      strong_factorEmbedding _ _ (f.onVertex_strong v) (i.onVertex_strong v) _
    comm := by
      intro a b hab; ext x
      apply (i.onVertex b).injective
      simpa only [Language.Embedding.comp_apply, hj] using
        (DFunLike.congr_fun (f.comm hab) x).trans
          ((congrArg ((W.asSystem hρ H).edge hab) (hj a x).symm).trans
            (DFunLike.congr_fun (i.comm hab) (jv a x)).symm) }
  have hc v : (i.onVertex v).comp (j.onVertex v) = f.onVertex v := factorEmbedding_comp _ _ _
  exact ⟨j, W.coherent j f i hf hi hc, SystemArrow.ext hc⟩

/-- Compress the two legs of a Galois witness into one object at the level `μ` of the larger
host (mixed-level form of the compression in `General.isolation_trans`; Def 5.2(2), mixed
downward closure). -/
theorem infra_79s_compress {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {a μ ρ : Cardinal.{u}}
    {ha : a ∈ W.eligible} {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object a ha} {Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem ha X) (W.asSystem hρ H))
    (g : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hρ H))
    (hf : W.permitted (X := X) (Y := H) f) (hg : W.permitted (X := Y) (Y := H) g)
    (haμ : a ≤ μ) :
    ∃ (D : W.Object μ hμ) (j : SystemArrow K S (W.asSystem hμ D) (W.asSystem hρ H))
      (f' : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ D))
      (g' : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ D)),
      W.permitted (X := X) (Y := D) f' ∧ W.permitted (X := Y) (Y := D) g' ∧
      f'.comp j = f ∧ g'.comp j = g := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ ρ := by
      have a1 := W.vertex_card hμ Y v
      have b1 := W.vertex_card hρ H v
      exact a1.symm.le.trans
        ((Cardinal.mk_le_of_injective (g.onVertex v).injective).trans b1.le)
    let xs := Sum.elim f.mapOcc g.mapOcc
    have hb : #(Occurrence K S (W.asSystem ha X) ⊕ Occurrence K S (W.asSystem hμ Y)) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add ((General.cardOcc X).trans haμ) (General.cardOcc Y)).trans
        (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨D, j, hj, hjr⟩ := hW.2.1.downward hρ hμ H _ xs hle hb
    obtain ⟨f', hf', hfc⟩ := infra_79s_factorImage f j hf hj (fun x => hjr (.inl x))
    obtain ⟨g', hg', hgc⟩ := infra_79s_factorImage g j hg hj (fun x => hjr (.inr x))
    exact ⟨D, j, f', g', hf', hg', hfc, hgc⟩
  · let f' : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y) :=
      { onVertex := fun v => (hv ⟨v⟩).elim
        onVertex_strong := fun v => (hv ⟨v⟩).elim
        comm := fun {i} _ _ => (hv ⟨i⟩).elim }
    have hf' : W.permitted (X := X) (Y := Y) f' :=
      W.coherent f' f g hf hg (fun v => (hv ⟨v⟩).elim)
    exact ⟨Y, g, f', SystemArrow.refl _, hf', W.structural_iso _ _ _ (W.isStructIso_refl _),
      SystemArrow.ext (fun v => (hv ⟨v⟩).elim), SystemArrow.ext (fun v => (hv ⟨v⟩).elim)⟩

/-- Transitivity of Galois types through a middle tuple at an amalgamation level `l` that
bounds the levels of the two end hosts. -/
theorem infra_79s_trans_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν l : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} (hap : General.AmalgamationAt W hl)
    {X : W.Object ν hν} {p r1 r2 : TupleOver K S W hν X} {I : Type u}
    {e0 : p.idx ≃ I} {e1 : r1.idx ≃ I} {e2 : r2.idx ≃ I}
    (hr1 : r1.ν = l) (hp : p.ν ≤ l) (hr2 : r2.ν ≤ l)
    (h1 : SameGaloisType p r1 e0 e1) (h2 : SameGaloisType r1 r2 e1 e2) :
    SameGaloisType p r2 e0 e2 := by
  rcases r1 with ⟨ν1, hν1, R, ri, hri, ridx, rv⟩
  dsimp only at hr1 e1 h1 h2
  subst hr1
  obtain ⟨ρ, hρ, H, i, j, hi, hj, hc, hv⟩ := h1
  obtain ⟨D, k, i', j', hi', hj', hik, hjk⟩ := infra_79s_compress hW i j hi hj hp
  obtain ⟨ρ2, hρ2, H2, m, n, hm, hn, hc2, hv2⟩ := h2
  obtain ⟨E, k2, n', m', hn', hm', hnk, hmk⟩ := infra_79s_compress hW n m hn hm hr2
  obtain ⟨Hf, a1, a2, ha1, ha2, hamal⟩ := hap R D E j' m' hj' hm'
  subst hik hjk hnk hmk
  refine ⟨_, _, Hf, i'.comp a1, n'.comp a2, W.comp _ _ hi' ha1, W.comp _ _ hn' ha2, ?_, ?_⟩
  · intro v
    ext x
    have e1' : (k.onVertex v) (i'.onVertex v (p.incl.onVertex v x)) =
        (k.onVertex v) (j'.onVertex v (ri.onVertex v x)) := DFunLike.congr_fun (hc v) x
    have e2' : (k2.onVertex v) (m'.onVertex v (ri.onVertex v x)) =
        (k2.onVertex v) (n'.onVertex v (r2.incl.onVertex v x)) := DFunLike.congr_fun (hc2 v) x
    have e3 : a1.onVertex v (j'.onVertex v (ri.onVertex v x)) =
        a2.onVertex v (m'.onVertex v (ri.onVertex v x)) :=
      DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hamal) (ri.onVertex v x)
    change a1.onVertex v (i'.onVertex v (p.incl.onVertex v x)) =
      a2.onVertex v (n'.onVertex v (r2.incl.onVertex v x))
    rw [(k.onVertex v).injective e1', e3, (k2.onVertex v).injective e2']
  · intro t
    have v1 : k.mapOcc (i'.mapOcc (p.val (e0.symm t))) = k.mapOcc (j'.mapOcc (rv (e1.symm t))) :=
      hv t
    have v2 : k2.mapOcc (m'.mapOcc (rv (e1.symm t))) =
        k2.mapOcc (n'.mapOcc (r2.val (e2.symm t))) := hv2 t
    have v3 : a1.mapOcc (j'.mapOcc (rv (e1.symm t))) = a2.mapOcc (m'.mapOcc (rv (e1.symm t))) :=
      congrArg (fun z => z.mapOcc (rv (e1.symm t))) hamal
    change a1.mapOcc (i'.mapOcc (p.val (e0.symm t))) = a2.mapOcc (n'.mapOcc (r2.val (e2.symm t)))
    rw [k.mapOcc_injective v1, v3, k2.mapOcc_injective v2]

/-- Transitivity of types over `X` through a middle tuple hosted at a larger level of the tail. -/
theorem infra_79s_galois_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (_hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p r1 r2 : TupleOver K S W hν X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = l → p.ν ≤ l → r2.ν ≤ l → #I < ν →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2 := by
  obtain ⟨T, hT, hA⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl X p r1 r2 I e0 e1 e2 hr1 hp hr2 hI h1 h2
  exact infra_79s_trans_at hW (hA l hlT hl) hr1 hp hr2 h1 h2

end
end AEC
