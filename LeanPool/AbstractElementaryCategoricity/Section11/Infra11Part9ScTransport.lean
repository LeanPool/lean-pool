/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.GLShape
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:865-867
- step: transport to G_L: the second assertion for arbitrary pointed systems follows from the same
  assertion for objects of G_L with their faces.
- excerpt: aec.tex 4492 "We finish the second assertion of the theorem. Identify the two bases with
  X, and keep the prescribed bijections of all complementary pieces."; 4332 "The resulting scheme
  is denoted G_L"
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). Each system is realized as an object of G_L by a pointed vertex-bijective arrow
  carrying pieces onto pieces (GLSchemeBase.realize); the arrows and the prescribed bijections are
  carried along. Proved (Dec 15): conjugate fY, fZ by the realizing isomorphisms
  (GeometricArrow.exists_inverse, exists_comp), get scheme arrows by arrow_exists, apply the G_L
  assertion and conjugate the isomorphism back.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_transport (Gd : GLSchemeData W D n L) (_hD : D.ProductAxioms)
    (_hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (_hlam : D.lam0 ≤ μ)
    (h : infra119SchemeAmalgam Gd hμ) : ClassifyAmalgam D n L μ := by
  classical
  have pt : ∀ {A B : GeometricSystem K n L} {PA : A.IsPointed D} {PB : B.IsPointed D}
      (f : GeometricArrow K A B), f.IsPointed PA PB → ∀ t a,
        f.onVertex t (PA.copy t a) = PB.copy t a := fun f hf t a => by
    simpa using DFunLike.congr_fun (hf t) a
  intro X Y Z PX PY PZ hX hY hZ fY fZ hfYp hfZp CY CZ hCY hCZ e
  obtain ⟨X', φX, hφXp, hφXb, hφXo⟩ := Gd.realize μ hμ X PX hX
  obtain ⟨Y', φY, hφYp, hφYb, hφYo⟩ := Gd.realize μ hμ Y PY hY
  obtain ⟨Z', φZ, hφZp, hφZb, hφZo⟩ := Gd.realize μ hμ Z PZ hZ
  obtain ⟨ψX, -, -, hψφX, -⟩ := GeometricArrow.exists_inverse φX hφXb hφXo
  obtain ⟨ψZ, hψZb, -, hψφZ, -⟩ := GeometricArrow.exists_inverse φZ hφZb hφZo
  have hψXp : ∀ t a, ψX.onVertex t ((Gd.P X').copy t a) = PX.copy t a := fun t a => by
    rw [← pt φX hφXp t a, hψφX]
  have hψZp : ∀ t a, ψZ.onVertex t ((Gd.P Z').copy t a) = PZ.copy t a := fun t a => by
    rw [← pt φZ hφZp t a, hψφZ]
  -- the two arrows of G_L
  have conj : ∀ {V : GeometricSystem K n L} {PV : V.IsPointed D} {V' : W.Object μ hμ}
      (φV : GeometricArrow K V (Gd.G V')), φV.IsPointed PV (Gd.P V') →
      (∀ s (hs : s ∈ L), φV.onVertex s '' V.piece s hs = (Gd.G V').piece s hs) →
      ∀ (fV : GeometricArrow K X V), fV.IsPointed PX PV →
      ∀ (CV : ∀ s, s ∈ L → Set (V.vertex s).carrier), IsPieceExtension fV CV →
      ∃ (fV' : GeometricArrow K (Gd.G X') (Gd.G V'))
        (sfV : SystemArrow K S (W.asSystem hμ X') (W.asSystem hμ V')),
        W.permitted (X := X') (Y := V') sfV ∧ fV'.IsPointed (Gd.P X') (Gd.P V') ∧
        SchemeFacesAgree fV' sfV (Gd.F X') (Gd.F V') ∧
        IsPieceExtension fV' (fun s hs => φV.onVertex s '' CV s hs) ∧
        ∀ t x, fV'.onVertex t (φX.onVertex t x) = φV.onVertex t (fV.onVertex t x) := by
    intro V PV V' φV hφVp hφVo fV hfVp CV hCV
    obtain ⟨a1, ha1⟩ := GeometricArrow.exists_comp K _ _ _ ψX fV
    obtain ⟨fV', hfV'⟩ := GeometricArrow.exists_comp K _ _ _ a1 φV
    have hx : ∀ t x, fV'.onVertex t x = φV.onVertex t (fV.onVertex t (ψX.onVertex t x)) :=
      fun t x => by rw [hfV', Language.Embedding.comp_apply, ha1, Language.Embedding.comp_apply]
    have hp : fV'.IsPointed (Gd.P X') (Gd.P V') := fun t => by
      ext a
      rw [Language.Embedding.comp_apply, hx, hψXp, pt fV hfVp, pt φV hφVp]
    obtain ⟨sfV, hsfV⟩ := Gd.arrow_exists μ μ hμ hμ X' V' (fV'.toPointedSystemMap hp)
    have himg : ∀ s (hs : s ∈ L), fV'.onVertex s '' (Gd.G X').piece s hs =
        φV.onVertex s '' (fV.onVertex s '' X.piece s hs) := by
      intro s hs
      rw [← hφXo s hs]
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        exact ⟨fV.onVertex s x, ⟨x, hx', rfl⟩, by rw [hx, hψφX]⟩
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        exact ⟨φX.onVertex s x, ⟨x, hx', rfl⟩, by rw [hx, hψφX]⟩
    refine ⟨fV', sfV, (Gd.permitted_iff μ μ hμ hμ X' V' sfV).mpr ⟨_, hsfV⟩, hp,
      fun v => hsfV v, fun s hs => ⟨?_, ?_⟩, fun t x => by rw [hx, hψφX]⟩
    · rw [himg s hs]
      exact (Set.disjoint_image_iff (φV.onVertex s).injective).mpr (hCV s hs).1
    · rw [himg s hs, ← Set.image_union, (hCV s hs).2, hφVo]
  obtain ⟨fY', sfY', hpY, hfY'p, hfaY, hCY', hfY'x⟩ := conj φY hφYp hφYo fY hfYp CY hCY
  obtain ⟨fZ', sfZ', hpZ, hfZ'p, hfaZ, hCZ', hfZ'x⟩ := conj φZ hφZp hφZo fZ hfZp CZ hCZ
  let e' : ∀ s (hs : s ∈ L), (φY.onVertex s '' CY s hs) ≃ (φZ.onVertex s '' CZ s hs) :=
    fun s hs => ((Equiv.Set.image (φY.onVertex s) (CY s hs) (φY.onVertex s).injective).symm.trans
      (e s hs)).trans (Equiv.Set.image (φZ.onVertex s) (CZ s hs) (φZ.onVertex s).injective)
  obtain ⟨g', hg'p, hg'b, hg'c, hg'e⟩ :=
    h X' Y' Z' sfY' sfZ' hpY hpZ fY' fZ' hfY'p hfZ'p hfaY hfaZ _ _ hCY' hCZ' e'
  obtain ⟨b1, hb1⟩ := GeometricArrow.exists_comp K _ _ _ φY g'
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K _ _ _ b1 ψZ
  have hgx : ∀ t y, g.onVertex t y = ψZ.onVertex t (g'.onVertex t (φY.onVertex t y)) :=
    fun t y => by rw [hg, Language.Embedding.comp_apply, hb1, Language.Embedding.comp_apply]
  refine ⟨g, fun t => ?_, fun t => ?_, fun t x => ?_, fun s hs y => ?_⟩
  · ext a
    rw [Language.Embedding.comp_apply, hgx, pt φY hφYp, pt g' hg'p, hψZp]
  · have : ⇑(g.onVertex t) = ψZ.onVertex t ∘ g'.onVertex t ∘ φY.onVertex t := funext (hgx t)
    rw [this]
    exact (hψZb t).comp ((hg'b t).comp (hφYb t))
  · rw [hgx, ← hfY'x, hg'c, hfZ'x, hψφZ]
  · have hy : φY.onVertex s y.val ∈ φY.onVertex s '' CY s hs := ⟨y.val, y.property, rfl⟩
    have h1 := hg'e s hs ⟨φY.onVertex s y.val, hy⟩
    have h2 : (Equiv.Set.image (φY.onVertex s) (CY s hs) (φY.onVertex s).injective).symm
        ⟨φY.onVertex s y.val, hy⟩ = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
    rw [hgx]
    simp only [h1, e', Equiv.trans_apply, h2, Equiv.Set.image_apply, hψφZ]

end
end AEC
