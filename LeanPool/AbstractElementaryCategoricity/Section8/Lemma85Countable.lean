/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma85Transfer
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralRetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sRetSubclass

/-!
# Lemma 8.5 for chains of countable cofinality

When the chain has a cofinal `ω`-sequence of stages, the small-pair system of the
paper has no proper limit stages. Each small top lies in one stage, so its whole
enumeration is a bounded stage tuple at the union level and the extension step
is the realization step of Proposition 7.5. Only the final limit needs the
retraction families.
-/

@[expose] public section

namespace AEC

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- `General.factorImage` with source and target at different levels. -/
theorem infra_85_factorImage_mixed {ν μ ρ : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object ν hν} {Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem hν X) (W.asSystem hρ H))
    (i : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hρ H))
    (hf : W.permitted (X := X) (Y := H) f) (hi : W.permitted (X := Y) (Y := H) i)
    (hr : ∀ a, ∃ b, f.mapOcc a = i.mapOcc b) :
    ∃ j : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ Y),
      W.permitted (X := X) (Y := Y) j ∧ j.comp i = f := by
  have hr' (v) (x : ((W.asSystem hν X).obj v).carrier) :
      ∃ y, i.onVertex v y = f.onVertex v x := by
    obtain ⟨⟨w, y⟩, he⟩ := hr ⟨v, x⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  let jv v := factorEmbedding (f.onVertex v) (i.onVertex v) (hr' v)
  have hj v x : i.onVertex v (jv v x) = f.onVertex v x := factorEmbedding_apply _ _ _ _
  let j : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ Y) := {
    onVertex := jv
    onVertex_strong := fun v =>
      strong_factorEmbedding _ _ (f.onVertex_strong v) (i.onVertex_strong v) _
    comm := by
      intro a b hab; ext x
      apply (i.onVertex b).injective
      simpa only [FirstOrder.Language.Embedding.comp_apply, hj] using
        (DFunLike.congr_fun (f.comm hab) x).trans
          ((congrArg ((W.asSystem hρ H).edge hab) (hj a x).symm).trans
            (DFunLike.congr_fun (i.comm hab) (jv a x)).symm) }
  have hc v : (i.onVertex v).comp (j.onVertex v) = f.onVertex v := factorEmbedding_comp _ _ _
  exact ⟨j, W.coherent j f i hf hi hc, SystemArrow.ext hc⟩

theorem infra_85_arrow_ext {X Y : SystemObject K S} {f g : SystemArrow K S X Y}
    (h : ∀ o, f.mapOcc o = g.mapOcc o) : f = g := by
  apply SystemArrow.ext
  intro v
  ext x
  exact eq_of_heq (Sigma.mk.inj_iff.mp (h ⟨v, x⟩)).2

/-- The union of a nonempty chain of at most `ν` level-`ν` subobjects, with
its factorization clause into any object receiving the stages compatibly. -/
theorem infra_85_image_union (hu : HasChainUnions W) {ν lam : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlam : lam ∈ W.eligible} (hνlam : ν ≤ lam)
    {X : W.Object lam hlam} {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I ≤ ν) (A : I → General.LevelSubobject hν X)
    (hA : Monotone fun n => (A n).image) :
    ∃ V : General.LevelSubobject hν X, V.image = ⋃ n, (A n).image ∧
      ∀ {ρ : Cardinal.{u}} (hρ : ρ ∈ W.eligible) (Z : W.Object ρ hρ)
        (toZ : ∀ n, SystemArrow K S (W.asSystem hν (A n).obj) (W.asSystem hρ Z)),
        (∀ n, W.permitted (X := (A n).obj) (Y := Z) (toZ n)) →
        (∀ n m, n ≤ m → ∀ y y', (A n).into.mapOcc y = (A m).into.mapOcc y' →
          (toZ n).mapOcc y = (toZ m).mapOcc y') →
        ν ≤ ρ →
        ∃ f : SystemArrow K S (W.asSystem hν V.obj) (W.asSystem hρ Z),
          W.permitted (X := V.obj) (Y := Z) f ∧
          ∀ n y u, V.into.mapOcc u = (A n).into.mapOcc y →
            f.mapOcc u = (toZ n).mapOcc y := by
  classical
  let obj (n : I) := (A n).obj
  let toX (n : I) := (A n).into
  have fac (i j : I) (hij : i ≤ j) :
      ∃ g : SystemArrow K S (W.asSystem hν (obj i)) (W.asSystem hν (obj j)),
        W.permitted (X := obj i) (Y := obj j) g ∧ g.comp (toX j) = toX i := by
    exact General.factorImage (toX i) (toX j) (A i).permitted (A j).permitted
      fun a => by
        obtain ⟨b, hb⟩ := hA hij (Set.mem_range_self a)
        exact ⟨b, hb.symm⟩
  choose g hg hcomp using fac
  have cancel {n : I} {Y : SystemObject K S}
      {p q : SystemArrow K S Y (W.asSystem hν (obj n))}
      (h : p.comp (toX n) = q.comp (toX n)) : p = q := by
    apply infra_85_arrow_ext
    intro o
    apply (toX n).mapOcc_injective
    exact congrArg (fun a => a.mapOcc o) h
  have hrefl (i : I) : g i i le_rfl = SystemArrow.refl _ := by
    apply cancel (n := i)
    rw [hcomp]
    rfl
  have htrans (i j k : I) (hij : i ≤ j) (hjk : j ≤ k) :
      (g i j hij).comp (g j k hjk) = g i k (hij.trans hjk) := by
    apply cancel (n := k)
    rw [SystemArrow.comp_assoc, hcomp, hcomp, hcomp]
  obtain ⟨V, inc, hinc, hincc, hcover, hfactor⟩ :=
    hu.union hν I obj g hg hrefl htrans (by
      intro v
      refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
      have hcard : #I * ν ≤ ν := mul_le_of_le (W.eligible_infinite _ hν) hI le_rfl
      simpa [mk_univ, mk_sigma, show (fun n => #((W.asSystem hν (obj n)).obj v).carrier) =
        fun _ => ν from funext (fun n => W.vertex_card hν (obj n) v),
        sum_const, lift_id] using hcard)
  obtain ⟨iV, hiV, hV⟩ := hfactor hlam X toX (fun i => (A i).permitted) hcomp hνlam
  have hpt (u : Occurrence K S (W.asSystem hν V)) : ∃ n y, (inc n).mapOcc y = u := by
    obtain ⟨v, x⟩ := u
    obtain ⟨i, y, hy⟩ := hcover v x
    exact ⟨i, ⟨v, y⟩, congrArg (Sigma.mk v) hy⟩
  have hinto (n : I) (y) : iV.mapOcc ((inc n).mapOcc y) = (toX n).mapOcc y :=
    congrArg (fun f => f.mapOcc y) (hV n)
  refine ⟨⟨V, iV, hiV⟩, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨n, y, rfl⟩ := hpt u
    exact Set.mem_iUnion.mpr ⟨n, ⟨y, (hinto n y).symm⟩⟩
  · intro x hx
    obtain ⟨n, ⟨a, ha⟩⟩ := Set.mem_iUnion.mp hx
    exact ⟨(inc n).mapOcc a, (hinto n a).trans ha⟩
  · intro ρ hρ Z toZ htoZ hcompat hνρ
    obtain ⟨f, hf, hfc⟩ := hfactor hρ Z toZ htoZ
      (fun i j hij => by
        apply infra_85_arrow_ext
        intro o
        exact (hcompat i j hij o ((g i j hij).mapOcc o)
          (congrArg (fun f => f.mapOcc o) (hcomp i j hij)).symm).symm) hνρ
    refine ⟨f, hf, ?_⟩
    intro n y u hu'
    have hu'' : u = (inc n).mapOcc y := by
      apply iV.mapOcc_injective
      exact hu'.trans (hinto n y).symm
    rw [hu'']
    exact congrArg (fun f => f.mapOcc y) (hfc n)

/-- Countable specialization, with the original natural-number index in the
universe of the caller. -/
theorem infra_85_omega_union (hu : HasChainUnions W) {ν lam : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlam : lam ∈ W.eligible} (hνlam : ν ≤ lam)
    {X : W.Object lam hlam} (A : ℕ → General.LevelSubobject hν X)
    (hA : Monotone fun n => (A n).image) :
    ∃ V : General.LevelSubobject hν X, V.image = ⋃ n, (A n).image ∧
      ∀ {ρ : Cardinal.{u}} (hρ : ρ ∈ W.eligible) (Z : W.Object ρ hρ)
        (toZ : ∀ n, SystemArrow K S (W.asSystem hν (A n).obj) (W.asSystem hρ Z)),
        (∀ n, W.permitted (X := (A n).obj) (Y := Z) (toZ n)) →
        (∀ n m, n ≤ m → ∀ y y', (A n).into.mapOcc y = (A m).into.mapOcc y' →
          (toZ n).mapOcc y = (toZ m).mapOcc y') →
        ν ≤ ρ →
        ∃ f : SystemArrow K S (W.asSystem hν V.obj) (W.asSystem hρ Z),
          W.permitted (X := V.obj) (Y := Z) f ∧
          ∀ n y u, V.into.mapOcc u = (A n).into.mapOcc y →
            f.mapOcc u = (toZ n).mapOcc y := by
  obtain ⟨V, hV, hfac⟩ := infra_85_image_union hu hνlam (I := ULift.{u} ℕ)
    (by simpa [mk_uLift, mk_nat, lift_aleph0] using W.eligible_infinite ν hν)
    (fun n => A n.down) (fun _ _ h => hA h)
  refine ⟨V, hV.trans ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n.down, hn⟩, fun ⟨n, hn⟩ => ⟨ULift.up n, hn⟩⟩
  · intro ρ hρ Z toZ hZ hc hle
    obtain ⟨f, hf, hh⟩ := hfac hρ Z (fun n => toZ n.down) (fun n => hZ n.down)
      (fun i j => hc i.down j.down) hle
    exact ⟨f, hf, fun n => hh (ULift.up n)⟩

namespace MarkedChain85.RawUnion

/-- A matched list extends along any bounded list contained in one stage, keeping
the old images and the joint type with the mark over the whole union base. -/
def StageExtends {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {C : MarkedChain85 W P μ I} (U : C.RawUnion) (B : W.Object μ C.eligible)
    (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
    (hj : W.permitted (X := U.X) (Y := B) j)
    (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)) : Prop :=
  ∀ {α β : Type u} (c : α → Occurrence K S (W.asSystem C.eligible U.Y))
    (c' : β → Occurrence K S (W.asSystem C.eligible U.Y)) (e : α → β),
    (∀ a, c' (e a) = c a) → #β < μ →
    (∃ i, ∃ t : β → Occurrence K S (W.asSystem (C.pair i).hμ (C.pair i).Y),
      ∀ k, (U.legY i).mapOcc (t k) = c' k) →
    ∀ d : α → Occurrence K S (W.asSystem C.eligible B),
      SameGaloisType (asTuple U.incl U.incl_arrow (seqJoint U.mark c))
        (asTuple j hj (seqJoint b d)) (Equiv.refl _) (Equiv.refl _) →
      ∃ d' : β → Occurrence K S (W.asSystem C.eligible B),
        (∀ a, d' (e a) = d a) ∧
        SameGaloisType (asTuple U.incl U.incl_arrow (seqJoint U.mark c'))
          (asTuple j hj (seqJoint b d')) (Equiv.refl _) (Equiv.refl _)

/-- Extend a matched list by a bounded list contained in one stage. The old
images are kept, and the new joint type over the whole union base is the source
type. With an empty old list this is `infra_85_stage_transfer`. -/
theorem infra_85_stage_extend [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        U.StageExtends B j hj b := by
  obtain ⟨R, hR, push⟩ := infra_85_isolating_fragment_of_mixed hW T5 hT5
  refine ⟨R, hR, ?_⟩
  rintro μ hμ I _ _ C U B j hj b ⟨e0, he⟩ α β c c' e hce hβ ⟨i, t, ht⟩ d hGal
  let M := C.pair i
  let σ := C.markEquiv i
  have hlev : M.μ = μ := C.level i
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity _ _)).symm
  have hb : #M.bIdx < M.μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ M.hμ)
  have htlen : #β < M.μ := hβ.trans_eq hlev.symm
  let p := asTuple M.incl M.incl_arrow (seqJoint M.b t)
  let q := asTuple U.incl U.incl_arrow (seqJoint (U.mark ∘ σ) c')
  have hmark := infra_82_mark_tied_general P hTA hlev.le M.incl M.incl_arrow U.incl
    U.incl_arrow (U.legX i) (U.legX_arrow i) (U.legY i) (U.legY_arrow i)
    (U.square i) M.b U.mark σ M.realEq M.realizes e0 he (U.preserves_mark i)
  have hext : SameGaloisType p (q.restrict (U.legX i) (U.legX_arrow i))
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, C.eligible, U.Y, U.legY i, SystemArrow.refl _, U.legY_arrow i,
      W.structural_iso _ _ _ (W.isStructIso_refl _), ?_, ?_⟩
    · exact fun v => congrArg (fun f => f.onVertex v) (U.square i)
    · rintro (k | a)
      · exact U.preserves_mark i k
      · exact ht a
  obtain ⟨ι, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated (M.dominated β t htlen)
  have hiso := push (U.legX i) (U.legX_arrow i) p q (Equiv.refl _) (Equiv.refl _) Z
    hlev.le (hlev ▸ hμ : M.μ ∈ R) hμ
    (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite _ M.hμ) hb htlen)
    rfl rfl hZ hext hmark
  obtain ⟨d', hd', hjoint⟩ := infra_75s_es_step_iso W hW C.eligible U.X U.Y U.incl
    U.incl_arrow (U.mark ∘ σ) (hb.trans_eq hlev) B j hj (b ∘ σ)
    c c' e hce hβ (IsRelativelyIsolated.of_fragment hiso) d (by
      obtain ⟨ρ, hρ, H, f, g, hf, hg, hc, hv⟩ := hGal
      refine ⟨ρ, hρ, H, f, g, hf, hg, hc, ?_⟩
      rintro (k | a)
      · exact hv (.inl (σ k))
      · exact hv (.inr a))
  obtain ⟨ρ, hρ, H, f, g, hf, hg, hc, hv⟩ := hjoint
  refine ⟨d', hd', ρ, hρ, H, f, g, hf, hg, hc, ?_⟩
  rintro (k | a)
  · obtain ⟨k, rfl⟩ := σ.surjective k
    exact hv (.inl k)
  · exact hv (.inr a)

variable {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
  {C : MarkedChain85 W P μ I}

theorem range_legX_mono (U : C.RawUnion) {i i' : I} (h : i ≤ i') :
    Set.range (U.legX i).mapOcc ⊆ Set.range (U.legX i').mapOcc := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(C.step i i' h).onX.mapOcc y,
    congrArg (fun f => f.mapOcc y) (U.compatX i i' h)⟩

theorem range_legY_mono (U : C.RawUnion) {i i' : I} (h : i ≤ i') :
    Set.range (U.legY i).mapOcc ⊆ Set.range (U.legY i').mapOcc := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(C.step i i' h).onY.mapOcc y,
    congrArg (fun f => f.mapOcc y) (U.compatY i i' h)⟩

/-- A small pair inside one stage of the chain, with the images in the comparison
object of the whole enumeration of its top. The type clause is equation (9) for
that enumeration, read in the actual ambients. -/
structure SmallStage (U : C.RawUnion) {ν : Cardinal.{u}} (hν : ν ∈ W.eligible)
    (B : W.Object μ C.eligible)
    (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
    (hj : W.permitted (X := U.X) (Y := B) j)
    (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)) (i : I) where
  /-- The small subobject of the union's base. -/
  A : General.LevelSubobject hν U.X
  /-- The small subobject of the union's upper system. -/
  V : General.LevelSubobject hν U.Y
  /-- The comparison of upper-subobject occurrences with the designated target. -/
  g : V.image → Occurrence K S (W.asSystem C.eligible B)
  base_stage : A.image ⊆ Set.range (U.legX i).mapOcc
  base_le : U.incl.mapOcc '' A.image ⊆ V.image
  in_stage : V.image ⊆ Set.range (U.legY i).mapOcc
  mark_mem : Set.range U.mark ⊆ V.image
  type_eq : SameGaloisType
    (asTuple U.incl U.incl_arrow (seqJoint U.mark (fun x : V.image => x.1)))
    (asTuple j hj (seqJoint b g)) (Equiv.refl _) (Equiv.refl _)

/-- Mixed downward closure inside a stage, followed by one extension step. -/
theorem exists_smallStage (U : C.RawUnion) (hW : IsWorkingPackage W)
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (hνμ : ν < μ)
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
    (hext : U.StageExtends B j hj b) (i : I) {α : Type u}
    (c : α → Occurrence K S (W.asSystem C.eligible U.Y))
    (dd : α → Occurrence K S (W.asSystem C.eligible B))
    (hc : SameGaloisType (asTuple U.incl U.incl_arrow (seqJoint U.mark c))
      (asTuple j hj (seqJoint b dd)) (Equiv.refl _) (Equiv.refl _))
    (hci : Set.range c ⊆ Set.range (U.legY i).mapOcc) (hcc : #(Set.range c) ≤ ν)
    (sX : Set (Occurrence K S (W.asSystem C.eligible U.X))) (hsX : #sX ≤ ν)
    (hsXi : sX ⊆ Set.range (U.legX i).mapOcc)
    (sY : Set (Occurrence K S (W.asSystem C.eligible U.Y))) (hsY : #sY ≤ ν)
    (hsYi : sY ⊆ Set.range (U.legY i).mapOcc) :
    ∃ st : U.SmallStage hν B j hj b i, sX ⊆ st.A.image ∧ sY ⊆ st.V.image ∧
      ∀ a (h : c a ∈ st.V.image), st.g ⟨c a, h⟩ = dd a := by
  classical
  have hν0 := W.eligible_infinite ν hν
  let M := C.pair i
  have hlev : M.μ = μ := C.level i
  have hνM : ν ≤ M.μ := hνμ.le.trans_eq hlev.symm
  have hunion {γ : Type u} (x y : Set γ) (hx : #x ≤ ν) (hy : #y ≤ ν) :
      #(x ∪ y : Set γ) ≤ ν :=
    (mk_union_le _ _).trans ((add_le_add hx hy).trans (add_eq_self hν0).le)
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  have hmarkc : #(Set.range U.mark) ≤ ν :=
    mk_range_le.trans ((Cardinal.lt_aleph0_of_finite _).le.trans hν0)
  let sX' : Set (Occurrence K S (W.asSystem M.hμ M.X)) := (U.legX i).mapOcc ⁻¹' sX
  have hsX' : #sX' ≤ ν :=
    (mk_preimage_of_injective _ _ (U.legX i).mapOcc_injective).trans hsX
  obtain ⟨A0, iA, hiA, hcovA⟩ := hW.2.1.downward M.hμ hν M.X sX' Subtype.val hνM hsX'
  let sY' : Set (Occurrence K S (W.asSystem M.hμ M.Y)) :=
    ((U.legY i).mapOcc ⁻¹' (sY ∪ Set.range c ∪ Set.range U.mark)) ∪
      M.incl.mapOcc '' Set.range iA.mapOcc
  have hsY' : #sY' ≤ ν := by
    refine hunion _ _ ((mk_preimage_of_injective _ _ (U.legY i).mapOcc_injective).trans
      (hunion _ _ (hunion _ _ hsY hcc) hmarkc)) ?_
    exact mk_image_le.trans (mk_range_le.trans (General.cardOcc A0))
  obtain ⟨V0, iV, hiV, hcovV⟩ := hW.2.1.downward M.hμ hν M.Y sY' Subtype.val hνM hsY'
  let A : General.LevelSubobject hν U.X :=
    ⟨A0, iA.comp (U.legX i), W.comp _ _ hiA (U.legX_arrow i)⟩
  let V : General.LevelSubobject hν U.Y :=
    ⟨V0, iV.comp (U.legY i), W.comp _ _ hiV (U.legY_arrow i)⟩
  have hVmem : ∀ o, o ∈ sY' → (U.legY i).mapOcc o ∈ V.image := by
    intro o ho
    obtain ⟨y, hy⟩ := hcovV ⟨o, ho⟩
    exact ⟨y, congrArg (U.legY i).mapOcc hy.symm⟩
  have hYmem : ∀ x, x ∈ sY ∪ Set.range c ∪ Set.range U.mark →
      x ∈ Set.range (U.legY i).mapOcc → x ∈ V.image := by
    rintro x hx ⟨o, rfl⟩
    exact hVmem o (Or.inl hx)
  have hVlt : #V.image < μ := V.card_image_le.trans_lt hνμ
  have hcV : ∀ a, c a ∈ V.image :=
    fun a => hYmem _ (Or.inl (Or.inr ⟨a, rfl⟩)) (hci ⟨a, rfl⟩)
  have hstage : ∀ x : V.image, ∃ o, (U.legY i).mapOcc o = x.1 := by
    rintro ⟨_, y, rfl⟩
    exact ⟨iV.mapOcc y, rfl⟩
  choose t ht using hstage
  obtain ⟨d', hd', htype⟩ := hext c (fun x : V.image => x.1) (fun a => ⟨c a, hcV a⟩)
    (fun _ => rfl) hVlt ⟨i, t, ht⟩ dd hc
  refine ⟨⟨A, V, d', ?_, ?_, ?_, ?_, htype⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨iA.mapOcc y, rfl⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    have hsq : (U.legY i).mapOcc (M.incl.mapOcc (iA.mapOcc y)) =
        U.incl.mapOcc ((U.legX i).mapOcc (iA.mapOcc y)) :=
      congrArg (fun f => f.mapOcc (iA.mapOcc y)) (U.square i)
    have hmem := hVmem (M.incl.mapOcc (iA.mapOcc y)) (Or.inr ⟨_, ⟨y, rfl⟩, rfl⟩)
    rw [hsq] at hmem
    exact hmem
  · rintro _ ⟨y, rfl⟩
    exact ⟨iV.mapOcc y, rfl⟩
  · rintro _ ⟨k, rfl⟩
    have h := U.preserves_mark i ((C.markEquiv i).symm k)
    rw [Equiv.apply_symm_apply] at h
    exact hYmem _ (Or.inr ⟨k, rfl⟩) ⟨_, h⟩
  · intro x hx
    obtain ⟨o, rfl⟩ := hsXi hx
    obtain ⟨y, hy⟩ := hcovA ⟨o, hx⟩
    exact ⟨y, congrArg (U.legX i).mapOcc hy.symm⟩
  · exact fun x hx => hYmem x (Or.inl (Or.inl hx)) (hsYi hx)
  · intro a h
    exact hd' a

/-- The matched enumeration of a small top is an arrow into the comparison
object. It fixes the small base and takes the mark to the comparison mark. -/
theorem SmallStage.exists_arrow {U : C.RawUnion} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)} {i : I}
    (st : U.SmallStage hν B j hj b i) :
    ∃ f : SystemArrow K S (W.asSystem hν st.V.obj) (W.asSystem C.eligible B),
      W.permitted (X := st.V.obj) (Y := B) f ∧
      (∀ y, f.mapOcc y = st.g ⟨st.V.into.mapOcc y, Set.mem_range_self y⟩) ∧
      (∀ y a, st.V.into.mapOcc y = U.incl.mapOcc a → f.mapOcc y = j.mapOcc a) ∧
      (∀ y k, st.V.into.mapOcc y = U.mark k → f.mapOcc y = b k) := by
  obtain ⟨ρ, hρ, H, k1, k2, hk1, hk2, hbase, hval⟩ := st.type_eq
  change SystemArrow K S (W.asSystem C.eligible U.Y) (W.asSystem hρ H) at k1
  change SystemArrow K S (W.asSystem C.eligible B) (W.asSystem hρ H) at k2
  have hvalm : ∀ k, k1.mapOcc (U.mark k) = k2.mapOcc (b k) := fun k => hval (Sum.inl k)
  have hvalg : ∀ x : st.V.image, k1.mapOcc x.1 = k2.mapOcc (st.g x) :=
    fun x => hval (Sum.inr x)
  have hbase' : ∀ a, k1.mapOcc (U.incl.mapOcc a) = k2.mapOcc (j.mapOcc a) := by
    rintro ⟨v, x⟩
    exact congrArg (Sigma.mk v) (DFunLike.congr_fun (hbase v) x)
  obtain ⟨f, hf, hfc⟩ := infra_85_factorImage_mixed (st.V.into.comp k1) k2
    (W.comp _ _ st.V.permitted hk1) hk2
    (fun a => ⟨st.g ⟨st.V.into.mapOcc a, Set.mem_range_self a⟩,
      hvalg ⟨st.V.into.mapOcc a, Set.mem_range_self a⟩⟩)
  have hfk : ∀ y, k2.mapOcc (f.mapOcc y) = k1.mapOcc (st.V.into.mapOcc y) :=
    fun y => congrArg (fun a => a.mapOcc y) hfc
  refine ⟨f, hf, fun y => k2.mapOcc_injective
      ((hfk y).trans (hvalg ⟨st.V.into.mapOcc y, Set.mem_range_self y⟩)),
    fun y a h => k2.mapOcc_injective ?_, fun y k h => k2.mapOcc_injective ?_⟩
  · rw [hfk, h, hbase']
  · rw [hfk, h, hvalm]

private theorem buildSmallStages {μ : Cardinal.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {C : MarkedChain85 W P μ I} (U : C.RawUnion) (hW : IsWorkingPackage W)
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (hνμ : ν < μ)
    {B : W.Object μ C.eligible}
    {j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B)}
    {hj : W.permitted (X := U.X) (Y := B) j}
    {b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)}
    (hext : U.StageExtends B j hj b)
    (hm : SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
        (Equiv.refl _) (Equiv.refl _))
    {s : ℕ → I} (hs : Monotone s)
    (dset : ℕ → Set (Occurrence K S (W.asSystem C.eligible U.Y)))
    (hdset : ∀ n, #(dset n) ≤ ν) (hdstage : ∀ n, dset n ⊆ Set.range (U.legY (s n)).mapOcc)
    (Req : Set (Occurrence K S (W.asSystem C.eligible U.Y)) →
      Set (Occurrence K S (W.asSystem C.eligible B)) →
      Set (Occurrence K S (W.asSystem C.eligible U.X)))
    (hReq : ∀ (sV : Set (Occurrence K S (W.asSystem C.eligible U.Y)))
      (sB : Set (Occurrence K S (W.asSystem C.eligible B))),
      #sV ≤ ν → #sB ≤ ν → #(Req sV sB) ≤ ν) :
    ∃ seq : ∀ n, U.SmallStage hν B j hj b (s n),
      dset 0 ⊆ (seq 0).V.image ∧ ∀ n,
        (seq n).A.image ⊆ (seq (n + 1)).A.image ∧
        Req (seq n).V.image (Set.range (seq n).g) ∩ Set.range (U.legX (s (n + 1))).mapOcc ⊆
          (seq (n + 1)).A.image ∧
        (seq n).V.image ⊆ (seq (n + 1)).V.image ∧ dset (n + 1) ⊆ (seq (n + 1)).V.image ∧
        ∀ x (h : x ∈ (seq n).V.image) (h' : x ∈ (seq (n + 1)).V.image),
          (seq (n + 1)).g ⟨x, h'⟩ = (seq n).g ⟨x, h⟩ := by
  classical
  have hinf := W.eligible_infinite ν hν
  have hunion {γ : Type u} (x y : Set γ) (hx : #x ≤ ν) (hy : #y ≤ ν) :
      #(x ∪ y : Set γ) ≤ ν :=
    (mk_union_le _ _).trans ((add_le_add hx hy).trans (add_eq_self hinf).le)
  have hm0 : SameGaloisType
      (asTuple U.incl U.incl_arrow (seqJoint U.mark (PEmpty.elim : PEmpty.{u + 1} → _)))
      (asTuple j hj (seqJoint b (PEmpty.elim : PEmpty.{u + 1} → _)))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, H, f, g, hf, hg, hc, hv⟩ := hm
    refine ⟨ρ, hρ, H, f, g, hf, hg, hc, ?_⟩
    rintro (k | a)
    · exact hv k
    · exact a.elim
  obtain ⟨st0, -, hd0, -⟩ := U.exists_smallStage hW hν hνμ hext (s 0)
    (PEmpty.elim : PEmpty.{u + 1} → _) (PEmpty.elim : PEmpty.{u + 1} → _) hm0
    (by rintro _ ⟨a, _⟩; exact a.elim)
    (mk_range_le.trans (by simp))
    ∅ (by simp) (Set.empty_subset _)
    (dset 0) (hdset 0) (hdstage 0)
  have step : ∀ n (st : U.SmallStage hν B j hj b (s n)),
      ∃ st' : U.SmallStage hν B j hj b (s (n + 1)),
        st.A.image ⊆ st'.A.image ∧
        Req st.V.image (Set.range st.g) ∩ Set.range (U.legX (s (n + 1))).mapOcc ⊆
          st'.A.image ∧
        st.V.image ⊆ st'.V.image ∧ dset (n + 1) ⊆ st'.V.image ∧
        ∀ x (h : x ∈ st.V.image) (h' : x ∈ st'.V.image), st'.g ⟨x, h'⟩ = st.g ⟨x, h⟩ := by
    intro n st
    have hle : s n ≤ s (n + 1) := hs (Nat.le_succ n)
    obtain ⟨st', hX, hY, hg⟩ := U.exists_smallStage hW hν hνμ hext (s (n + 1))
      (fun x : st.V.image => x.1) st.g st.type_eq
      (by rintro _ ⟨x, rfl⟩; exact U.range_legY_mono hle (st.in_stage x.2))
      (mk_range_le.trans st.V.card_image_le)
      ((st.A.image ∪ Req st.V.image (Set.range st.g)) ∩
        Set.range (U.legX (s (n + 1))).mapOcc)
      ((mk_le_mk_of_subset Set.inter_subset_left).trans
        (hunion _ _ st.A.card_image_le
          (hReq _ _ st.V.card_image_le (mk_range_le.trans st.V.card_image_le))))
      Set.inter_subset_right
      (st.V.image ∪ dset (n + 1)) (hunion _ _ st.V.card_image_le (hdset (n + 1)))
      (Set.union_subset (fun x hx => U.range_legY_mono hle (st.in_stage hx))
        (hdstage (n + 1)))
    exact ⟨st', fun x hx => hX ⟨Or.inl hx, U.range_legX_mono hle (st.base_stage hx)⟩,
      fun x hx => hX ⟨Or.inr hx.1, hx.2⟩, fun x hx => hY (Or.inl hx),
      fun x hx => hY (Or.inr hx), fun x h h' => hg ⟨x, h⟩ h'⟩
  choose next hnext using step
  let seq : ∀ n, U.SmallStage hν B j hj b (s n) :=
    fun n => Nat.rec st0 (fun n st => next n st) n
  exact ⟨seq, hd0, fun n => hnext n (seq n)⟩

private theorem finiteException_restrict {A J X : Type u}
    (f : A → J) (hf : Function.Injective f) (test : J → X) (x : X)
    (hfinite : Finite {j : J // test j ≠ x}) :
    Finite {i : A // test (f i) ≠ x} := by
  exact Finite.of_injective
    (fun i : {i : A // test (f i) ≠ x} => (⟨f i.1, i.2⟩ : {j : J // test j ≠ x}))
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

private theorem smallerLevelAbove {levels : Set Cardinal.{u}} {μ κ : Cardinal.{u}} (hne : μ ≠ 0)
    (hlim : sSup (levels ∩ Set.Iio μ) = μ) (hκ : κ < μ) :
    ∃ ν ∈ levels ∩ Set.Iio μ, κ < ν := by
  have hnonempty : (levels ∩ Set.Iio μ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hne (hlim.symm.trans ((congrArg sSup h).trans (csSup_empty.trans bot_eq_zero')))
  exact exists_lt_of_lt_csSup hnonempty (hlim.symm ▸ hκ)

/-- Whole-base transfer for a chain with a cofinal `ω`-sequence of stages. The
small pairs run along that sequence. Each small top lies in one stage, so
`infra_85_stage_extend` extends the map on its whole enumeration, and there are
no proper limit stages. Both retraction families are scheduled for the final
limit, where `infra_85_types_of_retractions` gives the type over the union base. -/
theorem infra_85_countable_transfer [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        (∃ s : ℕ → I, Monotone s ∧ ∀ x, ∃ n, x ≤ s n) →
        U.TransfersTo B j hj b := by
  classical
  obtain ⟨Cl⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨R1, h1, ext⟩ := infra_85_stage_extend (P := P) hW hTA T5 hT5
  obtain ⟨R2, h2, types⟩ := infra_85_types_of_retractions hW T5 hT5 Cl
  obtain ⟨R3, hE3, hsub3, ret⟩ := infra_72s_ret_subclass W hW T5 hT5
  have h3 : EligibleSubclass T5 R3 := ⟨hsub3, hE3.2.1, hE3.2.2⟩
  have hS : EligibleSubclass T5 (testingClosed Cl Order.succ) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ :=
      general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  have hG := ((h1.inter h2).inter h3).inter hS
  refine ⟨_, hG.lim, ?_⟩
  rintro μ ⟨⟨⟨⟨hμ1, hμ2⟩, hμ3⟩, hμS⟩, hlim⟩ I _ _ C U B j hj b hr hm ⟨s, hs, hcof⟩ α d hα
  -- A smaller level above the tuple length.
  obtain ⟨ν, ⟨⟨⟨⟨hν1, hν2⟩, hν3⟩, hνS⟩, hνμ⟩, hαν⟩ :=
    smallerLevelAbove hlim.2.ne' hlim.1 hα
  have hν : ν ∈ W.eligible := hT5.1 hνS.1.1
  have hν0 := W.eligible_infinite ν hν
  have hunion {γ : Type u} (x y : Set γ) (hx : #x ≤ ν) (hy : #y ≤ ν) :
      #(x ∪ y : Set γ) ≤ ν :=
    (mk_union_le _ _).trans ((add_le_add hx hy).trans (add_eq_self hν0).le)
  -- The two retraction families, on one index set of size `ν`.
  obtain ⟨RT⟩ := (ret μ hμ3).2 U.X U.Y U.incl U.incl_arrow
  obtain ⟨RB⟩ := (ret μ hμ3).2 U.X B j hj
  obtain ⟨IT, hIT⟩ := le_mk_iff_exists_set.mp (RT.index_card.symm ▸ (show ν < μ from hνμ).le)
  obtain ⟨IB, hIB⟩ := le_mk_iff_exists_set.mp (RB.index_card.symm ▸ (show ν < μ from hνμ).le)
  obtain ⟨eqv⟩ := Cardinal.eq.mp (hIT.trans hIB.symm)
  let rT : IT → SystemArrow K S (W.asSystem C.eligible U.Y) (W.asSystem C.eligible U.X) :=
    fun ξ => RT.retr ξ.1
  let rB : IT → SystemArrow K S (W.asSystem C.eligible B) (W.asSystem C.eligible U.X) :=
    fun ξ => RB.retr (eqv ξ).1
  let Req (sV : Set (Occurrence K S (W.asSystem C.eligible U.Y)))
      (sB : Set (Occurrence K S (W.asSystem C.eligible B))) :
      Set (Occurrence K S (W.asSystem C.eligible U.X)) :=
    (⋃ ξ, (rT ξ).mapOcc '' sV) ∪ ⋃ ξ, (rB ξ).mapOcc '' sB
  have hReq (sV : Set (Occurrence K S (W.asSystem C.eligible U.Y)))
      (sB : Set (Occurrence K S (W.asSystem C.eligible B)))
      (hV : #sV ≤ ν) (hB : #sB ≤ ν) : #(Req sV sB) ≤ ν := by
    refine hunion _ _ ?_ ?_
    · exact (mk_iUnion_le _).trans ((mul_le_mul' hIT.le
        (ciSup_le' fun ξ => mk_image_le.trans hV)).trans (mul_eq_self hν0).le)
    · exact (mk_iUnion_le _).trans ((mul_le_mul' hIT.le
        (ciSup_le' fun ξ => mk_image_le.trans hB)).trans (mul_eq_self hν0).le)
  have hext : U.StageExtends B j hj b := ext μ hμ1 I C U B j hj b hr
  -- The entries of `d` available at each stage.
  let dset (n : ℕ) : Set (Occurrence K S (W.asSystem C.eligible U.Y)) :=
    Set.range d ∩ Set.range (U.legY (s n)).mapOcc
  have hdset (n : ℕ) : #(dset n) ≤ ν :=
    (mk_le_mk_of_subset Set.inter_subset_left).trans (mk_range_le.trans hαν.le)
  obtain ⟨seq, hd0, hnext⟩ := buildSmallStages U hW hν hνμ hext hm hs dset hdset
    (fun _ => Set.inter_subset_right) Req hReq
  have hAmono : Monotone fun n => (seq n).A.image :=
    monotone_nat_of_le_succ fun n => (hnext n).1
  have hVmono : Monotone fun n => (seq n).V.image :=
    monotone_nat_of_le_succ fun n => (hnext n).2.2.1
  have hgcoh : ∀ n m, n ≤ m → ∀ x (h : x ∈ (seq n).V.image) (h' : x ∈ (seq m).V.image),
      (seq m).g ⟨x, h'⟩ = (seq n).g ⟨x, h⟩ := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro x h h'; rfl
    | succ m hnm ih =>
      intro x h h'
      have hm' := hVmono hnm h
      exact ((hnext m).2.2.2.2 x hm' h').trans (ih x h hm')
  have hdseq : ∀ n, dset n ⊆ (seq n).V.image := by
    intro n
    cases n with
    | zero => exact hd0
    | succ n => exact (hnext n).2.2.2.1
  -- Stage arrows and the underlying unions.
  choose fB hfB using fun n => (seq n).exists_arrow
  obtain ⟨Aω, hAω, -⟩ := infra_85_omega_union hW.1 hνμ.le (fun n => (seq n).A) hAmono
  obtain ⟨Vω, hVω, hVfac⟩ := infra_85_omega_union hW.1 hνμ.le (fun n => (seq n).V) hVmono
  obtain ⟨toB, htoB, htoBv⟩ := hVfac C.eligible B fB (fun n => (hfB n).1)
    (fun n m hnm y y' hyy' => by
      rw [(hfB n).2.1, (hfB m).2.1]
      exact (hgcoh n m hnm _ (Set.mem_range_self y)
        (hyy' ▸ Set.mem_range_self y')).symm.trans
        (congrArg (seq m).g (Subtype.ext hyy'))) hνμ.le
  have hVpt : ∀ u, ∃ n y, (seq n).V.into.mapOcc y = Vω.into.mapOcc u := by
    intro u
    have hu : Vω.into.mapOcc u ∈ ⋃ n, (seq n).V.image := hVω ▸ Set.mem_range_self u
    obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hu
    exact ⟨n, y, hy⟩
  have hVin : ∀ n, (seq n).V.image ⊆ Vω.image := by
    intro n x hx
    rw [hVω]
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  -- The scheduled requests are all met in the union base.
  have hstageX : ∀ a : Occurrence K S (W.asSystem C.eligible U.X),
      ∃ m, a ∈ Set.range (U.legX (s m)).mapOcc := by
    rintro ⟨v, x⟩
    obtain ⟨i0, y, hy⟩ := U.coversX v x
    obtain ⟨m, hm⟩ := hcof i0
    exact ⟨m, U.range_legX_mono hm ⟨⟨v, y⟩, congrArg (Sigma.mk v) hy⟩⟩
  have hReqmono : ∀ n k, n ≤ k → Req (seq n).V.image (Set.range (seq n).g) ⊆
      Req (seq k).V.image (Set.range (seq k).g) := by
    intro n k hnk
    refine Set.union_subset_union
      (Set.iUnion_mono fun ξ => Set.image_mono (hVmono hnk))
      (Set.iUnion_mono fun ξ => Set.image_mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, hVmono hnk x.2⟩, hgcoh n k hnk x.1 x.2 _⟩
  have hclosure : ∀ n, Req (seq n).V.image (Set.range (seq n).g) ⊆ Aω.image := by
    intro n a ha
    obtain ⟨m, hm⟩ := hstageX a
    have hmem : a ∈ (seq (max n m + 1)).A.image :=
      (hnext (max n m)).2.1 ⟨hReqmono n _ (le_max_left n m) ha,
        U.range_legX_mono (hs ((le_max_right n m).trans (Nat.le_succ _))) hm⟩
    rw [hAω]
    exact Set.mem_iUnion.mpr ⟨max n m + 1, hmem⟩
  obtain ⟨gi, hgi, hsq⟩ := General.factorImage (Aω.into.comp U.incl) Vω.into
    (W.comp _ _ Aω.permitted U.incl_arrow) Vω.permitted (fun a => by
      have ha : Aω.into.mapOcc a ∈ ⋃ n, (seq n).A.image := hAω ▸ Set.mem_range_self a
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      obtain ⟨o, ho⟩ := hVin n ((seq n).base_le ⟨_, hn, rfl⟩)
      exact ⟨o, ho.symm⟩)
  have himT : ∀ ξ u, (rT ξ).mapOcc (Vω.into.mapOcc u) ∈ Aω.image := by
    intro ξ u
    obtain ⟨n, y, hy⟩ := hVpt u
    exact hclosure n (Or.inl (Set.mem_iUnion.mpr ⟨ξ, ⟨_, ⟨y, hy⟩, rfl⟩⟩))
  have htoBg : ∀ u n y, (seq n).V.into.mapOcc y = Vω.into.mapOcc u →
      toB.mapOcc u = (seq n).g ⟨(seq n).V.into.mapOcc y, Set.mem_range_self y⟩ :=
    fun u n y hy => (htoBv n y u hy.symm).trans ((hfB n).2.1 y)
  have himB : ∀ ξ u, (rB ξ).mapOcc (toB.mapOcc u) ∈ Aω.image := by
    intro ξ u
    obtain ⟨n, y, hy⟩ := hVpt u
    exact hclosure n (Or.inr (Set.mem_iUnion.mpr
      ⟨ξ, ⟨_, ⟨⟨_, Set.mem_range_self y⟩, (htoBg u n y hy).symm⟩, rfl⟩⟩))
  have hsig {a : Occurrence K S (W.asSystem C.eligible U.X)} (h : a ∈ Aω.image) :
      ∃ y, Aω.into.onVertex a.1 y = a.2 := by
    obtain ⟨v, z⟩ := a
    obtain ⟨⟨w, y⟩, he⟩ := h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, eq_of_heq he⟩
  let F : RetractedComparison85 hν U.incl j :=
    { A := Aω.obj
      U := Vω.obj
      incl := gi
      incl_arrow := hgi
      toC := Aω.into
      toT := Vω.into
      toB := toB
      toC_arrow := Aω.permitted
      toT_arrow := Vω.permitted
      toB_arrow := htoB
      squareT := hsq.symm
      squareB := by
        apply infra_85_arrow_ext
        intro a
        change j.mapOcc (Aω.into.mapOcc a) = toB.mapOcc (gi.mapOcc a)
        obtain ⟨n, y, hy⟩ := hVpt (gi.mapOcc a)
        rw [htoBv n y _ hy.symm]
        refine ((hfB n).2.2.1 y (Aω.into.mapOcc a) ?_).symm
        rw [hy]
        exact congrArg (fun f => f.mapOcc a) hsq
      rIdx := IT
      rCard := hIT
      rT := rT
      rB := rB
      rT_arrow := fun ξ => RT.retr_arrow _
      rB_arrow := fun ξ => RB.retr_arrow _
      fixesT := fun a => finiteException_restrict Subtype.val Subtype.val_injective
        (fun i => (RT.retr i).onVertex a.1 (U.incl.onVertex a.1 a.2)) a.2 (RT.almost_id a)
      fixesB := fun a => finiteException_restrict (fun ξ => (eqv ξ).1)
        (Subtype.val_injective.comp eqv.injective)
        (fun i => (RB.retr i).onVertex a.1 (j.onVertex a.1 a.2)) a.2 (RB.almost_id a)
      imagesT := fun v ξ x => hsig (himT ξ ⟨v, x⟩)
      imagesB := fun v ξ x => hsig (himB ξ ⟨v, x⟩) }
  -- Read the mark and `d` in the small union top.
  have : Finite (C.pair C.origin).bIdx := Finite.of_equiv _
    ((C.pair C.origin).realEq.trans (P.arity _ _)).symm
  have hbν : #(C.pair C.origin).bIdx < ν :=
    (Cardinal.lt_aleph0_of_finite _).trans_le hν0
  have hmk : ∀ k, ∃ o, Vω.into.mapOcc o = U.mark k :=
    fun k => hVin 0 ((seq 0).mark_mem ⟨k, rfl⟩)
  have hdk : ∀ a, ∃ o, Vω.into.mapOcc o = d a := by
    intro a
    obtain ⟨i0, y, hy⟩ := U.coversY (d a).1 (d a).2
    obtain ⟨m, hm⟩ := hcof i0
    have hmem : d a ∈ dset m :=
      ⟨⟨a, rfl⟩, U.range_legY_mono hm ⟨⟨(d a).1, y⟩, congrArg (Sigma.mk (d a).1) hy⟩⟩
    exact hVin m (hdseq m hmem)
  choose om hom using hmk
  choose od hod using hdk
  have htoBmark : ∀ k, toB.mapOcc (om k) = b k := by
    intro k
    obtain ⟨n, y, hy⟩ := hVpt (om k)
    rw [htoBv n y _ hy.symm]
    exact (hfB n).2.2.2 y k (hy.trans (hom k))
  have hres := types hν2 hμ2 hνμ.le hνS U.incl j U.incl_arrow hj F (Sum.elim om od)
    (WorkingScheme.sum_mk_lt_of_lt hν0 hbν hαν)
  refine ⟨fun a => toB.mapOcc (od a), ?_⟩
  obtain ⟨ρ, hρ, H, f, g, hf, hg, hc, hv⟩ := hres
  refine ⟨ρ, hρ, H, f, g, hf, hg, hc, ?_⟩
  rintro (k | a)
  · have h := hv (Sum.inl k)
    change f.mapOcc (Vω.into.mapOcc (om k)) = g.mapOcc (toB.mapOcc (om k)) at h
    rw [hom k, htoBmark k] at h
    exact h
  · have h := hv (Sum.inr a)
    change f.mapOcc (Vω.into.mapOcc (od a)) = g.mapOcc (toB.mapOcc (od a)) at h
    rw [hod a] at h
    exact h

end MarkedChain85.RawUnion

end AEC
