/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport

/-!
# Hole tip `infra_9_3_zero`

Theorem 9.3 at zero axes. `Fin 0` has one subset, so a 0-cube is the single-model scheme
placed at `∅`, with the reflexive edge as its only specified map. A strict inclusion of
faces is impossible, and the stationary prescription is the given one read in that shape.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal SingleModelData

variable {K : AbstractElementaryClass.{u}}

namespace ZeroCube

/-- The single vertex of `oneVertexShape`, named so tactics need not unfold the shape. -/
@[reducible] def u0 : (oneVertexShape.{u}).Vertex := PUnit.unit

/-- The only vertex of a 0-cube. -/
def v0 : (cubeShape.{u} 0).Vertex := ⟨(∅ : Set (Fin 0))⟩

instance : Subsingleton (cubeShape.{u} 0).Vertex where
  allEq := by
    rintro ⟨s⟩ ⟨t⟩
    congr
    ext i
    exact i.elim0

/-- The single model, copied to the unique cube vertex. The specified edge is the identity. -/
@[reducible] def liftSys (X : SystemObject K oneVertexShape) : SystemObject K (cubeShape 0) where
  obj _ := X.obj u0
  inK _ := X.inK u0
  edge _ := Language.Embedding.refl K.τ (X.obj u0).carrier
  edge_strong _ := by
    simpa using K.strong_refl (X.obj u0) (X.inK u0)

/-- Every vertex map of an arrow out of `liftSys` is the same map: the edge is the identity. -/
theorem onVertex_eq {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K (cubeShape 0) (liftSys X) (liftSys Y)) (v w : (cubeShape 0).Vertex) :
    f.onVertex v = f.onVertex w := by
  have hsub : v.down ⊆ w.down := fun i => i.elim0
  have hc := f.comm hsub
  ext x
  have hx := congrFun (congrArg DFunLike.coe hc) x
  simp only [liftSys, Language.Embedding.comp_apply, Language.Embedding.refl_apply] at hx
  exact hx.symm

/-- Interpret a single-vertex system arrow as an arrow on the zero-cube shape. -/
def liftArr {X Y : SystemObject K oneVertexShape} (f : SystemArrow K oneVertexShape X Y) :
    SystemArrow K (cubeShape 0) (liftSys X) (liftSys Y) where
  onVertex _ := f.onVertex u0
  onVertex_strong _ := f.onVertex_strong u0
  comm := by
    intro i j h
    have hX : (liftSys X).edge h = Language.Embedding.refl K.τ (X.obj u0).carrier := rfl
    have hY : (liftSys Y).edge h = Language.Embedding.refl K.τ (Y.obj u0).carrier := rfl
    ext x
    simp only [Language.Embedding.comp_apply, Language.Embedding.refl_apply]

/-- Read a zero-cube system arrow as an arrow on the single-vertex shape. -/
def dropArr {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K (cubeShape 0) (liftSys X) (liftSys Y)) :
    SystemArrow K oneVertexShape X Y where
  onVertex _ := f.onVertex v0
  onVertex_strong _ := f.onVertex_strong v0
  comm := fun h => h.elim

theorem drop_lift {X Y : SystemObject K oneVertexShape} (f : SystemArrow K oneVertexShape X Y) :
    dropArr (liftArr f) = f := by
  apply SystemArrow.ext
  intro _
  rfl

theorem lift_drop {X Y : SystemObject K oneVertexShape}
    (f : SystemArrow K (cubeShape 0) (liftSys X) (liftSys Y)) :
    liftArr (dropArr f) = f := by
  apply SystemArrow.ext
  intro v
  exact (onVertex_eq f v v0).symm


/-- Use the shape identification to regard a single-vertex occurrence as a zero-cube occurrence. -/
def liftOcc {X : SystemObject K oneVertexShape} (a : Occurrence K oneVertexShape X) :
    Occurrence K (cubeShape 0) (liftSys X) :=
  ⟨v0, a.2⟩

/-- The order presentation, read on the 0-cube. Substitution is still `E(f)`. -/
def zeroTemplate (B : SingleModelData K) : TermTemplate K (cubeShape 0) where
  present I := liftSys (B.template.present I)
  onOrder f := liftArr (B.template.onOrder f)
  onOrder_id := fun {_I} _ _ _ x => B.template.onOrder_id u0 x
  onOrder_comp := fun {_I _J _P} _ _ _ _ _ _ f g _ x =>
    B.template.onOrder_comp f g u0 x

/-- Equality of two realizations along the identity edge depends only on the joint pattern. -/
theorem pattern_edge_refl (B : SingleModelData K) {I : Type u} [LinearOrder I] [Nonempty I]
    (a b : B.E.lab) (p p' : Fin (B.E.arity a) → I) (q q' : Fin (B.E.arity b) → I)
    (hp : StrictMono p) (hp' : StrictMono p') (hq : StrictMono q) (hq' : StrictMono q')
    (hpat : ∀ x y, (p x = q y ↔ p' x = q' y) ∧ (p x < q y ↔ p' x < q' y) ∧
      (q y < p x ↔ q' y < p' x)) :
    (B.E.realize ⟨a, p, hp⟩ = B.E.realize ⟨b, q, hq⟩ ↔
      B.E.realize ⟨a, p', hp'⟩ = B.E.realize ⟨b, q', hq'⟩) := by
  let t : Fin 2 → SupportTerm B.E.lab B.E.arity I :=
    fun i => if i = 0 then ⟨a, p, hp⟩ else ⟨b, q, hq⟩
  let s : Fin 2 → SupportTerm B.E.lab B.E.arity I :=
    fun i => if i = 0 then ⟨a, p', hp'⟩ else ⟨b, q', hq'⟩
  have hlabel : ∀ i, (t i).label = (s i).label := by
    intro i
    fin_cases i <;> simp [t, s]
  have heq : ∀ i j (x : Fin (B.E.arity (t i).label)) (y : Fin (B.E.arity (t j).label)),
      (t i).pos x = (t j).pos y ↔
        (s i).pos (Fin.cast (congrArg B.E.arity (hlabel i)) x) =
          (s j).pos (Fin.cast (congrArg B.E.arity (hlabel j)) y) := by
    intro i j x y
    fin_cases i <;> fin_cases j
    · simp [t, s, hp.injective.eq_iff, hp'.injective.eq_iff]
    · simpa [t, s] using (hpat x y).1
    · simpa [t, s, eq_comm] using (hpat y x).1
    · simp [t, s, hq.injective.eq_iff, hq'.injective.eq_iff]
  have hlt : ∀ i j (x : Fin (B.E.arity (t i).label)) (y : Fin (B.E.arity (t j).label)),
      (t i).pos x < (t j).pos y ↔
        (s i).pos (Fin.cast (congrArg B.E.arity (hlabel i)) x) <
          (s j).pos (Fin.cast (congrArg B.E.arity (hlabel j)) y) := by
    intro i j x y
    fin_cases i <;> fin_cases j
    · simp [t, s, hp.lt_iff_lt, hp'.lt_iff_lt]
    · simpa [t, s] using (hpat x y).2.1
    · simpa [t, s] using (hpat y x).2.2
    · simp [t, s, hq.lt_iff_lt, hq'.lt_iff_lt]
  simpa [t, s] using (B.E.pattern_determines t s hlabel heq hlt).1 0 1

/-- The finite-support operations of the zero-cube order template obtained from single-model
data. -/
def zeroFS (B : SingleModelData K) : (zeroTemplate B).FiniteSupport where
  Lab := fun _ => B.E.lab
  arity := fun _ => B.E.arity
  realize := fun _ t => B.E.realize t
  realize_surjective := fun _ => B.E.realize_surjective
  realize_map := fun f _ t => B.E.realize_map f t
  pattern_vertex := fun _ => B.E.pattern_determines
  pattern_edge := fun _ a b p p' q q' hp hp' hq hq' hpat => by
    simp only [zeroTemplate, liftSys]
    exact pattern_edge_refl B a b p p' q q' hp hp' hq hq' hpat

/-- Transport the single-model working scheme to the zero-cube shape. -/
noncomputable def zeroScheme (B : SingleModelData K) : WorkingScheme K (cubeShape 0) where
  eligible := B.eligible
  eligible_unbounded := B.scheme.eligible_unbounded
  eligible_infinite := B.scheme.eligible_infinite
  Object := fun _ _ => SMObject K _
  asSystem := fun _ X => liftSys X.system
  vertex_card := fun _ X _ => X.card
  template := zeroTemplate B
  permitted := fun _ _ _ => True
  IsStructIso := fun _ _ f => ∀ v, Function.Bijective (f.onVertex v)
  isStructIso_bijective := fun _ _ _ h => h
  isStructIso_refl := fun _ _ => Function.bijective_id
  structural_iso := by intros; trivial
  comp := by intros; trivial
  coherent := by intros; trivial
  DiagramEq := fun {α _ _} {hμ} {hν} X Y xs ys =>
    DiagramEq hμ hν X Y (fun i => (xs i).2) (fun i => (ys i).2)
  diagram_refl := fun {α _} {hμ} X xs => diagramEq_refl hμ X (fun i => (xs i).2)
  diagram_symm := fun _ _ _ _ h => h.symm
  diagram_trans := fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
  diagram_empty := fun {μ ν} {hμ} {hν} X Y => by
    intro ρ hρ hμρ hνρ hα
    let xs : PEmpty.{u + 1} → (B.G ρ).carrier := fun i =>
      push hμ hμρ X ((i.elim : Occurrence K (cubeShape 0) (liftSys X.system)).2)
    have he : xs = fun i =>
        push hν hνρ Y ((i.elim : Occurrence K (cubeShape 0) (liftSys Y.system)).2) :=
      funext fun i => i.elim
    exact he ▸ sameD_refl hρ (B.mem_G ρ) (card_G hρ) xs hα
  diagram_preserved := fun {α _ _} {hμ} {hν} X Y f _ xs hαμ hαν => by
    have h := diagramEq_of_strong hμ hν X Y (f.onVertex v0) (f.onVertex_strong v0)
      (fun i => (xs i).2) hαμ hαν
    have hfun : (fun i => f.onVertex v0 (xs i).2) =
        fun i => ((⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩ :
          Occurrence K (cubeShape 0) (liftSys Y.system))).2 := by
      funext i
      exact congrFun (congrArg DFunLike.coe (onVertex_eq f v0 (xs i).1)) (xs i).2
    exact hfun ▸ h
  diagram_reindex := fun {_ _} {_ _} {hμ} {hν} _ _ e xs ys =>
    ⟨fun h => h.comp e.symm, fun h => by simpa using h.comp e⟩
  diagram_restrict := fun _ _ _ _ _ _ h => ⟨h.comp Sum.inl, h.comp Sum.inr⟩
  diagram_iso := fun {α _} {hμ} X Y xs ys hα => by
    constructor
    · intro h
      obtain ⟨e, he⟩ :=
        (diagramEq_iff_equiv hμ X Y (fun i => (xs i).2) (fun i => (ys i).2) hα).mp h
      refine ⟨liftArr (oneVertexArrow e.toEmbedding (strong_of_equiv K e X.mem)),
        fun _ => e.bijective, fun i => ?_⟩
      apply Sigma.ext
      · exact Subsingleton.elim _ _
      · exact heq_of_eq (he i).symm
    · rintro ⟨f, -, hf⟩
      have h := diagramEq_of_strong hμ hμ X Y (f.onVertex v0) (f.onVertex_strong v0)
        (fun i => (xs i).2) hα hα
      have hfun : (fun i => (ys i).2) = fun i => f.onVertex v0 (xs i).2 := by
        funext i
        have hfi : ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩ = ys i := (hf i).symm
        have hsnd : (ys i).2 = f.onVertex (xs i).1 (xs i).2 :=
          Eq.rec (motive := fun o _ => o.2 = f.onVertex (xs i).1 (xs i).2) rfl hfi
        exact hsnd.trans (congrFun (congrArg DFunLike.coe (onVertex_eq f (xs i).1 v0)) (xs i).2)
      exact hfun.symm ▸ h
  diagram_count_bound := fun α => by
    obtain ⟨bound, hB⟩ := count_bound (P := B) α
    exact ⟨bound, fun {ι} μ hμ X xs hα hne =>
      hB μ hμ X (fun i a => (xs i a).2) hα hne⟩

theorem eligible_subclass (B : SingleModelData K) :
    EligibleSubclass B.scheme.eligible B.scheme.eligible := by
  refine ⟨subset_rfl, B.exists_ge, ?_⟩
  constructor
  intro f hf hstrict
  let μ := ⨆ n, f n
  have hμn (n : ℕ) : f n ≤ μ := le_ciSup bddAbove_of_small n
  have hpoint (n : ℕ) : IsClosurePoint {B.D.t, B.g} (f n) := (hf n).1
  have hinf : ℵ₀ ≤ μ := hpoint 0 |>.working.infinite |>.trans (hμn 0)
  have hstrong : μ.IsStrongLimit := by
    refine ⟨(aleph0_pos.trans_le hinf).ne', fun θ hθ => ?_⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hθ
    exact ((hpoint n).working.strongLimit.isStrongPrelimit hn).trans_le (hμn n)
  have hcof : Ordinal.cof μ.ord = ℵ₀ := by
    dsimp [μ]
    rw [Ordinal.iSup_ord]
    exact cof_iSup_nat_of_strictMono (fun n => (f n).ord) fun a b hab =>
      ord_lt_ord.mpr (hstrict hab)
  have hworking : IsWorkingLevel μ := ⟨hinf, hstrong, hcof⟩
  have hclosed : IsClosurePoint {B.D.t, B.g} μ := by
    refine ⟨hworking, ?_⟩
    intro u hu
    refine ⟨fun θ hθinf hθ => ?_⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hθ
    exact (((hpoint n).closed u hu).below θ hθinf hn).trans_le (hμn n)
  have hls : ls K < μ := (hf 0).2 |>.trans_le (hμn 0)
  have hmem : μ ∈ B.eligible := ⟨hclosed, hls⟩
  have hsSup : sSup (Set.range f) = μ := by rfl
  rw [hsSup]
  exact hmem

theorem hasChainUnions (B : SingleModelData K) : HasChainUnions (zeroScheme B) where
  union := fun {μ} hμ index _ hne obj le _ hid hcomp hcov => by
    let DS : DirectedSystem K.τ :=
      { ι := index
        nonempty := hne
        rel := (· ≤ ·)
        refl := fun i => le_refl i
        trans := fun h₁ h₂ => h₁.trans h₂
        directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩
        obj := fun i => (obj i).model
        map := fun {i j} h => (le i j h).onVertex v0
        map_refl := fun i => by rw [hid i]; rfl
        map_trans := fun {i j k} hij hjk => by
          rw [← hcomp i j k hij hjk]
          rfl }
    obtain ⟨A, hA, hcovA⟩ := hcov v0
    have hcovDS : ∃ A' : Set (Σ i, (DS.obj i).carrier), #A' ≤ μ ∧ ∀ i (x : (DS.obj i).carrier),
        ∃ p, p ∈ A' ∧ ∃ (k : DS.ι) (hik : DS.rel i k) (hpk : DS.rel p.1 k),
          DS.map hik x = DS.map hpk p.2 :=
      ⟨A, hA, hcovA⟩
    obtain ⟨U, incl, hincl, hcoh, hcover, huniv⟩ :=
      exists_directed_union_cover (P := B) hμ DS (fun i => (obj i).mem) (fun i => SMObject.card _)
        (fun {i j} h => (le i j h).onVertex_strong v0) hcovDS
    refine ⟨U, fun i => liftArr (oneVertexArrow (incl i) (hincl i)), fun _ => trivial, ?_, ?_, ?_⟩
    · intro i j h
      apply SystemArrow.ext
      intro v
      exact (congrArg (fun e => (incl j).comp e) (onVertex_eq (le i j h) v v0)).trans (hcoh h)
    · intro v x
      obtain ⟨i, y, hy⟩ := hcover x
      exact ⟨i, y, hy⟩
    · intro ν hν Z toZ _ hcocone _
      obtain ⟨f, hf, hfg⟩ := huniv Z.model (fun i => (toZ i).onVertex v0) Z.mem
        (fun i => (toZ i).onVertex_strong v0)
        (fun {i j} h => congrArg (fun a => a.onVertex v0) (hcocone i j h))
      refine ⟨liftArr (oneVertexArrow f hf), trivial, fun i => ?_⟩
      apply SystemArrow.ext
      intro v
      exact (hfg i).trans (onVertex_eq (toZ i) v0 v)

theorem hasMixedDownward (B : SingleModelData K) : HasMixedDownward (zeroScheme B) where
  downward := fun {μ ν} hμ hν X ι occ hνμ hι => by
    obtain ⟨Y, f, hf, hcov⟩ :=
      exists_downward (P := B) hμ hν X (fun i => (occ i).2) hνμ hι
    refine ⟨Y, liftArr (oneVertexArrow f hf), trivial, fun i => ?_⟩
    obtain ⟨y, hy⟩ := hcov i
    refine ⟨⟨v0, y⟩, ?_⟩
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq hy.symm

theorem isSaturated (B : SingleModelData K) : IsSaturated (zeroScheme B) where
  saturated := fun {μ ν} {hμ} {hν} {α β} X Y xs base ext hα hβ hext hEq => by
    have hext' : ∀ i, (ext (Sum.inl i)).2 = (base i).2 := fun i =>
      congrArg Sigma.snd (hext i)
    obtain ⟨Z, f, zs, hf, hzs, hD⟩ :=
      exists_saturation (P := B) hμ hν X Y (fun i => (xs i).2) (fun i => (base i).2)
        (fun i => (ext i).2) hα hβ hext' hEq
    refine ⟨Z, liftArr (oneVertexArrow f hf), fun i => ⟨v0, zs i⟩, trivial, ?_, ?_⟩
    · intro i
      apply Sigma.ext
      · exact Subsingleton.elim _ _
      · exact heq_of_eq ((hzs i).trans
          (congrFun (congrArg DFunLike.coe (onVertex_eq
            (liftArr (oneVertexArrow f hf)) v0 (xs i).1)) (xs i).2))
    · exact hD

theorem satisfiesExhaustion (B : SingleModelData K) : SatisfiesExhaustion (zeroScheme B) where
  exhaustion := fun _ _ _ _ _ _ _ _ _ => trivial

theorem hasTermPresentations (B : SingleModelData K) : HasTermPresentations (zeroScheme B) where
  finiteSupport := ⟨zeroFS B⟩
  present := by
    refine ⟨zeroFS B, fun {μ} hμ I _ _ _ hI =>
        SMObject.ofModel (B.E.obj I) (B.hE I) (card_obj_eq hμ I hI),
      fun {μ} hμ I _ _ _ hI _ => SMObject.ofModelEquiv (B.E.obj I) (B.hE I)
        (card_obj_eq hμ I hI), ?_, ?_, ?_, ?_⟩
    · intro μ hμ I _ _ _ hI i j h x
      rfl
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
      let eI := SMObject.ofModelEquiv (B.E.obj I) (B.hE I) (card_obj_eq hμ I hI)
      let eJ := SMObject.ofModelEquiv (B.E.obj J) (B.hE J) (card_obj_eq hν J hJ)
      refine ⟨liftArr (oneVertexArrow (eJ.toEmbedding.comp ((B.E.map f).comp eI.symm.toEmbedding))
        (K.strong_trans _ _
          (K.strong_trans _ _ (strong_of_equiv K eI.symm (SMObject.mem _)) (B.E.map_strong f))
          (strong_of_equiv K eJ (B.hE J)))), trivial, ?_⟩
      intro v x
      change eJ (B.E.map f (eI.symm (eI x))) = eJ (B.E.map f x)
      exact congrArg (fun y => eJ (B.E.map f y)) (eI.symm_apply_apply x)
    · intro μ hμ X
      have hμ1 : ℵ₀ ≤ μ := B.aleph0_le hμ
      obtain ⟨e⟩ := exists_present_equiv hμ X (lvlOrder μ) (mk_lvlOrder hμ1)
      let eI := SMObject.ofModelEquiv (B.E.obj (lvlOrder μ)) (B.hE _)
        (card_obj_eq hμ (lvlOrder μ) (mk_lvlOrder hμ1))
      refine ⟨lvlOrder μ, inferInstance, inferInstance, inferInstance, mk_lvlOrder hμ1,
        liftArr (oneVertexArrow (e.toEmbedding.comp eI.symm.toEmbedding)
          (strong_of_equiv K (e.comp eI.symm) (SMObject.mem _))), ?_⟩
      intro v
      exact (e.comp eI.symm).bijective
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
      refine (diagramEq_iff_sameD hμ hν _ _ _ _ hαμ hαν).2 ?_
      let eI := SMObject.ofModelEquiv (B.E.obj I) (B.hE I) (card_obj_eq hμ I hI)
      let eJ := SMObject.ofModelEquiv (B.E.obj J) (B.hE J) (card_obj_eq hν J hJ)
      have h := B.term_natural hμ hν I J hI hJ hαμ hαν t U hU ρ
      have hI' := sameD_of_strong hμ hμ (card_obj_eq hμ I hI) (SMObject.card _) eI.toEmbedding
        (strong_of_equiv K eI (B.hE I)) (fun i => B.E.realize (t i)) _ (fun _ => rfl) hαμ hαμ
      have hJ' := sameD_of_strong hν hν (card_obj_eq hν J hJ) (SMObject.card _) eJ.toEmbedding
        (strong_of_equiv K eJ (B.hE J))
        (fun i => B.E.realize ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩) _ (fun _ => rfl) hαν hαν
      exact hI'.symm.trans (h.trans hJ')

theorem isWorking (B : SingleModelData K) : IsWorkingPackage (zeroScheme B) :=
  isWorkingPackage_of_core ⟨hasChainUnions B, hasMixedDownward B, isSaturated B,
    satisfiesExhaustion B⟩ (hasTermPresentations B)

/-- The base case of the cube construction, built from single-model data. -/
noncomputable def zeroCube (B : SingleModelData K) : CubeScheme K 0 where
  W := zeroScheme B
  markData := DistinguishedData.none (zeroScheme B)
  edge_refl := fun _ _ _ => rfl
  edge_trans := fun _ _ _ _ _ hst htr => by
    change Language.Embedding.refl K.τ _ =
      (Language.Embedding.refl K.τ _).comp (Language.Embedding.refl K.τ _)
    apply DFunLike.ext
    intro x
    rw [Language.Embedding.comp_apply, Language.Embedding.refl_apply, Language.Embedding.refl_apply]

/-- Transport a tuple over a one-vertex base to the zero-cube scheme. -/
def liftTuple {B : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ B.eligible}
    {X : (zeroScheme B).Object μ hμ}
    (t : TupleOver K oneVertexShape B.scheme hμ X) :
    TupleOver K (cubeShape 0) (zeroScheme B) hμ X where
  ν := t.ν
  hν := t.hν
  host := t.host
  incl := liftArr t.incl
  incl_arrow := trivial
  idx := t.idx
  val := fun i => liftOcc (t.val i)

theorem lift_restrict {B : SingleModelData K} {μ ν : Cardinal.{u}} {hμ : μ ∈ B.eligible}
    {hν : ν ∈ B.eligible} {A : B.scheme.Object μ hμ} {X : B.scheme.Object ν hν}
    (f : SystemArrow K oneVertexShape (B.scheme.asSystem hμ A) (B.scheme.asSystem hν X))
    (q : TupleOver K oneVertexShape B.scheme hν X) :
    liftTuple (q.restrict f trivial) = (liftTuple q).restrict (liftArr f) trivial := by
  cases q with
  | mk ν' hν' host incl incl_arrow idx val =>
    unfold TupleOver.restrict liftTuple
    congr 1

theorem lift_same {B : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ B.eligible}
    {base : B.scheme.Object μ hμ} {idx : Type u}
    {t1 t2 : TupleOver K oneVertexShape B.scheme hμ base}
    {e1 : t1.idx ≃ idx} {e2 : t2.idx ≃ idx}
    (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (liftTuple t1) (liftTuple t2) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := h
  refine ⟨ρ, hρ, top, liftArr f1, liftArr f2, trivial, trivial, ?_, ?_⟩
  · intro v
    exact hcomm u0
  · intro i
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (congrArg Sigma.snd (hv i))

theorem lift_tiedFreeMixed {B : SingleModelData K} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ B.eligible} {hν : ν ∈ B.eligible}
    {A : B.scheme.Object μ hμ} {X : B.scheme.Object ν hν}
    (f : SystemArrow K oneVertexShape (B.scheme.asSystem hμ A) (B.scheme.asSystem hν X))
    (p : TupleOver K oneVertexShape B.scheme hμ A)
    (q : TupleOver K oneVertexShape B.scheme hν X)
    (e : p.idx ≃ q.idx)
    (h : General.IsTiedFreeMixed f p q e) :
    General.IsTiedFreeMixed (liftArr f) (liftTuple p) (liftTuple q) e := by
  intro seq ι Z Z0 hlen hι hιν hmove
  let seq0 : ApproximationSequence p :=
    { τ := seq.τ
      κIndex := seq.κIndex
      family := fun i j => ⟨u0, (seq.family i j).2⟩
      concat_bounded := by simpa [liftTuple] using seq.concat_bounded
      few_exceptions := by
        intro β Z hβ
        let Zlift : β → Occurrence K (cubeShape 0) ((zeroScheme B).asSystem hμ A) :=
          fun j => ⟨v0, (Z j).2⟩
        let Zsrc : β → Occurrence K oneVertexShape (B.scheme.asSystem hμ A) :=
          fun j => ⟨u0, (Z j).2⟩
        have hfew := seq.few_exceptions Zlift hβ
        have hpred : ∀ i,
            (zeroScheme B).DiagramEq (X := (liftTuple p).host) (Y := A)
              (typeJoint (p := liftTuple p) Zlift)
              (seqJoint (seq.family i) Zlift) ↔
            B.scheme.DiagramEq (X := p.host) (Y := A)
              (typeJoint (p := p) Zsrc)
              (seqJoint (fun j => ⟨u0, (seq.family i j).2⟩) Zsrc) := by
          intro i
          exact iff_of_eq (congr_arg₂
            (fun xs ys => DiagramEq (liftTuple p).hν hμ (liftTuple p).host A xs ys)
            (by funext t; cases t <;> rfl)
            (by funext t; cases t <;> rfl))
        have hset := congrArg (fun r : seq.κIndex → Prop => {i // r i})
          (funext fun i => propext (not_congr (hpred i)))
        exact hset.symm ▸ hfew }
  let Z' : ι → Occurrence K oneVertexShape (B.scheme.asSystem hν X) :=
    fun i => ⟨u0, (Z i).2⟩
  let Z0' : ι → Occurrence K oneVertexShape (B.scheme.asSystem hμ A) :=
    fun i => ⟨u0, (Z0 i).2⟩
  have hmove0 : infra78IsMoveMixed f seq0 Z' Z0' := by
    intro i
    have h := hmove i
    have hleft : (fun t => (seqJoint (seq.family i) Z0 t).2) =
        (fun t => (seqJoint (fun j => ⟨u0, (seq.family i j).2⟩) Z0' t).2) := by
      funext t
      cases t <;> rfl
    have hright :
        (fun t => (seqJoint
          (fun j => ⟨(seq.family i j).1, (liftArr f).onVertex (seq.family i j).1
            (seq.family i j).2⟩) Z t).2) =
        (fun t => (seqJoint
          (fun j => ⟨u0, f.onVertex u0 (seq.family i j).2⟩) Z' t).2) := by
      funext t
      cases t <;> rfl
    have hiff : (zeroScheme B).DiagramEq (X := A) (Y := X)
        (seqJoint (seq.family i) Z0)
        (seqJoint
          (fun j => ⟨(seq.family i j).1, (liftArr f).onVertex (seq.family i j).1
            (seq.family i j).2⟩) Z) ↔
        B.scheme.DiagramEq (X := A) (Y := X)
          (seqJoint (fun j => ⟨u0, (seq.family i j).2⟩) Z0')
          (seqJoint (fun j => ⟨u0, f.onVertex u0 (seq.family i j).2⟩) Z') := by
      exact iff_of_eq (congr_arg₂ (fun xs ys => DiagramEq hμ hν A X xs ys)
        hleft hright)
    exact hiff.mp h
  have hout := h seq0 Z' Z0' hlen hι hιν hmove0
  have hleft : (fun t => (typeJoint (p := liftTuple p) Z0 t).2) =
      (fun t => (typeJoint (p := p) Z0' t).2) := by
    funext t
    cases t <;> rfl
  have hright : (fun t => (General.infra612Anchored e
      (liftTuple q).incl (liftTuple q).val Z t).2) =
      (fun t => (General.infra612Anchored e q.incl q.val Z' t).2) := by
    funext t
    cases t <;> rfl
  have hiff : (zeroScheme B).DiagramEq (X := p.host) (Y := q.host)
      (typeJoint (p := liftTuple p) Z0)
      (General.infra612Anchored e (liftTuple q).incl (liftTuple q).val Z) ↔
    B.scheme.DiagramEq (X := p.host) (Y := q.host)
      (typeJoint (p := p) Z0') (General.infra612Anchored e q.incl q.val Z') := by
    exact iff_of_eq (congr_arg₂
      (fun xs ys => DiagramEq (liftTuple p).hν (liftTuple q).hν
        (liftTuple p).host (liftTuple q).host xs ys)
      hleft hright)
  exact hiff.mpr hout

theorem lift_free {B : SingleModelData K} {μ ν : Cardinal.{u}} {hμ : μ ∈ B.eligible}
    {hν : ν ∈ B.eligible} {A : B.scheme.Object μ hμ} {X : B.scheme.Object ν hν}
    (f : SystemArrow K oneVertexShape (B.scheme.asSystem hμ A) (B.scheme.asSystem hν X))
    (p : TupleOver K oneVertexShape B.scheme hμ A)
    (q : TupleOver K oneVertexShape B.scheme hν X)
    (e : p.idx ≃ q.idx)
    (h : IsFreeLift p q f trivial e) :
    IsFreeLift (liftTuple p) (liftTuple q) (liftArr f) trivial e := by
  rcases h with ⟨hSG, I, hmaj⟩
  refine ⟨?_, ?_⟩
  · let t0 := liftTuple (q.restrict f trivial)
    have hidx : t0.idx = q.idx := rfl
    have hs : SameGaloisType (liftTuple p) t0 e (Equiv.refl q.idx) := lift_same hSG
    exact Eq.rec (motive := fun t ht =>
      SameGaloisType (liftTuple p) t e
        (cast (congrArg (fun α => α ≃ q.idx) (hidx.symm.trans (congrArg TupleOver.idx ht)))
          (Equiv.refl q.idx)))
      hs (lift_restrict f q)
  · refine ⟨⟨I.τ, I.κIndex, fun i j => liftOcc (I.family i j), I.concat_bounded, ?_⟩, ?_⟩
    · intro ι Z hι
      have hfew := I.few_exceptions (fun j => ⟨u0, (Z j).2⟩) hι
      have hsnd : ∀ i,
          ((fun t => (typeJoint (p := liftTuple p) Z t).2) =
            fun t => (typeJoint (p := p) (fun j => ⟨u0, (Z j).2⟩) t).2) ∧
          ((fun t => (seqJoint (fun j => liftOcc (I.family i j)) Z t).2) =
            fun t => (seqJoint (I.family i) (fun j => ⟨u0, (Z j).2⟩) t).2) := by
        intro i
        constructor
        · funext t
          cases t <;> rfl
        · funext t
          cases t <;> rfl
      have hpred : ∀ i,
          (zeroScheme B).DiagramEq (X := (liftTuple p).host) (Y := A)
            (typeJoint (p := liftTuple p) Z) (seqJoint (fun j => liftOcc (I.family i j)) Z) ↔
          B.scheme.DiagramEq (X := p.host) (Y := A)
            (typeJoint (p := p) (fun j => ⟨u0, (Z j).2⟩))
            (seqJoint (I.family i) (fun j => ⟨u0, (Z j).2⟩)) := by
        intro i
        exact iff_of_eq (congr_arg₂
          (fun xs ys => DiagramEq (liftTuple p).hν hμ (liftTuple p).host A xs ys)
          (hsnd i).1 (hsnd i).2)
      have hset := congrArg (fun r : I.κIndex → Prop => {i // r i})
        (funext fun i => propext (not_congr (hpred i)))
      exact hset.symm ▸ hfew
    · intro ι Z hι
      obtain ⟨Z0, xs, hval⟩ := hmaj (fun j => ⟨u0, (Z j).2⟩) hι
      refine ⟨fun j => liftOcc (Z0 j), fun t => liftOcc (xs t), ?_⟩
      change # {i // ¬ DiagramEq hμ q.hν A q.host
          (fun t => (seqJoint (fun j => liftOcc (I.family i j)) (fun j => liftOcc (Z0 j)) t).2)
          (fun t => (liftOcc (xs t)).2)} ≤ #ι + ℵ₀
      have hdiagram (i : I.κIndex) :
          DiagramEq hμ q.hν A q.host
            (fun t => (seqJoint (fun j => liftOcc (I.family i j)) (fun j => liftOcc (Z0 j)) t).2)
            (fun t => (liftOcc (xs t)).2) ↔
          DiagramEq hμ q.hν A q.host
            (fun t => (seqJoint (I.family i) Z0 t).2) (fun t => (xs t).2) :=
        iff_of_eq (congr_arg₂ (fun a b => DiagramEq hμ q.hν A q.host a b)
          (by funext t; cases t <;> rfl) (by funext t; rfl))
      have hset := congrArg (fun r : I.κIndex → Prop => {i // r i})
        (funext fun i => propext (not_congr (hdiagram i)))
      exact hset.symm ▸ hval

/-- Carry the stationary mark assignment to the zero-cube working scheme. -/
def zeroPrescription {B : SingleModelData K} (r : StationaryPrescription K _ B.scheme) :
    StationaryPrescription K _ (zeroScheme B) where
  n := r.n
  assign := fun hμ X => liftTuple (r.assign hμ X)
  arity := fun hμ X => r.arity hμ X
  assign_level := fun hμ X => r.assign_level hμ X
  along := fun {μ ν} {hμ} {hν} {X} {Y} f _ => by
    obtain ⟨e, hfree⟩ := r.along (dropArr f) trivial
    have hfree' := lift_free (dropArr f) (r.assign hμ X) (r.assign hν Y) e hfree
    exact ⟨e, (lift_drop f) ▸ hfree'⟩

theorem zero_tiedAlongGeneral {B : SingleModelData K}
    (r : StationaryPrescription K _ B.scheme) (hrTA : r.TiedAlongGeneral) :
    (zeroPrescription r).TiedAlongGeneral := by
  intro ν μ hν hμ X Y f hf
  have hν0 : ν ∈ B.scheme.eligible := hν
  have hμ0 : μ ∈ B.scheme.eligible := hμ
  have hνeq : hν0 = hν := Subsingleton.elim _ _
  have hμeq : hμ0 = hμ := Subsingleton.elim _ _
  subst hν
  subst hμ
  let f0 := dropArr (X := X.system) (Y := Y.system) f
  have hdrop : liftArr f0 = f := by
    dsimp [f0]
    exact lift_drop f
  have h := hrTA (hν := hν0) (hμ := hμ0) X Y f0 trivial
  refine ⟨?_, ?_⟩
  · let p0 := liftTuple (r.assign hν0 X)
    let q0 := liftTuple (r.assign hμ0 Y)
    let restricted := (r.assign hμ0 Y).restrict
      (hμ := hν0) (hν := hμ0) f0 trivial
    let t0 := liftTuple (hμ := hν0) (X := X) restricted
    have htype0 := lift_same h.1
    have hidx : t0.idx = (q0.restrict f hf).idx := rfl
    have hrest : t0 = q0.restrict f hf := by
      calc
        t0 = q0.restrict (liftArr f0) trivial := by
          dsimp [t0, q0, restricted]
          exact lift_restrict (hμ := hν0) (hν := hμ0)
            (A := X) (X := Y) f0 (r.assign hμ0 Y)
        _ = q0.restrict f hf := by
          rw [hdrop]
    have htype : SameGaloisType p0 t0
        ((r.arity hν0 X).trans (r.arity hμ0 Y).symm) (Equiv.refl q0.idx) := by
      dsimp [p0, t0, q0] at htype0 ⊢
      exact htype0
    have htype' : SameGaloisType p0 (q0.restrict f hf)
        ((r.arity hν0 X).trans (r.arity hμ0 Y).symm)
        (Equiv.refl (q0.restrict f hf).idx) :=
      Eq.rec (motive := fun t ht =>
        SameGaloisType p0 t ((r.arity hν0 X).trans (r.arity hμ0 Y).symm)
          (cast (congrArg (fun α => α ≃ (q0.restrict f hf).idx)
            (hidx.symm.trans (congrArg TupleOver.idx ht)))
            (Equiv.refl (q0.restrict f hf).idx)))
        htype hrest
    simpa [p0, q0, zeroPrescription, liftTuple] using htype'
  · have hfree := lift_tiedFreeMixed f0
      (r.assign hν0 X) (r.assign hμ0 Y)
      ((r.arity hν0 X).trans (r.arity hμ0 Y).symm) h.2
    simpa [zeroPrescription] using hdrop ▸ hfree

theorem zero_commutes {B : SingleModelData K} (r : StationaryPrescription K _ B.scheme)
    (hr : r.CommutesWithIso) : (zeroPrescription r).CommutesWithIso := by
  intro μ hμ X X' e he hbij
  have hdrop : ∀ v, Function.Bijective ((dropArr e).onVertex v) := fun _ => hbij v0
  have hμ0 : μ ∈ B.scheme.eligible := hμ
  let e0 := dropArr (X := X.system) (Y := X'.system) e
  have hSG' := lift_same (hr (hμ := hμ0) X X' e0 trivial hdrop)
  let t0 := liftTuple (hμ := hμ0) ((r.assign (hμ := hμ0) X').restrict e0 trivial)
  have hidx : t0.idx = (r.assign hμ0 X').idx := rfl
  have hs : SameGaloisType (liftTuple (r.assign hμ0 X)) t0
      ((r.arity hμ0 X).trans (r.arity hμ0 X').symm) (Equiv.refl (r.assign hμ0 X').idx) := hSG'
  have hrw : t0 = (liftTuple (r.assign hμ0 X')).restrict e he :=
    Eq.rec (motive := fun arr _ =>
      t0 = (liftTuple (r.assign hμ0 X')).restrict arr he)
      (lift_restrict e0 (r.assign hμ0 X')) (lift_drop e)
  exact Eq.rec (motive := fun t ht =>
      SameGaloisType ((zeroPrescription r).assign hμ X) t
        (((zeroPrescription r).arity hμ X).trans ((zeroPrescription r).arity hμ X').symm)
        (cast (congrArg (fun α => α ≃ (r.assign hμ0 X').idx)
          (hidx.symm.trans (congrArg TupleOver.idx ht)))
          (Equiv.refl (r.assign hμ0 X').idx)))
    hs hrw

/-- Projection onto the single vertex. Objects, arrows, and bounded diagrams are unchanged. -/
noncomputable def zeroRoot (B : SingleModelData K) : CubeScheme.AtZero (zeroCube B) B.scheme where
  vmap := fun _ => v0
  levels := fun h => h
  obj := fun X => X
  iso := fun X _ => Language.Equiv.refl K.τ X.model.carrier
  arr := fun _ _ f _ => dropArr f
  arr_permitted := fun _ _ _ _ => trivial
  arr_comm := fun _ _ _ _ _ _ => rfl
  eligible := rfl
  objects := fun _ _ => Function.bijective_id
  comparison := by
    intro μ ν hμ hν X Y α xs ys _ _
    change DiagramEq hμ hν X Y (fun i => (xs i).2) (fun i => (ys i).2) ↔
      DiagramEq hμ hν X Y (fun i => (xs i).2) (fun i => (ys i).2)
    exact Iff.rfl
  full := fun _ _ a _ => ⟨liftArr a, trivial, drop_lift a⟩

theorem zero_lifts {B : SingleModelData K} (r : StationaryPrescription K _ B.scheme) :
    (zeroRoot B).toSchemeProjection.LiftsPrescription (zeroPrescription r) r := by
  refine ⟨rfl, fun μ hμ X => ?_⟩
  let t0 := r.assign hμ X
  let retained : (zeroRoot B).toSchemeProjection.RetainedOver hμ X :=
    ⟨t0.ν, t0.hν, t0.host, liftArr t0.incl, trivial, t0.idx, fun i => ⟨u0, (t0.val i).2⟩⟩
  refine ⟨retained, r.arity hμ X, ?_, ?_, ?_⟩
  · exact r.assign_level hμ X
  · unfold SchemeProjection.RetainedOver.toFull SchemeProjection.full zeroPrescription liftTuple
    rw [Equiv.self_trans_symm]
    exact SameGaloisType.refl _
  · let raw : TupleOver K oneVertexShape B.scheme hμ X :=
      ⟨t0.ν, t0.hν, t0.host, dropArr (liftArr t0.incl), trivial, t0.idx,
        fun i => ⟨u0, (Language.Equiv.refl K.τ t0.host.model.carrier) (t0.val i).2⟩⟩
    have hraw : retained.toProj = raw := by
      unfold SchemeProjection.RetainedOver.toProj SchemeProjection.proj
      rfl
    have hstep : raw =
        (⟨t0.ν, t0.hν, t0.host, t0.incl, trivial, t0.idx,
          fun i => ⟨u0, (Language.Equiv.refl K.τ t0.host.model.carrier) (t0.val i).2⟩⟩ :
          TupleOver K oneVertexShape B.scheme hμ X) :=
      Eq.rec (motive := fun arr _ => raw =
        ⟨t0.ν, t0.hν, t0.host, arr, trivial, t0.idx,
          fun i => ⟨u0, (Language.Equiv.refl K.τ t0.host.model.carrier) (t0.val i).2⟩⟩)
        rfl (drop_lift t0.incl)
    have hval : (⟨t0.ν, t0.hν, t0.host, t0.incl, trivial, t0.idx,
        fun i => ⟨u0, (Language.Equiv.refl K.τ t0.host.model.carrier) (t0.val i).2⟩⟩ :
        TupleOver K oneVertexShape B.scheme hμ X) = t0 := by
      cases t0 with
      | mk ν' hν' host incl incl_arrow idx val =>
        congr
    have hp : retained.toProj = t0 := hraw.trans (hstep.trans hval)
    have hμ0 : μ ∈ B.scheme.eligible := hμ
    have hidx : t0.idx = (r.assign hμ0 X).idx := rfl
    let eAr := r.arity hμ0 X
    let cFin := finCongr (rfl : (zeroPrescription r).n = r.n)
    have hf : cFin = Equiv.refl (Fin r.n) := Equiv.ext fun _ => rfl
    have hrefl : Equiv.refl t0.idx = eAr.trans eAr.symm := (Equiv.self_trans_symm eAr).symm
    have hmid : eAr.trans (Equiv.refl (Fin r.n)) = eAr := Equiv.trans_refl eAr
    have hcong : (eAr.trans cFin).trans eAr.symm =
        (eAr.trans (Equiv.refl (Fin r.n))).trans eAr.symm :=
      congrArg (fun f => (eAr.trans f).trans eAr.symm) hf
    have hdrop : (eAr.trans (Equiv.refl (Fin r.n))).trans eAr.symm = eAr.trans eAr.symm :=
      congrArg (fun f => f.trans eAr.symm) hmid
    have he : Equiv.refl t0.idx = (eAr.trans cFin).trans eAr.symm :=
      hrefl.trans (hdrop.symm.trans hcong.symm)
    have base : SameGaloisType t0 (r.assign hμ0 X)
        (((r.arity hμ0 X).trans (finCongr (rfl : (zeroPrescription r).n = r.n))).trans
          (r.arity hμ0 X).symm)
        (Equiv.refl (r.assign hμ0 X).idx) :=
      Eq.rec (motive := fun e _ =>
        SameGaloisType t0 (r.assign hμ0 X) e (Equiv.refl (r.assign hμ0 X).idx))
        (SameGaloisType.refl t0) he
    exact Eq.rec (motive := fun t ht =>
        SameGaloisType t (r.assign hμ0 X)
          (cast (congrArg (fun α => α ≃ (r.assign hμ0 X).idx)
              (hidx.symm.trans (congrArg TupleOver.idx ht)))
            (((r.arity hμ0 X).trans (finCongr (rfl : (zeroPrescription r).n = r.n))).trans
              (r.arity hμ0 X).symm))
          (Equiv.refl (r.assign hμ0 X).idx))
      base hp

end ZeroCube

theorem infra_9_3_zero (K : AbstractElementaryClass.{u})
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso)
    (hrTA : r.TiedAlongGeneral) :
    ∃ (C : CubeScheme K 0) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r 0 C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin 0)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  refine ⟨ZeroCube.zeroCube B, ZeroCube.zeroPrescription r, ?_, ?_, ?_⟩
  · exact ⟨ZeroCube.isWorking B, fun μ hμ => nonempty_object hμ,
      fun μ hμ => hμ.1.working,
      fun X Y f =>
        ⟨fun _ => ⟨f.onVertex_strong, DistinguishedData.preserves_none f⟩, fun _ => trivial⟩,
      (fun _ _ f => ⟨fun hf => ⟨trivial, hf⟩, fun h => h.2⟩),
      ZeroCube.eligible_subclass B,
      ddFixedPres_none _ (ZeroCube.isWorking B)⟩
  · exact CubeScheme.IteratedIncrement.zero (ZeroCube.zeroRoot B)
      (ZeroCube.zero_lifts r) (ZeroCube.zero_commutes r hr)
      (ZeroCube.zero_tiedAlongGeneral r hrTA)
  · intro _ μ hμ X s t h _
    exact h.ne (by ext i; exact i.elim0)

end
end AEC
