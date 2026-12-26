/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtSucc
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtLimit
public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the pre-chain recursion: an all-dominated-increment pre-chain inside a common ambient with
  the list
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original
  list and the already constructed witnessing chain. ... At limits take the coherent unions. ...
  the chain has the stipulated total size."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart
  of `infra712PrechainStatement`. Proved (Dec 8): port of `Lemma712Recursion.lean`. Stages are
  objects over the ambient `L.host` (`General.WtRec.Over`: an object with a permitted arrow into
  the host — the scheme counterpart of the single-model `StrongSub`, whose subsets are replaced by
  arrows; maps between stages are the unique factorizations, so composition laws follow from
  injectivity). The recursion is the model-independent `infra_78_coherent_chain_engine` (reused
  unchanged) with trivial maps; successors by `infra_713s_wt_succ`, limits by
  `infra_713s_wt_limit`. interpretation: the chain is indexed by `WithTop L.δ` with top stage
  `M_δ`; `top = L.host`, `listToTop = id`.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General
namespace WtRec

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

/-- A stage over the ambient `N`: an object of the level with a permitted arrow into `N`
(scheme counterpart of the single-model `Infra712Rec.StrongSub`). -/
def Over (N : W.Object μ hμ) : Type u :=
  Σ Y : W.Object μ hμ, {h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) //
    W.permitted (X := Y) (Y := N) h}

variable {N : W.Object μ hμ}

/-- `s` sits in `t` over `N`: a permitted arrow `s → t` commuting with the maps into `N`. -/
def Le (s t : Over N) : Prop :=
  ∃ f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1),
    W.permitted (X := s.1) (Y := t.1) f ∧ SystemArrow.comp f t.2.val = s.2.val

/-- Maps into a stage are determined by their composite into `N` (vertex maps are embeddings). -/
theorem arrow_eq (t : Over N) {X : W.Object μ hμ}
    (f f' : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ t.1))
    (h : SystemArrow.comp f t.2.val = SystemArrow.comp f' t.2.val) : f = f' := by
  apply SystemArrow.ext; intro v; ext x
  exact (t.2.val.onVertex v).injective (DFunLike.congr_fun (congrArg (fun e => e.onVertex v) h) x)

theorem comp_refl_left {X Y : SystemObject K S} (g : SystemArrow K S X Y) :
    SystemArrow.comp (SystemArrow.refl X) g = g := SystemArrow.ext fun _ => rfl

theorem comp_assoc' {X Y Z V : SystemObject K S} (f : SystemArrow K S X Y)
    (g : SystemArrow K S Y Z) (h : SystemArrow K S Z V) :
    SystemArrow.comp (SystemArrow.comp f g) h = SystemArrow.comp f (SystemArrow.comp g h) :=
  SystemArrow.ext fun _ => rfl

theorem le_refl' (s : Over N) : Le s s :=
  ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), comp_refl_left _⟩

theorem le_trans' {s t r : Over N} : Le s t → Le t r → Le s r := by
  rintro ⟨f, hf, hfc⟩ ⟨g, hg, hgc⟩
  exact ⟨SystemArrow.comp f g, W.comp f g hf hg, by rw [comp_assoc', hgc, hfc]⟩

/-- The (unique) factorization witnessing `Le s t`. -/
noncomputable def lmap {s t : Over N} (h : Le s t) :
    SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1) := Classical.choose h

theorem lmap_arrow {s t : Over N} (h : Le s t) : W.permitted (X := s.1) (Y := t.1) (lmap h) :=
  (Classical.choose_spec h).1

theorem lmap_spec {s t : Over N} (h : Le s t) : SystemArrow.comp (lmap h) t.2.val = s.2.val :=
  (Classical.choose_spec h).2

theorem lmap_trans {s t r : Over N} (h1 : Le s t) (h2 : Le t r) (h3 : Le s r) :
    SystemArrow.comp (lmap h1) (lmap h2) = lmap h3 :=
  arrow_eq r _ _ (by rw [comp_assoc', lmap_spec, lmap_spec, lmap_spec])

/-- The output of one limit step (`infra_713s_wt_limit`). -/
structure LimOut {ι : Type u} [LinearOrder ι] (cf : ι → Over N)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) where
  /-- The new scheme object at the limit stage of the witnessing recursion. -/
  U : W.Object μ hμ
  /-- The canonical arrow from each previously built stage into the limit object. -/
  u : ∀ i, SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ U)
  hu : ∀ i, W.permitted (X := (cf i).1) (Y := U) (u i)
  /-- The arrow comparing the limit object with the intended target scheme object. -/
  h : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ N)
  hh : W.permitted (X := U) (Y := N) h
  cov : ∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x
  fac : ∀ i, SystemArrow.comp (u i) h = (cf i).2.val

theorem limOut_nonempty (hW : IsWorkingPackage W) {ι : Type u} [LinearOrder ι] [Nonempty ι]
    (cf : ι → Over N) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) : Nonempty (LimOut cf hch) := by
  obtain ⟨U, u, h, hu, hh, -, hcov, hfac⟩ := infra_713s_wt_limit hW hμ N ι (fun j => (cf j).1)
    (fun {i j} hij => lmap (hch i j hij)) (fun {i j} hij => lmap_arrow _)
    (fun {i j k} hij hjk v => congrArg (fun e => e.onVertex v)
      (lmap_trans (hch i j hij) (hch j k hjk) (hch i k (hij.trans hjk))))
    (fun j => (cf j).2.val) (fun j => (cf j).2.property)
    (fun {i j} hij v => congrArg (fun e => e.onVertex v) (lmap_spec (hch i j hij)))
  exact ⟨⟨U, u, hu, h, hh, hcov, fun i => SystemArrow.ext (hfac i)⟩⟩

/-- The chosen limit output. -/
noncomputable def limOutOf (hW : IsWorkingPackage W) {ι : Type u} [LinearOrder ι] (k : ι)
    (cf : Set.Iio k → Over N) (hne : ∃ j, j < k) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    LimOut cf hch :=
  haveI : Nonempty (Set.Iio k) := let ⟨j, hj⟩ := hne; ⟨⟨j, hj⟩⟩
  Classical.choice (limOut_nonempty hW cf hch)

open Classical in
/-- The limit stage: the coherent union over `N` (default `s0` off valid chains). -/
noncomputable def limStage (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) : Over N :=
  if h : (∃ j, j < k) ∧ ∀ i j : Set.Iio k, i ≤ j → Le (cf i) (cf j) then
    ⟨(limOutOf hW k cf h.1 h.2).U, (limOutOf hW k cf h.1 h.2).h, (limOutOf hW k cf h.1 h.2).hh⟩
  else s0

theorem limStage_eq (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (hne : ∃ j, j < k)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    limStage hW s0 k cf =
      ⟨(limOutOf hW k cf hne hch).U, (limOutOf hW k cf hne hch).h,
        (limOutOf hW k cf hne hch).hh⟩ := by
  unfold limStage
  exact dite_eq_left_of_eq_true (eq_true ⟨hne, hch⟩)

theorem lim_le (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (hne : ∃ j, j < k)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (j : Set.Iio k) : Le (cf j) (limStage hW s0 k cf) := by
  rw [limStage_eq hW s0 k cf hne hch]
  exact ⟨(limOutOf hW k cf hne hch).u j, (limOutOf hW k cf hne hch).hu j,
    (limOutOf hW k cf hne hch).fac j⟩

theorem lim_cover (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (t : Over N) (ht : t = limStage hW s0 k cf)
    (hne : ∃ j, j < k) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (v : S.Vertex)
    (x : ((W.asSystem hμ t.1).obj v).carrier) :
    ∃ i y, ∀ f : SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ t.1),
      SystemArrow.comp f t.2.val = (cf i).2.val → f.onVertex v y = x := by
  rw [limStage_eq hW s0 k cf hne hch] at ht
  subst ht
  obtain ⟨i, y, hy⟩ := (limOutOf hW k cf hne hch).cov v x
  refine ⟨i, y, fun f hf => ?_⟩
  rw [arrow_eq _ f ((limOutOf hW k cf hne hch).u i)
    (hf.trans ((limOutOf hW k cf hne hch).fac i).symm)]
  exact hy

/-- Same-object maps over `N` that factor the base map are vertexwise bijective. -/
theorem bij_of_eq (s t : Over N) (ht : t = s)
    (f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1))
    (hf : SystemArrow.comp f t.2.val = s.2.val) (v : S.Vertex) :
      Function.Bijective (f.onVertex v) := by
  subst ht
  rw [arrow_eq _ f (SystemArrow.refl _) (hf.trans (comp_refl_left _).symm)]
  exact ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩

section Ops
variable {A : W.Object μ hμ} (L : TupleList W hμ A) [L.FiniteEach]
  (hS : ∀ (X N' : W.Object μ hμ) (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N'))
    (_hg : W.permitted (X := X) (Y := N') g) (idx : Type u) [Finite idx]
    (b' : idx → Occurrence K S (W.asSystem hμ N')),
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
      (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N')),
      AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N') h ∧
      SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k)

/-- The output of one successor step (`infra_713s_wt_succ`). -/
structure SuccOut (s : Over L.host) (i : L.δ) where
  /-- The object chosen at the successor stage. -/
  Y : W.Object μ hμ
  /-- The transition arrow from the current stage into the successor. -/
  f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ Y)
  hf : W.permitted (X := s.1) (Y := Y) f
  /-- The occurrences in the successor stage that witness the current row. -/
  b : L.indexAt i → Occurrence K S (W.asSystem hμ Y)
  /-- The arrow comparing the successor object with the original list host. -/
  h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ L.host)
  dom : AllDominated f hf (L.indexAt i) b
  hh : W.permitted (X := Y) (Y := L.host) h
  comp : SystemArrow.comp f h = s.2.val
  val : ∀ k, h.mapOcc (b k) = L.val i k

include hS in
theorem succOut_nonempty (s : Over L.host) (i : L.δ) : Nonempty (SuccOut L s i) := by
  have := L.finite_each i
  obtain ⟨Y, f, hf, b, h, hd, hh, hc, hv⟩ :=
    hS s.1 L.host s.2.val s.2.property (L.indexAt i) (L.val i)
  exact ⟨⟨Y, f, hf, b, h, hd, hh, hc, hv⟩⟩

/-- The chosen successor output. -/
noncomputable def succOut (s : Over L.host) (i : L.δ) : SuccOut L s i :=
  Classical.choice (succOut_nonempty L hS s i)

/-- The successor stage. -/
noncomputable def succStage (s : Over L.host) (i : L.δ) : Over L.host :=
  ⟨(succOut L hS s i).Y, (succOut L hS s i).h, (succOut L hS s i).hh⟩

theorem le_succ (s : Over L.host) (i : L.δ) : Le s (succStage L hS s i) :=
  ⟨(succOut L hS s i).f, (succOut L hS s i).hf, (succOut L hS s i).comp⟩

theorem succ_dom (s : Over L.host) (i : L.δ) (t : Over L.host) (ht : t = succStage L hS s i)
    (f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1))
    (hf : W.permitted (X := s.1) (Y := t.1) f) (hfc : SystemArrow.comp f t.2.val = s.2.val)
    (b : L.indexAt i → Occurrence K S (W.asSystem hμ t.1))
    (hb : ∀ a, t.2.val.mapOcc (b a) = L.val i a) : AllDominated f hf (L.indexAt i) b := by
  subst ht
  have h1 : f = (succOut L hS s i).f :=
    arrow_eq (succStage L hS s i) _ _ (hfc.trans (succOut L hS s i).comp.symm)
  have h2 : b = (succOut L hS s i).b := funext fun a =>
    SystemArrow.mapOcc_injective _ ((hb a).trans ((succOut L hS s i).val a).symm)
  subst h1; subst h2
  exact (succOut L hS s i).dom

theorem succ_val (s : Over L.host) (i : L.δ) (t : Over L.host) (ht : t = succStage L hS s i)
    (a : L.indexAt i) : ∃ o, t.2.val.mapOcc o = L.val i a := by
  subst ht
  exact ⟨_, (succOut L hS s i).val a⟩

end Ops

section Assemble
variable (hW : IsWorkingPackage W) {A : W.Object μ hμ} (L : TupleList W hμ A) [LinearOrder L.δ]
  [L.FiniteEach] [WellFoundedLT L.δ]
  (hS : ∀ (X N' : W.Object μ hμ) (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N'))
    (_hg : W.permitted (X := X) (Y := N') g) (idx : Type u) [Finite idx]
    (b' : idx → Occurrence K S (W.asSystem hμ N')),
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
      (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N')),
      AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N') h ∧
      SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k)

/-- The first stage `M₀ = A`, inside the host by the list's inclusion. -/
def s0 : Over L.host := ⟨A, L.incl, L.incl_arrow⟩

/-- Successor operator: at `i` adjoin `bᵢ` (`⊤` has no successor; identity). -/
noncomputable def sopF (β : WithTop L.δ) (s : Over L.host) : Over L.host × Unit :=
  (if h : β = ⊤ then s else succStage L hS s (β.untop h), ())

/-- Limit operator: the coherent union. -/
noncomputable def lopF (k : WithTop L.δ) (cf : Set.Iio k → Over L.host)
    (_ : Set.Iio k → Set.Iio k → Unit) : Over L.host × (Set.Iio k → Unit) :=
  (limStage hW (s0 L) k cf, fun _ => ())

/-- The stages of the recursion. -/
noncomputable def c (j : WithTop L.δ) : Over L.host :=
  infra78EngineObj (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) j

omit [WellFoundedLT L.δ] in
theorem sop_coe (i : L.δ) (s : Over L.host) : (sopF L hS (i : WithTop L.δ) s).1 =
    succStage L hS s i := by
  simp [sopF]

theorem c_le : ∀ i k, i ≤ k → Le (c hW L hS i) (c hW L hS k) :=
  (infra_78_coherent_chain_engine (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L)
    (fun s t _ => Le s t) le_refl' (fun h1 h2 => le_trans' h1 h2) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun β s => by
      by_cases h : β = ⊤
      · simp only [sopF, h, dite_true]; exact le_refl' s
      · simp only [sopF, h, dite_false]; exact le_succ L hS s _)
    (fun k hk _ cf mf hArr _ _ =>
      ⟨fun j => lim_le hW (s0 L) k cf (not_isMin_iff.1 hk) (fun i j h => hArr i j h) j,
        fun _ _ _ => rfl⟩)).1

theorem c_min (j : WithTop L.δ) (hj : IsMin j) : c hW L hS j = s0 L :=
  (infra_78_engine_min_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) hj).1

theorem s0_le (j : WithTop L.δ) : Le (s0 L) (c hW L hS j) := by
  let m := (wellFounded_lt (α := WithTop L.δ)).min Set.univ ⟨j, Set.mem_univ j⟩
  have hm : IsMin m := fun b _ =>
    not_lt.1 ((wellFounded_lt (α := WithTop L.δ)).not_lt_min Set.univ (Set.mem_univ b))
  have h := c_le hW L hS m j
    (not_lt.1 ((wellFounded_lt (α := WithTop L.δ)).not_lt_min Set.univ (Set.mem_univ j)))
  rwa [c_min hW L hS m hm] at h

theorem c_succ {i : L.δ} {j : WithTop L.δ} (h : (i : WithTop L.δ) ⋖ j) :
    c hW L hS j = succStage L hS (c hW L hS i) i :=
  (infra_78_engine_succ_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) h).1.trans
    (sop_coe L hS i _)

theorem val_mem (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) < j) (a : L.indexAt i) :
    ∃ o, (c hW L hS j).2.val.mapOcc o = L.val i a := by
  have hne1 : Set.Nonempty {k : WithTop L.δ | (i : WithTop L.δ) < k} := ⟨j, h⟩
  let k1 := (wellFounded_lt (α := WithTop L.δ)).min {k | (i : WithTop L.δ) < k} hne1
  have hk1 : (i : WithTop L.δ) < k1 :=
    (wellFounded_lt (α := WithTop L.δ)).min_mem {k | (i : WithTop L.δ) < k} hne1
  have hcov : (i : WithTop L.δ) ⋖ k1 := ⟨hk1, fun b hb hb2 =>
    (wellFounded_lt (α := WithTop L.δ)).not_lt_min {k | (i : WithTop L.δ) < k} hb hb2⟩
  have hk1j : k1 ≤ j := not_lt.1
    ((wellFounded_lt (α := WithTop L.δ)).not_lt_min {k | (i : WithTop L.δ) < k} h)
  obtain ⟨o, ho⟩ := succ_val L hS (c hW L hS i) i (c hW L hS k1) (c_succ hW L hS hcov) a
  refine ⟨(lmap (c_le hW L hS k1 j hk1j)).mapOcc o, ?_⟩
  rw [SystemArrow.mapOcc_of_comp_eq _ _ _
    (fun v => congrArg (fun e => e.onVertex v) (lmap_spec (c_le hW L hS k1 j hk1j))) o]
  exact ho

/-- **The pre-chain.** -/
noncomputable def preChain : TiedListPreChain L where
  stage j := (c hW L hS j).1
  into j := lmap (s0_le hW L hS j)
  into_arrow j := lmap_arrow (s0_le hW L hS j)
  step h := lmap (c_le hW L hS _ _ h)
  step_arrow h := lmap_arrow (c_le hW L hS _ _ h)
  step_comp hij hjk v := congrArg (fun e => e.onVertex v)
    (lmap_trans (c_le hW L hS _ _ hij) (c_le hW L hS _ _ hjk) (c_le hW L hS _ _ (hij.trans hjk)))
  into_step h v := congrArg (fun e => e.onVertex v)
    (lmap_trans (s0_le hW L hS _) (c_le hW L hS _ _ h) (s0_le hW L hS _))
  first i hi v := bij_of_eq (s0 L) (c hW L hS i) (c_min hW L hS i (fun b _ => hi b)) _
    (lmap_spec (s0_le hW L hS i)) v
  continuous j hno hex v x := by
    have hk : ¬ IsMin j := not_isMin_iff.2 hex
    have hs : ¬ ∃ β, β ⋖ j := fun ⟨β, hβ⟩ => hno β hβ
    obtain ⟨⟨i, hi⟩, y, hy⟩ := lim_cover hW (s0 L) j (fun j' => c hW L hS j'.val) (c hW L hS j)
      (infra_78_engine_lim_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) hk hs).1
      hex (fun a b h => c_le hW L hS a b h) v x
    exact ⟨i, hi, y, hy _ (lmap_spec _)⟩
  top := L.host
  toTop := (c hW L hS ⊤).2.val
  toTop_arrow := (c hW L hS ⊤).2.property
  listToTop := SystemArrow.refl _
  listToTop_arrow := W.structural_iso _ _ _ (W.isStructIso_refl _)
  comm_A v := congrArg (fun e => e.onVertex v) (lmap_spec (s0_le hW L hS ⊤))
  mark i j h a := Classical.choose (val_mem hW L hS i j h a)
  mark_step i j k hj hjk a := by
    apply SystemArrow.mapOcc_injective (c hW L hS k).2.val
    rw [SystemArrow.mapOcc_of_comp_eq _ _ _
      (fun v => congrArg (fun e => e.onVertex v) (lmap_spec (c_le hW L hS j k hjk))),
      Classical.choose_spec (val_mem hW L hS i j hj a),
      Classical.choose_spec (val_mem hW L hS i k (lt_of_lt_of_le hj hjk) a)]
  mark_spec i a := by
    rw [SystemArrow.mapOcc_refl]
    exact Classical.choose_spec (val_mem hW L hS i ⊤ (WithTop.coe_lt_top i) a)

theorem preChain_allDominated : (preChain hW L hS).AllDominatedIncrement := by
  intro i j h
  exact succ_dom L hS (c hW L hS i) i (c hW L hS j) (c_succ hW L hS h) _ _
    (lmap_spec (c_le hW L hS _ _ h.le)) _
    (fun a => Classical.choose_spec (val_mem hW L hS i j h.lt a))

end Assemble

end WtRec
end General

/-- **7.12(1) pre-chain (scheme).** Port of `infra_712_recursion` (Lemma712Recursion.lean):
well-founded recursion along `WithTop L.δ` (`infra_78_coherent_chain_engine`), successors by
`infra_713s_wt_succ`, limits by `infra_713s_wt_limit` (aec.tex 3062 "maintain a common ambient
containing the original list and the already constructed witnessing chain ... At limits take the
coherent unions"). -/
theorem infra_713s_wt_prechain (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        #(Σ i, L.indexAt i) < μ →
        ∃ C : General.TiedListPreChain L, C.AllDominatedIncrement := by
  obtain ⟨T, hT, H⟩ := infra_713s_wt_succ W hW T5 hT5 Cl
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ _ _ hsz
  exact ⟨General.WtRec.preChain hW L (H μ hμT hμ),
    General.WtRec.preChain_allDominated hW L (H μ hμT hμ)⟩

end
end AEC
