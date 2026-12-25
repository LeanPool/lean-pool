/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionOffLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWtPrechain

/-!
Branch chains for Proposition 9.1 (injectivity): a continuous chain at one level `μ` inside an
ambient `N` of a larger level, whose successor steps adjoin a retained 6.10 free lift of a
prescribed type over the current stage. The recursion follows `General.WtRec` (stages are objects
over the ambient, so maps between stages are unique factorizations); limits are directed unions
(`general_54_directed_union`) of chains of length at most `μ`.
-/

@[expose] public section

namespace AEC.SchemeProjection
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'}

namespace BrRec

variable {μ l : Cardinal.{u}}

/-- A stage: an object of level `μ` with a permitted arrow into the ambient `N`. -/
abbrev Over (hμ : μ ∈ C.eligible) {hl : l ∈ C.eligible} (N : C.Object l hl) : Type u :=
  Σ Y : C.Object μ hμ, {h : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hl N) //
    C.permitted (X := Y) (Y := N) h}

variable {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible} {N : C.Object l hl}

/-- `s` sits in `t` over `N`. -/
def Le (s t : Over hμ N) : Prop :=
  ∃ f : SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ t.1),
    C.permitted (X := s.1) (Y := t.1) f ∧ SystemArrow.comp f t.2.val = s.2.val

theorem arrow_eq (t : Over hμ N) {ν : Cardinal.{u}} {hν : ν ∈ C.eligible}
    {X : C.Object ν hν} (f f' : SystemArrow K S (C.asSystem hν X) (C.asSystem hμ t.1))
    (h : SystemArrow.comp f t.2.val = SystemArrow.comp f' t.2.val) : f = f' := by
  apply SystemArrow.ext; intro v; ext x
  exact (t.2.val.onVertex v).injective (DFunLike.congr_fun (congrArg (fun e => e.onVertex v) h) x)

theorem le_refl' (s : Over hμ N) : Le s s :=
  ⟨SystemArrow.refl _, C.structural_iso _ _ _ (C.isStructIso_refl _),
    General.WtRec.comp_refl_left _⟩

theorem le_trans' {s t r : Over hμ N} : Le s t → Le t r → Le s r := by
  rintro ⟨f, hf, hfc⟩ ⟨g, hg, hgc⟩
  exact ⟨SystemArrow.comp f g, C.comp f g hf hg, by
    rw [General.WtRec.comp_assoc', hgc, hfc]⟩

/-- The unique factorization witnessing `Le s t`. -/
def lmap {s t : Over hμ N} (h : Le s t) :
    SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ t.1) := Classical.choose h

theorem lmap_arrow {s t : Over hμ N} (h : Le s t) : C.permitted (X := s.1) (Y := t.1) (lmap h) :=
  (Classical.choose_spec h).1

theorem lmap_spec {s t : Over hμ N} (h : Le s t) : SystemArrow.comp (lmap h) t.2.val = s.2.val :=
  (Classical.choose_spec h).2

theorem lmap_trans {s t r : Over hμ N} (h1 : Le s t) (h2 : Le t r) (h3 : Le s r) :
    SystemArrow.comp (lmap h1) (lmap h2) = lmap h3 :=
  arrow_eq r _ _ (by rw [General.WtRec.comp_assoc', lmap_spec, lmap_spec, lmap_spec])

theorem lmap_apply {s t : Over hμ N} (h : Le s t) (v : S.Vertex) (x) :
    t.2.val.onVertex v ((lmap h).onVertex v x) = s.2.val.onVertex v x :=
  DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (lmap_spec h)) x

/-- The output of one limit step. -/
structure LimOut {ι : Type u} [LinearOrder ι] (cf : ι → Over hμ N)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) where
  /-- The object obtained at a limit stage of the branch recursion. -/
  U : C.Object μ hμ
  /-- The canonical arrows from earlier branch stages to the limit object. -/
  u : ∀ i, SystemArrow K S (C.asSystem hμ (cf i).1) (C.asSystem hμ U)
  hu : ∀ i, C.permitted (X := (cf i).1) (Y := U) (u i)
  /-- The arrow comparing the limit object with the prescribed target. -/
  h : SystemArrow K S (C.asSystem hμ U) (C.asSystem hl N)
  hh : C.permitted (X := U) (Y := N) h
  cov : ∀ v (x : ((C.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x
  fac : ∀ i, SystemArrow.comp (u i) h = (cf i).2.val

theorem limOut_nonempty (hC : IsWorkingPackage C) (hμl : μ ≤ l) {ι : Type u} [LinearOrder ι]
    [Nonempty ι] (hι : #ι ≤ μ) (cf : ι → Over hμ N) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    Nonempty (LimOut cf hch) := by
  have hμ0 : ℵ₀ ≤ μ := C.eligible_infinite μ hμ
  have hid : ∀ i, lmap (hch i i le_rfl) = SystemArrow.refl _ := fun i =>
    arrow_eq (cf i) _ _ (by rw [lmap_spec, General.WtRec.comp_refl_left])
  have htr : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (lmap (hch i j hij)) (lmap (hch j k hjk)) =
        lmap (hch i k (hij.trans hjk)) := fun i j k hij hjk => lmap_trans _ _ _
  have hcov : ∀ v, ∃ A : Set (Σ i, ((C.asSystem hμ (cf i).1).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((C.asSystem hμ (cf i).1).obj v).carrier), ∃ p, p ∈ A ∧
        ∃ (k : ι) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (lmap (hch i k hik)).onVertex v x = (lmap (hch p.1 k hpk)).onVertex v p.2 := by
    intro v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, trivial, i, le_rfl, le_rfl, rfl⟩⟩
    rw [mk_univ, mk_sigma]
    calc sum (fun i => #((C.asSystem hμ (cf i).1).obj v).carrier) = sum (fun _ : ι => μ) := by
          congr 1; funext i; exact C.vertex_card hμ (cf i).1 v
      _ = #ι * μ := sum_const' ι μ
      _ ≤ μ * μ := by gcongr
      _ = μ := mul_eq_self hμ0
  obtain ⟨U, u, hu, huc, hcovU, univ⟩ := General.general_54_directed_union C hC hμ ι
    (fun j => (cf j).1) (fun i j h => lmap (hch i j h)) (fun i j h => lmap_arrow _) hid htr hcov
  obtain ⟨h, hh, hhc⟩ := univ hl N (fun i => (cf i).2.val) (fun i => (cf i).2.property)
    (fun i j hij => lmap_spec _) hμl
  exact ⟨⟨U, u, hu, h, hh, hcovU, hhc⟩⟩

/-- The chosen limit output. -/
def limOutOf (hC : IsWorkingPackage C) (hμl : μ ≤ l) {ι : Type u} [LinearOrder ι] (k : ι)
    (cf : Set.Iio k → Over hμ N) (hne : ∃ j, j < k) (hι : #(Set.Iio k) ≤ μ)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) : LimOut cf hch :=
  haveI : Nonempty (Set.Iio k) := let ⟨j, hj⟩ := hne; ⟨⟨j, hj⟩⟩
  Classical.choice (limOut_nonempty hC hμl hι cf hch)

open Classical in
/-- The limit stage: the directed union (default `s0` off valid chains). -/
def limStage (hC : IsWorkingPackage C) (hμl : μ ≤ l) (s0 : Over hμ N) {ι : Type u}
    [LinearOrder ι] (k : ι) (cf : Set.Iio k → Over hμ N) : Over hμ N :=
  if h : (∃ j, j < k) ∧ #(Set.Iio k) ≤ μ ∧ ∀ i j : Set.Iio k, i ≤ j → Le (cf i) (cf j) then
    ⟨(limOutOf hC hμl k cf h.1 h.2.1 h.2.2).U, (limOutOf hC hμl k cf h.1 h.2.1 h.2.2).h,
      (limOutOf hC hμl k cf h.1 h.2.1 h.2.2).hh⟩
  else s0

theorem limStage_eq (hC : IsWorkingPackage C) (hμl : μ ≤ l) (s0 : Over hμ N) {ι : Type u}
    [LinearOrder ι] (k : ι) (cf : Set.Iio k → Over hμ N) (hne : ∃ j, j < k)
    (hι : #(Set.Iio k) ≤ μ) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    limStage hC hμl s0 k cf = ⟨(limOutOf hC hμl k cf hne hι hch).U,
      (limOutOf hC hμl k cf hne hι hch).h, (limOutOf hC hμl k cf hne hι hch).hh⟩ := by
  unfold limStage
  exact dite_eq_left_of_eq_true (eq_true ⟨hne, hι, hch⟩)

theorem lim_le (hC : IsWorkingPackage C) (hμl : μ ≤ l) (s0 : Over hμ N) {ι : Type u}
    [LinearOrder ι] (k : ι) (cf : Set.Iio k → Over hμ N) (hne : ∃ j, j < k)
    (hι : #(Set.Iio k) ≤ μ) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (j : Set.Iio k) :
    Le (cf j) (limStage hC hμl s0 k cf) := by
  rw [limStage_eq hC hμl s0 k cf hne hι hch]
  exact ⟨(limOutOf hC hμl k cf hne hι hch).u j, (limOutOf hC hμl k cf hne hι hch).hu j,
    (limOutOf hC hμl k cf hne hι hch).fac j⟩

theorem lim_cover (hC : IsWorkingPackage C) (hμl : μ ≤ l) (s0 : Over hμ N) {ι : Type u}
    [LinearOrder ι] (k : ι) (cf : Set.Iio k → Over hμ N) (t : Over hμ N)
    (ht : t = limStage hC hμl s0 k cf) (hne : ∃ j, j < k) (hι : #(Set.Iio k) ≤ μ)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (v : S.Vertex)
    (x : ((C.asSystem hμ t.1).obj v).carrier) :
    ∃ i y, ∀ f : SystemArrow K S (C.asSystem hμ (cf i).1) (C.asSystem hμ t.1),
      SystemArrow.comp f t.2.val = (cf i).2.val → f.onVertex v y = x := by
  rw [limStage_eq hC hμl s0 k cf hne hι hch] at ht
  subst ht
  obtain ⟨i, y, hy⟩ := (limOutOf hC hμl k cf hne hι hch).cov v x
  refine ⟨i, y, fun f hf => ?_⟩
  rw [arrow_eq _ f ((limOutOf hC hμl k cf hne hι hch).u i)
    (hf.trans ((limOutOf hC hμl k cf hne hι hch).fac i).symm)]
  exact hy

/-- Same-object maps over `N` that factor the base map are vertexwise bijective. -/
theorem bij_of_eq (s t : Over hμ N) (ht : t = s)
    (f : SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ t.1))
    (hf : SystemArrow.comp f t.2.val = s.2.val) (v : S.Vertex) :
    Function.Bijective (f.onVertex v) := by
  subst ht
  rw [arrow_eq _ f (SystemArrow.refl _) (hf.trans (General.WtRec.comp_refl_left _).symm)]
  exact ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩

end BrRec

variable (P : SchemeProjection C D)

/-- Push a retained tuple along an arrow. -/
def push {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {Y : C.Object μ hμ} {Z : C.Object ν hν}
    (h : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hν Z)) {α : Type u}
    (b : P.Retained Y α) : P.Retained Z α :=
  fun a => ⟨(b a).1, h.onVertex _ (b a).2⟩

theorem push_injective {μ ν : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {Y : C.Object μ hμ} {Z : C.Object ν hν}
    (h : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hν Z)) {α : Type u}
    {b b' : P.Retained Y α} (H : P.push h b = P.push h b') : b = b' := by
  funext a
  have H := congrFun H a
  simp only [push] at H
  revert H
  generalize b a = x
  generalize b' a = y
  rcases x with ⟨w, x⟩
  rcases y with ⟨w', y⟩
  intro H
  obtain ⟨rfl, H⟩ := Sigma.mk.inj_iff.mp H
  have e := (h.onVertex _).injective (eq_of_heq H)
  exact Sigma.ext rfl (heq_of_eq e)

namespace BrRec

section Succ

variable {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible} {N : C.Object l hl}
  {X : C.Object μ hμ} {I : Type u} (T : I → P.RetainedOver hμ X) {α : Type u}
  (E : ∀ i, (T i).idx ≃ α)

/-- The successor requirement: the new mark is a free lift of the `i`-th prescribed type over
the current stage, of that type over `X`. -/
def Good (i : I) {Z : C.Object μ hμ} (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ Z))
    (hg : C.permitted (X := X) (Y := Z) g) {Y : C.Object μ hμ}
    (f : SystemArrow K S (C.asSystem hμ Z) (C.asSystem hμ Y)) (hf : C.permitted (X := Z) (Y := Y) f)
    (b : P.Retained Y α) : Prop :=
  SameGaloisType (T i).toFull ⟨μ, hμ, Y, SystemArrow.comp g f, C.comp g f hg hf, α, P.full b⟩
      (E i) (Equiv.refl _) ∧
    General.IsTiedFreeMixed g (T i).toFull ⟨μ, hμ, Y, f, hf, α, P.full b⟩ (E i)

/-- The successor hypothesis: free lifts embed into the ambient over the current stage. -/
def SuccHyp (N : C.Object l hl) : Prop :=
  ∀ (s : Over hμ N) (i : I) (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g),
    ∃ (Y : C.Object μ hμ) (f : SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ Y))
      (hf : C.permitted (X := s.1) (Y := Y) f) (b : P.Retained Y α)
      (h : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hl N))
      (_hh : C.permitted (X := Y) (Y := N) h),
      SystemArrow.comp f h = s.2.val ∧ Good P T E i g hg f hf b

/-- The output of one successor step. -/
structure SuccOut (s : Over hμ N) (i : I)
    (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) where
  /-- The scheme object chosen at the successor stage. -/
  Y : C.Object μ hμ
  /-- The transition arrow from the current branch stage into its successor. -/
  f : SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ Y)
  hf : C.permitted (X := s.1) (Y := Y) f
  /-- The retained occurrences chosen at the successor stage. -/
  b : P.Retained Y α
  /-- The arrow comparing the new branch stage with the prescribed target. -/
  h : SystemArrow K S (C.asSystem hμ Y) (C.asSystem hl N)
  hh : C.permitted (X := Y) (Y := N) h
  comp : SystemArrow.comp f h = s.2.val
  good : Good P T E i g hg f hf b

variable {T E} (hS : SuccHyp P T E N)

/-- The chosen successor output. -/
def succOut (s : Over hμ N) (i : I) (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) : SuccOut P T E s i g hg :=
  Classical.choice (let ⟨Y, f, hf, b, h, hh, hc, hG⟩ := hS s i g hg; ⟨⟨Y, f, hf, b, h, hh, hc, hG⟩⟩)

/-- The successor stage. -/
def succStage (s : Over hμ N) (i : I) (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) : Over hμ N :=
  ⟨(succOut P hS s i g hg).Y, (succOut P hS s i g hg).h, (succOut P hS s i g hg).hh⟩

theorem le_succ (s : Over hμ N) (i : I)
    (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) : Le s (succStage P hS s i g hg) :=
  ⟨(succOut P hS s i g hg).f, (succOut P hS s i g hg).hf, (succOut P hS s i g hg).comp⟩

/-- The new mark, read in the ambient. -/
def markOf (s : Over hμ N) (i : I) (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) : P.Retained N α :=
  P.push (succOut P hS s i g hg).h (succOut P hS s i g hg).b

theorem succ_good (s : Over hμ N) (i : I)
    (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) (t : Over hμ N) (ht : t = succStage P hS s i g hg)
    (f : SystemArrow K S (C.asSystem hμ s.1) (C.asSystem hμ t.1))
    (hf : C.permitted (X := s.1) (Y := t.1) f) (hfc : SystemArrow.comp f t.2.val = s.2.val)
    (b : P.Retained t.1 α) (hb : P.push t.2.val b = markOf P hS s i g hg) :
    Good P T E i g hg f hf b := by
  subst ht
  have h1 : f = (succOut P hS s i g hg).f :=
    arrow_eq (succStage P hS s i g hg) _ _ (hfc.trans (succOut P hS s i g hg).comp.symm)
  have h2 : b = (succOut P hS s i g hg).b := P.push_injective _ hb
  subst h1; subst h2
  exact (succOut P hS s i g hg).good

theorem succ_val (s : Over hμ N) (i : I)
    (g : SystemArrow K S (C.asSystem hμ X) (C.asSystem hμ s.1))
    (hg : C.permitted (X := X) (Y := s.1) g) (t : Over hμ N) (ht : t = succStage P hS s i g hg)
    (a : α) : ∃ y, t.2.val.onVertex _ y = (markOf P hS s i g hg a).2 := by
  subst ht
  exact ⟨((succOut P hS s i g hg).b a).2, rfl⟩

end Succ

section Assemble

variable {μ l : Cardinal.{u}} {hμ : μ ∈ C.eligible} {hl : l ∈ C.eligible} {N : C.Object l hl}
  {X : C.Object μ hμ} {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {T : I → P.RetainedOver hμ X} {α : Type u} {E : ∀ i, (T i).idx ≃ α}
  (hC : IsWorkingPackage C) (hμl : μ ≤ l) (hI : #(WithTop I) ≤ μ)
  (x0 : SystemArrow K S (C.asSystem hμ X) (C.asSystem hl N)) (hx0 : C.permitted (X :=
    X) (Y := N) x0)
  (hS : SuccHyp P T E N)

/-- The first stage `X`, inside the ambient. -/
def s0 : Over hμ N := ⟨X, x0, hx0⟩

open Classical in
/-- Successor operator. -/
def sopF (β : WithTop I) (s : Over hμ N) : Over hμ N × Unit :=
  (if h : β = ⊤ then s else
    if h' : Le (s0 x0 hx0) s then succStage P hS s (β.untop h) (lmap h') (lmap_arrow h') else s, ())

/-- Limit operator. -/
def lopF (k : WithTop I) (cf : Set.Iio k → Over hμ N) (_ : Set.Iio k → Set.Iio k → Unit) :
    Over hμ N × (Set.Iio k → Unit) :=
  (limStage hC hμl (s0 x0 hx0) k cf, fun _ => ())

/-- The stages. -/
def c (j : WithTop I) : Over hμ N :=
  infra78EngineObj (s0 x0 hx0) () (fun _ _ => ()) (sopF P x0 hx0 hS) (lopF hC hμl x0 hx0) j

include hI in
theorem c_le : ∀ i k, i ≤ k → Le (c P hC hμl x0 hx0 hS i) (c P hC hμl x0 hx0 hS k) :=
  (infra_78_coherent_chain_engine (s0 x0 hx0) () (fun _ _ => ()) (sopF P x0 hx0 hS)
    (lopF hC hμl x0 hx0) (fun s t _ => Le s t) le_refl' (fun h1 h2 => le_trans' h1 h2)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun β s => by
      by_cases h : β = ⊤
      · simp only [sopF, h, dite_true]; exact le_refl' s
      · simp only [sopF, h, dite_false]
        by_cases h' : Le (s0 x0 hx0) s
        · simp only [h', dite_true]; exact le_succ P hS s _ _ _
        · simp only [h', dite_false]; exact le_refl' s)
    (fun k hk _ cf mf hArr _ _ =>
      ⟨fun j => lim_le hC hμl (s0 x0 hx0) k cf (not_isMin_iff.1 hk)
        ((mk_subtype_le _).trans hI) (fun i j h => hArr i j h) j,
        fun _ _ _ => rfl⟩)).1

theorem c_min (j : WithTop I) (hj : IsMin j) : c P hC hμl x0 hx0 hS j = s0 x0 hx0 :=
  (infra_78_engine_min_eq (s0 x0 hx0) () (fun _ _ => ()) (sopF P x0 hx0 hS)
    (lopF hC hμl x0 hx0) hj).1

include hI in
theorem s0_le (j : WithTop I) : Le (s0 x0 hx0) (c P hC hμl x0 hx0 hS j) := by
  let m := (wellFounded_lt (α := WithTop I)).min Set.univ ⟨j, Set.mem_univ j⟩
  have hm : IsMin m := fun b _ =>
    not_lt.1 ((wellFounded_lt (α := WithTop I)).not_lt_min Set.univ (Set.mem_univ b))
  have h := c_le P hC hμl hI x0 hx0 hS m j
    (not_lt.1 ((wellFounded_lt (α := WithTop I)).not_lt_min Set.univ (Set.mem_univ j)))
  rwa [c_min P hC hμl x0 hx0 hS m hm] at h

include hI in
theorem c_succ {i : I} {j : WithTop I} (h : (i : WithTop I) ⋖ j) :
    c P hC hμl x0 hx0 hS j = succStage P hS (c P hC hμl x0 hx0 hS i) i
      (lmap (s0_le P hC hμl hI x0 hx0 hS i)) (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i)) := by
  refine (infra_78_engine_succ_eq (s0 x0 hx0) () (fun _ _ => ()) (sopF P x0 hx0 hS)
    (lopF hC hμl x0 hx0) h).1.trans ?_
  simp only [sopF, WithTop.coe_ne_top, dite_false]
  exact dite_eq_left_of_eq_true (eq_true (s0_le P hC hμl hI x0 hx0 hS i))

/-- The `i`-th mark, read in the ambient. -/
def markN (i : I) : P.Retained N α :=
  markOf P hS (c P hC hμl x0 hx0 hS i) i (lmap (s0_le P hC hμl hI x0 hx0 hS i))
    (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))

theorem exists_covBy (i : I) : ∃ k : WithTop I, (i : WithTop I) ⋖ k ∧
    ∀ j, (i : WithTop I) < j → k ≤ j := by
  have hne1 : Set.Nonempty {k : WithTop I | (i : WithTop I) < k} := ⟨⊤, WithTop.coe_lt_top i⟩
  let k1 := (wellFounded_lt (α := WithTop I)).min {k | (i : WithTop I) < k} hne1
  have hk1 : (i : WithTop I) < k1 :=
    (wellFounded_lt (α := WithTop I)).min_mem {k | (i : WithTop I) < k} hne1
  exact ⟨k1, ⟨hk1, fun b hb hb2 =>
    (wellFounded_lt (α := WithTop I)).not_lt_min {k | (i : WithTop I) < k} hb hb2⟩,
    fun j h => not_lt.1 ((wellFounded_lt (α := WithTop I)).not_lt_min _ h)⟩

theorem val_mem (i : I) (j : WithTop I) (h : (i : WithTop I) < j) (a : α) :
    ∃ y, (c P hC hμl x0 hx0 hS j).2.val.onVertex _ y = (markN P hC hμl hI x0 hx0 hS i a).2 := by
  obtain ⟨k1, hcov, hmin⟩ := exists_covBy i
  have hk1j := hmin j h
  obtain ⟨y, hy⟩ := succ_val P hS (c P hC hμl x0 hx0 hS i) i _ _ (c P hC hμl x0 hx0 hS k1)
    (c_succ P hC hμl hI x0 hx0 hS hcov) a
  exact ⟨(lmap (c_le P hC hμl hI x0 hx0 hS k1 j hk1j)).onVertex _ y, by
    exact (lmap_apply _ _ _).trans hy⟩

/-- The `i`-th mark in a later stage. -/
def mark (i : I) (j : WithTop I) (h : (i : WithTop I) < j) : P.Retained (c P hC hμl x0 hx0 hS
    j).1 α :=
  fun a => ⟨(markN P hC hμl hI x0 hx0 hS i a).1,
    Classical.choose (val_mem P hC hμl hI x0 hx0 hS i j h a)⟩

theorem push_mark (i : I) (j : WithTop I) (h : (i : WithTop I) < j) :
    P.push (c P hC hμl x0 hx0 hS j).2.val (mark P hC hμl hI x0 hx0 hS i j h) =
      markN P hC hμl hI x0 hx0 hS i := by
  funext a
  exact Sigma.ext rfl (heq_of_eq (Classical.choose_spec (val_mem P hC hμl hI x0 hx0 hS i j h a)))

theorem mark_step (i : I) {j k : WithTop I} (hj : (i : WithTop I) < j) (hjk : j ≤ k) :
    P.push (lmap (c_le P hC hμl hI x0 hx0 hS j k hjk)) (mark P hC hμl hI x0 hx0 hS i j hj) =
      mark P hC hμl hI x0 hx0 hS i k (lt_of_lt_of_le hj hjk) := by
  apply P.push_injective (c P hC hμl x0 hx0 hS k).2.val
  rw [push_mark]
  funext a
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (lmap_apply _ _ _).trans (Classical.choose_spec (val_mem P hC hμl hI x0 hx0 hS i j hj a))

theorem good_succ (i : I) (j : WithTop I) (h : (i : WithTop I) ⋖ j) :
    Good P T E i (lmap (s0_le P hC hμl hI x0 hx0 hS i)) (lmap_arrow (s0_le P hC hμl hI x0 hx0 hS i))
      (lmap (c_le P hC hμl hI x0 hx0 hS i j h.le)) (lmap_arrow (c_le P hC hμl hI x0 hx0 hS i j
        h.le))
      (mark P hC hμl hI x0 hx0 hS i j h.lt) :=
  succ_good P hS _ i _ _ (c P hC hμl x0 hx0 hS j) (c_succ P hC hμl hI x0 hx0 hS h) _ _
    (lmap_spec _) _ (push_mark P hC hμl hI x0 hx0 hS i j h.lt)

theorem first (i : WithTop I) (hi : ∀ k, i ≤ k) (v : S.Vertex) :
    Function.Bijective ((lmap (s0_le P hC hμl hI x0 hx0 hS i)).onVertex v) :=
  bij_of_eq (s0 x0 hx0) (c P hC hμl x0 hx0 hS i) (c_min P hC hμl x0 hx0 hS i (fun b _ => hi b)) _
    (lmap_spec _) v

theorem continuous (j : WithTop I) (hno : ∀ i, ¬ i ⋖ j) (hex : ∃ i, i < j) (v : S.Vertex)
    (x : ((C.asSystem hμ (c P hC hμl x0 hx0 hS j).1).obj v).carrier) :
    ∃ i, ∃ h : i < j, ∃ y, (lmap (c_le P hC hμl hI x0 hx0 hS i j h.le)).onVertex v y = x := by
  have hk : ¬ IsMin j := not_isMin_iff.2 hex
  have hs : ¬ ∃ β, β ⋖ j := fun ⟨β, hβ⟩ => hno β hβ
  obtain ⟨⟨i, hi⟩, y, hy⟩ := lim_cover hC hμl (s0 x0 hx0) j (fun j' => c P hC hμl x0 hx0 hS j'.val)
    (c P hC hμl x0 hx0 hS j)
    (infra_78_engine_lim_eq (s0 x0 hx0) () (fun _ _ => ()) (sopF P x0 hx0 hS)
      (lopF hC hμl x0 hx0) hk hs).1
    hex ((mk_subtype_le _).trans hI) (fun a b h => c_le P hC hμl hI x0 hx0 hS a b h) v x
  exact ⟨i, hi, y, hy _ (lmap_spec _)⟩

end Assemble

end BrRec

end
end AEC.SchemeProjection
