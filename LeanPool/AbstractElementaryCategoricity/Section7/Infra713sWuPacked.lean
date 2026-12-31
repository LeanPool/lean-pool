/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuSucc
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWuLimit

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: packed states of the common-object recursion and their successor, limit and base steps
- excerpt: aec.tex 3056-3058 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into
  N_i, agreeing on A and identifying all marks already processed. At a successor, take the free
  lift over N_i of the next common marginal type over A ... Retain the old common object
  throughout. At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_recursion`; general-scheme port of the packed recursion of
  `Lemma712Common` (`infra712uState`, `_succ_R`, `_trivial_R`, `_base_R`, `_stable_R`,
  `_cof_R`, `_nontriv_card`). Level-`μ` objects of an arbitrary scheme have their own
  carriers, so a packed arrow is a function on the disjoint union of all level-`μ` occurrences
  (`infra713sWuU`) that agrees on the occurrences of its source with a permitted arrow; all
  laws are stated on the source occurrences only. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

/-- The disjoint union of the occurrences of all level-`μ` objects. -/
abbrev infra713sWuU (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :
    Type u :=
  Σ X : W.Object μ hμ, Occurrence K S (W.asSystem hμ X)

/-- `f` agrees on the occurrences of `X` with a permitted arrow `X → Y`. -/
def Infra713sWuIsArr (X Y : W.Object μ hμ)
    (f : infra713sWuU W μ hμ → infra713sWuU W μ hμ) : Prop :=
  ∃ a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y), W.permitted (X := X) (Y := Y) a ∧
    ∀ o, f ⟨X, o⟩ = ⟨Y, a.mapOcc o⟩

open Classical in
/-- The packed form of an arrow (identity off its source). -/
def infra713sWuPack {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) :
    infra713sWuU W μ hμ → infra713sWuU W μ hμ := fun z =>
  if h : z.1 = X then ⟨Y, a.mapOcc (h ▸ z.2)⟩ else z

theorem infra_713s_wuPack_apply {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (o : Occurrence K S (W.asSystem hμ X)) :
    infra713sWuPack a ⟨X, o⟩ = ⟨Y, a.mapOcc o⟩ := by
  unfold infra713sWuPack
  rw [dite_eq_left rfl]

theorem Infra713sWuIsArr.of_arrow {X Y : W.Object μ hμ}
    (a : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (ha : W.permitted (X := X) (Y := Y) a) :
    Infra713sWuIsArr X Y (infra713sWuPack a) :=
  ⟨a, ha, infra_713s_wuPack_apply a⟩

/-- The arrow underlying a packed arrow. -/
def Infra713sWuIsArr.arr {X Y : W.Object μ hμ}
    {f : infra713sWuU W μ hμ → infra713sWuU W μ hμ} (h : Infra713sWuIsArr X Y f) :
    SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y) :=
  Classical.choose h

theorem Infra713sWuIsArr.arr_perm {X Y : W.Object μ hμ}
    {f : infra713sWuU W μ hμ → infra713sWuU W μ hμ} (h : Infra713sWuIsArr X Y f) :
    W.permitted (X := X) (Y := Y) h.arr :=
  (Classical.choose_spec h).1

theorem Infra713sWuIsArr.arr_apply {X Y : W.Object μ hμ}
    {f : infra713sWuU W μ hμ → infra713sWuU W μ hμ} (h : Infra713sWuIsArr X Y f)
    (o : Occurrence K S (W.asSystem hμ X)) : f ⟨X, o⟩ = ⟨Y, h.arr.mapOcc o⟩ :=
  (Classical.choose_spec h).2 o

theorem infra_713s_wu_occ_inj {Y : W.Object μ hμ} {o o' : Occurrence K S (W.asSystem hμ Y)}
    (h : (⟨Y, o⟩ : infra713sWuU W μ hμ) = ⟨Y, o'⟩) : o = o' :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem infra_713s_wu_arrow_eq {X Y : SystemObject K S} {a b : SystemArrow K S X Y}
    (h : ∀ o : Occurrence K S X, a.mapOcc o = b.mapOcc o) : a = b :=
  SystemArrow.ext fun v => DFunLike.ext _ _ fun x => eq_of_heq (Sigma.mk.inj_iff.mp (h ⟨v, x⟩)).2

theorem Infra713sWuIsArr.comp {X Y Z : W.Object μ hμ}
    {f g : infra713sWuU W μ hμ → infra713sWuU W μ hμ}
    (hf : Infra713sWuIsArr X Y f) (hg : Infra713sWuIsArr Y Z g) :
    Infra713sWuIsArr X Z (g ∘ f) :=
  ⟨SystemArrow.comp hf.arr hg.arr, W.comp _ _ hf.arr_perm hg.arr_perm, fun o => by
    change g (f ⟨X, o⟩) = _
    rw [hf.arr_apply, hg.arr_apply]
    rfl⟩

theorem Infra713sWuIsArr.id (X : W.Object μ hμ) : Infra713sWuIsArr X X id :=
  ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), fun _o => rfl⟩

section ChainFacts
variable {A₀ : W.Object μ hμ} {L₀ : TupleList W hμ A₀} [LinearOrder L₀.δ]
  (D : General.TiedListWitnessingChain L₀)

theorem infra_713s_wu_step_mapOcc {i j k : WithTop L₀.δ} (hij : i ≤ j) (hjk : j ≤ k)
    (o : Occurrence K S (W.asSystem hμ (D.stage i))) :
    (D.step hjk).mapOcc ((D.step hij).mapOcc o) = (D.step (hij.trans hjk)).mapOcc o := by
  obtain ⟨v, x⟩ := o
  exact congrArg (fun y => (⟨v, y⟩ : Occurrence K S (W.asSystem hμ (D.stage k))))
    (DFunLike.congr_fun (D.step_comp hij hjk v) x)

theorem infra_713s_wu_into_mapOcc {i j : WithTop L₀.δ} (h : i ≤ j)
    (o : Occurrence K S (W.asSystem hμ A₀)) :
    (D.step h).mapOcc ((D.into i).mapOcc o) = (D.into j).mapOcc o := by
  obtain ⟨v, x⟩ := o
  exact congrArg (fun y => (⟨v, y⟩ : Occurrence K S (W.asSystem hμ (D.stage j))))
    (DFunLike.congr_fun (D.into_step h v) x)

theorem infra_713s_wu_step_self {i : WithTop L₀.δ} (h : i ≤ i)
    (o : Occurrence K S (W.asSystem hμ (D.stage i))) : (D.step h).mapOcc o = o := by
  rw [infra_713s_wu_step_refl D i h]
  rfl

/-- An onto step of a witnessing chain has a permitted inverse. -/
theorem infra_713s_wu_step_inverse {i j : WithTop L₀.δ} (h : i ≤ j)
    (hs : ∀ v, Function.Surjective ((D.step h).onVertex v)) :
    ∃ ψ : SystemArrow K S (W.asSystem hμ (D.stage j)) (W.asSystem hμ (D.stage i)),
      W.permitted (X := D.stage j) (Y := D.stage i) ψ ∧
      (∀ o, ψ.mapOcc ((D.step h).mapOcc o) = o) ∧ ∀ o, (D.step h).mapOcc (ψ.mapOcc o) = o := by
  obtain ⟨ψ, h1, h2⟩ := infra_713s_wu_inverse_arrow (D.step h)
    fun v => ⟨((D.step h).onVertex v).injective, hs v⟩
  refine ⟨ψ, W.coherent ψ (SystemArrow.refl _) (D.step h)
    (W.structural_iso _ _ _ (W.isStructIso_refl _)) (D.step_arrow h)
    (fun v => DFunLike.ext _ _ fun x => h1 v x), fun o => ?_, fun o => ?_⟩
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h2 v x)
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h1 v x)

/-- At a first stage the inclusion of `A` has a permitted inverse (`M_0 = A`). -/
theorem infra_713s_wu_into_inverse (k : WithTop L₀.δ) (hk : ∀ j, k ≤ j) :
    ∃ r : SystemArrow K S (W.asSystem hμ (D.stage k)) (W.asSystem hμ A₀),
      W.permitted (X := D.stage k) (Y := A₀) r ∧
      (∀ o, r.mapOcc ((D.into k).mapOcc o) = o) ∧ ∀ o, (D.into k).mapOcc (r.mapOcc o) = o := by
  obtain ⟨r, h1, h2⟩ := infra_713s_wu_inverse_arrow (D.into k) (D.first k hk)
  refine ⟨r, W.coherent r (SystemArrow.refl _) (D.into k)
    (W.structural_iso _ _ _ (W.isStructIso_refl _)) (D.into_arrow k)
    (fun v => DFunLike.ext _ _ fun x => h1 v x), fun o => ?_, fun o => ?_⟩
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h2 v x)
  · obtain ⟨v, x⟩ := o
    exact congrArg (Sigma.mk v) (h1 v x)

/-- **Onto steps pass to limits** (continuity; port of `infra_712u_surj_limit`). -/
theorem infra_713s_wu_surj_limit (k : WithTop L₀.δ) (hs : ∀ i, ¬ i ⋖ k) (b : WithTop L₀.δ)
    (hb : b < k)
    (hsb : ∀ i (h : b ≤ i), i < k → ∀ v, Function.Surjective ((D.step h).onVertex v)) :
    ∀ v, Function.Surjective ((D.step (le_of_lt hb)).onVertex v) := by
  intro v x
  obtain ⟨i, h, y, rfl⟩ := D.continuous k hs ⟨b, hb⟩ v x
  have him : i ≤ max i b := le_max_left _ _
  have hbm : b ≤ max i b := le_max_right _ _
  have hmk : max i b < k := max_lt h hb
  obtain ⟨z, hz⟩ := hsb (max i b) hbm hmk v ((D.step him).onVertex v y)
  refine ⟨z, ?_⟩
  have e1 := DFunLike.congr_fun (D.step_comp hbm (le_of_lt hmk) v) z
  have e2 := DFunLike.congr_fun (D.step_comp him (le_of_lt hmk) v) y
  exact e1.symm.trans ((congrArg _ hz).trans e2)

/-- **Few non-onto steps (stub).** -/
theorem infra_713s_wu_nonsurj_card (v : S.Vertex) :
    #{β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k, ¬ Function.Surjective ((D.step h.le).onVertex v)} ≤
      μ := by
  classical
  let F : {β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k,
      ¬ Function.Surjective ((D.step h.le).onVertex v)} →
      ((W.asSystem hμ (D.stage ⊤)).obj v).carrier := fun b =>
    (D.step (le_top : b.property.choose ≤ ⊤)).onVertex v
      (not_forall.1 b.property.choose_spec.choose_spec).choose
  have key : ∀ b1 b2 : {β : WithTop L₀.δ // ∃ k, ∃ h : β ⋖ k,
      ¬ Function.Surjective ((D.step h.le).onVertex v)}, b1.val < b2.val → F b1 ≠ F b2 := by
    intro b1 b2 hlt heq
    have h1 := b1.property.choose_spec.choose
    have h2 := b2.property.choose_spec.choose
    have hk1 : b1.property.choose ≤ b2.val := le_of_not_gt fun h => h1.2 hlt h
    have hy2 := (not_forall.1 b2.property.choose_spec.choose_spec).choose_spec
    apply hy2
    refine ⟨(D.step hk1).onVertex v (not_forall.1 b1.property.choose_spec.choose_spec).choose, ?_⟩
    have e1 := DFunLike.congr_fun (D.step_comp hk1 h2.le v)
      (not_forall.1 b1.property.choose_spec.choose_spec).choose
    have e2 := DFunLike.congr_fun (D.step_comp (hk1.trans h2.le) (le_top : b2.property.choose ≤ ⊤)
      v) (not_forall.1 b1.property.choose_spec.choose_spec).choose
    apply (D.step (le_top : b2.property.choose ≤ ⊤)).onVertex v |>.injective
    refine (congrArg _ e1).trans (e2.trans ?_)
    exact heq
  refine (Cardinal.mk_le_of_injective (f := F) ?_).trans (W.vertex_card hμ (D.stage ⊤) v).le
  intro b1 b2 h
  rcases lt_trichotomy b1.val b2.val with hl | he | hg
  · exact absurd h (key b1 b2 hl)
  · exact Subtype.ext he
  · exact absurd h.symm (key b2 b1 hg)

end ChainFacts

/-- The successor property of `infra_713s_wu_succ` at one level. -/
def infra713sWuSuccHyp (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :
    Prop :=
  ∀ {A M M' N : W.Object μ hμ}
        (a : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M))
        (a' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M'))
        (g : SystemArrow K S (W.asSystem hμ M) (W.asSystem hμ N))
        (g' : SystemArrow K S (W.asSystem hμ M') (W.asSystem hμ N))
        (ha : W.permitted (X := A) (Y := M) a) (ha' : W.permitted (X := A) (Y := M') a')
        (_hg : W.permitted (X := M) (Y := N) g) (_hg' : W.permitted (X := M') (Y := N) g'),
        SystemArrow.comp a g = SystemArrow.comp a' g' →
        ∀ (q : TupleOver K S W hμ M) (q' : TupleOver K S W hμ M'),
          q.ν = μ → q'.ν = μ → #q.idx < μ →
          General.IsTiedFree a (q.restrict a ha) q (Equiv.refl _) →
          General.IsTiedFree a' (q'.restrict a' ha') q' (Equiv.refl _) →
          ∀ e : q'.idx ≃ q.idx,
          SameGaloisType (q'.restrict a' ha') (q.restrict a ha) e (Equiv.refl _) →
          ∃ (N₁ : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ N₁))
            (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ N₁))
            (k' : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ N₁)),
            W.permitted (X := N) (Y := N₁) h ∧ W.permitted (X := q.host) (Y := N₁) k ∧
            W.permitted (X := q'.host) (Y := N₁) k' ∧
            SystemArrow.comp q.incl k = SystemArrow.comp g h ∧
            SystemArrow.comp q'.incl k' = SystemArrow.comp g' h ∧
            ∀ x : q.idx, k.mapOcc (q.val x) = k'.mapOcc (q'.val (e.symm x))

/-- A packed state: the common object with the packed arrows from both current stages. -/
abbrev infra713sWuState (W : WorkingScheme K S) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) :=
  W.Object μ hμ × (infra713sWuU W μ hμ → infra713sWuU W μ hμ) ×
    (infra713sWuU W μ hμ → infra713sWuU W μ hμ)

section Chain
variable {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
  (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
  (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))

/-- A state is valid at stage `k`: both arrows, agreeing on `A`, identifying the marks below
`k` (aec.tex 3056 "agreeing on A and identifying all marks already processed"). -/
def infra713sWuOK (k : WithTop L.δ) (s : infra713sWuState W μ hμ) : Prop :=
  Infra713sWuIsArr (C.stage k) s.1 s.2.1 ∧
  Infra713sWuIsArr (C'.stage (e.withTopCongr k)) s.1 s.2.2 ∧
  (∀ o : Occurrence K S (W.asSystem hμ A),
    s.2.1 ⟨C.stage k, (C.into k).mapOcc o⟩ =
      s.2.2 ⟨C'.stage (e.withTopCongr k), (C'.into (e.withTopCongr k)).mapOcc o⟩) ∧
  ∀ (m : L.δ) (hm : (m : WithTop L.δ) < k) (a : L.indexAt m),
    s.2.1 ⟨C.stage k, C.mark m k hm a⟩ =
      s.2.2 ⟨C'.stage (e.withTopCongr k),
        C'.mark (e m) (e.withTopCongr k) (e.withTopCongr.strictMono hm) (ei m a)⟩

/-- Successor specification: a valid state at `k` with a transition from the old object
compatible with the chain steps. -/
def infra713sWuSuccSpec (β k : WithTop L.δ) (s : infra713sWuState W μ hμ)
    (R : infra713sWuState W μ hμ × (infra713sWuU W μ hμ → infra713sWuU W μ hμ)) : Prop :=
  infra713sWuOK C C' e ei k R.1 ∧ Infra713sWuIsArr s.1 R.1.1 R.2 ∧
  ∀ h : β ≤ k,
    (∀ o, R.1.2.1 ⟨C.stage k, (C.step h).mapOcc o⟩ = R.2 (s.2.1 ⟨C.stage β, o⟩)) ∧
    (∀ o, R.1.2.2 ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩ =
      R.2 (s.2.2 ⟨C'.stage (e.withTopCongr β), o⟩))

/-- A trivial index: empty entry, both chains' steps onto. -/
def infra713sWuTriv (β : WithTop L.δ) : Prop :=
  (∀ j : L.δ, β = ↑j → IsEmpty (L.indexAt j)) ∧
  ∀ k (h : β ⋖ k) v, Function.Surjective ((C.step h.le).onVertex v) ∧
    Function.Surjective ((C'.step (e.withTopCongr.monotone h.le)).onVertex v)

/-- Limit hypotheses on the earlier states and transitions. -/
def infra713sWuLimHyp (k : WithTop L.δ) (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ) : Prop :=
  (∀ i, ¬ i ⋖ k) ∧ (∃ i, i < k) ∧ (∀ i : Set.Iio k, infra713sWuOK C C' e ei i.val (cf i)) ∧
  (∀ i j, i ≤ j → Infra713sWuIsArr (cf i).1 (cf j).1 (mf i j)) ∧
  (∀ i o, mf i i ⟨(cf i).1, o⟩ = ⟨(cf i).1, o⟩) ∧
  (∀ i j l, i ≤ j → j ≤ l → ∀ o, mf i l ⟨(cf i).1, o⟩ = mf j l (mf i j ⟨(cf i).1, o⟩)) ∧
  (∀ i j (h : i ≤ j) o, mf i j ((cf i).2.1 ⟨C.stage i.val, o⟩) =
    (cf j).2.1 ⟨C.stage j.val, (C.step (show i.val ≤ j.val from h)).mapOcc o⟩) ∧
  (∀ i j (h : i ≤ j) o, mf i j ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.val), o⟩) =
    (cf j).2.2 ⟨C'.stage (e.withTopCongr j.val),
      (C'.step (e.withTopCongr.monotone (show i.val ≤ j.val from h))).mapOcc o⟩)

/-- Limit specification. -/
def infra713sWuLimSpec (k : WithTop L.δ) (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (R : infra713sWuState W μ hμ × (Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)) :
    Prop :=
  infra713sWuOK C C' e ei k R.1 ∧ (∀ i, Infra713sWuIsArr (cf i).1 R.1.1 (R.2 i)) ∧
  (∀ i j, i ≤ j → ∀ o, R.2 j (mf i j ⟨(cf i).1, o⟩) = R.2 i ⟨(cf i).1, o⟩) ∧
  (∀ i o, R.1.2.1 ⟨C.stage k, (C.step (le_of_lt i.property)).mapOcc o⟩ =
    R.2 i ((cf i).2.1 ⟨C.stage i.val, o⟩)) ∧
  (∀ i o, R.1.2.2 ⟨C'.stage (e.withTopCongr k),
      (C'.step (e.withTopCongr.monotone (le_of_lt i.property))).mapOcc o⟩ =
    R.2 i ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.val), o⟩))

/-- The system is constant from `b` on (same object, identity transitions, onto steps). -/
def infra713sWuStableAt (k : WithTop L.δ) (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (b : Set.Iio k) : Prop :=
  (∀ i, b ≤ i → (cf i).1 = (cf b).1) ∧
  (∀ i, b ≤ i → ∀ w : infra713sWuU W μ hμ, w.1 = (cf b).1 → mf b i w = w) ∧
  (∀ i (h : b ≤ i) v, Function.Surjective ((C.step (show b.val ≤ i.val from h)).onVertex v)) ∧
  (∀ i (h : b ≤ i) v, Function.Surjective
    ((C'.step (e.withTopCongr.monotone (show b.val ≤ i.val from h))).onVertex v))

/-- **7.12(2) successor, packed (any scheme).** -/
theorem infra_713s_wu_succ_R (Hs : infra713sWuSuccHyp W μ hμ) (hap : General.AmalgamationAt W hμ)
    (hW : IsWorkingPackage W) (hsz : #(Σ i, L.indexAt i) < μ)
    (hone : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _))
    (β k : WithTop L.δ) (hβ : β ⋖ k) (s : infra713sWuState W μ hμ)
    (hs : infra713sWuOK C C' e ei β s) :
    ∃ R, infra713sWuSuccSpec C C' e ei β k s R := by
  classical
  have hβt : β ≠ ⊤ := fun h => by
    subst h
    exact not_top_lt hβ.lt
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.1 hβt
  obtain ⟨hG, hG', hA, hmk⟩ := hs
  let g := hG.arr
  let g' := hG'.arr
  have hcomm : SystemArrow.comp (C.into (j : WithTop L.δ)) g =
      SystemArrow.comp (C'.into ((e j : L'.δ) : WithTop L'.δ)) g' :=
    infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hA o
      rw [hG.arr_apply, hG'.arr_apply] at this
      exact this)
  have hidx : #(L.indexAt j) < μ := lt_of_le_of_lt (Cardinal.mk_le_of_injective
    (f := fun a => (⟨j, a⟩ : Σ i, L.indexAt i)) (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    hsz
  let q := asTuple (C.step (le_top : (j : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
    (C.mark j ⊤ (WithTop.coe_lt_top j))
  let q' := asTuple (C'.step (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤)) (C'.step_arrow _)
    (C'.mark (e j) ⊤ (WithTop.coe_lt_top (e j)))
  let qr := q.restrict (C.into (j : WithTop L.δ)) (C.into_arrow _)
  let q'r := q'.restrict (C'.into ((e j : L'.δ) : WithTop L'.δ)) (C'.into_arrow _)
  -- the chains' ambients identify the marks with the list entries
  have M1 : SameGaloisType (L.one j) qr (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, C.top, C.listToTop, C.toTop, C.listToTop_arrow, C.toTop_arrow, fun v => ?_,
      fun a => (C.mark_spec j a).symm⟩
    change (C.listToTop.onVertex v).comp (L.incl.onVertex v) =
      (C.toTop.onVertex v).comp (((C.step _).onVertex v).comp ((C.into _).onVertex v))
    rw [C.into_step]
    exact (C.comm_A v).symm
  have M2 : SameGaloisType q'r (L'.one (e j)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, C'.top, C'.toTop, C'.listToTop, C'.toTop_arrow, C'.listToTop_arrow,
      fun v => ?_, fun a => C'.mark_spec (e j) a⟩
    change (C'.toTop.onVertex v).comp (((C'.step _).onVertex v).comp ((C'.into _).onVertex v)) =
      (C'.listToTop.onVertex v).comp (L'.incl.onVertex v)
    rw [C'.into_step]
    exact C'.comm_A v
  have sg_congr : ∀ {t1 t2 : TupleOver K S W hμ A} {ι : Type u} {f f' : t1.idx ≃ ι}
      {g g' : t2.idx ≃ ι}, SameGaloisType t1 t2 f g → f = f' → g = g' →
      SameGaloisType t1 t2 f' g' := by
    intro _ _ _ _ _ _ _ h hf hg
    subst hf
    subst hg
    exact h
  have tr_eq : ∀ {t1 t2 : TupleOver K S W hμ A} {ι ι' : Type u} {e1 : t1.idx ≃ ι}
      {e2 : t2.idx ≃ ι}, SameGaloisType t1 t2 e1 e2 → ∀ g : ι ≃ ι',
      SameGaloisType t1 t2 (e1.trans g) (e2.trans g) := by
    rintro _ _ _ _ _ _ ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ g
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (g.symm i)⟩
  -- the next marks have the same type over `A` (transitivity, aec.tex 3058)
  have T1 : SameGaloisType q'r (L.one j) (ei j).symm (Equiv.refl _) :=
    infra_79s_trans_at hW hap (r1 := L'.one (e j)) rfl le_rfl le_rfl
      (sg_congr (tr_eq M2 (ei j).symm) (Equiv.refl_trans _) (Equiv.refl_trans _))
      (sg_congr (tr_eq (hone j).symm (ei j).symm) (Equiv.refl_trans _) (Equiv.self_trans_symm _))
  have T2 : SameGaloisType q'r qr (ei j).symm (Equiv.refl _) :=
    infra_79s_trans_at hW hap (r1 := L.one j) rfl le_rfl le_rfl T1 M1
  obtain ⟨N₁, h, kk, kk', hh, hkk, hkk', H1, H2, H3⟩ := Hs (C.into (j : WithTop L.δ))
    (C'.into ((e j : L'.δ) : WithTop L'.δ)) g g' (C.into_arrow _) (C'.into_arrow _)
    hG.arr_perm hG'.arr_perm hcomm q q' rfl rfl hidx (C.free j) (C'.free (e j)) (ei j).symm T2
  have KK : ∀ y, kk.mapOcc ((C.step (le_top : (j : WithTop L.δ) ≤ ⊤)).mapOcc y) =
      h.mapOcc (g.mapOcc y) := fun y => congrArg (fun F => SystemArrow.mapOcc F y) H1
  have KK' : ∀ y, kk'.mapOcc ((C'.step (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤)).mapOcc y) =
      h.mapOcc (g'.mapOcc y) := fun y => congrArg (fun F => SystemArrow.mapOcc F y) H2
  let G₁ := SystemArrow.comp (C.step (le_top : k ≤ ⊤)) kk
  let G₁' := SystemArrow.comp (C'.step (le_top : e.withTopCongr k ≤ ⊤)) kk'
  refine ⟨((N₁, infra713sWuPack G₁, infra713sWuPack G₁'), infra713sWuPack h),
    ⟨Infra713sWuIsArr.of_arrow G₁ (W.comp _ _ (C.step_arrow _) hkk),
      Infra713sWuIsArr.of_arrow G₁' (W.comp _ _ (C'.step_arrow _) hkk'), fun o => ?_,
      fun m hm a => ?_⟩, Infra713sWuIsArr.of_arrow h hh, fun hjk => ⟨fun o => ?_, fun o => ?_⟩⟩
  · dsimp only
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    change kk.mapOcc ((C.step _).mapOcc ((C.into k).mapOcc o)) =
      kk'.mapOcc ((C'.step _).mapOcc ((C'.into _).mapOcc o))
    rw [infra_713s_wu_into_mapOcc, infra_713s_wu_into_mapOcc,
      ← infra_713s_wu_into_mapOcc C (le_top : (j : WithTop L.δ) ≤ ⊤),
      ← infra_713s_wu_into_mapOcc C' (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤), KK, KK']
    exact congrArg (fun F => SystemArrow.mapOcc h (SystemArrow.mapOcc F o)) hcomm
  · dsimp only
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    have hle : (m : WithTop L.δ) ≤ j := by
      by_contra hc
      exact hβ.2 (lt_of_not_ge hc) hm
    have inner : kk.mapOcc (C.mark m ⊤ (WithTop.coe_lt_top m) a) =
        kk'.mapOcc (C'.mark (e m) ⊤ (WithTop.coe_lt_top (e m)) (ei m a)) := by
      rcases hle.lt_or_eq with hlt | heq
      · have := hmk m hlt a
        rw [hG.arr_apply, hG'.arr_apply] at this
        refine (congrArg kk.mapOcc (C.mark_step m hlt (le_top : (j : WithTop L.δ) ≤ ⊤)
          a).symm).trans
          ((KK _).trans ((congrArg h.mapOcc (infra_713s_wu_occ_inj this)).trans ?_))
        refine (KK' _).symm.trans (congrArg kk'.mapOcc ?_)
        exact C'.mark_step (e m) (e.withTopCongr.strictMono hlt)
          (le_top : ((e j : L'.δ) : WithTop L'.δ) ≤ ⊤) (ei m a)
      · have hj : m = j := WithTop.coe_injective heq
        subst hj
        exact H3 a
    exact (congrArg kk.mapOcc (C.mark_step m hm (le_top : k ≤ ⊤) a)).trans (inner.trans
      (congrArg kk'.mapOcc (C'.mark_step (e m) (e.withTopCongr.strictMono hm)
        (le_top : e.withTopCongr k ≤ ⊤) (ei m a))).symm)
  · dsimp only
    rw [infra_713s_wuPack_apply, hG.arr_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    exact (congrArg kk.mapOcc (infra_713s_wu_step_mapOcc C hjk (le_top : k ≤ ⊤) o)).trans (KK o)
  · dsimp only
    rw [infra_713s_wuPack_apply, hG'.arr_apply, infra_713s_wuPack_apply]
    refine congrArg (Sigma.mk N₁) ?_
    exact (congrArg kk'.mapOcc (infra_713s_wu_step_mapOcc C' (e.withTopCongr.monotone hjk)
      (le_top : e.withTopCongr k ≤ ⊤) o)).trans (KK' o)

/-- **Trivial successor step, packed (any scheme).** Empty entry and onto steps: keep the
state ("Retain the old common object throughout", aec.tex 3058). -/
theorem infra_713s_wu_trivial_R (β k : WithTop L.δ) (hβ : β ⋖ k) (s : infra713sWuState W μ hμ)
    (hs : infra713sWuOK C C' e ei β s) (hT : infra713sWuTriv C C' e β) :
    ∃ R, infra713sWuSuccSpec C C' e ei β k s R ∧ R.1.1 = s.1 ∧ R.2 = id := by
  obtain ⟨hG, hG', hA, hmk⟩ := hs
  obtain ⟨ψ, hψ, hψ1, -⟩ := infra_713s_wu_step_inverse C hβ.le fun v => (hT.2 k hβ v).1
  obtain ⟨ψ', hψ', hψ1', -⟩ := infra_713s_wu_step_inverse C' (e.withTopCongr.monotone hβ.le)
    fun v => (hT.2 k hβ v).2
  refine ⟨((s.1, s.2.1 ∘ infra713sWuPack ψ, s.2.2 ∘ infra713sWuPack ψ'), id),
    ⟨⟨(Infra713sWuIsArr.of_arrow ψ hψ).comp hG, (Infra713sWuIsArr.of_arrow ψ' hψ').comp hG',
      fun o => ?_, fun m hm a => ?_⟩, Infra713sWuIsArr.id _, fun h => ⟨fun o => ?_, fun o => ?_⟩⟩,
    rfl, rfl⟩
  · change s.2.1 (infra713sWuPack ψ ⟨_, _⟩) = s.2.2 (infra713sWuPack ψ' ⟨_, _⟩)
    rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, ← infra_713s_wu_into_mapOcc C hβ.le,
      ← infra_713s_wu_into_mapOcc C' (e.withTopCongr.monotone hβ.le), hψ1, hψ1']
    exact hA o
  · have hle : (m : WithTop L.δ) ≤ β := le_of_not_gt fun h => hβ.2 h hm
    rcases hle.lt_or_eq with hlt | heq
    · change s.2.1 (infra713sWuPack ψ ⟨_, _⟩) = s.2.2 (infra713sWuPack ψ' ⟨_, _⟩)
      rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, ← C.mark_step m hlt hβ.le,
        ← C'.mark_step (e m) (e.withTopCongr.strictMono hlt) (e.withTopCongr.monotone hβ.le),
        hψ1, hψ1']
      exact hmk m hlt a
    · exact ((hT.1 m heq.symm).false a).elim
  · change s.2.1 (infra713sWuPack ψ ⟨_, _⟩) = s.2.1 ⟨_, o⟩
    rw [infra_713s_wuPack_apply, hψ1]
  · change s.2.2 (infra713sWuPack ψ' ⟨_, _⟩) = s.2.2 ⟨_, o⟩
    rw [infra_713s_wuPack_apply, hψ1']

/-- **The base state (any scheme).** `M_0 = A` on both chains: the inverse inclusions. -/
theorem infra_713s_wu_base_R (k : WithTop L.δ) (hk : IsMin k) :
    ∃ s, infra713sWuOK C C' e ei k s := by
  have hk' : ∀ j, k ≤ j := fun j => (le_total k j).elim id (fun h => hk h)
  have hE : ∀ j, e.withTopCongr k ≤ j := fun j => by
    obtain ⟨i, rfl⟩ := e.withTopCongr.surjective j
    exact e.withTopCongr.monotone (hk' i)
  obtain ⟨r, hr, hr1, -⟩ := infra_713s_wu_into_inverse C k hk'
  obtain ⟨r', hr', hr1', -⟩ := infra_713s_wu_into_inverse C' _ hE
  refine ⟨(A, infra713sWuPack r, infra713sWuPack r'), Infra713sWuIsArr.of_arrow r hr,
    Infra713sWuIsArr.of_arrow r' hr', fun o => ?_, fun m hm => absurd hm (not_lt.2 (hk' _))⟩
  change infra713sWuPack r ⟨_, _⟩ = infra713sWuPack r' ⟨_, _⟩
  rw [infra_713s_wuPack_apply, infra_713s_wuPack_apply, hr1, hr1']

/-- **Validity at a limit (any scheme).** -/
theorem infra_713s_wu_limit_finish (k : WithTop L.δ) (hs : ∀ i, ¬ i ⋖ k) (hne : ∃ i, i < k)
    (cf : Set.Iio k → infra713sWuState W μ hμ)
    (hok : ∀ i : Set.Iio k, infra713sWuOK C C' e ei i.val (cf i))
    (R : infra713sWuState W μ hμ)
    (l : Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (HG : Infra713sWuIsArr (C.stage k) R.1 R.2.1)
    (HG' : Infra713sWuIsArr (C'.stage (e.withTopCongr k)) R.1 R.2.2)
    (H1 : ∀ i o, R.2.1 ⟨C.stage k, (C.step (le_of_lt i.property)).mapOcc o⟩ =
      l i ((cf i).2.1 ⟨C.stage i.val, o⟩))
    (H2 : ∀ i o, R.2.2 ⟨C'.stage (e.withTopCongr k),
        (C'.step (e.withTopCongr.monotone (le_of_lt i.property))).mapOcc o⟩ =
      l i ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.val), o⟩)) :
    infra713sWuOK C C' e ei k R := by
  obtain ⟨i0, hi0⟩ := hne
  refine ⟨HG, HG', fun o => ?_, fun m hmk a => ?_⟩
  · rw [← infra_713s_wu_into_mapOcc C (le_of_lt hi0),
      ← infra_713s_wu_into_mapOcc C' (e.withTopCongr.monotone (le_of_lt hi0))]
    exact (H1 ⟨i0, hi0⟩ _).trans ((congrArg (l ⟨i0, hi0⟩) ((hok ⟨i0, hi0⟩).2.2.1 o)).trans
      (H2 ⟨i0, hi0⟩ _).symm)
  · have : ∃ i, (m : WithTop L.δ) < i ∧ i < k := by
      by_contra hc
      push Not at hc
      exact hs m ⟨hmk, fun i h1 h2 => absurd (hc i h1) (not_le.2 h2)⟩
    obtain ⟨i, hmi, hik⟩ := this
    rw [← C.mark_step m hmi (le_of_lt hik),
      ← C'.mark_step (e m) (e.withTopCongr.strictMono hmi) (e.withTopCongr.monotone (le_of_lt hik))]
    exact (H1 ⟨i, hik⟩ _).trans ((congrArg (l ⟨i, hik⟩) ((hok ⟨i, hik⟩).2.2.2 m hmi a)).trans
      (H2 ⟨i, hik⟩ _).symm)

/-- **7.12(2) limit, cofinal union (any scheme).** At a limit with a cofinal set of at most `μ`
earlier indices, the coherent union of the common objects (`infra_713s_wu_limit`, aec.tex 3058
"At limits, coherent unions give the required arrows") is the next state. -/
theorem infra_713s_wu_cof_R (hW : IsWorkingPackage W) (k : WithTop L.δ)
    (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (H : infra713sWuLimHyp C C' e ei k cf mf)
    (HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d) :
    ∃ R, infra713sWuLimSpec C C' e ei k cf mf R := by
  obtain ⟨hs, hne, hok, hn, hnid, hntr, hnG, hnG'⟩ := H
  let n : ∀ i j : Set.Iio k, i ≤ j →
      SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ (cf j).1) :=
    fun i j h => (hn i j h).arr
  have hnapp : ∀ i j (h : i ≤ j) o, mf i j ⟨(cf i).1, o⟩ = ⟨(cf j).1, (n i j h).mapOcc o⟩ :=
    fun i j h o => (hn i j h).arr_apply o
  have hid : ∀ i, n i i le_rfl = SystemArrow.refl _ := fun i =>
    infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj ((hnapp i i le_rfl o).symm.trans (hnid
      i o))
  have hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      SystemArrow.comp (n i j hij) (n j l hjl) = n i l (hij.trans hjl) :=
    fun i j l hij hjl => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hntr i j l hij hjl o
      rw [hnapp i l (hij.trans hjl), hnapp i j hij, hnapp j l hjl] at this
      exact this.symm)
  let G : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C.stage i)) (W.asSystem hμ (cf i).1) :=
    fun i => (hok i).1.arr
  let G' : ∀ i : Set.Iio k,
      SystemArrow K S (W.asSystem hμ (C'.stage (e.withTopCongr i))) (W.asSystem hμ (cf i).1) :=
    fun i => (hok i).2.1.arr
  have hnGa : ∀ i j (h : i ≤ j), SystemArrow.comp (G i) (n i j h) =
      SystemArrow.comp (C.step (show i.val ≤ j.val from h)) (G j) :=
    fun i j h => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hnG i j h o
      rw [(hok i).1.arr_apply, hnapp i j h, (hok j).1.arr_apply] at this
      exact this)
  have hnGa' : ∀ i j (h : i ≤ j), SystemArrow.comp (G' i) (n i j h) =
      SystemArrow.comp (C'.step (e.withTopCongr.monotone (show i.val ≤ j.val from h))) (G' j) :=
    fun i j h => infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hnG' i j h o
      rw [(hok i).2.1.arr_apply, hnapp i j h, (hok j).2.1.arr_apply] at this
      exact this)
  obtain ⟨U, l, Gk, Gk', hl, hGk, hGk', hlc, hGkc, hGkc'⟩ := infra_713s_wu_limit hW C C'
    e.withTopCongr k hs hne HC (fun i => (cf i).1) n (fun i j h => (hn i j h).arr_perm) hid hcomp
    G G' (fun i => (hok i).1.arr_perm) (fun i => (hok i).2.1.arr_perm) hnGa hnGa'
  have H1 : ∀ i o, infra713sWuPack Gk ⟨C.stage k, (C.step (le_of_lt i.property)).mapOcc o⟩ =
      infra713sWuPack (l i) ((cf i).2.1 ⟨C.stage i.val, o⟩) := fun i o => by
    rw [infra_713s_wuPack_apply, (hok i).1.arr_apply, infra_713s_wuPack_apply]
    exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hGkc i))
  have H2 : ∀ i o, infra713sWuPack Gk' ⟨C'.stage (e.withTopCongr k),
      (C'.step (e.withTopCongr.monotone (le_of_lt i.property))).mapOcc o⟩ =
      infra713sWuPack (l i) ((cf i).2.2 ⟨C'.stage (e.withTopCongr i.val), o⟩) := fun i o => by
    rw [infra_713s_wuPack_apply, (hok i).2.1.arr_apply, infra_713s_wuPack_apply]
    exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hGkc' i))
  refine ⟨((U, infra713sWuPack Gk, infra713sWuPack Gk'), fun i => infra713sWuPack (l i)),
    infra_713s_wu_limit_finish C C' e ei k hs hne cf hok _ _
      (Infra713sWuIsArr.of_arrow Gk hGk) (Infra713sWuIsArr.of_arrow Gk' hGk') H1 H2,
    fun i => Infra713sWuIsArr.of_arrow (l i) (hl i), fun i j h o => ?_, H1, H2⟩
  change infra713sWuPack (l j) (mf i j ⟨(cf i).1, o⟩) = infra713sWuPack (l i) ⟨(cf i).1, o⟩
  rw [hnapp i j h, infra_713s_wuPack_apply, infra_713s_wuPack_apply]
  exact congrArg (Sigma.mk U) (congrArg (fun F => SystemArrow.mapOcc F o) (hlc i j h))

/-- One side of the stable limit: the function on `M_κ` is the one on `M_{φ b}` after the
inverse of the onto step `φ b → κ`. -/
theorem infra_713s_wu_stable_side {A₀ : W.Object μ hμ} {L₀ : TupleList W hμ A₀}
    [LinearOrder L₀.δ] (D : General.TiedListWitnessingChain L₀) (κ : WithTop L₀.δ)
    {ι : Type u} [LinearOrder ι] (φ : ι → WithTop L₀.δ) (hφm : Monotone φ) (hφ : ∀ i, φ i < κ)
    (b : ι) (Nb : W.Object μ hμ) (G : ι → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (n : ι → ι → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (hGb : Infra713sWuIsArr (D.stage (φ b)) Nb (G b))
    (hnb : ∀ i, b ≤ i → ∀ w : infra713sWuU W μ hμ, w.1 = Nb → n b i w = w)
    (hsb : ∀ i (h : b ≤ i) v, Function.Surjective ((D.step (hφm h)).onVertex v))
    (hsk : ∀ v, Function.Surjective ((D.step (le_of_lt (hφ b))).onVertex v))
    (hnG : ∀ i j (h : i ≤ j) o, n i j (G i ⟨D.stage (φ i), o⟩) =
      G j ⟨D.stage (φ j), (D.step (hφm h)).mapOcc o⟩) :
    ∃ Gk, Infra713sWuIsArr (D.stage κ) Nb Gk ∧
      ∀ i o, Gk ⟨D.stage κ, (D.step (le_of_lt (hφ i))).mapOcc o⟩ =
        (if i ≤ b then n i b else id) (G i ⟨D.stage (φ i), o⟩) := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := infra_713s_wu_step_inverse D (le_of_lt (hφ b)) hsk
  refine ⟨G b ∘ infra713sWuPack ψ, (Infra713sWuIsArr.of_arrow ψ hψ).comp hGb, fun i o => ?_⟩
  change G b (infra713sWuPack ψ ⟨_, _⟩) = _
  by_cases hib : i ≤ b
  · rw [ite_eq_left hib, hnG i b hib o, ← infra_713s_wu_step_mapOcc D (hφm hib) (le_of_lt (hφ b)),
      infra_713s_wuPack_apply, hψ1]
  · have hbi : b ≤ i := le_of_lt (lt_of_not_ge hib)
    rw [ite_eq_right hib]
    obtain ⟨v, y⟩ := o
    obtain ⟨x, rfl⟩ := hsb i hbi v y
    have hx : (⟨v, (D.step (hφm hbi)).onVertex v x⟩ : Occurrence K S (W.asSystem hμ (D.stage (φ
      i))))
        = (D.step (hφm hbi)).mapOcc ⟨v, x⟩ := rfl
    rw [hx, infra_713s_wu_step_mapOcc, infra_713s_wuPack_apply, hψ1, ← hnG b i hbi ⟨v, x⟩]
    refine (hnb i hbi _ ?_).symm
    rw [hGb.arr_apply]

/-- **7.12(2) limit, stable case (any scheme).** The system is constant from `b` on: keep
`N_b` ("Retain the old common object throughout", aec.tex 3058). -/
theorem infra_713s_wu_stable_R (k : WithTop L.δ) (cf : Set.Iio k → infra713sWuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ)
    (H : infra713sWuLimHyp C C' e ei k cf mf) (b : Set.Iio k)
    (HS : infra713sWuStableAt C C' e k cf mf b) :
    ∃ R, infra713sWuLimSpec C C' e ei k cf mf R ∧ R.1.1 = (cf b).1 ∧
      (∀ i, b ≤ i → ∀ w : infra713sWuU W μ hμ, w.1 = (cf i).1 → R.2 i w = w) ∧
      (∀ i, i ≤ b → ∀ w, R.2 i w = mf i b w) := by
  classical
  obtain ⟨hs, hne, hok, hn, hnid, hntr, hnG, hnG'⟩ := H
  obtain ⟨hNb, hnb, hsb, hsb'⟩ := HS
  let E := e.withTopCongr
  have hs' : ∀ i, ¬ i ⋖ E k := fun i hi => by
    have h1 : E (E.symm i) ⋖ E k := by rw [E.apply_symm_apply]; exact hi
    exact hs _ ((apply_covBy_apply_iff E).1 h1)
  have hsk := infra_713s_wu_surj_limit C k hs b.val b.property (fun i h hi v => hsb ⟨i, hi⟩ h v)
  have hsk' := infra_713s_wu_surj_limit C' (E k) hs' (E b.val) (E.strictMono b.property)
    (fun i' h hi' v => by
      obtain ⟨i, rfl⟩ := E.surjective i'
      exact hsb' ⟨i, E.lt_iff_lt.1 hi'⟩ (E.le_iff_le.1 h) v)
  obtain ⟨Gk, HG, H1⟩ := infra_713s_wu_stable_side C k (fun i : Set.Iio k => i.val)
    (fun _ _ h => h) (fun i => i.property) b (cf b).1 (fun i => (cf i).2.1) mf (hok b).1 hnb hsb hsk
    hnG
  obtain ⟨Gk', HG', H2⟩ := infra_713s_wu_stable_side C' (E k) (fun i : Set.Iio k => E i.val)
    (fun _ _ h => E.monotone h) (fun i => E.strictMono i.property) b (cf b).1
      (fun i => (cf i).2.2) mf
    (hok b).2.1 hnb hsb' hsk' hnG'
  have hnapp : ∀ i j (h : i ≤ j) o, mf i j ⟨(cf i).1, o⟩ = ⟨(cf j).1, (hn i j h).arr.mapOcc o⟩ :=
    fun i j h o => (hn i j h).arr_apply o
  -- transitions from `i ≥ b` are the identity on their source
  have hid : ∀ i j, b ≤ i → i ≤ j → ∀ w : infra713sWuU W μ hμ, w.1 = (cf i).1 → mf i j w = w := by
    intro i j hbi hij w hw
    obtain ⟨X, o⟩ := w
    dsimp only at hw
    rw [hNb i hbi] at hw
    subst hw
    have h1 := hntr b i j hbi hij o
    rw [hnb i hbi ⟨(cf b).1, o⟩ rfl, hnb j (hbi.trans hij) ⟨(cf b).1, o⟩ rfl] at h1
    exact h1.symm
  let Rl : Set.Iio k → infra713sWuU W μ hμ → infra713sWuU W μ hμ :=
    fun i => if i ≤ b then mf i b else id
  refine ⟨(((cf b).1, Gk, Gk'), Rl), ⟨infra_713s_wu_limit_finish C C' e ei k hs hne cf hok _ Rl
    HG HG' H1 H2, fun i => ?_, fun i j hij o => ?_, H1, H2⟩, rfl, fun i hbi w hw => ?_,
    fun i hib w => by simp only [Rl, ite_eq_left hib]⟩
  · by_cases hib : i ≤ b
    · simp only [Rl, ite_eq_left hib]
      exact hn i b hib
    · simp only [Rl, ite_eq_right hib]
      rw [hNb i (le_of_lt (lt_of_not_ge hib))]
      exact Infra713sWuIsArr.id _
  · by_cases hjb : j ≤ b
    · simp only [Rl, ite_eq_left hjb, ite_eq_left (hij.trans hjb)]
      exact (hntr i j b hij hjb o).symm
    · simp only [Rl, ite_eq_right hjb]
      by_cases hib : i ≤ b
      · simp only [ite_eq_left hib, id]
        have hbj : b ≤ j := le_of_lt (lt_of_not_ge hjb)
        rw [hntr i b j hib hbj o, hnapp i b hib o]
        exact hnb j hbj _ rfl
      · simp only [ite_eq_right hib, id]
        exact hid i j (le_of_lt (lt_of_not_ge hib)) hij _ rfl
  · by_cases hib : i ≤ b
    · obtain rfl := le_antisymm hib hbi
      simp only [Rl, ite_eq_left hib]
      obtain ⟨X, o⟩ := w
      dsimp only at hw
      subst hw
      exact hnid i o
    · simp only [Rl, ite_eq_right hib, id]

/-- **Few nontrivial indices (any scheme).** -/
theorem infra_713s_wu_nontriv_card (hsz : #(Σ i, L.indexAt i) < μ) :
    #{β : WithTop L.δ // ¬ infra713sWuTriv C C' e β} ≤ μ := by
  classical
  have hμ0 := W.eligible_infinite μ hμ
  have := S.vertexFinite
  let S1 : Set (WithTop L.δ) := {β | ∃ j : L.δ, β = ↑j ∧ Nonempty (L.indexAt j)}
  let S2 : Set (WithTop L.δ) := ⋃ v, {β | ∃ k, ∃ h : β ⋖ k,
    ¬ Function.Surjective ((C.step h.le).onVertex v)}
  let S3 : Set (WithTop L.δ) := ⋃ v, {β | ∃ k, ∃ h : β ⋖ k,
    ¬ Function.Surjective ((C'.step (e.withTopCongr.monotone h.le)).onVertex v)}
  have hsub : {β : WithTop L.δ | ¬ infra713sWuTriv C C' e β} ⊆ S1 ∪ S2 ∪ S3 := by
    intro β hβ
    by_contra hc
    apply hβ
    refine ⟨fun j hj => ?_, fun k h v => ⟨fun x => ?_, fun x => ?_⟩⟩
    · by_contra hne
      exact hc (Or.inl (Or.inl ⟨j, hj, not_isEmpty_iff.1 hne⟩))
    · by_contra hx
      exact hc (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, k, h, fun hs => hx (hs x)⟩)))
    · by_contra hx
      exact hc (Or.inr (Set.mem_iUnion.2 ⟨v, k, h, fun hs => hx (hs x)⟩))
  have h1 : #S1 ≤ μ := by
    refine (Cardinal.mk_le_of_injective (f := fun b : S1 =>
      (⟨b.property.choose, Classical.choice b.property.choose_spec.2⟩ :
        Σ i, L.indexAt i)) ?_).trans hsz.le
    intro b1 b2 h
    have := congrArg Sigma.fst h
    exact Subtype.ext
      (b1.property.choose_spec.1.trans ((congrArg _ this).trans b2.property.choose_spec.1.symm))
  have hV : #S.Vertex ≤ μ := (Cardinal.mk_lt_aleph0 S.Vertex).le.trans hμ0
  have hUn : ∀ f : S.Vertex → Set (WithTop L.δ), (∀ v, #(f v) ≤ μ) → #(⋃ v, f v) ≤ μ := by
    intro f hf
    calc #(⋃ v, f v) ≤ Cardinal.sum (fun v => #(f v)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : S.Vertex => μ) := Cardinal.sum_le_sum _ _ hf
      _ = #S.Vertex * μ := Cardinal.sum_const' _ _
      _ ≤ μ * μ := mul_le_mul_left hV μ
      _ = μ := Cardinal.mul_eq_self hμ0
  have h2 : #S2 ≤ μ := hUn _ fun v => infra_713s_wu_nonsurj_card C v
  have h3 : #S3 ≤ μ := hUn _ fun v => by
    refine (Cardinal.mk_le_of_injective (f := fun b =>
      (⟨e.withTopCongr b.val, e.withTopCongr b.property.choose,
        (apply_covBy_apply_iff e.withTopCongr).2 b.property.choose_spec.choose,
        b.property.choose_spec.choose_spec⟩ : {β' : WithTop L'.δ // ∃ k, ∃ h : β' ⋖ k,
          ¬ Function.Surjective ((C'.step h.le).onVertex v)})) ?_).trans
      (infra_713s_wu_nonsurj_card C' v)
    intro b1 b2 h
    exact Subtype.ext (e.withTopCongr.injective (congrArg Subtype.val h))
  calc #{β : WithTop L.δ // ¬ infra713sWuTriv C C' e β}
      ≤ #(S1 ∪ S2 ∪ S3 : Set (WithTop L.δ)) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(S1 ∪ S2 : Set (WithTop L.δ)) + #S3 := Cardinal.mk_union_le _ _
    _ ≤ (#S1 + #S2) + #S3 := by gcongr; exact Cardinal.mk_union_le _ _
    _ ≤ μ := Cardinal.add_le_of_le hμ0 (Cardinal.add_le_of_le hμ0 h1 h2) h3

end Chain

end
end AEC
