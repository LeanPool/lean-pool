/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Chain
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2FreeExt

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:66-73
- step: At a successor step, split every current p_η over a model extending A_i.
- excerpt: At a successor step, split every current $ p_{η}$ over a model extending $ A_{i}.$ There
  are at most \(λ_{0}\) such models. Successive amalgamation over $ A_{i},$ followed by unions,
  puts all of them into one next base $ A_{i+1}$ of size \(λ_{0}.\) Freely extend each of the two
  split types to that base. Their restrictions to the splitting model are different, so they remain
  different, and Lemma 10.1 keeps them nonalgebraic.
- note: since λ₀ has countable cofinality the tree is taken of height ω with λ₀-fold branching
  (λ₀^ℵ₀ > λ₀ branches, the same count as 2^ε > λ₀): each node is split λ₀ times along one
  continuous chain of length λ₀ (`infra_10_2_chain`), every successor stage splitting the current
  spine of one node over a model extending the current base (no type is minimal), the other spines
  freely extended (`infra_10_2_free_ext`); the λ₀ split-off types of a node are pairwise different,
  being different from the spine at their first splitting stage.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace Level102

variable {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}}

/-- The λ₀-type of a valid type on the fixed carrier. -/
noncomputable def lam {sA : K.τ.Structure (TCar lam0)} (t : TType K lam0) (hv : t.Valid sA) :
    LamType K lam0 (TM K sA) :=
  ⟨TM K t.s, Classical.choose hv.2.1, t.c, hv.1, (Classical.choose_spec hv.2.1).2,
    Cardinal.mk_ord_toType lam0, fun y => by
      rw [show (Classical.choose hv.2.1) y = t.g y from
        congrFun (Classical.choose_spec hv.2.1).1 y]
      exact hv.2.2 y⟩

theorem lam_g {sA : K.τ.Structure (TCar lam0)} (t : TType K lam0) (hv : t.Valid sA) (x) :
    (lam t hv).g x = t.g x := congrFun (Classical.choose_spec hv.2.1).1 x

theorem carrier_iso (B : Model K.τ) (hB : K.Mem B) (hBc : Model.card B = lam0) :
    ∃ s : K.τ.Structure (TCar lam0), K.Mem (TM K s) ∧
      Nonempty (B.carrier ≃[K.τ] (TM K s).carrier) := by
  let φ : B.carrier ≃ TCar lam0 :=
    Classical.choice (Cardinal.eq.1 (hBc.trans (Cardinal.mk_ord_toType lam0).symm))
  exact ⟨φ.inducedStructure, K.iso_closed ⟨φ.inducedStructureEquiv⟩ hB, ⟨φ.inducedStructureEquiv⟩⟩

/-- Rebase a type along an isomorphism of bases. -/
noncomputable def rebase {B B' : Model K.τ} (ψ : B.carrier ≃[K.τ] B'.carrier) (hB' : K.Mem B')
    (q : LamType K lam0 B) : LamType K lam0 B' :=
  ⟨q.N, q.g.comp ψ.symm.toEmbedding, q.c, q.mem,
    K.strong_trans _ _ (strong_of_equiv K ψ.symm hB') q.strong, q.card, fun _y => q.out _⟩

theorem rebase_g {B B' : Model K.τ} (ψ : B.carrier ≃[K.τ] B'.carrier) (hB' : K.Mem B')
    (q : LamType K lam0 B) (x : B.carrier) : (rebase ψ hB' q).g (ψ x) = q.g x := by
  change q.g (ψ.symm (ψ x)) = q.g x
  rw [ψ.symm_apply_apply]

/-- A λ₀-type over a carrier model, moved onto the fixed carrier. -/
theorem to_carrier {sA : K.τ.Structure (TCar lam0)}
    (r : LamType K lam0 (TM K sA)) :
    ∃ (t : TType K lam0) (hv : t.Valid sA) (φ : Language.Embedding K.τ r.N.carrier (TM K
      t.s).carrier),
      K.Strong φ ∧ (∀ x, φ (r.g x) = t.g x) ∧ φ r.c = t.c ∧ LamType.Same r (lam t hv) := by
  obtain ⟨s, hs, ⟨φ⟩⟩ := carrier_iso r.N r.mem r.card
  let t : TType K lam0 := ⟨s, φ ∘ r.g, φ r.c⟩
  have hv : t.Valid sA := ⟨hs, ⟨φ.toEmbedding.comp r.g, rfl, K.transport_strong _ φ r.strong⟩,
    fun y h => r.out y (φ.injective h)⟩
  refine ⟨t, hv, φ.toEmbedding, strong_of_equiv K φ r.mem, fun x => rfl, rfl, ?_⟩
  exact LamType.WExt.toExtends ⟨φ.toEmbedding, strong_of_equiv K φ r.mem,
    fun x => (lam_g t hv x).symm, rfl⟩

end Level102

private theorem splittingStages {lam0 : Cardinal.{u}} (hinf : ℵ₀ ≤ lam0)
    {Λ : Type u} [Nonempty Λ] (hΛ : #Λ ≤ lam0) :
    ∃ stage : Λ × TCar lam0 → Ordinal.{u}, Function.Injective stage ∧
      (∀ x, stage x < lam0.ord) ∧ ∃ label : Ordinal.{u} → Λ, ∀ x, label (stage x) = x.1 := by
  classical
  have hcardI : #(Λ × TCar lam0) ≤ #(TCar lam0) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    calc #Λ * lam0 ≤ lam0 * lam0 := by gcongr
      _ = lam0 := Cardinal.mul_eq_self hinf
  obtain ⟨ι0⟩ := Cardinal.le_def _ _ |>.1 hcardI
  let stage : Λ × TCar lam0 → Ordinal.{u} := fun x => Ordinal.typein (α := TCar lam0) (· < ·) (ι0 x)
  have hstage : ∀ x, stage x < lam0.ord := fun x => Ordinal.typein_lt_self _
  have hstinj : Function.Injective stage := fun x y h => ι0.injective (Ordinal.typein_inj _ |>.1 h)
  let ηj : Ordinal.{u} → Λ := fun j =>
    if h : ∃ x, stage x = j then (Classical.choose h).1 else Classical.arbitrary Λ
  have hηj : ∀ x, ηj (stage x) = x.1 := by
    intro x
    have h : ∃ y, stage y = stage x := ⟨x, rfl⟩
    simp only [ηj, dite_eq_left h]
    rw [hstinj (Classical.choose_spec h)]
  exact ⟨stage, hstinj, hstage, ηj, hηj⟩

/-- Successor level of the splitting tree: over one strong λ₀-extension of the base, every node
gets λ₀ pairwise different nonalgebraic extensions, each witnessed from the node. -/
theorem infra_10_2_level (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0)
    (hno : ∀ (A' : Model K.τ) (p' : LamType K lam0 A'), K.Mem A' → Model.card A' = lam0 →
      ¬ p'.Minimal)
    {A : Model K.τ} (hA : K.Mem A) (hAc : Model.card A = lam0) {Λ : Type u} [Nonempty Λ]
    (hΛ : #Λ ≤ lam0) (p : Λ → LamType K lam0 A) :
    ∃ (B : Model K.τ) (e : Language.Embedding K.τ A.carrier B.carrier)
      (q : Λ → TCar lam0 → LamType K lam0 B),
      K.Mem B ∧ K.Strong e ∧ Model.card B = lam0 ∧ (∀ η t, LamType.WExt e (p η) (q η t)) ∧
      ∀ η t t', t ≠ t' → ¬ (q η t).Same (q η t') := by
  classical
  have hinf : aleph0 ≤ lam0 := hL.1.le
  -- the base on the fixed carrier
  obtain ⟨sA0, hsA0, ⟨ψA⟩⟩ := Level102.carrier_iso A hA hAc
  obtain ⟨stage, hstinj, hstage, ηj, hηj⟩ := splittingStages hinf hΛ
  let Good : Ordinal.{u} → TFan K lam0 Λ → TFan K lam0 Λ → (TCar lam0 → TCar lam0) →
      (Λ → TCar lam0 → TCar lam0) → Prop := fun j F F' e m =>
    ∀ (hv : (F.ty (ηj j)).Valid F.sA) (hv' : (F'.ty (ηj j)).Valid F'.sA) (hE : SR K F.sA F'.sA e),
      ∃ off : LamType K lam0 (TM K F'.sA),
        LamType.Extends (Classical.choose hE) (Level102.lam _ hv) off ∧
        ¬ (Level102.lam _ hv').Same off
  -- the initial fan: the given types on the fixed carrier
  have hty0 : ∀ η, ∃ (t : TType K lam0) (hv : t.Valid sA0),
      LamType.Same (Level102.rebase ψA hsA0 (p η)) (Level102.lam t hv) := fun η => by
    obtain ⟨t, hv, -, -, -, -, hS⟩ := Level102.to_carrier (Level102.rebase ψA hsA0 (p η))
    exact ⟨t, hv, hS⟩
  choose t0 hv0 hS0 using hty0
  let F0 : TFan K lam0 Λ := ⟨sA0, t0⟩
  have hF0 : F0.Valid := ⟨hsA0, hv0⟩
  have step : ∀ j, j < lam0.ord → ∀ F : TFan K lam0 Λ, F.Valid →
      ∃ (F' : TFan K lam0 Λ) (e : TCar lam0 → TCar lam0) (m : Λ → TCar lam0 → TCar lam0),
        F'.Valid ∧ F.Map F' e m ∧ Good j F F' e m := by
    intro j _ F hF
    let η := ηj j
    let P := Level102.lam (F.ty η) (hF.2 η)
    have hnm := hno _ P hF.1 (Cardinal.mk_ord_toType lam0)
    unfold LamType.Minimal at hnm
    push Not at hnm
    obtain ⟨B, e', hB, he', hBc, q1, q2, hq1, hq2, hne⟩ := hnm
    obtain ⟨s', hs', ⟨ψ⟩⟩ := Level102.carrier_iso B hB hBc
    let E := ψ.toEmbedding.comp e'
    have hE : K.Strong E := K.transport_strong _ ψ he'
    have hreb : ∀ q, LamType.Extends e' P q → LamType.Extends E P (Level102.rebase ψ hs' q) := by
      rintro q ⟨Q, k1, k2, hQ, hk1, hk2, hcomm, hc⟩
      exact ⟨Q, k1, k2, hQ, hk1, hk2, fun x => by
        rw [hcomm]; exact (congrArg k2 (Level102.rebase_g ψ hs' q (e' x))).symm, hc⟩
    have hne' : ¬ (Level102.rebase ψ hs' q1).Same (Level102.rebase ψ hs' q2) := by
      rintro ⟨Q, k1, k2, hQ, hk1, hk2, hcomm, hc⟩
      refine hne ⟨Q, k1, k2, hQ, hk1, hk2, fun x => ?_, hc⟩
      have := hcomm (ψ x)
      rw [Level102.rebase_g] at this
      exact this.trans (congrArg k2 (Level102.rebase_g ψ hs' q2 x))
    obtain ⟨r1, hr1, hSr1⟩ := (hreb q1 hq1).toWExt hL
    -- every spine gets a witnessed extension; the split spine gets `q₁`
    have hr : ∀ η', ∃ r : LamType K lam0 (TM K s'),
      LamType.WExt E (Level102.lam (F.ty η') (hF.2 η')) r ∧
        (η' = η → r = r1) := by
      intro η'
      by_cases h : η' = η
      · subst h; exact ⟨r1, hr1, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := infra_10_2_free_ext K hL hF.1 hs' (Cardinal.mk_ord_toType lam0)
          (Cardinal.mk_ord_toType lam0) E hE (Level102.lam (F.ty η') (hF.2 η'))
        exact ⟨r, hr, fun h' => absurd h' h⟩
    choose r hrW hrη using hr
    have hc : ∀ η', ∃ (t : TType K lam0) (hv : t.Valid s')
        (φ : Language.Embedding K.τ (r η').N.carrier (TM K t.s).carrier),
        K.Strong φ ∧ (∀ x, φ ((r η').g x) = t.g x) ∧ φ (r η').c = t.c ∧
          LamType.Same (r η') (Level102.lam t hv) := fun η' => Level102.to_carrier (r η')
    choose t hv φ hφ hφg hφc hφS using hc
    choose wm hwm hwmg hwmc using hrW
    refine ⟨⟨s', t⟩, ⇑E, fun η' => ⇑(φ η') ∘ ⇑(wm η'), ⟨hs', hv⟩,
      ⟨⟨E, rfl, hE⟩, fun η' => ⟨⟨(φ η').comp (wm η'), rfl, K.strong_trans _ _ (hwm η') (hφ η')⟩,
        fun x => ?_, ?_⟩⟩, ?_⟩
    · change φ η' (wm η' ((F.ty η').g x)) = (t η').g (E x)
      have h1 := hwmg η' x
      rw [← hφg]
      convert congrArg (φ η') h1 using 3
      exact congrArg (wm η') (Level102.lam_g _ _ x).symm
    · change φ η' (wm η' (F.ty η').c) = (t η').c
      exact (congrArg (φ η') (hwmc η')).trans (hφc η')
    · intro hv1 hv2 hEs
      refine ⟨Level102.rebase ψ hs' q2, LamType.Extends.congr (fun x => ?_) (hreb q2 hq2), ?_⟩
      · exact (congrFun (Classical.choose_spec hEs).1 x).symm
      · intro hS
        apply hne'
        have h1 : (Level102.lam (t η) (hv η)).Same (Level102.rebase ψ hs' q2) := hS
        have h2 : r η = r1 := hrη η rfl
        have h3 := LamType.Same.trans hL (hφS η) h1
        rw [h2] at h3
        exact LamType.Same.trans hL hSr1 h3
  obtain ⟨F, e, m, hFz, hV, hMap, hcoh, hGood⟩ :=
    infra_10_2_chain K hL lam0.ord le_rfl F0 hF0 Good step
  have hδ : lam0.ord ≤ lam0.ord := le_rfl
  let eI : Ordinal.{u} → Ordinal.{u} → TCar lam0 → TCar lam0 := fun i k =>
    if i < k then e i k else id
  have hSR : ∀ i k, i ≤ k → k ≤ lam0.ord → SR K (F i).sA (F k).sA (eI i k) := by
    intro i k hik hk
    rcases hik.lt_or_eq with hlt | rfl
    · simp only [eI, ite_eq_left hlt]; exact (hMap i k hlt hk).1
    · simp only [eI, lt_irrefl, ite_false]; exact Chain102.SR.id (hV i hk).1
  have hcohI : ∀ i k l, i ≤ k → k ≤ l → l ≤ lam0.ord → ∀ x, eI k l (eI i k x) = eI i l x := by
    intro i k l hik hkl hl x
    rcases hik.lt_or_eq with h1 | rfl
    · rcases hkl.lt_or_eq with h2 | rfl
      · simp only [eI, ite_eq_left h1, ite_eq_left h2,
        ite_eq_left (h1.trans h2)]; exact (hcoh i k l h1 h2 hl).1 x
      · simp [eI, h1]
    · simp [eI]
  let Em : ∀ i k, i ≤ k → k ≤ lam0.ord → Language.Embedding K.τ (TM K (F i).sA).carrier
      (TM K (F k).sA).carrier := fun i k h1 h2 => Classical.choose (hSR i k h1 h2)
  have hEm : ∀ i k h1 h2 x, Em i k h1 h2 x = eI i k x := fun i k h1 h2 x =>
    congrFun (Classical.choose_spec (hSR i k h1 h2)).1 x
  have hEms : ∀ i k h1 h2, K.Strong (Em i k h1 h2) := fun i k h1 h2 =>
    (Classical.choose_spec (hSR i k h1 h2)).2
  let L : ∀ i, i ≤ lam0.ord → Λ → LamType K lam0 (TM K (F i).sA) := fun i hi η =>
    Level102.lam ((F i).ty η) ((hV i hi).2 η)
  have hExt : ∀ i k (h1 : i ≤ k) (h2 : k ≤ lam0.ord) η,
      LamType.Extends (Em i k h1 h2) (L i (h1.trans h2) η) (L k h2 η) := by
    intro i k h1 h2 η
    rcases h1.lt_or_eq with hlt | rfl
    · obtain ⟨⟨M, hM, hMs⟩, hmg, hmc⟩ := (hMap i k hlt h2).2 η
      refine LamType.WExt.toExtends ⟨M, hMs, fun x => ?_, ?_⟩
      · change M ((L i (h1.trans h2) η).g x) = (L k h2 η).g (Em i k h1 h2 x)
        rw [show (L i (h1.trans h2) η).g x = ((F i).ty η).g x from Level102.lam_g _ _ x,
          show (L k h2 η).g (Em i k h1 h2 x) = ((F k).ty η).g (Em i k h1 h2 x) from
            Level102.lam_g _ _ _, hEm i k h1 h2]
        refine (congrFun hM _).trans ?_
        simp only [eI, ite_eq_left hlt]; exact hmg x
      · change M ((F i).ty η).c = ((F k).ty η).c
        exact (congrFun hM _).trans hmc
    · refine LamType.WExt.toExtends ⟨Language.Embedding.refl K.τ _,
      K.strong_refl _ ((hV i h2).2 η).1,
        fun x => ?_, rfl⟩
      change (L i (h1.trans h2) η).g x = (L i h2 η).g (Em i i h1 h2 x)
      congr 1
      rw [hEm i i h1 h2]; simp [eI]; rfl
  -- the given types sit over stage 0
  have key0 : ∀ G : TFan K lam0 Λ, G = F0 → ∀ hG : G.Valid,
      ∃ ψ0 : Language.Embedding K.τ A.carrier (TM K G.sA).carrier, K.Strong ψ0 ∧
        ∀ η, LamType.Extends ψ0 (p η) (Level102.lam (G.ty η) (hG.2 η)) := by
    rintro G rfl hG
    refine ⟨ψA.toEmbedding, strong_of_equiv K ψA hA, fun η => ?_⟩
    have h1 : LamType.Extends ψA.toEmbedding (p η) (Level102.rebase ψA hsA0 (p η)) :=
      LamType.WExt.toExtends ⟨Language.Embedding.refl K.τ _, K.strong_refl _ (p η).mem,
        fun x => (Level102.rebase_g ψA hsA0 (p η) x).symm, rfl⟩
    exact LamType.Extends.congr (fun x => rfl) (LamType.Extends.trans hL h1 (hS0 η))
  obtain ⟨ψ0, hψ0, hψ0E⟩ := key0 (F 0) hFz (hV 0 (zero_le : (0 : Ordinal.{u}) ≤ _))
  -- every pair `(η, t)` gives one witnessed extension over the top base
  have hx : ∀ x : Λ × TCar lam0, ∃ q : LamType K lam0 (TM K (F lam0.ord).sA),
      (∀ i (hi : i ≤ stage x), LamType.Extends (Em i lam0.ord (hi.trans (hstage x).le) le_rfl)
        (L i (hi.trans (hstage x).le) x.1) q) ∧
      ∃ off : LamType K lam0 (TM K (F (stage x + 1)).sA),
        LamType.Extends (Em (stage x + 1) lam0.ord (Order.add_one_le_of_lt (hstage x)) le_rfl)
          off q ∧
        ¬ (L (stage x + 1) (Order.add_one_le_of_lt (hstage x)) x.1).Same off := by
    intro x
    set j := stage x with hjdef
    have hj : j < lam0.ord := hstage x
    have hj1 : j + 1 ≤ lam0.ord := Order.add_one_le_of_lt hj
    have hjlt : j < j + 1 := Order.lt_add_one_iff.2 le_rfl
    have hG := hGood j hj
    simp only [Good] at hG
    rw [hηj x] at hG
    obtain ⟨off, hoff1, hoff2⟩ := hG ((hV j hj.le).2 x.1) ((hV (j + 1) hj1).2 x.1)
      (hMap j (j + 1) hjlt hj1).1
    obtain ⟨q, hq⟩ := infra_10_2_free_ext K hL (hV (j + 1) hj1).1 (hV lam0.ord le_rfl).1
      (Cardinal.mk_ord_toType lam0) (Cardinal.mk_ord_toType lam0) (Em (j + 1) lam0.ord hj1 le_rfl)
      (hEms (j + 1) lam0.ord hj1 le_rfl) off
    refine ⟨q, fun i hi => ?_, off, hq.toExtends, hoff2⟩
    have h3 := LamType.Extends.trans hL (LamType.Extends.trans hL (hExt i j hi hj.le x.1) hoff1)
      hq.toExtends
    refine LamType.Extends.congr (fun y => ?_) h3
    change Em (j + 1) lam0.ord hj1 le_rfl (Classical.choose (hMap j (j + 1) hjlt hj1).1
      (Em i j hi hj.le y)) = Em i lam0.ord (hi.trans hj.le) le_rfl y
    rw [hEm (j + 1) lam0.ord hj1 le_rfl, hEm i j hi hj.le,
      hEm i lam0.ord (hi.trans hj.le) le_rfl,
      show (Classical.choose (hMap j (j + 1) hjlt hj1).1) (eI i j y) =
      e j (j + 1) (eI i j y) from congrFun (Classical.choose_spec (hMap j (j + 1) hjlt hj1).1).1 _]
    have hejj : eI j (j + 1) = e j (j + 1) := by funext z; simp [eI, hjlt]
    have c1 := hcohI i j (j + 1) hi hjlt.le hj1 y
    rw [hejj] at c1
    rw [c1]; exact hcohI i (j + 1) lam0.ord (hi.trans hjlt.le) hj1 le_rfl y
  choose qx hqx1 hqx2 using hx
  let eF := (Em 0 lam0.ord (zero_le : (0 : Ordinal.{u}) ≤ _) le_rfl).comp ψ0
  have heF : K.Strong eF := K.strong_trans _ _ hψ0 (hEms 0 lam0.ord (zero_le : (0 : Ordinal.{u})
    ≤ _) le_rfl)
  have hfin : ∀ x : Λ × TCar lam0, ∃ q : LamType K lam0 (TM K (F lam0.ord).sA),
      LamType.WExt eF (p x.1) q ∧ (qx x).Same q := by
    intro x
    have h := LamType.Extends.trans hL (hψ0E x.1) (hqx1 x 0 (zero_le : (0 : Ordinal.{u}) ≤ _))
    exact (LamType.Extends.congr (fun y => rfl) h).toWExt hL
  choose qf hqfW hqfS using hfin
  refine ⟨TM K (F lam0.ord).sA, eF, fun η t => qf (η, t), (hV _ le_rfl).1, heF,
    Cardinal.mk_ord_toType lam0, fun η t => hqfW (η, t), fun η t t' htt hS => ?_⟩
  have hS' : (qx (η, t)).Same (qx (η, t')) :=
    LamType.Same.trans hL (hqfS (η, t)) (LamType.Same.trans hL hS (hqfS (η, t')).symm)
  have hne : stage (η, t) ≠ stage (η, t') := fun h => htt (congrArg Prod.snd (hstinj h))
  have aux : ∀ x y : Λ × TCar lam0, x.1 = y.1 → stage x < stage y → ¬ (qx x).Same (qx y) := by
    rintro ⟨η1, t1⟩ ⟨η2, t2⟩ h12 hlt hS
    simp only at h12
    subst h12
    obtain ⟨off, hoff, hne⟩ := hqx2 (η1, t1)
    have hy := hqx1 (η1, t2) (stage (η1, t1) + 1) (Order.add_one_le_of_lt hlt)
    exact hne (LamType.Same.symm (LamType.same_of_extends hL hoff hy hS))
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux (η, t) (η, t') rfl h hS'
  · exact aux (η, t') (η, t) rfl h hS'.symm

end
end AEC
