/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalTypeDefs
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:77-82
- step: At a limit take the unions of the common bases and, separately on each branch, of its
  coherent witness models.
- excerpt: Along each branch retain a witness model and the same distinguished realization. ... At
  a limit take the unions of the common bases and, separately on each branch, of its coherent
  witness models. The realization is outside every base stage, so it is outside the union base. All
  these unions have size \(λ_{0}\) because the construction has length at most \(λ_{0}.\)
- note: the limit of a countable chain of bases, and for every coherent sequence of witnessed types
  along it, the union of the witness models with the image of the realization.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Composite of a countable chain of embeddings, `A n → A m` for `n ≤ m`. -/
noncomputable def chainMap102 {τ : Tau.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n : ℕ) :
    ∀ {m : ℕ}, n ≤ m → Language.Embedding τ (A n).carrier (A m).carrier :=
  fun h => Nat.leRec (motive := fun m _ => Language.Embedding τ (A n).carrier (A m).carrier)
    (Language.Embedding.refl τ _) (fun k _ f => (e k).comp f) h

theorem chainMap102_self {τ : Tau.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n : ℕ) (h : n ≤ n) (x) :
    chainMap102 A e n h x = x := by
  unfold chainMap102; rw [Nat.leRec_self]; rfl

theorem chainMap102_succ {τ : Tau.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n m : ℕ) (h : n ≤ m)
    (h' : n ≤ m + 1) (x) : chainMap102 A e n h' x = e m (chainMap102 A e n h x) := by
  unfold chainMap102; rw [Nat.leRec_succ _ _ h]; rfl

/-- A cocone of the chain commutes with every composite. -/
theorem chainMap102_cocone {τ : Tau.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) {N : Model τ}
    (g : ∀ n, Language.Embedding τ (A n).carrier N.carrier)
    (hg : ∀ n x, g (n + 1) (e n x) = g n x) (n : ℕ) :
    ∀ m (h : n ≤ m) x, g m (chainMap102 A e n h x) = g n x := by
  intro m h
  induction m, h using Nat.le_induction with
  | base => intro x; rw [chainMap102_self]
  | succ k hk ih => intro x; rw [chainMap102_succ A e n k hk, hg, ih]

theorem chainMap102_trans {τ : Tau.{u}} (A : ℕ → Model τ)
    (e : ∀ n, Language.Embedding τ (A n).carrier (A (n + 1)).carrier) (n m : ℕ) (hnm : n ≤ m) :
    ∀ k (hmk : m ≤ k) (hnk : n ≤ k) x,
      chainMap102 A e n hnk x = chainMap102 A e m hmk (chainMap102 A e n hnm x) := by
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base => intro hnk x; rw [chainMap102_self]
  | succ k hk ih =>
    intro hnk x
    rw [chainMap102_succ A e n k (hnm.trans hk), chainMap102_succ A e m k hk, ih]

/-- The union of a countable strong chain of λ₀-models: a λ₀-model, every stage strong in it,
covered by the stages, with the universal property of Lemma 2.1. -/
theorem chainLimit102 (K : AbstractElementaryClass.{u}) {lam0 : Cardinal.{u}}
    (hinf : aleph0 ≤ lam0) (A : ℕ → Model K.τ)
    (hA : ∀ n, K.Mem (A n)) (hAc : ∀ n, Model.card (A n) = lam0)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier) (he : ∀ n, K.Strong (e n)) :
    ∃ (Aw : Model K.τ) (a : ∀ n, Language.Embedding K.τ (A n).carrier Aw.carrier),
      K.Mem Aw ∧ Model.card Aw = lam0 ∧ (∀ n, K.Strong (a n)) ∧ (∀ n x, a (n + 1) (e n x) = a n x) ∧
      (∀ x, ∃ n y, a n y = x) ∧
      ∀ (N : Model K.τ) (g : ∀ n, Language.Embedding K.τ (A n).carrier N.carrier),
        K.Mem N → (∀ n, K.Strong (g n)) → (∀ n x, g (n + 1) (e n x) = g n x) →
        ∃ f : Language.Embedding K.τ Aw.carrier N.carrier, K.Strong f ∧ ∀ n x,
          f (a n x) = g n x := by
  classical
  have hstr : ∀ n m (h : n ≤ m), K.Strong (chainMap102 A e n h) := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      have : chainMap102 A e n (le_refl n) = Language.Embedding.refl K.τ _ := by
        ext x; exact chainMap102_self A e n _ x
      rw [this]; exact K.strong_refl _ (hA n)
    | succ k hk ih =>
      have : chainMap102 A e n (hk.trans (Nat.le_succ k)) = (e k).comp (chainMap102 A e n hk) := by
        ext x; exact chainMap102_succ A e n k hk _ x
      rw [this]; exact K.strong_trans _ _ ih (he k)
  let S : DirectedSystem K.τ :=
    { ι := ULift.{u} ℕ
      nonempty := ⟨⟨0⟩⟩
      rel := fun i j => i.down ≤ j.down
      refl := fun i => le_refl i.down
      trans := fun h1 h2 => le_trans h1 h2
      directed := fun i j => ⟨⟨max i.down j.down⟩, le_max_left _ _, le_max_right _ _⟩
      obj := fun i => A i.down
      map := fun {i j} h => chainMap102 A e i.down h
      map_refl := fun i => by ext x; exact chainMap102_self A e _ _ x
      map_trans := fun {i j k} hij hjk => by
        ext x; exact chainMap102_trans A e i.down j.down hij k.down hjk _ x }
  obtain ⟨L, hLmem, hLs, hLu⟩ := directLimit_of_countable K S (fun i => hA i.down)
    (fun {i j} h => hstr i.down j.down h) (by simp [Index, S])
  let a : ∀ n, Language.Embedding K.τ (A n).carrier L.obj.carrier := fun n => L.canon ⟨n⟩
  have hsucc : ∀ n x, a (n + 1) (e n x) = a n x := by
    intro n x
    have h := congrArg (fun f => f x) (L.compat (i := ⟨n⟩) (j := ⟨n + 1⟩) (Nat.le_succ n))
    simp only [Language.Embedding.comp_apply] at h
    rw [← h]
    change a (n + 1) (e n x) = a (n + 1) (chainMap102 A e n (Nat.le_succ n) x)
    rw [chainMap102_succ A e n n le_rfl, chainMap102_self]
  have hcov : ∀ x, ∃ n y, a n y = x := fun x => by
    obtain ⟨i, y, hy⟩ := L.joint x; exact ⟨i.down, y, hy⟩
  have hcard : Model.card L.obj = lam0 := by
    apply le_antisymm
    · have hφ : ∀ n, Nonempty (TCar lam0 ≃ (A n).carrier) := fun n => by
        apply Cardinal.eq.1
        rw [Cardinal.mk_toType, Cardinal.card_ord]; exact (hAc n).symm
      let φ := fun n => Classical.choice (hφ n)
      have hs : Function.Surjective (fun p : ULift.{u} ℕ × TCar lam0 =>
        a p.1.down (φ p.1.down p.2)) := by
        intro x
        obtain ⟨n, y, hy⟩ := hcov x
        exact ⟨(⟨n⟩, (φ n).symm y), by simp [hy]⟩
      refine (Cardinal.mk_le_of_surjective hs).trans ?_
      simp only [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.mk_toType, Cardinal.card_ord, Cardinal.lift_id]
      exact (Cardinal.aleph0_mul_eq hinf).le
    · rw [← hAc 0]; exact Cardinal.mk_le_of_injective (a 0).injective
  refine ⟨L.obj, a, hLmem, hcard, fun n => hLs ⟨n⟩, hsucc, hcov, ?_⟩
  intro N g hN hg hgc
  obtain ⟨f, hf, hfc⟩ := hLu N (fun i => g i.down) hN (fun i => hg i.down) (fun {i j} hij => by
    ext x
    exact chainMap102_cocone A e g hgc i.down j.down hij x)
  exact ⟨f, hf, fun n x => congrArg (fun h => h x) (hfc ⟨n⟩)⟩

/-- The union of a countable chain of λ₀-models, and the union type of every branch of witnessed
extensions along it. -/
theorem infra_10_2_union (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) (A : ℕ → Model K.τ)
    (hA : ∀ n, K.Mem (A n)) (hAc : ∀ n, Model.card (A n) = lam0)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier) (he : ∀ n, K.Strong (e n)) :
    ∃ (Aw : Model K.τ) (a : ∀ n, Language.Embedding K.τ (A n).carrier Aw.carrier),
      K.Mem Aw ∧ Model.card Aw = lam0 ∧ (∀ n, K.Strong (a n)) ∧ (∀ n x, a (n + 1) (e n x) = a n x) ∧
      ∀ (r : ∀ n, LamType K lam0 (A n)), (∀ n, LamType.WExt (e n) (r n) (r (n + 1))) →
        ∃ rw : LamType K lam0 Aw, ∀ n, LamType.WExt (a n) (r n) rw := by
  classical
  have hinf : aleph0 ≤ lam0 := hL.1.le
  obtain ⟨Aw, a, hAw, hAwc, ha, hac, hcov, hu⟩ := chainLimit102 K hinf A hA hAc e he
  refine ⟨Aw, a, hAw, hAwc, ha, hac, ?_⟩
  intro r hr
  choose m hm hmg hmc using hr
  obtain ⟨Nw, b, hNw, hNwc, hb, hbc, -, -⟩ := chainLimit102 K hinf (fun n => (r n).N)
    (fun n => (r n).mem) (fun n => (r n).card) m hm
  obtain ⟨gw, hgw, hgwc⟩ := hu Nw (fun n => (b n).comp (r n).g) hNw
    (fun n => K.strong_trans _ _ (r n).strong (hb n)) (fun n x => by
      simp only [Language.Embedding.comp_apply]
      rw [← hmg, hbc])
  have hcc : ∀ n, b n (r n).c = b 0 (r 0).c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← hmc, hbc, ih]
  refine ⟨⟨Nw, gw, b 0 (r 0).c, hNw, hgw, hNwc, fun y hy => ?_⟩, fun n => ⟨b n, hb n, fun x =>
    ?_, hcc n⟩⟩
  · obtain ⟨n, z, rfl⟩ := hcov y
    rw [hgwc, ← hcc n] at hy
    exact (r n).out z ((b n).injective hy)
  · change b n ((r n).g x) = gw (a n x)
    rw [hgwc]; rfl

end
end AEC
