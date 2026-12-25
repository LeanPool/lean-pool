/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalTypeDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:64-69
- step: Construct a continuous chain (A_i : i ≤ ε) of models of size λ₀ and types p_η over A_i.
- excerpt: Construct a continuous chain $ (A_{i}: i ≤$ ε) of models of size \(λ_{0}\) and types $
  p_{η}$ over $ A_{i},$ for η ∈ 2, as follows. At a successor step, split every current $ p_{η}$
  over a model extending $ A_{i}.$ ... At a limit take the unions of the common bases and,
  separately on each branch, of its coherent witness models.
- note: a continuous chain of length δ ≤ λ₀ of fans (a λ₀-base with a family of witnessed types over
  it, on the fixed carrier of size λ₀), coherent maps, any successor rule `step` at successor
  stages, unions at limit stages.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace Chain102

variable {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}} {Λ : Type u}

theorem SR.comp {s s' s'' : K.τ.Structure (TCar lam0)} {f f' : TCar lam0 → TCar lam0}
    (h : SR K s s' f) (h' : SR K s' s'' f') : SR K s s'' (f' ∘ f) := by
  obtain ⟨e, rfl, he⟩ := h
  obtain ⟨e', rfl, he'⟩ := h'
  exact ⟨e'.comp e, rfl, K.strong_trans _ _ he he'⟩

theorem SR.id {s : K.τ.Structure (TCar lam0)} (hs : K.Mem (TM K s)) : SR K s s id :=
  ⟨Language.Embedding.refl K.τ _, rfl, K.strong_refl _ hs⟩

theorem SR.injective {s s' : K.τ.Structure (TCar lam0)} {f : TCar lam0 → TCar lam0}
    (h : SR K s s' f) : Function.Injective f := by
  obtain ⟨e, rfl, -⟩ := h; exact e.injective

/-- The union of a chain of length `κ ≤ λ₀` of λ₀-models on the fixed carrier, again on the fixed
carrier, with its universal property (Definition 1.1 chain axioms). -/
theorem union_on_carrier [CategoricalUnbounded K] (hL : LamClosedLevel K lam0) (κ : Ordinal.{u})
    (hκ0 : κ ≠ 0)
    (hκ : κ ≤ lam0.ord) (s : ∀ i, i < κ → K.τ.Structure (TCar lam0))
    (h : ∀ i j, i < κ → j < κ → TCar lam0 → TCar lam0)
    (hs : ∀ i hi, K.Mem (TM K (s i hi)))
    (hh : ∀ i j hi hj, i ≤ j → SR K (s i hi) (s j hj) (h i j hi hj))
    (hcomp : ∀ i j l hi hj hl, i ≤ j → j ≤ l → h i l hi hl = h j l hj hl ∘ h i j hi hj) :
    ∃ (s' : K.τ.Structure (TCar lam0)) (u : ∀ i, i < κ → TCar lam0 → TCar lam0),
      K.Mem (TM K s') ∧ (∀ i hi, SR K (s i hi) s' (u i hi)) ∧
      (∀ i j hi hj, i ≤ j → u j hj ∘ h i j hi hj = u i hi) ∧
      (∀ y, ∃ i hi x, u i hi x = y) ∧
      ∀ (N : Model K.τ) (g : ∀ i (hi : i < κ),
        Language.Embedding K.τ (TM K (s i hi)).carrier N.carrier),
        K.Mem N → (∀ i hi, K.Strong (g i hi)) →
        (∀ i j hi hj, i ≤ j → ∀ x, g j hj (h i j hi hj x) = g i hi x) →
        ∃ f : Language.Embedding K.τ (TM K s').carrier N.carrier, K.Strong f ∧
          ∀ i hi x, f (u i hi x) = g i hi x := by
  classical
  have hinf : aleph0 ≤ lam0 := hL.1.le
  let E : ∀ i j (hi : i < κ) (hj : j < κ), i < j →
      Language.Embedding K.τ (TM K (s i hi)).carrier (TM K (s j hj)).carrier :=
    fun i j hi hj hij => Classical.choose (hh i j hi hj hij.le)
  have hE : ∀ i j hi hj hij, ⇑(E i j hi hj hij) = h i j hi hj := fun i j hi hj hij =>
    (Classical.choose_spec (hh i j hi hj hij.le)).1
  have hEs : ∀ i j hi hj hij, K.Strong (E i j hi hj hij) := fun i j hi hj hij =>
    (Classical.choose_spec (hh i j hi hj hij.le)).2
  let C : OrdinalChain K.τ := ⟨κ, hκ0, fun i hi => TM K (s i hi), E⟩
  have hC : OrdinalChain.mapCompProp K.τ C := by
    intro i j k hi hj hk hij hjk
    apply DFunLike.coe_injective
    change ⇑((E j k hj hk hjk).comp (E i j hi hj hij)) = ⇑(E i k hi hk (hij.trans hjk))
    funext x
    rw [Language.Embedding.comp_apply, hE i j hi hj hij, hE j k hj hk hjk,
      hE i k hi hk (hij.trans hjk), hcomp i j k hi hj hk hij.le hjk.le]
    rfl
  obtain ⟨U, hU, hUs⟩ := K.chain_union C hC (fun i hi => hs i hi) (fun i j hi hj hij =>
    hEs i j hi hj hij)
  -- `U` has size λ₀
  have hUc : #U.obj.carrier = lam0 := by
    apply le_antisymm
    · let F : κ.ToType × TCar lam0 → U.obj.carrier := fun p =>
        U.incl (Ordinal.typein (α := κ.ToType) (· < ·) p.1) (Ordinal.typein_lt_self p.1) p.2
      have hF : Function.Surjective F := by
        intro y
        obtain ⟨i, hi, x, rfl⟩ := U.covers y
        have hi' : i < Ordinal.type (α := κ.ToType) (· < ·) := by rw [Ordinal.type_toType]; exact hi
        refine ⟨(Ordinal.enum (α := κ.ToType) (· < ·) ⟨i, hi'⟩, x), ?_⟩
        have ht : Ordinal.typein (α := κ.ToType) (· < ·)
            (Ordinal.enum (α := κ.ToType) (· < ·) ⟨i, hi'⟩) = i := Ordinal.typein_enum _ _
        have key : ∀ j (hj : j < κ), j = i → U.incl j hj x = U.incl i hi x := by
          rintro j hj rfl; rfl
        exact key _ _ ht
      refine (Cardinal.mk_le_of_surjective hF).trans ?_
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType,
        Cardinal.mk_toType, Cardinal.card_ord]
      calc κ.card * lam0 ≤ lam0 * lam0 := by
            gcongr
            simpa using Ordinal.card_le_card hκ
        _ = lam0 := Cardinal.mul_eq_self hinf
    · have h0 : (0 : Ordinal) < κ := pos_iff_ne_zero.2 hκ0
      have := Cardinal.mk_le_of_injective (U.incl 0 h0).injective
      simpa [C, TM, Cardinal.mk_toType, Cardinal.card_ord] using this
  let φ : U.obj.carrier ≃ TCar lam0 :=
    Classical.choice (Cardinal.eq.1 (hUc.trans (Cardinal.mk_ord_toType lam0).symm))
  let : K.τ.Structure U.obj.carrier := U.obj.str
  let s' : K.τ.Structure (TCar lam0) := φ.inducedStructure
  let ψ : U.obj.carrier ≃[K.τ] (TM K s').carrier := φ.inducedStructureEquiv
  have hM : K.Mem (TM K s') := K.iso_closed ⟨ψ⟩ hU
  have hψs : K.Strong ψ.symm.toEmbedding := strong_of_equiv K ψ.symm hM
  refine ⟨s', fun i hi => ψ ∘ U.incl i hi, hM, fun i hi => ⟨ψ.toEmbedding.comp (U.incl i hi), rfl,
    K.transport_strong _ ψ (hUs i hi)⟩, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rcases hij.lt_or_eq with hij | rfl
    · funext x
      have this : U.incl j hj (E i j hi hj hij x) = U.incl i hi x :=
        congrArg (fun f => f x) (U.compat i j hi hj hij)
      change ψ (U.incl j hj (h i j hi hj x)) = ψ (U.incl i hi x)
      rw [← hE i j hi hj hij]; exact congrArg ψ this
    · funext x
      have hid : ∀ y, h i i hi hj y = y := fun y =>
        (SR.injective (hh i i hi hi le_rfl)) (congrArg (fun f => f y)
          (hcomp i i i hi hi hi le_rfl le_rfl)).symm
      change ψ (U.incl i hj (h i i hi hj x)) = ψ (U.incl i hi x)
      rw [hid]
  · intro y
    obtain ⟨i, hi, x, hx⟩ := U.covers (ψ.symm y)
    exact ⟨i, hi, x, by change ψ (U.incl i hi x) = y; rw [hx]; exact ψ.apply_symm_apply y⟩
  · intro N g hN hg hgc
    obtain ⟨f0, hf0, hf0c⟩ := K.chain_upper C U N g hC (fun i hi => hs i hi)
      (fun i j hi hj hij => hEs i j hi hj hij) hUs hN hg (fun i j hi hj hij => by
        ext x
        simp only [Language.Embedding.comp_apply]
        change g j hj (E i j hi hj hij x) = _
        rw [hE i j hi hj hij]; exact hgc i j hi hj hij.le x)
    refine ⟨f0.comp ψ.symm.toEmbedding, K.strong_trans _ _ hψs hf0, fun i hi x => ?_⟩
    have this : f0 (U.incl i hi x) = g i hi x := congrArg (fun f => f x) (hf0c i hi)
    change f0 (ψ.symm (ψ (U.incl i hi x))) = _
    rw [ψ.symm_apply_apply]; exact this

/-- Raw maps of fans: base map and one map per index. -/
abbrev MM (lam0 : Cardinal.{u}) (Λ : Type u) := (TCar lam0 → TCar lam0) × (Λ → TCar lam0 →
  TCar lam0)

/-- Composition "first `f`, then `g`". -/
abbrev compMM (f g : MM lam0 Λ) : MM lam0 Λ := (g.1 ∘ f.1, fun η => g.2 η ∘ f.2 η)

/-- The identity map on the coded common base and on each of its type carriers. -/
abbrev idMM : MM lam0 Λ := (id, fun _ => id)

theorem map_comp {F F' F'' : TFan K lam0 Λ} {f g : MM lam0 Λ} (h : F.Map F' f.1 f.2)
    (h' : F'.Map F'' g.1 g.2) : F.Map F'' (compMM f g).1 (compMM f g).2 := by
  refine ⟨(SR.comp h.1 h'.1 : SR K F.sA F''.sA (g.1 ∘ f.1)), fun η =>
    ⟨(SR.comp (h.2 η).1 (h'.2 η).1 : SR K _ _ (g.2 η ∘ f.2 η)), fun x => ?_, ?_⟩⟩
  · change g.2 η (f.2 η ((F.ty η).g x)) = (F''.ty η).g (g.1 (f.1 x))
    rw [(h.2 η).2.1, (h'.2 η).2.1]
  · change g.2 η (f.2 η (F.ty η).c) = (F''.ty η).c
    rw [(h.2 η).2.2, (h'.2 η).2.2]

theorem map_id {F : TFan K lam0 Λ} (hF : F.Valid) : F.Map F (idMM (lam0 := lam0) (Λ := Λ)).1
    (idMM (lam0 := lam0) (Λ := Λ)).2 :=
  ⟨SR.id hF.1, fun η => ⟨SR.id (hF.2 η).1, fun _ => rfl, rfl⟩⟩

/-- Limit stage of a continuous chain of fans: unions of the bases and, separately for each index,
of the realizing models (aec.tex 4004). -/
theorem fan_limit [CategoricalUnbounded K] (hL : LamClosedLevel K lam0) (κ : Ordinal.{u})
    (hκ0 : κ ≠ 0) (hκ : κ ≤ lam0.ord) (G : ∀ i, i < κ → TFan K lam0 Λ)
    (Mf : ∀ i j, i < κ → j < κ → MM lam0 Λ) (hV : ∀ i hi, (G i hi).Valid)
    (hM : ∀ i j hi hj, i ≤ j → (G i hi).Map (G j hj) (Mf i j hi hj).1 (Mf i j hi hj).2)
    (hcomp : ∀ i j l hi hj hl, i ≤ j → j ≤ l →
      Mf i l hi hl = compMM (Mf i j hi hj) (Mf j l hj hl)) :
    ∃ (F : TFan K lam0 Λ) (f : ∀ i, i < κ → MM lam0 Λ), F.Valid ∧
      (∀ i hi, (G i hi).Map F (f i hi).1 (f i hi).2) ∧
      ∀ i j hi hj, i ≤ j → compMM (Mf i j hi hj) (f j hj) = f i hi := by
  classical
  have h0 : (0 : Ordinal) < κ := pos_iff_ne_zero.2 hκ0
  obtain ⟨sB, uB, hsB, hSRB, hcB, hcovB, hunivB⟩ := union_on_carrier hL κ hκ0 hκ
    (fun i hi => (G i hi).sA) (fun i j hi hj => (Mf i j hi hj).1) (fun i hi => (hV i hi).1)
    (fun i j hi hj hij => (hM i j hi hj hij).1)
    (fun i j l hi hj hl hij hjl => by rw [hcomp i j l hi hj hl hij hjl])
  have hty : ∀ η, ∃ (sT : K.τ.Structure (TCar lam0)) (uT : ∀ i, i < κ → TCar lam0 → TCar lam0),
      K.Mem (TM K sT) ∧ (∀ i hi, SR K ((G i hi).ty η).s sT (uT i hi)) ∧
      (∀ i j hi hj, i ≤ j → uT j hj ∘ (Mf i j hi hj).2 η = uT i hi) := fun η => by
    obtain ⟨sT, uT, h1, h2, h3, -, -⟩ := union_on_carrier hL κ hκ0 hκ
      (fun i hi => ((G i hi).ty η).s) (fun i j hi hj => (Mf i j hi hj).2 η)
      (fun i hi => ((hV i hi).2 η).1) (fun i j hi hj hij => ((hM i j hi hj hij).2 η).1)
      (fun i j l hi hj hl hij hjl => by rw [hcomp i j l hi hj hl hij hjl])
    exact ⟨sT, uT, h1, h2, h3⟩
  choose sT uT hsT hSRT hcT using hty
  have hgSR : ∀ η i hi, SR K (G i hi).sA (sT η) (uT η i hi ∘ ((G i hi).ty η).g) := fun η i hi =>
    SR.comp ((hV i hi).2 η).2.1 (hSRT η i hi)
  have hf : ∀ η, ∃ f : Language.Embedding K.τ (TM K sB).carrier (TM K (sT η)).carrier,
      K.Strong f ∧ ∀ i hi x, f (uB i hi x) = uT η i hi (((G i hi).ty η).g x) := fun η => by
    obtain ⟨f, hf, hfc⟩ := hunivB (TM K (sT η)) (fun i hi => Classical.choose (hgSR η i hi))
      (hsT η) (fun i hi => (Classical.choose_spec (hgSR η i hi)).2) (fun i j hi hj hij x => by
        rw [(Classical.choose_spec (hgSR η j hj)).1, (Classical.choose_spec (hgSR η i hi)).1]
        change uT η j hj (((G j hj).ty η).g ((Mf i j hi hj).1 x)) = uT η i hi (((G i hi).ty η).g x)
        rw [← ((hM i j hi hj hij).2 η).2.1]
        exact congrArg (fun f => f (((G i hi).ty η).g x)) (hcT η i j hi hj hij))
    refine ⟨f, hf, fun i hi x => ?_⟩
    rw [hfc i hi x, (Classical.choose_spec (hgSR η i hi)).1]; rfl
  choose fη hfη hfηc using hf
  have hc : ∀ η i hi, uT η i hi ((G i hi).ty η).c = uT η 0 h0 ((G 0 h0).ty η).c := by
    intro η i hi
    rw [← ((hM 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i)).2 η).2.2]
    exact congrArg (fun f => f ((G 0 h0).ty η).c) (hcT η 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i))
  let F : TFan K lam0 Λ := ⟨sB, fun η => ⟨sT η, ⇑(fη η), uT η 0 h0 ((G 0 h0).ty η).c⟩⟩
  refine ⟨F, fun i hi => (uB i hi, fun η => uT η i hi), ⟨hsB, fun η => ⟨hsT η, ⟨fη η, rfl, hfη η⟩,
    fun y hy => ?_⟩⟩, fun i hi => ⟨hSRB i hi, fun η => ⟨hSRT η i hi, fun x => (hfηc η i hi x).symm,
    hc η i hi⟩⟩, fun i j hi hj hij => ?_⟩
  · obtain ⟨i, hi, x, rfl⟩ := hcovB y
    change fη η (uB i hi x) = uT η 0 h0 ((G 0 h0).ty η).c at hy
    rw [hfηc, ← hc η i hi] at hy
    exact ((hV i hi).2 η).2.2 x (SR.injective (hSRT η i hi) hy)
  · change (uB j hj ∘ (Mf i j hi hj).1, fun η => uT η j hj ∘ (Mf i j hi hj).2 η) = _
    rw [hcB i j hi hj hij]
    congr 1
    funext η
    exact hcT η i j hi hj hij

/-- Whether the optional stage contains a valid coded family of types. -/
def OV (s : Option (TFan K lam0 Λ)) : Prop := ∃ F, s = some F ∧ F.Valid

/-- The condition that the proposed map compares the optional coded stages compatibly. -/
def OMap (s t : Option (TFan K lam0 Λ)) (f : MM lam0 Λ) : Prop :=
  ∃ F F', s = some F ∧ t = some F' ∧ F.Map F' f.1 f.2

/-- Arrows of the recursion: validity of the target forces validity of the source and a map. -/
def Arr (s t : Option (TFan K lam0 Λ)) (f : MM lam0 Λ) : Prop := OV t → OV s ∧ OMap s t f

theorem arr_id (s : Option (TFan K lam0 Λ)) : Arr s s idMM := by
  rintro ⟨F, rfl, hF⟩
  exact ⟨⟨F, rfl, hF⟩, F, F, rfl, rfl, map_id hF⟩

theorem arr_comp {s t w : Option (TFan K lam0 Λ)} {f g : MM lam0 Λ} (h1 : Arr s t f)
    (h2 : Arr t w g) : Arr s w (compMM f g) := by
  intro hw
  obtain ⟨ht, F', F'', rfl, rfl, hm2⟩ := h2 hw
  obtain ⟨hs, F, F'2, rfl, hF', hm1⟩ := h1 ht
  cases hF'
  exact ⟨hs, F, F'', rfl, rfl, map_comp hm1 hm2⟩

theorem getD_of_eq {s : Option (TFan K lam0 Λ)} {F F0 : TFan K lam0 Λ} (h : s = some F) :
    s.getD F0 = F := by rw [h]; rfl

theorem choose_valid {β : Sort*} {P : TFan K lam0 Λ → β → Prop}
    (h : ∃ F : TFan K lam0 Λ, ∃ f : β, F.Valid ∧ P F f) : (Classical.choose h).Valid :=
  (Classical.choose_spec (Classical.choose_spec h)).1

theorem choose_maps {κ : Ordinal.{u}} {G : ∀ i, i < κ → TFan K lam0 Λ}
    {Mf : ∀ i j, i < κ → j < κ → MM lam0 Λ}
    (h : ∃ (F : TFan K lam0 Λ) (f : ∀ i, i < κ → MM lam0 Λ), F.Valid ∧
      (∀ i hi, (G i hi).Map F (f i hi).1 (f i hi).2) ∧
      ∀ i j hi hj, i ≤ j → compMM (Mf i j hi hj) (f j hj) = f i hi) :
    (∀ i hi, (G i hi).Map (Classical.choose h) (Classical.choose (Classical.choose_spec h) i hi).1
      (Classical.choose (Classical.choose_spec h) i hi).2) ∧
    ∀ i j hi hj, i ≤ j → compMM (Mf i j hi hj) (Classical.choose (Classical.choose_spec h) j hj) =
      Classical.choose (Classical.choose_spec h) i hi :=
  (Classical.choose_spec (Classical.choose_spec h)).2

end Chain102

/-- Transfinite construction of a continuous coherent chain of fans of length `δ ≤ λ₀`. -/
theorem infra_10_2_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hL : LamClosedLevel K lam0) {Λ : Type u}
    (δ : Ordinal.{u}) (hδ : δ ≤ lam0.ord) (F0 : TFan K lam0 Λ) (h0 : F0.Valid)
    (Good : Ordinal.{u} → TFan K lam0 Λ → TFan K lam0 Λ → (TCar lam0 → TCar lam0) →
      (Λ → TCar lam0 → TCar lam0) → Prop)
    (step : ∀ j, j < δ → ∀ F : TFan K lam0 Λ, F.Valid →
      ∃ (F' : TFan K lam0 Λ) (e : TCar lam0 → TCar lam0) (m : Λ → TCar lam0 → TCar lam0),
        F'.Valid ∧ F.Map F' e m ∧ Good j F F' e m) :
    ∃ (F : Ordinal.{u} → TFan K lam0 Λ) (e : Ordinal.{u} → Ordinal.{u} → TCar lam0 → TCar lam0)
      (m : Ordinal.{u} → Ordinal.{u} → Λ → TCar lam0 → TCar lam0),
      F 0 = F0 ∧ (∀ j, j ≤ δ → (F j).Valid) ∧
      (∀ j k, j < k → k ≤ δ → (F j).Map (F k) (e j k) (m j k)) ∧
      (∀ j k l, j < k → k < l → l ≤ δ →
        (∀ x, e k l (e j k x) = e j l x) ∧ ∀ η x, m k l η (m j k η x) = m j l η x) ∧
      ∀ j, j < δ → Good j (F j) (F (j + 1)) (e j (j + 1)) (m j (j + 1)) := by
  classical
  have hTne : Nonempty (TCar lam0) := by
    rw [Ordinal.nonempty_toType_iff]
    intro h; rw [Cardinal.ord_eq_zero] at h; rw [h] at hL; exact absurd hL.1 (by simp)
  obtain ⟨x0⟩ := hTne
  let S := Option (TFan K lam0 Λ)
  let M := Chain102.MM lam0 Λ
  let ι := Set.Iic δ
  let sop : ι → S → S × M := fun β s =>
    if h : ∃ F, s = some F ∧ F.Valid ∧ β.val < δ then
      (some (Classical.choose (step β.val (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)),
       (Classical.choose (Classical.choose_spec (step β.val (Classical.choose_spec h).2.2
          (Classical.choose h) (Classical.choose_spec h).2.1)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (step β.val
          (Classical.choose_spec h).2.2 (Classical.choose h) (Classical.choose_spec h).2.1)))))
    else (none, Chain102.idMM)
  let junk : M := (fun _ => x0, fun _ _ => x0)
  let lop : (k : ι) → (Set.Iio k → S) → (Set.Iio k → Set.Iio k → M) → S × (Set.Iio k → M) :=
    fun k cf mf =>
      if h : (∀ j, Chain102.OV (cf j)) ∧ (∀ i j, i ≤ j → Chain102.OMap (cf i) (cf j) (mf i j)) ∧
          (∀ i j l, i ≤ j → j ≤ l → mf i l = Chain102.compMM (mf i j) (mf j l)) ∧ k.val ≠ 0 then
        have hex := Chain102.fan_limit (Λ := Λ) hL k.val h.2.2.2 (k.property.trans hδ)
          (fun i hi => (cf ⟨⟨i, hi.le.trans k.property⟩, hi⟩).getD F0)
          (fun i j hi hj => mf ⟨⟨i, hi.le.trans k.property⟩, hi⟩ ⟨⟨j, hj.le.trans k.property⟩, hj⟩)
          (fun i hi => by
            obtain ⟨F, hF, hv⟩ := h.1 ⟨⟨i, hi.le.trans k.property⟩, hi⟩
            rw [Chain102.getD_of_eq hF]; exact hv)
          (fun i j hi hj hij => by
            obtain ⟨F, F', hF, hF', hm⟩ := h.2.1 ⟨⟨i, hi.le.trans k.property⟩, hi⟩ ⟨⟨j,
              hj.le.trans k.property⟩, hj⟩ hij
            rw [Chain102.getD_of_eq hF, Chain102.getD_of_eq hF']; exact hm)
          (fun i j l hi hj hl hij hjl => h.2.2.1 _ _ _ hij hjl)
        (some (Classical.choose hex), fun j =>
          Classical.choose (Classical.choose_spec hex) j.val.val j.property)
      else (none, fun _ => junk)
  have hsop : ∀ β s, Chain102.Arr s (sop β s).1 (sop β s).2 := by
    intro β s
    by_cases h : ∃ F, s = some F ∧ F.Valid ∧ β.val < δ
    · simp only [sop, dite_eq_left h]
      have hs := Classical.choose_spec
        (step β.val (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)
      obtain ⟨hv, hm, -⟩ := Classical.choose_spec (Classical.choose_spec hs)
      intro _
      exact ⟨⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩, _, _,
        (Classical.choose_spec h).1, rfl, hm⟩
    · simp only [sop, dite_eq_right h]
      rintro ⟨F, hF, -⟩; cases hF
  have hlop : ∀ (k : ι), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → S) (mf : Set.Iio k → Set.Iio k → M),
      (∀ i j, i ≤ j → Chain102.Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = Chain102.idMM) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = Chain102.compMM (mf i j) (mf j l)) →
      (∀ j, Chain102.Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → Chain102.compMM (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i) := by
    intro k hk hs cf mf harr hid hcomp
    by_cases h : (∀ j, Chain102.OV (cf j)) ∧ (∀ i j, i ≤ j → Chain102.OMap (cf i) (cf j) (mf i j)) ∧
          (∀ i j l, i ≤ j → j ≤ l → mf i l = Chain102.compMM (mf i j) (mf j l)) ∧ k.val ≠ 0
    · simp only [lop, dite_eq_left h]
      refine ⟨fun j _ => ⟨h.1 j, ?_⟩, fun i j hij =>
        (Chain102.choose_maps _).2 i.val.val j.val.val i.property j.property hij⟩
      obtain ⟨F, hF, -⟩ := h.1 j
      refine ⟨F, _, hF, rfl, ?_⟩
      rw [← Chain102.getD_of_eq (F0 := F0) hF]
      exact (Chain102.choose_maps _).1 j.val.val j.property
    · simp only [lop, dite_eq_right h]
      exact ⟨fun j hv => (by obtain ⟨F, hF, -⟩ := hv; cases hF), fun i j _ => rfl⟩
  have hEng := infra_78_coherent_chain_engine (some F0) Chain102.idMM Chain102.compMM sop lop
    Chain102.Arr Chain102.arr_id (fun h1 h2 => Chain102.arr_comp h1 h2) (fun _ => rfl)
    (fun _ _ _ => rfl) hsop hlop
  set c := infra78EngineObj (some F0) Chain102.idMM Chain102.compMM sop lop with hc
  set m := infra78EngineMap (some F0) Chain102.idMM Chain102.compMM sop lop with hm
  obtain ⟨hA, hI, hC⟩ := hEng
  -- every stage is valid
  have hval : ∀ k, Chain102.OV (c k) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    by_cases hs : ∃ β, β ⋖ k
    · obtain ⟨β, hβ⟩ := hs
      have h1 := (infra_78_engine_succ_eq (some F0) Chain102.idMM Chain102.compMM sop lop hβ).1
      rw [← hc] at h1
      obtain ⟨F, hF, hv⟩ := IH β hβ.lt
      have hcond : ∃ F, c β = some F ∧ F.Valid ∧ β.val < δ :=
        ⟨F, hF, hv, lt_of_lt_of_le (show β.val < k.val from hβ.lt) k.property⟩
      rw [h1]
      simp only [sop, dite_eq_left hcond]
      exact ⟨_, rfl, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (step β.val
        (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
        (Classical.choose_spec hcond).2.1)))).1⟩
    by_cases hmin : IsMin k
    · have h1 := (infra_78_engine_min_eq (some F0) Chain102.idMM Chain102.compMM sop lop hmin).1
      rw [← hc] at h1
      exact ⟨F0, h1, h0⟩
    · have h1 := (infra_78_engine_lim_eq (some F0) Chain102.idMM Chain102.compMM sop lop hmin hs).1
      rw [← hc, ← hm] at h1
      have hk0 : k.val ≠ 0 := by
        intro h0'
        apply hmin
        intro b _
        change k.val ≤ b.val
        rw [h0']; exact (zero_le : (0 : Ordinal) ≤ b.val)
      have hcond : (∀ j : Set.Iio k, Chain102.OV (c j.val)) ∧
          (∀ i j : Set.Iio k, i ≤ j → Chain102.OMap (c i.val) (c j.val) (m i.val j.val)) ∧
          (∀ i j l : Set.Iio k, i ≤ j → j ≤ l →
            m i.val l.val = Chain102.compMM (m i.val j.val) (m j.val l.val)) ∧
          k.val ≠ 0 :=
        ⟨fun j => IH j.val j.property, fun i j hij => (hA i.val j.val hij (IH j.val j.property)).2,
          fun i j l hij hjl => hC i.val j.val l.val hij hjl, hk0⟩
      rw [h1]
      simp only [lop, dite_eq_left hcond]
      refine ⟨_, rfl, ?_⟩
      exact Chain102.choose_valid _
  let Fo : Ordinal.{u} → TFan K lam0 Λ := fun j => if h : j ≤ δ then (c ⟨j, h⟩).getD F0 else F0
  let eo : Ordinal.{u} → Ordinal.{u} → TCar lam0 → TCar lam0 := fun j k =>
    if h : j ≤ δ ∧ k ≤ δ then (m ⟨j, h.1⟩ ⟨k, h.2⟩).1 else id
  let mo : Ordinal.{u} → Ordinal.{u} → Λ → TCar lam0 → TCar lam0 := fun j k =>
    if h : j ≤ δ ∧ k ≤ δ then (m ⟨j, h.1⟩ ⟨k, h.2⟩).2 else fun _ => id
  have h0δ : (0 : Ordinal) ≤ δ := (zero_le : (0 : Ordinal) ≤ δ)
  refine ⟨Fo, eo, mo, ?_, ?_, ?_, ?_, ?_⟩
  · have hmin0 : IsMin (⟨0, h0δ⟩ : ι) := fun b _ => (zero_le : (0 : Ordinal) ≤ b.val)
    have h1 := (infra_78_engine_min_eq (some F0) Chain102.idMM Chain102.compMM sop lop hmin0).1
    rw [← hc] at h1
    simp only [Fo, dite_eq_left h0δ]
    rw [Chain102.getD_of_eq h1]
  · intro j hj
    simp only [Fo, dite_eq_left hj]
    obtain ⟨F, hF, hv⟩ := hval ⟨j, hj⟩
    rw [Chain102.getD_of_eq hF]; exact hv
  · intro j k hjk hk
    have hj : j ≤ δ := hjk.le.trans hk
    simp only [Fo, eo, mo, dite_eq_left hj, dite_eq_left hk, dite_eq_left (And.intro hj hk)]
    obtain ⟨-, F, F', hF, hF', hmap⟩ := hA ⟨j, hj⟩ ⟨k, hk⟩ (show j ≤ k from hjk.le) (hval _)
    rw [Chain102.getD_of_eq hF, Chain102.getD_of_eq hF']; exact hmap
  · intro j k l hjk hkl hl
    have hk : k ≤ δ := hkl.le.trans hl
    have hj : j ≤ δ := hjk.le.trans hk
    have hjl := hC ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (show j ≤ k from hjk.le) (show k ≤ l from hkl.le)
    simp only [eo, mo, dite_eq_left (And.intro hj hk), dite_eq_left (And.intro hk hl),
      dite_eq_left (And.intro hj hl)]
    rw [hjl]
    exact ⟨fun x => rfl, fun η x => rfl⟩
  · intro j hj
    have hj1 : j + 1 ≤ δ := Order.add_one_le_of_lt hj
    let β : ι := ⟨j, hj.le⟩
    let kk : ι := ⟨j + 1, hj1⟩
    have hβk : β ⋖ kk := by
      refine ⟨show j < j + 1 from Order.lt_add_one_iff.2 le_rfl, fun x h1 h2 => ?_⟩
      have h1' : j < x.val := h1
      have h2' : x.val < j + 1 := h2
      exact absurd (Order.lt_add_one_iff.1 h2') (not_le.2 h1')
    obtain ⟨hs1, hs2⟩ := infra_78_engine_succ_eq (some F0) Chain102.idMM Chain102.compMM sop lop hβk
    rw [← hc] at hs1
    simp only [← hc, ← hm] at hs2
    obtain ⟨F, hF, hv⟩ := hval β
    have hcond : ∃ F, c β = some F ∧ F.Valid ∧ β.val < δ := ⟨F, hF, hv, hj⟩
    simp only [Fo, eo, mo, dite_eq_left hj.le, dite_eq_left hj1, dite_eq_left (And.intro hj.le hj1)]
    change Good j ((c β).getD F0) ((c kk).getD F0) (m β kk).1 (m β kk).2
    rw [hs1, hs2 β, ite_eq_left hβk.lt, hI β]
    simp only [sop, dite_eq_left hcond]
    rw [Chain102.getD_of_eq (Classical.choose_spec hcond).1]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step β.val
      (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
      (Classical.choose_spec hcond).2.1)))).2.2

end
end AEC
