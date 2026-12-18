/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
# Vocabulary for the proof of Proposition 10.2 (aec.tex 3990–4004)

Singleton types over a model `A` of size λ₀ are given by a realization `c` in a λ₀-sized strong
extension `N` of `A`, outside `A` (a nonalgebraic type, aec.tex 3994). Two realizations have the
same type when an amalgam identifies them (aec.tex 2655: "tp(v/A; B), defined by identification in
an amalgam over A"). At a closed level λ₀ these identifications compose (Theorem 4.11(1)).

`TCar λ₀ = λ₀.ord.ToType` is a fixed carrier of size λ₀; the chain construction of 4000–4004 is
carried out on structures on it (`TType`, `TFan`), so that the stages of a chain are plain data.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A nonalgebraic singleton type over `A` at level `λ₀`: a realization `c` in a strong extension
`N` of `A` of size `λ₀`, outside the image of `A`. -/
structure LamType (K : AbstractElementaryClass.{u}) (lam0 : Cardinal.{u}) (A : Model K.τ) where
  /-- The extension model in which the bounded type is witnessed. -/
  N : Model K.τ
  /-- The embedding of the given base model into the witness extension. -/
  g : Language.Embedding K.τ A.carrier N.carrier
  /-- The point in the extension witnessing the type. -/
  c : N.carrier
  mem : K.Mem N
  strong : K.Strong g
  card : Model.card N = lam0
  out : ∀ y, g y ≠ c

namespace LamType

variable {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}} {A B C : Model K.τ}

/-- `q` over `B` extends `p` over `A` along `e`: an amalgam identifies the realizations over `A`
(aec.tex 2655). -/
def Extends (e : Language.Embedding K.τ A.carrier B.carrier) (p : LamType K lam0 A)
    (q : LamType K lam0 B) : Prop :=
  ∃ (P : Model K.τ) (h1 : Language.Embedding K.τ p.N.carrier P.carrier)
    (h2 : Language.Embedding K.τ q.N.carrier P.carrier),
    K.Mem P ∧ K.Strong h1 ∧ K.Strong h2 ∧ (∀ x, h1 (p.g x) = h2 (q.g (e x))) ∧ h1 p.c = h2 q.c

/-- Two types over the same model are equal. -/
def Same (p q : LamType K lam0 A) : Prop := Extends (Language.Embedding.refl K.τ A.carrier) p q

/-- `q` extends `p` along `e`, witnessed by a strong map of the realizing models carrying the
realization (aec.tex 4004: "Along each branch retain a witness model and the same distinguished
realization"). -/
def WExt (e : Language.Embedding K.τ A.carrier B.carrier) (p : LamType K lam0 A)
    (q : LamType K lam0 B) : Prop :=
  ∃ m : Language.Embedding K.τ p.N.carrier q.N.carrier,
    K.Strong m ∧ (∀ x, m (p.g x) = q.g (e x)) ∧ m p.c = q.c

/-- **Minimality** (aec.tex 3990, 3996): over every strong extension of size λ₀ there is at most
one nonalgebraic extension of `p`. -/
def Minimal (p : LamType K lam0 A) : Prop :=
  ∀ (B : Model K.τ) (e : Language.Embedding K.τ A.carrier B.carrier),
    K.Mem B → K.Strong e → Model.card B = lam0 →
    ∀ q1 q2 : LamType K lam0 B, Extends e p q1 → Extends e p q2 → Same q1 q2

theorem WExt.toExtends {e : Language.Embedding K.τ A.carrier B.carrier} {p : LamType K lam0 A}
    {q : LamType K lam0 B} (h : WExt e p q) : Extends e p q := by
  obtain ⟨m, hm, hg, hc⟩ := h
  exact ⟨q.N, m, Language.Embedding.refl K.τ q.N.carrier, q.mem, hm, K.strong_refl _ q.mem,
    hg, hc⟩

theorem Extends.congr {e e' : Language.Embedding K.τ A.carrier B.carrier} (hee : ∀ x, e x = e' x)
    {p : LamType K lam0 A} {q : LamType K lam0 B} (h : Extends e p q) : Extends e' p q := by
  obtain ⟨P, h1, h2, hP, hh1, hh2, hg, hc⟩ := h
  exact ⟨P, h1, h2, hP, hh1, hh2, fun x => by rw [← hee]; exact hg x, hc⟩

theorem Same.refl (p : LamType K lam0 A) : Same p p :=
  ⟨p.N, Language.Embedding.refl K.τ _, Language.Embedding.refl K.τ _, p.mem,
    K.strong_refl _ p.mem, K.strong_refl _ p.mem, fun _ => rfl, rfl⟩

/-- Identifications in amalgams compose through a middle λ₀-model (Theorem 4.11(1)). -/
theorem amalg_trans [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {N1 N2 N3 P12 P23 : Model K.τ} (hN2 : K.Mem N2)
    (c1 : Model.card N1 = lam0) (c2 : Model.card N2 = lam0) (c3 : Model.card N3 = lam0)
    (hP12 : K.Mem P12) (hP23 : K.Mem P23)
    (a1 : Language.Embedding K.τ N1.carrier P12.carrier)
    (a2 : Language.Embedding K.τ N2.carrier P12.carrier)
    (b2 : Language.Embedding K.τ N2.carrier P23.carrier)
    (b3 : Language.Embedding K.τ N3.carrier P23.carrier)
    (ha1 : K.Strong a1) (ha2 : K.Strong a2) (hb2 : K.Strong b2) (hb3 : K.Strong b3) :
    ∃ (P : Model K.τ) (k1 : Language.Embedding K.τ N1.carrier P.carrier)
      (k3 : Language.Embedding K.τ N3.carrier P.carrier),
      K.Mem P ∧ K.Strong k1 ∧ K.Strong k3 ∧ Model.card P = lam0 ∧
      ∀ (y1 : N1.carrier) (z : N2.carrier) (y3 : N3.carrier),
        a1 y1 = a2 z → b2 z = b3 y3 → k1 y1 = k3 y3 := by
  have hcl := hL.closedLevel
  have hls : ls K ≤ lam0 := hcl.ls_lt.le
  have hinf : aleph0 ≤ lam0 := hcl.inf
  obtain ⟨S1, s1, f1, f2, hS1, hs1, hf1, hf2, hS1c, e1, e2⟩ :=
    exists_section_two K lam0 hls hinf hP12 a1 a2 ha1 ha2 c1 c2
  obtain ⟨S2, s2, g2, g3, hS2, hs2, hg2, hg3, hS2c, e2', e3⟩ :=
    exists_section_two K lam0 hls hinf hP23 b2 b3 hb2 hb3 c2 c3
  obtain ⟨P, j1, j2, hP, hj1, hj2, hPc, hj⟩ :=
    hcl.amalgamation N2 S1 S2 f2 g2 hN2 hS1 hS2 hf2 hg2 c2 hS1c hS2c
  refine ⟨P, j1.comp f1, j2.comp g3, hP, K.strong_trans _ _ hf1 hj1, K.strong_trans _ _ hg3 hj2,
    hPc, ?_⟩
  intro y1 z y3 h1 h2
  have k1 : f1 y1 = f2 z := s1.injective (by rw [e1, e2, h1])
  have k2 : g2 z = g3 y3 := s2.injective (by rw [e2', e3, h2])
  simp only [Language.Embedding.comp_apply]
  rw [k1, hj z, k2]

theorem Extends.trans [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {e : Language.Embedding K.τ A.carrier B.carrier} {e' : Language.Embedding K.τ B.carrier
      C.carrier}
    {p : LamType K lam0 A} {q : LamType K lam0 B} {r : LamType K lam0 C}
    (h : Extends e p q) (h' : Extends e' q r) : Extends (e'.comp e) p r := by
  obtain ⟨P1, h1, h2, hP1, hh1, hh2, hg, hc⟩ := h
  obtain ⟨P2, k1, k2, hP2, hk1, hk2, hg', hc'⟩ := h'
  obtain ⟨P, l1, l3, hP, hl1, hl3, -, hl⟩ :=
    amalg_trans hL q.mem p.card q.card r.card hP1 hP2 h1 h2 k1 k2 hh1 hh2 hk1 hk2
  exact ⟨P, l1, l3, hP, hl1, hl3, fun x => hl _ _ _ (hg x) (hg' (e x)), hl _ _ _ hc hc'⟩


theorem Same.symm {p q : LamType K lam0 A} (h : Same p q) : Same q p := by
  obtain ⟨P, h1, h2, hP, hh1, hh2, hg, hc⟩ := h
  exact ⟨P, h2, h1, hP, hh2, hh1, fun x => (hg x).symm, hc.symm⟩

theorem Same.trans [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {p q r : LamType K lam0 A} (h : Same p q) (h' : Same q r) : Same p r :=
  (Extends.trans hL h h').congr (fun _ => rfl)

/-- Extending along `e` respects equality of the extensions. -/
theorem Extends.of_same [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {e : Language.Embedding K.τ A.carrier B.carrier} {p : LamType K lam0 A}
    {q q' : LamType K lam0 B} (h : Extends e p q) (hq : Same q q') : Extends e p q' :=
  (Extends.trans hL h hq).congr (fun _ => rfl)

/-- Types whose extensions along `e` are equal are equal (restriction). -/
theorem same_of_extends [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {e : Language.Embedding K.τ A.carrier B.carrier} {p p' : LamType K lam0 A}
    {q q' : LamType K lam0 B} (h : Extends e p q) (h' : Extends e p' q') (hq : Same q q') :
    Same p p' := by
  have h1 : Extends e p q' := h.of_same hL hq
  obtain ⟨P1, a1, a2, hP1, ha1, ha2, hg1, hc1⟩ := h1
  obtain ⟨P2, b1, b2, hP2, hb1, hb2, hg2, hc2⟩ := h'
  obtain ⟨P, l1, l3, hP, hl1, hl3, -, hl⟩ :=
    amalg_trans hL q'.mem p.card q'.card p'.card hP1 hP2 a1 a2 b2 b1 ha1 ha2 hb2 hb1
  exact ⟨P, l1, l3, hP, hl1, hl3, fun x => hl _ _ _ (hg1 x) (hg2 x).symm, hl _ _ _ hc1 hc2.symm⟩

/-- An extension is equal to one witnessed by a map of realizing models (cut the amalgam to a
λ₀-section). -/
theorem Extends.toWExt [CategoricalUnbounded K] (hL : LamClosedLevel K lam0)
    {e : Language.Embedding K.τ A.carrier B.carrier} {p : LamType K lam0 A}
    {q : LamType K lam0 B} (h : Extends e p q) :
    ∃ q' : LamType K lam0 B, WExt e p q' ∧ Same q q' := by
  have hcl := hL.closedLevel
  obtain ⟨P, h1, h2, hP, hh1, hh2, hg, hc⟩ := h
  obtain ⟨S, s, f1, f2, hS, hs, hf1, hf2, hSc, e1, e2⟩ :=
    exists_section_two K lam0 hcl.ls_lt.le hcl.inf hP h1 h2 hh1 hh2 p.card q.card
  let q' : LamType K lam0 B :=
    { N := S, g := f2.comp q.g, c := f2 q.c, mem := hS, strong := K.strong_trans _ _ q.strong hf2,
      card := hSc, out := fun y h => q.out y (f2.injective h) }
  refine ⟨q', ⟨f1, hf1, fun x => s.injective ?_, s.injective ?_⟩, ?_⟩
  · change s (f1 (p.g x)) = s (f2 (q.g (e x)))
    rw [e1, e2, hg]
  · change s (f1 p.c) = s (f2 q.c)
    rw [e1, e2, hc]
  · exact ⟨S, f2, Language.Embedding.refl K.τ S.carrier, hS, hf2, K.strong_refl _ hS,
      fun _ => rfl, rfl⟩

end LamType

/-! ## Structures on a fixed carrier of size λ₀ -/

/-- The fixed carrier of size λ₀. -/
abbrev TCar (lam0 : Cardinal.{u}) : Type u := lam0.ord.ToType

/-- The model with carrier `TCar λ₀` and structure `s`. -/
def TM (K : AbstractElementaryClass.{u}) {lam0 : Cardinal.{u}}
    (s : K.τ.Structure (TCar lam0)) : Model K.τ := ⟨TCar lam0, s⟩

/-- `f` is (the underlying function of) a strong embedding `TM s → TM s'`. -/
def SR (K : AbstractElementaryClass.{u}) {lam0 : Cardinal.{u}}
    (s s' : K.τ.Structure (TCar lam0)) (f : TCar lam0 → TCar lam0) : Prop :=
  ∃ e : Language.Embedding K.τ (TM K s).carrier (TM K s').carrier, (⇑e = f) ∧ K.Strong e

/-- A singleton type on the fixed carrier: realizing structure, base map, realization. -/
structure TType (K : AbstractElementaryClass.{u}) (lam0 : Cardinal.{u}) where
  /-- The structure on the canonical bounded carrier where the type is represented. -/
  s : K.τ.Structure (TCar lam0)
  /-- The function representing the map from the named base into the type's carrier. -/
  g : TCar lam0 → TCar lam0
  /-- The carrier point distinguished by the type code. -/
  c : TCar lam0

/-- A nonalgebraic type over the base structure `sA`. -/
def TType.Valid {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}}
    (sA : K.τ.Structure (TCar lam0)) (t : TType K lam0) : Prop :=
  K.Mem (TM K t.s) ∧ SR K sA t.s t.g ∧ ∀ y, t.g y ≠ t.c

/-- A base with a family of types over it (one spine per index). -/
structure TFan (K : AbstractElementaryClass.{u}) (lam0 : Cardinal.{u}) (Λ : Type u) where
  /-- The chosen bounded structure serving as common base of the family of type codes. -/
  sA : K.τ.Structure (TCar lam0)
  /-- The bounded type code attached to each index of the family. -/
  ty : Λ → TType K lam0

/-- The condition that the coded family represents types over the common base and has the required
properties. -/
def TFan.Valid {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}} {Λ : Type u}
    (F : TFan K lam0 Λ) : Prop :=
  K.Mem (TM K F.sA) ∧ ∀ η, (F.ty η).Valid F.sA

/-- A map of fans: a strong map of bases and, for each index, a strong map of realizing models
over it carrying the realization. -/
def TFan.Map {K : AbstractElementaryClass.{u}} {lam0 : Cardinal.{u}} {Λ : Type u}
    (F F' : TFan K lam0 Λ) (e : TCar lam0 → TCar lam0) (m : Λ → TCar lam0 → TCar lam0) : Prop :=
  SR K F.sA F'.sA e ∧ ∀ η, SR K (F.ty η).s (F'.ty η).s (m η) ∧
    (∀ x, m η ((F.ty η).g x) = (F'.ty η).g (e x)) ∧ m η (F.ty η).c = (F'.ty η).c

end
end AEC
