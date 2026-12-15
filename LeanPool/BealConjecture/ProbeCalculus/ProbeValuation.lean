/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.ProbeLattice
public import LeanPool.BealConjecture.Cone.Costs
public import LeanPool.BealConjecture.ProbeCalculus.ProbePort

/-! # Probe Valuation in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

open scoped Classical in
theorem prod_body (P : Raw L X) (Q : Raw L Y) (i : ι) :
    (P.prod Q).b i = (P.b i).comap (fun p => (p.1.1,p.2.1)) +
      (Q.b i).comap (fun p => (p.1.2,p.2.2)) := rfl

variable (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i)

open scoped Classical in
theorem ask_body (i : ι) :
    (P.ask Q f).b i = ((P.prod Q).b i).comap (fun z => ((z.1, f i z.1), z.2)) := rfl

open scoped Classical in
theorem tr_body (I : Sector) (i : ι) :
    (P.tr I Q f).b i = ((P.prod Q).b i).comap
      (fun z => ((z.2.1,z.1 + f i z.2.1), z.2.2)) := rfl

open scoped Classical in
theorem seed_ask : (P.ask Q f).seed = (P.prod Q).seed := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, seed_b, ask_body, Body.comap_comap]
  simp only [Function.comp_def, map_zero]
  rfl

open scoped Classical in
theorem seed_tr (I : Sector) : (P.tr I Q f).seed = (P.ask Q f).port I := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, port_b, tr_body, ask_body, Body.comap_comap]
  simp only [Function.comp_def, zero_add]

open scoped Classical in
theorem port_ask (I : Sector) :
    ((P.ask Q f).port I).Iso ((P.port I).att Q (fun i z => f i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun i => by
    rw [Ctx.att_b, port_b, port_b, ask_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

open scoped Classical in
/-- The equivalence used to reindex the translated raw probe. -/
def trEquiv (i : ι) :
    Y i × X i × (P.Y i × Q.Y i) ≃ (X i × P.Y i) × (Y i × Q.Y i) where
  toFun z := ((z.2.1,z.2.2.1),(z.1 + f i z.2.1,z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

open scoped Classical in
theorem port_tr (h : I ≤ J) :
    ((P.port I).prod (Q.port J)).Iso ((P.tr I Q f).port J) (trEquiv P Q f) where
  env := .of_forall fun i => Env.isIso_iff.mpr ⟨by
    rintro _ _ _ ⟨hy,hx,hp,hq⟩
    exact ⟨⟨hx,hp⟩, fun k => congrArg₂ (·+·) (hy k)
      (congrArg (f i) (hx (h.trans k))), hq⟩, by
    rintro _ _ _ ⟨⟨hx,hp⟩,hy,hq⟩
    exact ⟨fun k => congrArg₂ (·-·) (hy k) (congrArg (f i) (hx (h.trans k))),hx,hp,hq⟩⟩
  body := .of_forall fun i => by
    rw [Ctx.prod_b, port_b, port_b, port_b, tr_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

open scoped Classical in
theorem len_ask (I : Sector) :
    (P.ask Q f).len I = P.len I + (P.port I).inc Q (fun i z => f i z.1) := by
  rw [len, len, Ctx.inc, ← (port_ask P Q f I).price, seed_ask, seed_price_prod]
  abel

open scoped Classical in
theorem len_ask_add_tr (h : I ≤ J) :
    (P.ask Q f).len I + (P.tr I Q f).len J = P.len I + Q.len J := by
  unfold len
  rw [seed_tr, (port_tr P Q f h).price, Ctx.price_prod, seed_ask, seed_price_prod]
  abel

end Raw

open scoped Classical in
/-- The capacity for the probe model, given by `P.len - (Probe.tap a : Probe L I X).len`. -/
def Probe.cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (Probe.tap a : Probe L I X).len

namespace Probe

open scoped Classical in
/-- The defect for the probe model, given by `(P ⊔ Q).len - Q.len`. -/
def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

open scoped Classical in
/-- The close condition, expressed by `P.defect Q ≤ d ∧ Q.defect P ≤ d`. -/
def Close (P Q : Probe L I X) (d : Asymptotic u) : Prop :=
  P.defect Q ≤ d ∧ Q.defect P ≤ d

open scoped Classical in
theorem len_ask_add_tr (P : Probe L I X) (Q : Probe L J Y)
    (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    (P.ask Q f).len + (P.tr Q f).len = P.len + Q.len := by
  rw [ask, tr, len_mk, len_mk]
  rw [len_def P, len_def Q]
  exact P.rep.len_ask_add_tr Q.rep f h

open scoped Classical in
theorem len_sup_add_len_inf (P Q : Probe L I X) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  len_ask_add_tr P Q (fun _ => .id _) le_rfl

open scoped Classical in
theorem defect_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = (Q.port I).inc P (fun _ => Prod.fst) := by
  rw [defect, sup_comm, ← ask_id, ← mk_ask _ _ _ le_rfl, len_mk, len_mk,
    Raw.len_ask, add_sub_cancel_left]
  rfl

end Probe

open scoped Classical in
theorem Ctx.inc_le_defect {P Q : Raw L X} {Γ : Ctx L C} {x : ∀ i, C i → X i}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Probe.mk I P).defect (Probe.mk I Q) := by
  rw [Probe.defect_mk]
  exact inc_le_port P hx hq

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
