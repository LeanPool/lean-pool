/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Syntax
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Capacity of the fund of an alphabet

Which types embed in the fund of an alphabet, and injectivity of the resulting sockets and
channels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine.Alphabet
open Cardinal Function

universe u v
variable {s : Alphabet}

open scoped Classical in
instance : Infinite s.Fund :=
  Infinite.of_injective _ (Sum.inl_injective (α := ℕ))

open scoped Classical in
instance : Infinite s.Store :=
  Infinite.of_injective (fun x : s.Fund => Store.mk ⟨0,0,0,x⟩ x) (by intro _ _ e; cases e; rfl)

open scoped Classical in
/-- The type `α` embeds in the fund `s.Fund` of the alphabet. -/
def Fits (s : Alphabet) (α : Type*) : Prop := Nonempty (α ↪ s.Fund)

namespace Fits

variable {α : Type u} {β : Type v}

open scoped Classical in
theorem fund : s.Fits s.Fund := ⟨.refl _⟩

open scoped Classical in
theorem direct (f : α → s.Fund) (i : Injective f) : s.Fits α := ⟨⟨f,i⟩⟩

open scoped Classical in
theorem inj (f : α → β) (h : s.Fits β) (i : Injective f) : s.Fits α :=
  direct _ ((Classical.choice h).injective.comp i)

open scoped Classical in
theorem surj (f : α → β) (h : s.Fits α) (i : Surjective f) : s.Fits β :=
  inj _ h (injective_surjInv i)

open scoped Classical in
theorem prod (h : s.Fits α) (k : s.Fits β) : s.Fits (α × β) := by
  apply inj _ ?_ ((Classical.choice h).prodMap (Classical.choice k)).injective
  change #(s.Fund × s.Fund) ≤ #s.Fund
  rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk _)]

open scoped Classical in
theorem sigma {γ : α → Type*} (h : s.Fits α) (k : ∀ x, s.Fits (γ x)) :
    s.Fits (Σ x, γ x) :=
  inj (fun p => (p.1,Classical.choice (k p.1) p.2)) (h.prod fund)
    (by
      rintro ⟨x,y⟩ ⟨x',y'⟩ e
      obtain rfl : x = x' := congrArg Prod.fst e
      obtain rfl : y = y' := (Classical.choice (k x)).injective (congrArg Prod.snd e)
      rfl)

open scoped Classical in
theorem list (h : s.Fits α) : s.Fits (List α) := by
  apply inj _ ?_ (List.map_injective_iff.mpr (Classical.choice h).injective)
  change #(List s.Fund) ≤ #s.Fund
  exact (mk_list_le_max _).trans (max_le (aleph0_le_mk _) le_rfl)

open scoped Classical in
theorem option (h : s.Fits α) : s.Fits (Option α) :=
  surj List.head? h.list (by
      rintro (_|x)
      · exact ⟨[],rfl⟩
      · exact ⟨[x],rfl⟩)

open scoped Classical in
theorem finset (h : s.Fits α) : s.Fits (Finset α) :=
  surj List.toFinset h.list (fun x => ⟨x.toList,by simp⟩)

open scoped Classical in
theorem nat : s.Fits ℕ :=
  direct (fun x => (Sum.inl x)) (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem real : s.Fits ℝ :=
  direct (fun x => (Sum.inr (Sum.inl x))) (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem tag : s.Fits s.Tag :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inl x)))) (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem target : s.Fits s.Target :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem coef {k} {a} : s.Fits (s.Coef k a) :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k,a,x⟩))))))
      (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem sensor {a} : s.Fits (s.Sensor a) :=
  direct (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a,x⟩))))))
      (by intro _ _ e; cases e; rfl)

open scoped Classical in
theorem owner : s.Fits s.Owner :=
  inj (fun x => (x.time,x.level,x.nonce,x.handle))
    (real.prod (nat.prod (nat.prod fund))) (by rintro ⟨⟩ ⟨⟩; simp)

open scoped Classical in
theorem store : s.Fits s.Store :=
  inj (fun x => (x.owner,x.localId)) (owner.prod fund) (by rintro ⟨⟩ ⟨⟩; simp)

open scoped Classical in
theorem key : s.Fits s.Key :=
  inj (fun x => (x.tag,x.time,x.store)) (tag.prod (real.prod store)) (by rintro ⟨⟩ ⟨⟩; simp)

open scoped Classical in
theorem expr {a} : s.Fits (s.Expr a) := by
  let spell (k : Σ i : s.Key, s.Coef i.tag a) : s.Expr a := DFinsupp.single k.1 k.2
  apply surj (fun l => (l.map spell).sum) ((key.sigma fun _ => coef).list)
  intro x
  induction x using DFinsupp.induction with
  | h0 => exact ⟨[],rfl⟩
  | ha i b _ _ _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨⟨i,b⟩::l,by simp [spell]⟩

open scoped Classical in
theorem claim : s.Fits s.Claim :=
  surj (fun p : Σ a : s.Target, s.Sensor a × ℝ × s.Expr a =>
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
    (target.sigma fun _ => sensor.prod (real.prod expr))
    fun c => ⟨⟨c.target,c.sensor,c.offset,c.expr⟩,rfl⟩

open scoped Classical in
theorem message : s.Fits s.Message :=
  inj (fun x => (x.parents,x.guard,x.tie))
    (owner.finset.prod (claim.finset.prod
      (target.sigma fun _ => sensor.prod (expr.prod expr)).option))
    (by rintro ⟨⟩ ⟨⟩; simp)

end Fits

open scoped Classical in
instance : Inhabited s.Owner :=
  ⟨⟨0,0,0,Sum.inl 0⟩⟩

open scoped Classical in
/-- The socket of the owner `o`, sending a store to the pair of `o` with its code in the fund. -/
def Owner.socket (o : s.Owner) : s.Socket :=
  let f : s.Store ↪ s.Fund := Classical.choice Fits.store
  ⟨fun x => ⟨o, f x⟩,fun _ _ h => f.injective (congrArg Store.localId h)⟩

open scoped Classical in
@[simp] theorem Owner.socket_owner (o : s.Owner) (x : s.Store) :
    (o.socket x).owner = o := rfl

open scoped Classical in
/-- The embedding of the messages of the alphabet `s` into its fund. -/
def messageCode (s : Alphabet) : s.Message ↪ s.Fund :=
  Classical.choice Fits.message

/-! Memory partitioning -/

open scoped Classical in
theorem partition_exists (I : Type) [Finite I] [Nonempty I] :
    Nonempty (I × s.Store ≃ s.Store) := by
  rw [← Cardinal.eq, mk_prod, lift_id'.{0,1}]
  apply Cardinal.mul_eq_right (aleph0_le_mk _)
  · refine le_trans ?_ (aleph0_le_mk _)
    simp
  · simp

open scoped Classical in
/-- The socket for index `i` of the index type `I`, using a partition of the stores when `I` is
finite and the identity otherwise. -/
def channel (s : Alphabet) (I : Type) (i : I) : s.Socket :=
  if h : Finite I then by
    letI := h; haveI : Nonempty I := ⟨i⟩
    let e : I × s.Store ≃ s.Store := Classical.choice (partition_exists I)
    exact ⟨fun x => e (i,x), fun _ _ he => congrArg Prod.snd (e.injective he)⟩
  else Embedding.refl _

variable {I : Type} [Finite I]

open scoped Classical in
theorem channel_joint : Injective (Function.uncurry fun i : I => ⇑(s.channel I i)) := by
  rcases isEmpty_or_nonempty I with h | h
  · rintro ⟨i,_⟩; exact isEmptyElim i
  simp only [channel,dite_eq_left (inferInstance : Finite I)]
  exact (Classical.choice (partition_exists (s := s) I)).injective

open scoped Classical in
theorem channel_surj [Nonempty I] (x : s.Store) : ∃ i y, s.channel I i y = x := by
  obtain ⟨⟨i,y⟩,e⟩ := (Classical.choice (partition_exists (s := s) I)).surjective x
  simp only [channel,dite_eq_left (inferInstance : Finite I)]
  exact ⟨i,y,e⟩

end OAI.NumberTheory.EllipticRank.Engine.Alphabet
