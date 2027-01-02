/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Place
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAction

/-! # Label readings in saturated spectrum models -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

section
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}

namespace Store

open scoped Classical in
/-- Store can have x at no cost. -/
def Has (u : Store S p A) (x : Asset S p A) :=
  Free (issue u.val x) u.r

variable {x y : Asset S p A}

open scoped Classical in
@[simp] lemma root_has [Token y] : (root y).Has x ↔ x ≤ y := by
  simp [Has,free_iff]

open scoped Classical in
lemma Has.weaken (h : u.Has x) (le : y ≤ x) : u.Has y :=
  Free.weaken h (issue_mono _ le)

open scoped Classical in
lemma has_zero (u : Store S p A) : u.Has 0 := by simp [Has,free_zero]

open scoped Classical in
lemma Has.add (h : u.Has x) (g : u.Has y) : u.Has (x+y) := by
  rw [Has,map_add]; exact Free.add h g

open scoped Classical in
lemma has_add [Token x] [Token y] :
    u.Has (x+y) ↔ u.Has x ∧ u.Has y :=
  ⟨fun h => ⟨h.weaken (le_add_of_nonneg_right (token_nn _)),
    h.weaken (le_add_of_nonneg_left (token_nn _))⟩, fun h => h.1.add h.2⟩

open scoped Classical in
lemma le_of_sat [Token y]
    (h : ∀ u : Store S p A, Sat u → u.Has y → u.Has x) : x ≤ y :=
  root_has.mp (h _ (Classical.ofNonempty) (root_has.mpr le_rfl))

open scoped Classical in
lemma eq_of_sat [Token x] [Token y]
    (h : ∀ u : Store S p A, Sat u → (u.Has x ↔ u.Has y)) : x = y :=
  le_antisymm (le_of_sat fun _ s => (h _ s).mpr) (le_of_sat fun _ s => (h _ s).mp)

end Store

namespace Sat
variable (s : Sat u) (q : Place r T)

open scoped Classical in
/-- Saturated signal reading a model value. -/
structure Reads (x : s.R) (a : (s.model q).A) : Prop where
  eval : s.Eval r x
  eq : s.dense q (s.den r x) = a

open scoped Classical in
lemma reads_zero : s.Reads q 0 0 :=
  ⟨s.eval_zero r, by rw [den_zero,map_zero]⟩

open scoped Classical in
lemma reads_one : s.Reads q 1 1 :=
  ⟨s.eval_one r, by rw [den_one,map_one]⟩

open scoped Classical in
lemma reads_scalar (c : Cp p) :
    s.Reads q (algebraMap (Cp p) _ c) (algebraMap (Cp p) _ c) :=
  ⟨s.eval_scalar r c, by rw [den_scalar,AlgHom.commutes]⟩

namespace Reads
variable {s q} {x y : s.R} {a b : (s.model q).A}

open scoped Classical in
lemma norm (h : s.Reads q x a) : ‖s.den r x‖ = ‖a‖ := by
  rw [← h.eq, norm_dense]

open scoped Classical in
lemma tap (h : s.Reads q x a) {d : ℝ} (ha : ‖a‖ < exp (-d)) :
    s.Tapped (flat r d) x :=
  h.eval.tap (by rwa [h.norm])

open scoped Classical in
lemma le (h : s.Reads q x a) {d : ℝ} (g : s.Tapped (flat r d) x) :
    ‖a‖ ≤ exp (-d) :=
  h.norm ▸ g.norm_le

open scoped Classical in
lemma add (h : s.Reads q x a) (g : s.Reads q y b) :
    s.Reads q (x+y) (a+b) :=
  ⟨h.eval.add g.eval, by rw [h.eval.den_add g.eval, map_add, h.eq, g.eq]⟩

open scoped Classical in
lemma sub (h : s.Reads q x a) (g : s.Reads q y b) :
    s.Reads q (x-y) (a-b) :=
  ⟨h.eval.sub g.eval, by rw [h.eval.den_sub g.eval, map_sub, h.eq, g.eq]⟩

open scoped Classical in
lemma mul (h : s.Reads q x a) (g : s.Reads q y b) :
    s.Reads q (x*y) (a*b) :=
  ⟨h.eval.mul g.eval, by rw [h.eval.den_mul g.eval, map_mul, h.eq, g.eq]⟩

open scoped Classical in
lemma smul (h : s.Reads q x a) (c : Cp p) : s.Reads q (c • x) (c • a) :=
  ⟨h.eval.smul _, by rw [h.eval.den_smul, map_smul, h.eq]⟩

open scoped Classical in
lemma neg (h : s.Reads q x a) : s.Reads q (-x) (-a) :=
  ⟨h.eval.neg, by rw [h.eval.den_neg, map_neg, h.eq]⟩

open scoped Classical in
lemma pow (h : s.Reads q x a) (n : ℕ) : s.Reads q (x^n) (a^n) := by
  induction n with
  | zero => simpa using s.reads_one q
  | succ n ih => simpa [pow_succ] using ih.mul h

end Reads

end Sat

end

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {α X Y : Type}
variable [Finite α] [Nonempty α]
variable {u : Store S p (α → Cp p)}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}

namespace Store

open scoped Classical in
/-- The store `u` has the stamp of `f` at the site `r`. -/
def Held (u : Store S p (α → Cp p)) (r : S.Site) (f : α → X) :=
  u.Has (stamp S p r f)

variable {f : α → X} {g : α → Y}

open scoped Classical in
lemma held_const (a : X) : u.Held r (fun _ => a) := by
  rw [Held,stamp_const]; exact has_zero _

open scoped Classical in
lemma Held.mono (h : u.Held r f) (e : ∀ a b, f a = f b → g a = g b) : u.Held r g :=
  Has.weaken h (stamp_le _ _ _ e)

open scoped Classical in
lemma Held.comp (h : u.Held r f) (k : X → Y) : u.Held r (k ∘ f) :=
  h.mono fun _ _ => congrArg k

open scoped Classical in
lemma Held.prod (h : u.Held r f) (h' : u.Held r g) :
    u.Held r (fun a => (f a,g a)) := by
  rw [Held,← stamp_add]
  exact Has.add h h'

open scoped Classical in
lemma Held.map₂ (h : u.Held r f) (h' : u.Held r g) {Z : Type} (k : X → Y → Z) :
    u.Held r (fun a => k (f a) (g a)) :=
  (h.prod h').comp (Function.uncurry k)

open scoped Classical in
lemma held_pi {ι : Type} [Finite ι] {X : ι → Type} {f : ∀ i, α → X i}
    (h : ∀ i, u.Held r (f i)) : u.Held r (fun a i => f i a) := by
  let := Fintype.ofFinite ι
  rw [Held,← stamp_sum, Has,map_sum]
  exact free_sum fun i _ => h i

open scoped Classical in
lemma exists_rep :
    ∃ j : α → α, u.Held r j ∧
      ∀ {X : Type} {f : α → X}, u.Held r f → f ∘ j = f := by
  let F := {j : α → α // u.Held r j}
  let code := fun a (j : F) => j.val a
  have hc : u.Held r code := held_pi (fun j => j.property)
  refine ⟨_, hc.comp (Function.invFun code), ?_⟩
  intro X f hf
  funext a
  let k : F := ⟨_, hf.comp (Function.invFun f)⟩
  let b := Function.invFun code (code a)
  have e : Function.invFun f (f b) = Function.invFun f (f a) :=
    congrFun (Function.apply_invFun_apply (f:=code) (a:=a)) k
  change f b = f a
  simpa only [Function.apply_invFun_apply] using congrArg f e

variable (u r)

open scoped Classical in
/-- A chosen representative of the site `r`. -/
def rep := (exists_rep (u:=u) (r:=r)).choose

open scoped Classical in
lemma held_rep : u.Held r (u.rep r) :=
  (exists_rep (u:=u) (r:=r)).choose_spec.1

variable {u r}

open scoped Classical in
lemma Held.rep (h : u.Held r f) : f ∘ u.rep r = f :=
  (exists_rep (u:=u) (r:=r)).choose_spec.2 h

variable {f : α → Cp p}

omit [Nonempty α]

open scoped Classical in
lemma Held.tap (h : u.Held r f) (s : Sat u) {a : ℝ}
    (ha : ∀ i, ‖f i‖ ≤ exp (-a)) : s.Tapped (flat r a) (s.val f) := by
  apply (s.tapped_of_iff _ (u.val f)).mpr
  rw [← issue_tap]
  exact Has.weaken h (tap_stamp _ _ ha)

open scoped Classical in
lemma Held.eval (h : u.Held r f) (s : Sat u) : s.Eval r (s.val f) := by
  obtain ⟨c,hc⟩ := (Set.finite_range fun a => ‖f a‖).bddAbove
  exact (h.tap s (a:= -c) fun i => (hc (Set.mem_range_self i)).trans
    (by rw [neg_neg]; linarith [Real.add_one_le_exp c])).eval

open scoped Classical in
lemma Held.norm (h : u.Held r f) (s : Sat u) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, ‖f i‖ ≤ c) : ‖s.den r (s.val f)‖ ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  have e := Real.exp_log (hc.trans_lt hd)
  rw [← e, ← neg_neg (Real.log d)]
  exact (h.tap s fun i => by simpa [e] using (hf i).trans hd.le).norm_le

end Store

namespace Sat
variable (s : Sat u) (r)

open scoped Classical in
lemma rep_eval (f) : s.Eval r (s.val (f ∘ u.rep r)) :=
  ((u.held_rep r).comp f).eval s

open scoped Classical in
/-- The algebra homomorphism from functions `α → Cp p` to `s.D r` given by evaluating at a
representative and taking the class. -/
def leaf : (α → Cp p) →ₐ[Cp p] s.D r where
  toFun f := s.den r (s.val (f ∘ u.rep r))
  map_one' := by change s.den r (s.val 1) = 1; rw [map_one,den_one]
  map_zero' := by change s.den r (s.val 0) = 0; rw [map_zero,den_zero]
  map_add' f g := by rw [← (s.rep_eval r f).den_add (s.rep_eval r g), ← map_add]; rfl
  map_mul' f g := by rw [← (s.rep_eval r f).den_mul (s.rep_eval r g), ← map_mul]; rfl
  commutes' c := by
    change s.den r (s.val (algebraMap (Cp p) _ c)) = _
    rw [AlgHom.commutes, den_scalar]

variable {r} (q : Place r T)

open scoped Classical in
/-- Symbol in the sat model, using an arbitrary retraction onto held codes. -/
def symbol : (s.model q).Symbol α where
  val := (s.dense q).comp (s.leaf r)
  bound f _ hc hf := by
    rw [AlgHom.comp_apply, norm_dense]
    exact ((u.held_rep r).comp f).norm s hc (fun _ => hf _)

open scoped Classical in
lemma symbol_reads {f} (h : u.Held r f) :
    s.Reads q (s.val f) ((s.symbol q).val f) := by
  refine ⟨h.eval s,?_⟩
  change _ = s.dense q (s.den r (s.val (f ∘ u.rep r)))
  rw [h.rep]

open scoped Classical in
lemma ghost_symbol_reads {f} (h : u.Held r f) (i : ℤ) :
    s.Reads q (s.val (fun a => W.ghost i (f a))) (W.ghost i ((s.symbol q).wval f)) := by
  rw [Model.Symbol.ghost_wval]
  exact s.symbol_reads q (h.comp _)

end Sat

namespace View

variable (v : View F x r) (s : Sat u)

open scoped Classical in
/-- The symbol of `s` at the view's place. -/
abbrev symbol : (v.model s).Symbol α := s.symbol v.place

open scoped Classical in
/-- Projected Witt evaluation. -/
def wproj (U : Set F.M) : (α → Ainf p) →ₗ[Ainf p] W p (v.model s).A :=
  ((v.model s).wact.e v.base U).comp (v.symbol s).wval.toLinearMap

open scoped Classical in
lemma wproj_apply (U : Set F.M) (f) :
    v.wproj s U f = (v.model s).wact.e v.base U ((v.symbol s).wval f) := rfl

end View
end OAI.NumberTheory.BSD.RADCOM.Dusk
