/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Mix

/-! # Hinge permutations and projections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
namespace Hinge

variable {I W : NSA.Obj.{0}}

namespace Std
/-- The permutation of `I × W` that, for a ticket `s`, applies `e`, `d s.2` or `c s.2` according to
the two Boolean bits of the ticket. -/
def move {I W : Type} (c d : W → Equiv.Perm W) (e : Equiv.Perm (I × W))
    (s : (Bool × Bool) × W) : Equiv.Perm (I × W) :=
  if s.1.1 then
    if s.1.2 then e else (Equiv.refl I).prodCongr (d s.2)
  else (Equiv.refl I).prodCongr (c s.2)
end Std

/-- The ticket type `(Bit ×ᵢ Bit) ×ᵢ W`. -/
abbrev Ticket (W : NSA.Obj.{0}) := (Bit ×ᵢ Bit) ×ᵢ W

/-- The side of a ticket, its first Boolean bit `ifst (ifst s)`. -/
def side (s : Ticket W) := ifst (ifst s)

variable (c d : Net W W) (e : HPerm (I ×ᵢ W))

/-- The internal net `I ×ᵢ W → Ticket W` transferring the standard `move c d e`. -/
@[internal] def move : Net (I ×ᵢ W) (Ticket W) := ★(Std.move c d e)

variable [Testable I] [Nonempty I] [Testable W] [Nonempty W]
variable (F : (I ×ᵢ W) → V.Flag) (l : Legal F)
include l

theorem cost :
    4 * edge (move c d e) F =
      2 * ravg (fun i => edge c (fun w => F (ipair i w))) +
      ravg (fun i => edge d (fun w => F (ipair i w))) +
      gap F (fun z => F (e z)) := by
  unfold edge
  rw [ravg_pair _,ravg_pair _,ravg_bit _,ravg_bit _,ravg_bit _]
  rw [ravg_swap (I:=I) _,ravg_swap (I:=I) _]
  focus_sum; intro u
  unfold gap
  rw [ravg_pair _,ravg_pair _,ravg_pair _,ravg_pair _,ravg_pair _]
  focus_sum; intro i; focus_sum; intro w
  have h0 (b) : move c d e (ipair (ipair (std false) b) u) (ipair i w) = ipair i (c u w) := by
      standardize; rfl
  have h1 : move c d e (ipair (ipair (std true) (std false)) u) (ipair i w) = ipair i (d u w) := by
      standardize; rfl
  have h2 : move c d e (ipair (ipair (std true) (std true)) u) = e := by standardize; rfl
  rw [h0,h0,h1,h2]; ring

omit l in
theorem residual (both : ∀ w, Function.Bijective fun u => c u (d u w))
    (A : W → V.Flag) (lA : Legal A) :
    variance A ≤ 2 * edge d A + 2 * edge c A := by
  have h :
      variance A = ravg fun u => ravg fun w => (A w).d (A (c u (d u w))) ^ 2 := by
    unfold variance; symm; rw [ravg_swap _]; congr; funext w
    exact ravg_reindex _ (by legal) (both w) (f:=fun x => (A w).d (A x)^2) (by legal)
  rw [h]; unfold edge
  focus_sum; intro u
  rw [←ravg_equiv (d u) (fun x => (A x).d (A (c u x)) ^ 2)]
  focus_sum; intro; exact d_sq_tri ..

variable {J : NSA.Obj.{0}} [Testable J] [Nonempty J]

omit l in
/-- The predicate that the net `p` projects through `e`: for every legal family `A`, `edge p A`
equals the gap between `A ∘ ifst` and `A ∘ ifst ∘ e`. -/
def Projects (p : Net I J) (V : C.Obj) (e : HPerm (I ×ᵢ W)) : Prop :=
  ∀ A : I → V.Flag, Legal A →
    edge p A = gap (fun z => A (ifst z)) (fun z => A (ifst (e z)))

theorem hinge {p : Net I J} (h : Projects p V e) :
    ravg (fun w => edge p (fun i => F (ipair i w))) ≤
      6 * ravg (fun i => variance (fun w => F (ipair i w))) +
      4 * gap F (fun z => F (e z)) := by
  let fw (w : W) (z : I ×ᵢ W) := F (ipair (ifst z) w)
  have eq : ravg (fun w => gap (fw w) F) =
      ravg (fun i => variance (fun w => F (ipair i w))) := by
    unfold variance gap; symm; rw [ravg_swap _]
    congr; funext w; symm; rw [ravg_pair _]; simp [fw]
  rw [←eq]; focus_sum; intro w; rw [h _ (by legal)]
  exact gap_shift e (fw w) F (by legal) (by legal)

omit l in
/-- Lift expansion to product with residual data, via moves for refreshing
the residual (in two steps) and a move projecting to the original edge cost. -/
theorem mild {p : Net I J} {a : Clock G} (ex : Expands a.d V p)
    (both : ∀ w, Function.Bijective fun u => c u (d u w))
    (h : Projects p V e) : Mix.Mild a V (move c d e) := by
  intro F l v
  have ex' :
      ravg (fun w => variance (fun i => F (ipair i w))) ≤ₐ[a.d]
        100 * ravg (fun w => edge p (fun i => F (ipair i w))) := by
    focus_sum; intro; exact ex _ (by legal) (fun _ => v _)
  have r : ravg (fun i => variance (fun w => F (ipair i w))) ≤
      2 * ravg (fun i => edge d (fun w => F (ipair i w))) +
      2 * ravg (fun i => edge c (fun w => F (ipair i w))) := by
    focus_sum; intro; exact residual c d both _ (by legal)
  have n (s : Net W W) : 0 ≤ ravg (fun i => edge s (fun w => F (ipair i w))) := by
    focus_sum; intro; exact edge_nonneg _ _
  trop only [ex',r,variance_pair F,cost c d e F l,hinge e F l h,n c,n d,
    gap_nonneg F (fun z => F (e z))]

end Hinge

theorem Mix.Mild.equiv {I I' J : NSA.Obj.{0}} [Testable I] [Nonempty I]
    [Testable I'] [Nonempty I'] [Testable J] [Nonempty J]
    {p : Net I J} {p' : Net I' J} {c : Clock G}
    (m : Mix.Mild c V p) (e : HEquiv I I')
    (eq : ∀ j i, p' j (e i) = e (p j i)) : Mix.Mild c V p' := by
  intro F l v
  rw [←variance_equiv e F,←edge_equiv e p' p eq F]
  exact m _ (by legal) (fun _ => v _)

end OAI.NumberTheory.EllipticRank.SAM
