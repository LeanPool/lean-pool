/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Kiln.Pane

/-! # Pairs of batches -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi Input.pairShape
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch
variable (ω : Oracle.Eye) (v : Mode z)
variable (x : Batch a) (y : Batch b)

/-- The internal form of the product batch `x.prod y`. -/
@[internal] def pair : Batch (prod a b) := ★(x.prod y)

@[simp] theorem depth_pair : (x.pair y).depth = max x.depth y.depth := by
  fqstd
  apply eq_of_forall_ge_iff
  intro t
  rw [max_le_iff,dmax_le,dmax_le,dmax_le]
  constructor
  · exact fun ⟨h,a⟩ => ⟨⟨h,fun _ => a (.inl _)⟩,⟨h,fun _ => a (.inr _)⟩⟩
  · rintro ⟨⟨h,a⟩,_,b⟩
    refine ⟨h,?_⟩
    rintro (_|_)
    · exact a _
    · exact b _

variable {x y}

theorem Ready.pair (h : x.Ready) (k : y.Ready) : (x.pair y).Ready :=
  (Stage.Sound.prod h k).project (by standardize; exact ⟨_, .of_reindex (x.prodView y).symm⟩)

/-- Batch pair gives product by same depiction. -/
theorem pane_pair (h : x.Ready) (k : y.Ready) :
    (x.pair y).pane ω v (h.pair k) = (x.pane ω v h).prod (y.pane ω v k) := by
  refine Shows.eq ((shows ω v _ (h.pair k)).same ?_) ((x.shows _ _ h).prod (y.shows _ _ k))
  standardize
  refine ⟨x.prodView y,by rintro (_|_) <;> rfl,?_,fun _ => rfl⟩
  simp only [Kiln.glass, Mold.pair, Block.prod, Test.zero_pull, id_eq, add_zero]; exact .refl _

theorem sale_pair (h : x.Ready) (k : y.Ready) :
    (x.pair y).sale ω (h.pair k) = (x.sale ω h).prod (y.sale ω k) :=
  pane_pair ..

theorem zone_pair (h : x.Ready) (k : y.Ready) :
    (x.pair y).zone (h.pair k) = (x.zone h).prod (y.zone k) :=
  sale_pair ..

theorem rate_pair (h : x.Ready) (k : y.Ready) :
    (x.pair y).rate ω = x.rate ω + y.rate ω := by
  rw [← sale_dim ω _ (h.pair k), sale_pair ω h k,HX.Zone.dim_prod,sale_dim,sale_dim]

theorem Clear.pair {r : z.Voices a} {s : z.Voices b}
    (h : x.Clear r) (k : y.Clear s) :
    (x.pair y).Clear (z.prodVoice r s) := by
  have l := h.1.pair k.1
  refine ⟨l,fun ω => ?_⟩
  rw [rate_pair ω h.1 k.1]
  let t := z.prodVoice r s
  let c := (x.pair y).stage
  let f : Scan (c.prod c) := ★(⟨_,fun u => (t.code u.1 - t.code u.2).1⟩)
  let g : Scan (c.prod c) := ★(⟨_,fun u => (t.code u.1 - t.code u.2).2⟩)
  have ready := Stage.Sound.prod l l
  refine (Scan.pair_le ω _ f g ready ?_).trans (le_trans (le_of_eq ?_) (add_le_add (h.2 ω) (k.2 ω)))
  · standardize; exact fun _ _ a b => Prod.ext a b
  refine congrArg₂ _ (f.marginal ω _ ready ?_) (g.marginal ω _ ready ?_)
  · standardize
    have p := (Ctx.Project.fst _ _).comp (.of_reindex (x.prodView y))
    exact ⟨_,p.prod p,fun _ _ => Iff.rfl⟩
  · standardize
    have p := (Ctx.Project.snd _ _).comp (.of_reindex (x.prodView y))
    exact ⟨_,p.prod p,fun _ _ => Iff.rfl⟩

end Batch
end OAI.NumberTheory.EllipticRank.Forge
