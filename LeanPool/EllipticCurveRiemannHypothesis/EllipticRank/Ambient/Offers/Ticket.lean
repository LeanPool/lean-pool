/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.FrontDesk
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Supply.Listing

/-! # Tickets and their rates and fees -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
namespace Playhouse
variable (z : Playhouse)

/-- The menu is nonempty. -/
@[internal] def Open := ℙᵖ(Nonempty P.U)

/-- Ticket indices: each specifies a mask key. -/
@[internal] def Tickets : Obj := ℙᵖ(P.U)

/-- The type of elements of the object of tickets `z.Tickets`. -/
abbrev Ticket := z.Tickets.El

/-- The rate `(P.item k).e` of the ticket `k` as a nonstandard real. -/
@[internal] def rate (k : z.Ticket) : ℝˢ := ℙᵖ((P.item k).e)
/-- The fee `(P.item k).h` of the ticket `k` as a nonstandard real. -/
@[internal] def fee (k : z.Ticket) : ℝˢ := ℙᵖ((P.item k).h)
/-- The parameter `P.rods` as a nonstandard real. -/
@[internal] def rods : ℝˢ := ℙᵖ(P.rods)
/-- The parameter `P.rent` as a nonstandard real. -/
@[internal] def rent : ℝˢ := ℙᵖ(P.rent)
/-- The parameter `P.par` as a nonstandard real. -/
@[internal] def par : ℝˢ := ℙᵖ(P.par)
/-- The parameter `P.coeff` as a nonstandard real. -/
@[internal] def coeff : ℝˢ := ℙᵖ(P.coeff)

end Playhouse

namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- Sticker guarantee. -/
@[internal] def Print (k : z.Ticket) :=
  ℙᵖ(f.Print (P.item k).sku P.tix)

/-- The ticket `P.index f e h` for the advert `f` and parameters `e`, `h`, given an opening `start`.
-/
@[internal] def index (e h : ℝˢ) (start : z.Open) : z.Ticket :=
  ℙᵖ(letI := start; P.index f e h)

/-- In stock at requested benchmarks, by minimax regret indexing. -/
def Stock (e h : ℝˢ) :=
  ∃ start,
    f.Print (f.index e h start) ∧
    e ≤ₐ[Ceiling.v] z.rate (f.index e h start) ∧
    z.fee (f.index e h start) ≤ₐ[Ceiling.v] h

/-- The proposition `f.Backed r p` that the advert is backed at `r` and `p`. -/
@[internal] def Backed (r p : ℝˢ) :=
  ℙᵖ(f.Backed r p)

variable [z.OffBook] {f}

/-- Sufficient to show an actual supply attaining the benchmarks
(after unit conversion and negligible errors). -/
theorem stock (fit : f.Fit) {e h r p : ℝˢ} (s : f.Backed r p)
    (me : Ceiling.Mod e) (mh : Ceiling.Mod h)
    (er : e ≤ₐ[Ceiling.v] r / z.par) (ph : p / z.rent ≤ₐ[Ceiling.v] h) :
    f.Stock e h := by
  let a := max (min e (r / z.par)) 0
  let b := max (p / z.rent) h
  have ea : a ≤ max (r / z.par) 0 := max_le_max (min_le_right ..) le_rfl
  have pb : p / z.rent ≤ b := le_max_left ..
  have mm : 0 ≤ a ∧ Ceiling.Mod a ∧ Ceiling.Mod b := by
    unfold a b
    trop only [me,mh,ph]
  have gap : max (e - a) (b - h) ≤ₐ[Ceiling.v] 0 := by
    unfold a b
    trop only [er,ph]
  have caps : (0 < (z.n : ℝˢ)) ∧ (0 ≤ a ∧ a ≤ z.dialG^4) ∧
      b ≤ z.dialG^4 ∧ |a| ≤ (z.n : ℝˢ)^2 ∧ |b| ≤ (z.n : ℝˢ)^2 := by
    trop only [mm,z.facts.2.1,z.dialG_eq]
  let loss := max (e - a) (b - h) + z.tix
  have low : loss ≤ₐ[Ceiling.v] 0 := by
    unfold loss; trop only [gap,z.facts.2.1,z.weather.2.2.2.2]
  suffices z.Open ∧ ∀ start,
      f.Print (f.index e h start) ∧
      e - z.rate (f.index e h start) ≤ loss ∧ z.fee (f.index e h start) - h ≤ loss by
    obtain ⟨start,check⟩ := this
    obtain ⟨q,ea',pb'⟩ := check start
    refine ⟨start,q,?_⟩
    trop only [low,ea',pb']
  have retail := z.retail
  have score := z.score
  have wide := fit.widths
  have box := fit.box
  unfold loss
  pstd with retail score wide box ea pb caps s
  obtain ⟨pos,ac,bc,ae,bh⟩ := caps
  have := score.laws
  obtain ⟨i,q,ab,bb⟩ := f.list pos (fun a => (wide a).2) s ea pb ac bc
  rw [←ab] at ae
  rw [←bb] at bh
  have start : Nonempty P.U := by
    obtain ⟨j,_⟩ := retail f box i q ae bh
    exact ⟨j⟩
  refine ⟨start,fun _ => ?_⟩
  rw [←ab,←bb]
  exact P.toProgram.index_spec retail box q ae bh e h

end Advert

end OAI.NumberTheory.EllipticRank.Casting
