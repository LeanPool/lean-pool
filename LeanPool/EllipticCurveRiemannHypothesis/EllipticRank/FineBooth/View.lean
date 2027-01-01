/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Closeup
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Cockpit.Pilot

/-! # Views, shifts and held points -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX

variable {z : Archive}

/-- The scale `QS 36000000`. -/
@[trop_unfold] abbrev S := QS 36000000
/-- The refinement of `z.Z` at the scale `S`. -/
abbrev V (z : Archive) := z.Z.refine (h := S) (by trop)

/-- The drop from `V z` to `z.Z`. -/
def down : (V z).Drop z.Z := z.Z.drop (h := S) (by trop)
/-- The drop from `V z` to `z.High`. -/
def below : (V z).Drop z.High := z.High.drop (h := S) (by trop)

theorem down_below {x : (V z).Pt} (p : x.Fits gS) :
    z.Zdrop (down x) = below x := by
  -- composition of refinements
  obtain ⟨X,u,h⟩ := z.High.drops (h := S) (by trop) p
  have t := z.Z.drop_rep (h := S) (by trop) u (h.fits.up (by trop))
  exact (z.High.drop_rep (h := topS) (by trop) t h.fits).uniq h

instance : Fact (S < Camp.main.G) := ⟨by trop⟩

/-- A shift of the archive: a matrix `P` over the spectrum with `NF.OK P`, normalized height at most
`(Q 38000000)⁻¹`, whose strand is full. -/
structure Shift (z : Archive) where
  /-- The square matrix `P` over the spectrum defining the shift. -/
  P : z.k.mat z.Spect z.Spect
  ok : NF.OK P
  ht : NF.ht P / z.main.n ≤ (Q 38000000)⁻¹
  full : z.main.Full (z.k.strand _ P)

namespace Shift
variable (s : Shift z)

/-- The strand matrix of `s.P`. -/
abbrev mat : z.main.mat := z.k.strand _ s.P

theorem price : z.main.price s.mat ≤ (Q 38000000)⁻¹ := by
  apply (z.main.price_le ((z.k.clones_strand ..).ok s.ok)).trans
  exact (div_le_div_of_nonneg_right ((z.k.clones_strand ..).ht s.P) (by trop)).trans s.ht

theorem ready : z.main.ReadyPilot (z.main.vert s.mat) := by
  constructor
  · rw [z.main.priceB_vert]
    trop [s.price]
  intro σ
  rw [z.main.vert_apply]
  exact s.full

/-- The pilot of the vertex of the shift's matrix in `z.main`. -/
def pilot : (V z).carrier.Aut := z.main.pilot hiSlot (z.main.vert s.mat)
/-- The automorphism of `V z` acting through the shift's pilot. -/
def act : (V z).Aut := (V z).act s.pilot

theorem hom : s.pilot.hom = z.main.ver hiSlot s.mat := z.main.pilot_hom (by trop) s.ready

theorem commutes {B : z.main.branch} (r : z.main.ReadyPilot B)
    (c : ∀ σ, s.mat * B σ = B σ * s.mat) (x) :
    s.act ((V z).act (z.main.pilot hiSlot B) x) = (V z).act (z.main.pilot hiSlot B) (s.act x) := by
  have h : s.pilot * z.main.pilot hiSlot B = z.main.pilot hiSlot B * s.pilot := by
    apply HX.Obj.Iso.hom_injective
    have l : z.main.Live hiSlot := by trop
    rw [HX.Obj.Iso.hom_mul,HX.Obj.Iso.hom_mul,pilot,
      z.main.pilot_hom l s.ready,z.main.pilot_hom l r]
    refine (z.main.br_mul l s.ready.cheap r.cheap).symm.trans
      (Eq.trans ?_ (z.main.br_mul l r.cheap s.ready.cheap))
    congr 1
    standardize with c
    funext σ; exact c σ
  rw [act, ← Arena.Obj.Iso.mul_apply, ← Arena.Obj.act_mul,h,Arena.Obj.act_mul,
    Arena.Obj.Iso.mul_apply]

end Shift

/-- The point `x` is held: every shift fixes it. -/
def Held (x : (V z).Pt) := ∀ s : Shift z, s.act x = x

theorem start_hold {p : z.Z.Pt} (h : z.Gobo (Archive.actorTag z.E) p) :
    ∃ x : (V z).Pt, x.Fits gS ∧ down x = p ∧ Held x := by
  obtain ⟨x,b,e,u⟩ := h.closeup (g := S) (by trop)
  refine ⟨x,b,e,fun s => ?_⟩
  have a := Arena.Obj.leak_eq_owe (V := V z) (W := V z) s.pilot rfl x x
  have n : 0 ≤ NF.ht s.P := by standardize; exact rowHt_nonneg _
  rw [s.hom,u s.P s.ok (by trop [s.ht])] at a
  exact Pt.eq_of_le_of_tr_ge (by simpa using! a.symm) (by simp)

end Film
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
