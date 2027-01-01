/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.View
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Extract
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Prox
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Mesh
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Stock
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Round

/-!
# Projection in boxes at reduced precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth HX
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

namespace Obj

variable {s : Grain G} {d : ℝˢ} (V : (C.views g).Obj)

/-- Rounding at mesh tiny for the view is invisible. -/
theorem project_round {X : V.carrier.Flag} (w : X.Within s.lo s.hi)
    (u : s.Pick) (hd : g.Tiny d) (f : s.Fine d)
    {hx : X.Fits g} {hy : (X.round u).Fits g} :
    V.project (X.round u) hy = V.project X hx := by
  have m : g.Mod d := by trop
  obtain ⟨l,r⟩ := w.round_bounds u f (V.up m)
  have l' := V.project_mono (hx := hx.shift m.neg) (hy := hy) l
  have r' := V.project_mono (hx := hy) (hy := hx.shift m) r
  rw [V.project_shift hx m.neg,show g.res (-d) = 0 by rtrop, Pt.shift_zero] at l'
  rw [V.project_shift hx m,show g.res d = 0 by rtrop, Pt.shift_zero] at r'
  exact le_antisymm r' l'

theorem exists_project_on {b} (lo : s.lo = -b) (hi : s.hi = b)
    (m : g.Mod b) (hd : g.Tiny d) (f : s.Fine d) {p : V.Pt} (hp : p.box (g.res b)) :
    ∃ X hx, X.On s ∧ V.project X hx = p := by
  obtain ⟨X,hx,w,rfl⟩ := V.exists_project_box m (by trop [s.lo_le_hi]) hp
  have u := X.round_on s.ends
  have r := u.within.fits (g := g) (by trop) (by trop)
  exact ⟨_,r,u,V.project_round (by rw [lo,hi]; exact w) _ hd f⟩

end Obj

end OAI.NumberTheory.RankCircuits.Arena

namespace OAI.NumberTheory.RankCircuits.HX
open Arena NSA Growth

variable {G g : Scale} {κ : HX.Sig G}

/-- Mint boxes in any separated view. -/
theorem view_stock (C : HX G κ) [C.FullStock] (sep : g < G) :
    BoxStock (C.views g) := by
  constructor
  intro P v a lv p
  obtain ⟨b,m,n,e⟩ : ∃ b, g.Mod b ∧ 0 ≤ b ∧ g.res b = a :=
    ⟨max a.val 0, by rtrop, by trop, by rtrop⟩
  subst a
  have mb : G.Mod b := by trop
  obtain ⟨s,lo,hi,f⟩ := Grain.exists_fine G (-b) b G.v⁻¹ (by trop) (by trop)
  have t : g.Tiny G.v⁻¹ := by trop
  have w (i : P) (X : (v i).carrier.Flag) (h : X.On s) : X.box b := by
    simpa only [lo,hi] using h.within
  refine (Obj.Flag.minted_on (fun i => (v i).carrier) (fun _ => s)).image
    (fun i X => ⟨(v i).project X.val ((w i _ X.property).fits m),
        (v i).box_project m (w _ _ X.property)⟩)
    (by rich) ?_ ?_
  · rintro i ⟨Y,h⟩
    obtain ⟨X,_,r,e⟩ := (v i).exists_project_on lo hi m t f h
    exact ⟨⟨X,r⟩,Subtype.ext e⟩
  · intro J r hr y hy
    obtain ⟨x,hx,h,e⟩ := Arena.Obj.rich_projects hy.subtype_val
    refine ⟨fun j => ⟨_, ((x j).clip b mb).round_on s.ends⟩, by rich,
      funext fun j => Subtype.ext ?_⟩
    symm
    refine ((v _).project_round (by rw [lo,hi]; exact Obj.Flag.clip_box n) _ t f
      (hx := Obj.Flag.fits_clip m n)).trans ?_
    rw [(v _).project_clip (h j) m n,←congrFun e j]
    exact (y j).property.clip

end OAI.NumberTheory.RankCircuits.HX
