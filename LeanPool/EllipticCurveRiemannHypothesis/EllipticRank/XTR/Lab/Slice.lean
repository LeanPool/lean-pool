/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Parse
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Cost
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Tray

/-! # Slices of rays and their trays -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {F : Bay E p} {R R' X X' Y Y' : E.Ray} {i j : ℤˢ}

/-- The difference `(R.cut i).dim - (R.cut j).dim` of the dimensions of the cuts of `R` at levels
`i` and `j`. -/
def width (R : E.Ray) (i j : ℤˢ) := (R.cut i).dim - (R.cut j).dim

/-- The conditions that `F.Wave R R'` holds, `i ≤ j`, the width of `R` between `i` and `j` is
positive, and its inverse is of order one at `p`. -/
structure Slice (F : Bay E p) (R R' : E.Ray) (i j : ℤˢ) : Prop where
  wave : F.Wave R R'
  le : i ≤ j
  positive : 0 < width R i j
  wide : (width R i j)⁻¹ ≼ₐ[p] 1

namespace Slice
variable (s : Slice F R R' i j)

/-- The sector `⟨R.cut j w, R.cut i w, _⟩` of the object at sample `w`. -/
def sector (w) : (E.V w).Sector :=
  ⟨R.cut j w,R.cut i w,(R w).antitone (by exact_mod_cast s.le)⟩

@[legal] theorem legal_sector : Legal s.sector := by unfold sector; legal

/-- The tray whose box at each sample is the sector `s.sector w`. -/
def tray : Tray E where
  box := s.sector
  legal := by legal
  pos := by
    have e : width R i j = E.stat (fun w => (s.sector w).obj.dim) := by
      exact Stat.same ((Cut.stat_dim _).sub (Cut.stat_dim _)) (E.eval_stat _)
        fun w => (s.sector w).dim_obj.symm
    unfold stat mean at e; trop only [e,s.positive,E.mass_pos]

theorem share : s.tray.share = width R i j := s.tray.share_eq
theorem thick : s.tray.Wide p := by unfold Tray.Wide; rw [share]; exact s.wide

/-- The proposition that the cut `a` is exposed: its wall ports the high walls of `R` at `k` and of
`R'` at `1 - k` for every `k`. -/
def Exposes (_ : Slice F R R' i j) (a : E.Cut) :=
  ∀ k, Ports (wall p a) (R.high p k) (R'.high p (1-k))

/-- The relation between a cut `a` of `E` and a cut `u` of the tray lab: `a` is exposed and the wall
of `s.tray.down a` equals the wall of `u`. -/
def link (a : E.Cut) (u : s.tray.lab.Cut) :=
  s.Exposes a ∧ wall p (s.tray.down a) = wall p u

theorem inf {a b} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊓ b)) = wall p (s.tray.down a ⊓ s.tray.down b) := by
  apply s.thick.up_eq.mp
  simp only [Tray.up_inf,Tray.up_down',wall_inf,wall_sup]
  rw [show wall p s.tray.lo = R.high p j by rfl]
  rw [Ports.inf_sup (s.wave.compl j) (x j) (y j)]
  rw [inf_inf_inf_comm _ (wall p s.tray.hi), inf_idem]

theorem sup {a b} (x : s.Exposes a) (y : s.Exposes b) :
    wall p (s.tray.down (a ⊔ b)) = wall p (s.tray.down a ⊔ s.tray.down b) := by
  apply s.thick.up_eq.mp
  simp only [Tray.up_sup,Tray.up_down,wall_inf,wall_sup]
  rw [show wall p s.tray.hi = R.high p i by rfl]
  rw [Ports.sup_inf (s.wave.compl i) (x i) (y i)]
  rw [sup_sup_sup_comm _ (wall p s.tray.lo), sup_idem]

theorem parse : Parse p p s.link where
  top := ⟨fun k => by simp [Ports,(s.wave.compl k).sup_eq_top], by simp⟩
  bot := ⟨fun _ => by simp [Ports],by simp⟩
  inf x y := ⟨fun k => Ports.inf (s.wave.compl k) (x.1 k) (y.1 k), by
    rw [s.inf x.1 y.1,wall_inf,wall_inf,x.2,y.2]⟩
  sup x y := ⟨fun k => Ports.sup (x.1 k) (y.1 k), by
    rw [s.sup x.1 y.1,wall_sup,wall_sup,x.2,y.2]⟩
  mono x y e := by
    rw [← x.2, ← y.2, ← s.thick.up_wall]
    simp only [Tray.up_down,wall_sup,wall_inf]
    exact sup_le_sup (inf_le_inf e le_rfl) le_rfl

/-- The cable from `E` to the lab of the tray `s.tray`, with budget `s.tray.share⁻¹` and link
`s.link`. -/
def cable : Cable E p s.tray.lab p s.tray.share⁻¹.val where
  aligned := by trop
  link := s.link
  top := s.parse.top
  bot := s.parse.bot
  go := s.parse.go
  budget := by rtrop only [s.thick]
  len := by
    intro a _ x
    xrtrop only [wall_dim x.2,s.tray.dim_down a,s.tray.share_pos]

theorem linked (x : F.Wave X X') : s.cable.Wire X (s.tray.see X) :=
  ⟨x.fst,s.tray.whole x.fst,fun t => ⟨fun k => x.split s.wave t k,rfl⟩⟩

theorem twin (x : F.Wave X X') : s.cable.Twin F X X' (s.tray.see X) (s.tray.see X') :=
  ⟨x,s.linked x,s.linked x.symm⟩

theorem energy (x : F.Wave X X') :
    (s.tray.see X).energy ≤ₐ[p] s.tray.share⁻¹ * X.energy := by
  let f : Curve G := ⟨fun t => t,fun _ _ e => e,fun _ e => e,by legal⟩
  have h := (s.twin x).energy (f:=f) (g:=f) rfl (fun _ e => e)
  have eq {D : Lab C} (Z : D.Ray) : Z.bend f = Z := by
    pilot D; intro w; stage (Z w) (Z w); intros; rfl
  rw [eq,eq] at h; rtrop only [h]

end Slice

theorem Bay.Beam.d2 {Y Y' : E.Ray} (x : F.Cal X) (y : F.Beam Y Y') :
    X.d2 Y =ₐ[p] (X + Y').energy := by
  rw [Ray.d2_formula,Ray.energy_add]; trop only [y.opp.energy,y.splits x]

namespace Slice
variable (s : Slice F R R' i j)

theorem d2 (x : F.Wave X X') (y : F.Wave Y Y') :
    (s.tray.see X).d2 (s.tray.see Y) ≤ₐ[p] s.tray.share⁻¹ * X.d2 Y := by
  have z := s.twin (x.add y.symm)
  have e := ((s.twin x).add (s.twin y).symm z (.refl _)).symm.energy z.fst.dst.mild
  xtrop only [s.thick,s.energy (x.add y.symm),e,y.beam.d2 x.beam.fst,
    (s.twin y).out.beam.d2 (s.twin x).out.beam.fst]

theorem within (w : E.Ω) : (s.tray.see R w).Within i j := by
  rw [Tray.see_val]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [Sector.cut_see,← (s.tray.box w).up_inj, Sector.up_down,Sector.up_top,
      inf_eq_right.mpr, sup_eq_left.mpr (Sector.le _)]
    exact (R w).antitone l
  · rw [Sector.cut_see,← (s.tray.box w).up_inj,Sector.up_down',Sector.up_bot,
      sup_eq_right.mpr, inf_eq_left.mpr (Sector.le _)]
    exact (R w).antitone l.le

end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
