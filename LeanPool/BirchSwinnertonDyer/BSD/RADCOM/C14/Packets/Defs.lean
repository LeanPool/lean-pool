/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Back.Bpjt
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.DFan.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Duo.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.RF

/-! # Packet systems on a drum -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Duo Finset Sheet OAI.NumberTheory.HeckeWeil.AR

/-- A packet system: a drum `D` with cuts `pkt B w i g x` indexed by box, width, coordinate, dyadic
point and level. -/
structure Packets (W : Coh) (d : ℕ) (E : Curve) where
  /-- The drum of the packet system. -/
  D : Drum W
  /-- The packet cut for each box, width, coordinate, dyadic point and level. -/
  pkt : Box → ℝ → Fin d → E.dyadic → ℝ → W.G.Back.Cut

namespace Packets
variable {W : Coh} {d : ℕ} {E : Curve} (P : Packets W d E)

/-- Keeping site fixed, as a thread. -/
def thread (i : Fin d) (g : E.dyadic) (x : ℝ) : Drum.Thread W :=
  fun B w => P.pkt B w i g x

/-- The thread whose cut is the meet over coordinates `i` of the packets at point `g i` and level `x
i`. -/
def rect (g : Sites d E.dyadic) (x : Depth d) : Drum.Thread W :=
  fun B w => fmeet (W.H (P.D.S B w)).full univ (fun i => P.pkt B w i (g i) (x i))

/-- The vertical datum with the drum `P.D` and the threads `P.rect`. -/
def vert : Vt W d E.dyadic := ⟨P.D, P.rect⟩

theorem vert_D : P.vert.D = P.D := rfl
theorem vert_rect : P.vert.rect = P.rect := rfl

variable [W.Zonal]

/-- The bar cut at prime `r` and height `h` of the packet cut at `i`, `g`, `x`. -/
def bar (r : Nat.Primes) (h : ℝ) (B : Box) (w : ℝ) (i : Fin d) (g : E.dyadic) (x : ℝ) :
    W.C.Back.Cut :=
  P.D.bar r h B w (P.pkt B w i g x)

/-- Goodness of packets at scale `a`: positivity, good vertical datum, fan families of packets and
bars, stitchedness and tightness. -/
structure Good (a : ℝ) : Prop where
  pos : 0 < a
  vert : P.vert.Good
  fam (B w) :
    IsDFanFam (W.H (P.D.S B w)).full Set.univ (fun _ => a) (P.pkt B w)
  bar_fam {r : Nat.Primes} : r ∈ P.D.primes → ∀ {h : ℝ}, 0 ≤ h → ∀ B w,
    IsDFanFam ((W.place r).bred h (P.D.S B w)).full Set.univ (fun _ => a) (P.bar r h B w)
  stitched (i g x) :
    P.D.Stitched (P.thread i g x) (min a (max 0 x) / a)
  tight (i g x) : P.D.Tight (P.thread i g x)
  low (i g x) : P.D.Low (P.thread i g x)
  stitched_rect (g x) :
    P.D.Stitched (P.rect g x) (∏ i, min a (max 0 (x i)) / a)
  low_rect (g x) : P.D.Low (P.rect g x)
  bar_rect {r : Nat.Primes} : r ∈ P.D.primes → ∀ {h : ℝ}, 0 ≤ h → ∀ B w g x,
    P.D.bar r h B w (P.rect g x B w) =
      fmeet ((W.place r).bred h (P.D.S B w)).full univ (fun i => P.bar r h B w i (g i) (x i))
  cross {r h A B} : P.D.Down r h A B →
    ∀ {S : Zone r} {g g' : E.dyadic}, S.Sends 1 g g' → ∀ w i x,
      (P.D.cross r h A B w).map ((W.bpjt S ((W.place r).bred h (P.D.S A w))).map
          (P.bar r h A w i g x)) ≤ P.bar r h B w i g' x
  cross_rect {r h A B} : P.D.Down r h A B →
    ∀ {S : Zone r} {g g' : Sites d E.dyadic}, (∀ i, S.Sends 1 (g i) (g' i)) → ∀ w x,
      (P.D.cross r h A B w).map ((W.bpjt S ((W.place r).bred h (P.D.S A w))).map
          (P.D.bar r h A w (P.rect g x A w))) ≤ P.D.bar r h B w (P.rect g' x B w)

namespace Good
variable {P} {a : ℝ} (hP : P.Good a)
include hP

theorem drum : P.D.Good := hP.vert.drum

theorem tight_rect (g x) : P.D.Tight (P.rect g x) :=
  hP.vert.tight g x

theorem mono_rect (g) : Monotone (P.rect g) :=
  hP.vert.mono g

theorem len_rect (g x) (hx : ∀ i, x i ∈ Set.Icc 0 a) (B w) :
    len (P.rect g x B w) = W.r (P.D.S B w) * ∏ i, x i / a := by
  rw [(hP.stitched_rect _ _).len]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [max_eq_right (hx i).1, min_eq_right (hx i).2]

end Good
end Packets
end OAI.NumberTheory.BSD.RADCOM.C14
