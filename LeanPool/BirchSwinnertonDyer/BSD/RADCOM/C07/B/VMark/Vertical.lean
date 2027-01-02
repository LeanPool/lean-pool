/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.PECDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Valid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.HullDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Push

/-! # Vertical packet cuts of markers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.VMark

variable {T : Tower} {h : Color} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  (v : VMark T h W P) {y : Finset ℕ}

/-- The closed cut on positive diagonal widths defined by the `y` packet kernel on axis `i`. -/
def packetKer (B : Box) (w : ℝ) (i : ℕ) (g : (h.curve T.E).dyadic) (b : ℝ) :=
  (v.vertical B w).gen.closeCut (Pen.dpDom v.y) (v.yKer B w i g b)

/-- The `Pen.dpHull` of the widths whose diagonal entry at `i` exceeds `b`. -/
abbrev packetTail (y : Finset ℕ) (i : ℕ) (b : ℝ) : Set (HMat ℕ) :=
  Pen.dpHull y fun A => b < A.diagonal i

theorem vertical_bun (B w) : (v.vertical B w).Bun :=
  fun _ _ => W.bundle_vertex _ _

theorem Actions.vertical_pd {v : VMark T h W P} (hv : v.Actions y) (B w) :
    (v.vertical B w).PD y :=
  ⟨hv.pd.ex.pushT _, hv.pd.linear.pushT _, hv.pd.supp, hv.pd.dom⟩

/-- The packet kernels are pencil event cuts on their tails and agree with the packet axes on
diagonal widths. -/
structure PacketCuts (y : Finset ℕ) : Prop where
  pec {i} : i ∈ y → ∀ B w g b,
    (v.vertical B w).PEC (packetTail y i b) (v.packetKer B w i g b)
  dp {i} {A : HMat ℕ} : i ∈ y → A.DP y → ∀ B w g b,
    v.packetKer B w i g b A = v.q.axes A i B w g b

/-- The property that valid markers have packet cuts, generically and after specialization. -/
class VerticalTheory : Prop where
  packet {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {h : Color} {v : VMark T h W P} {y c K}
    (hv : v.Valid y c K) (good : ∀ p ∈ P, T.E.Good p) :
    v.PacketCuts y
  packet_spec {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {h : Color} {v : VMark T h W P} {y c K}
    (hv : v.Local y c K) (good : ∀ p ∈ P, T.E.Good p) {p : Nat.Primes} {d : ℝ}
    (hp : p ∈ P) (hd : 0 ≤ d) {i} (hi : i ∈ y) (B w g b) :
    (v.vertical B w).SpecPEC (packetTail y i b) (v.packetKer B w i g b) (W.place p) d

alias Valid.packetCuts := VerticalTheory.packet
alias Local.packet_spec := VerticalTheory.packet_spec

end OAI.NumberTheory.BSD.RADCOM.VMark
