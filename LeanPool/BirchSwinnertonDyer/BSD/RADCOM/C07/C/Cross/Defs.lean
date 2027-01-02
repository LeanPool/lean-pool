/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Cable.Growth
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Cross.Gap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QGroup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Masks, rails, shuttles and benches for crossing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory

/-- A set of quaternions. -/
abbrev Mask := Set ℍ
/-- A pair of masks. -/
abbrev Masks := Mask × Mask

/-- Both masks of the pair are measurable. -/
def Borel (m : Masks) := MeasurableSet m.1 ∧ MeasurableSet m.2
/-- Two mask pairs are disjoint in at least one of the two components. -/
def Apart (m n : Masks) := Disjoint m.1 n.1 ∨ Disjoint m.2 n.2

/-- A source cable with a family of packet cables and reading arrows. -/
structure Rail (T : Tower) (C : Sheet) (J : Type) where
  /-- The source cable of the rail. -/
  src : Cable T C
  /-- The packet cable at each index. -/
  pkt : J → Cable T C
  /-- The reading arrows indexed by packet and width. -/
  read : J → Widths → C.Arr

/-- A system of source, output, auxiliary and packet cables with action, separation and reading
arrows. -/
structure Shuttle (T : Tower) (C : Sheet) (J : Type) where
  /-- The source cable of the shuttle. -/
  src : Cable T C
  /-- The output cable of the shuttle. -/
  out : Cable T C
  /-- The auxiliary cable of the shuttle. -/
  aux : Cable T C
  /-- The packet cable at each index. -/
  pkt : J → Cable T C
  /-- The action arrows indexed by masks and widths. -/
  act : Masks → Widths → C.Arr
  /-- The separation arrows indexed by masks and widths. -/
  sep : Masks → Widths → C.Arr
  /-- The arrow `r` at each width. -/
  r : Widths → C.Arr
  /-- The reading arrows indexed by packet and width. -/
  read : J → Widths → C.Arr
  /-- The sector arrows indexed by packet and width. -/
  sector : J → Widths → C.Arr

variable {T : Tower} {C : Sheet} {J : Type}

/-- Packet splitting criterion at fixed width. -/
structure PacketSplit {n : ℕ} (a : C.Arr) (p : Fin n → C.Arr) : Prop where
  src (i) : (p i).src = a.tgt
  iso : ((stack fun i => (p i).tgt).lift a.tgt p).Iso
  /-- On the source one can select any individual packet. -/
  select (i) : ∃ f : C.Arr, (f :ₒ a.src ⟶ a.src) ∧
    (p i ⊚ a) ⊚ f = p i ⊚ a ∧
    ∀ j ≠ i, (p j ⊚ a) ⊚ f = a.src.zero (p j).tgt

/-- `f` is finitely additive over disjoint measurable sets in each of its two arguments. -/
structure Splits {M : Type*} (f : Masks → M) [Add M] : Prop where
  left {a b c} : MeasurableSet a → MeasurableSet b → MeasurableSet c → Disjoint a b →
    f (a ∪ b,c) = f (a,c) + f (b,c)
  right {a b c} : MeasurableSet a → MeasurableSet b → MeasurableSet c → Disjoint b c →
    f (a,b ∪ c) = f (a,b) + f (a,c)

/-- The composite of the action by the masks, the reading of packet `j` and its sector arrow. -/
def Shuttle.signal (L : Shuttle T C J) (j : J) (m : Masks) (c : Widths) : C.Arr :=
  L.sector j c ⊚ L.read j c ⊚ L.act m c

variable {W : Coh} [W.Strict] [W.C.Linear KB] {v : W.Place}
  {ω : v.Ev} {d : ℝ}

/-- The rail's cables are sound, its readings are epic and its packet objects have length `d`. -/
structure Rail.Valid (H : Rail T W.C J) (d : ℝ) (ω : v.Ev) (z : ℕ) : Prop where
  src : H.src.Sound (v.Flat d) {z} 1
  pkt (j) : (H.pkt j).Sound (v.Flat d) {z} 1
  read (j) : H.src.Epic (H.pkt j) 1 (H.read j)
  size {c} : Above 1 c → ∀ j, ω.len.obj ((H.pkt j).obj c) = d

/-- The shuttle's cables are sound and growing, and its action is compatible and additive in the
masks. -/
structure Shuttle.Valid (L : Shuttle T W.C J) (d : ℝ) (ω : v.Ev) (y : ℕ) : Prop where
  src : L.src.Sound (v.Flat d) {y} 0
  out : L.out.Sound (v.Flat d) {y} 0
  aux : L.aux.Sound (v.Flat d) {y} 0
  src_grows : L.src.Grows ω.len y
  out_grows : L.out.Grows ω.len y
  act {m} : Borel m → L.src.Hom L.out 0 (L.act m)
  add {c} : Above 1 c → Splits (fun m => L.act m c)
  sep {m} : Borel m → L.aux.Hom L.src 0 (L.sep m)
  r : L.aux.Epic L.src 0 L.r
  same {c m} : Above 1 c → Borel m →
    L.act m c ⊚ L.sep m c = L.act m c ⊚ L.r c
  diff {c m n} : Above 1 c → Borel m → Borel n → Apart m n →
    L.act m c ⊚ L.sep n c = (L.aux.obj c).zero (L.out.obj c)
  pkt (j) : (L.pkt j).Sound (v.Flat d) {y} 1
  read (j) : L.out.Hom (L.pkt j) 1 (L.read j)
  packet {m c} : Borel m → Above 1 c → ∀ {n : ℕ}, c y = n → ∀ i : Fin n ↪ J,
    PacketSplit (L.act m c) (fun k => L.read (i k) c)
  sector (j) : (L.pkt j).Hom (L.pkt j) 1 (L.sector j)
  sector_rank {c} : Above 1 c →
    ∀ j, ω.len.arr (L.sector j c) = ω.len.obj ((L.pkt j).obj c)

/-- Robust non-vanishing: epic postcomposition with positive local target. -/
def Bright (ω : v.Ev) (a : W.C.Arr) : Prop :=
  ∃ g : W.C.Arr, g.src = a.tgt ∧ (g ⊚ a).Epi ∧ v.Local g.tgt ∧ 0 < ω.len.obj g.tgt

/-- Witness condition on open masks. -/
def Shuttle.Visible (L : Shuttle T W.C J) (ω : v.Ev) (y : ℕ) (s S : ℍ) : Prop :=
  ∃ w : ℚ, 0 < w ∧ ∀ {c}, Above 0 c → c y = w →
    ∀ {m n}, IsOpen m → IsOpen n → s ∈ m → S ∈ n → Bright ω (L.act (m,n) c)

/-- A target cable together with arrows into it at every width. -/
structure Port (T : Tower) (C : Sheet) where
  /-- The target cable of the port. -/
  tgt : Cable T C
  /-- The arrows into the target cable at each width. -/
  q : Widths → C.Arr

/-- The port's target is sound and its arrows are epic from the cable `X`. -/
structure Port.Valid (P : Port T W.C) (v : W.Place) (d : ℝ) (b : ℚ)
    (S : Finset ℕ) (X : Cable T W.C) : Prop where
  tgt : P.tgt.Sound (v.Flat d) S b
  q : X.Epic P.tgt b P.q

/-- The quaternion row with `1` at axis `y` and `-s` at axis `z`. -/
def pairRow (y z : ℕ) (s : ℍ) : QRow ℕ :=
  QMat.unitRow y - QMat.scalar s * QMat.unitRow z

/-- The row with `1` at `z₀`, `-a` at `z₁` and `p` at `z₂`. -/
def tripleRow (a p : ℤ) (z₀ z₁ z₂ : ℕ) : QRow ℕ :=
  QMat.unitRow z₀ - a • QMat.unitRow z₁ + p • QMat.unitRow z₂

/-- The charge of the port on a pair row near `s` is bounded by a finite measure of the mask times
`ε^2`. -/
structure SmallCost (P : Mask → Port T W.C)
    (ω : v.Ev) (Y : Tests T W.C) (b : ℚ) (S : Finset ℕ) (y z : ℕ) : Prop where
  bound {c} : Above b c →
    ∃ μ : Measure ℍ, IsFiniteMeasure μ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {m}, MeasurableSet m → ∀ s ∈ qRatH, ∀ ε : ℝ, 0 < ε →
        (∀ t ∈ m, dist s t ≤ ε) →
        (P m).tgt.charge ω.len Y S b c (pairRow y z s) ≤ K * μ.real m * ε^2

/-- The desired pair quotient exists on any sufficiently large tail. -/
def Linked (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (y z : ℕ) (L : Shuttle T W.C J) (H : Rail T W.C J) (π : Masks → Mask) : Prop :=
  ∀ᶠ b : ℚ in Filter.atTop, ∃ P : Mask → Port T W.C,
    (∀ m, MeasurableSet m → (P m).Valid v d b {y,z} (L.src * H.src)) ∧
    SmallCost P ω Y b {y,z} y z ∧
    ∀ {c}, Above b c → ∀ {m}, Borel m → ∀ j,
      ((P (π m)).q c).ker ≤ (L.signal j m c * H.read j c).ker

/-- At all large widths a valid port on the three rails has zero charge on the triple row and its
kernel lies in the rail readings. -/
def Triple (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (a p : ℤ) (z₀ z₁ z₂ : ℕ) (A B C : Rail T W.C J) : Prop :=
  ∀ᶠ b : ℚ in Filter.atTop, ∃ P : Port T W.C,
    P.Valid v d b {z₀,z₁,z₂} (A.src * B.src * C.src) ∧
    ∀ {c}, Above b c →
      P.tgt.charge ω.len Y {z₀,z₁,z₂} b c (tripleRow a p z₀ z₁ z₂) = 0 ∧
      ∀ j, (P.q c).ker ≤ (A.read j c * B.read j c * C.read j c).ker

/-- Five axis indices `y`, `w`, `z0`, `z1`, `z2`. -/
structure Axes where
  /-- The axis index `y`. -/
  y : ℕ
  /-- The axis index `w`. -/
  w : ℕ
  /-- The axis index `z0`. -/
  z0 : ℕ
  /-- The axis index `z1`. -/
  z1 : ℕ
  /-- The axis index `z2`. -/
  z2 : ℕ

/-- The set of the five axes. -/
def Axes.supp (x : Axes) : Finset ℕ := {x.y,x.w,x.z0,x.z1,x.z2}

/-- The five axes are distinct and all of color `E`. -/
structure Axes.Valid (x : Axes) : Prop where
  nodup : [x.y,x.w,x.z0,x.z1,x.z2].Nodup
  color : ∀ i ∈ x.supp, color i = .E

/-- Five input pieces. -/
structure Bench (T : Tower) (C : Sheet) (J : Type) where
  /-- The first shuttle input, `L`, of the bench. -/
  L : Shuttle T C J
  /-- The second shuttle input, `R`, of the bench. -/
  R : Shuttle T C J
  /-- The first rail input, `A`, of the bench. -/
  A : Rail T C J
  /-- The second rail input, `B`, of the bench. -/
  B : Rail T C J
  /-- The third rail input, `C'`, of the bench. -/
  C' : Rail T C J
  /-- The five axis indices of the bench. -/
  x : Axes

/-- The bench has valid axes, its two shuttles are valid and its three rails are valid on their
axes. -/
structure Bench.Valid (F : Bench T W.C J) (d : ℝ) (ω : v.Ev) : Prop where
  axes : F.x.Valid
  left : F.L.Valid d ω F.x.y
  right : F.R.Valid d ω F.x.w
  a : F.A.Valid d ω F.x.z0
  b : F.B.Valid d ω F.x.z1
  c : F.C'.Valid d ω F.x.z2

/-- The two shuttles are linked to the three rails as required, and the rails satisfy the triple
relation for `a`, `p`. -/
structure Bench.Links (F : Bench T W.C J) (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (a p : ℤ) : Prop where
  la : Linked d ω Y F.x.y F.x.z0 F.L F.A Prod.fst
  lb : Linked d ω Y F.x.y F.x.z1 F.L F.B Prod.snd
  rb : Linked d ω Y F.x.w F.x.z1 F.R F.B Prod.fst
  rc : Linked d ω Y F.x.w F.x.z2 F.R F.C' Prod.snd
  abc : Triple d ω Y a p F.x.z0 F.x.z1 F.x.z2 F.A F.B F.C'

end OAI.NumberTheory.BSD.RADCOM.Braid
