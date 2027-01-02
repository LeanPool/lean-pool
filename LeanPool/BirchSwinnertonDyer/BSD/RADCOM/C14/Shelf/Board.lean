/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Shelf.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Atlas.Support
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Crash.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit

/-! The collision shelf. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

/-- Addresses: a packet, a beam, or a desk with a load. -/
inductive Addr
  | packet (j : ℕ)
  | beam (j : ℕ)
  | desk (j : ℕ) (c : Load)

open Addr

instance : DecidableEq Addr := Classical.typeDecidableEq _

/-- The rail of an address: the encoding of `(j, false)` for packets and desks, `(j, true)` for
beams. -/
def rail : Addr → ℕ
  | packet j | desk j _ => encode (j, false)
  | beam j => encode (j, true)

/-- The pad of `j`: the two addresses `packet j` and `beam j`. -/
def pad (j : ℕ) : Finset Addr := {packet j} ∪ {beam j}

/-- The address with index `j` replaced by `π j`. -/
def reland (π : ℕ → ℕ) : Addr → Addr
  | packet j => packet (π j)
  | beam j => beam (π j)
  | desk j c => desk (π j) c

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]

/-- The capacity `∑ j ∈ c.s, c.w j * p.L ^ 2` of a load. -/
def cap (p : Param) (c : Load) := ∑ j ∈ c.s, c.w j * p.L^2

/-- The constant `p.P * p.alpha / 0.1 * t.gen.size`. -/
def beta (p : Param) (t : Torch W R ι κ) := p.P * p.alpha / 0.1 * t.gen.size

/-- The base object of an address: the packet, the fresh register, or the auxiliary object of the
price of the load. -/
def base (L : Lodge W R) (t : Torch W R ι κ) (price : Load → Price W R) : Addr → W.C.Ob
  | packet _ => L.pkt
  | beam _ => t.fresh
  | desk _ c => (price c).aux

/-- A price `P` is ready for the load `c`: for each site and bid, a suitable scaled evaluation of
tag flags satisfies the lodge condition. -/
def Ready (p : Param) (L : Lodge W R) (v : W.Place)
    (t : Torch W R ι κ) (err : ℝ) (c : Load) (P : Price W R) : Prop :=
  ∀ {j}, j ∈ c.s → ∀ {A f}, Bid L.rel A f (cap p c) →
    L.OK v p.T err (P.aux * A)
      ((beta p t * (c.w j)⁻¹) • P.eval (A * L.pkt)
        (fun r => f r * ((c.w j * t.gen.size⁻¹) • t.tag r)))

variable [W.Strict]

/-- Finite and global input data. -/
structure Board (M : Type 1) [RankLat M] (p : Param) (L : Lodge W R)
    (v : W.Place) (t : Torch W R ι κ) (ρ err : ℝ) where
  lodge : L.Good v
  torch : t.Good L p ρ
  /-- The price rule assigned to each load. -/
  price : Load → Price W R
  good (c) : (price c).Good L.rel
  ready (c) : Ready p L v t err c (price c)
  /-- The atlas over the base registers in the rank lattice `M`. -/
  atlas : Atlas (base L t price) M

namespace Board

variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)

/-- The atlas port at the packet address `j`. -/
def left (j : ℕ) := b.atlas.port (packet j)
/-- The atlas port at the beam address `j`. -/
def right (j : ℕ) := b.atlas.port (beam j)
/-- The product of the left and right ports at `j`. -/
def pairChart (j : ℕ) := b.left j * b.right j
/-- The chart `b.pairChart j` precomposed with the move `t.move i`. -/
def next (j : ℕ) (i : ι) := (b.pairChart j).pre (t.move i)

theorem sides (j : ℕ) : Disjoint ({packet j} : Finset Addr) {beam j} := by simp

theorem loc_left (j) : b.atlas.Loc {packet j} L.pkt (b.left j) :=
  b.atlas.loc_port _

theorem loc_right (j) : b.atlas.Loc {beam j} t.fresh (b.right j) :=
  b.atlas.loc_port _

theorem loc_pair (j) : b.atlas.Loc (pad j) (L.pkt * t.fresh) (b.pairChart j) :=
  (b.loc_left j).mul (b.loc_right j) (sides j)

theorem loc_next (j i) : b.atlas.Loc (pad j) (L.pkt * t.fresh) (b.next j i) :=
  (b.loc_pair j).pre (b.torch.on i) (b.torch.iso i)

/-- The block system of the atlas over the rail. -/
abbrev blk := b.atlas.block rail
/-- The spin of the atlas from the pair chart at `j` to its next chart at index `i`. -/
def singleHit (j : ℕ) (i : ι) := b.atlas.spin (b.pairChart j) (b.next j i)
/-- The tag flag at `r` sent through the left chart at `j` and dilated by the inverse generator
size. -/
def singleTag (j : ℕ) (r : R) := dil t.gen.size⁻¹ (b.atlas.send (b.left j) (t.tag r))
/-- The generator flag sent through the right chart at `j` and dilated by the inverse generator
size. -/
def singleGen (j : ℕ) := dil t.gen.size⁻¹ (b.atlas.send (b.right j) t.gen)

/-- Witness that y at scale beta is cheap, in a spectator chart away
from the pad plus the designated packet. -/
structure Fits (j : ℕ) (y : F M) (s : Finset Addr) (A : W.C.Ob) (e : Chart W Addr)
    (f : W.G.Back.NFlag) : Prop where
  loc : b.atlas.Loc s A e
  away : Disjoint s (pad j)
  cheap : L.OK v p.T err A f
  image : b.atlas.send (e * b.left j) f = dil (beta p t) y

/-- The flag `y` is admissible at `j` if some data `s, A, e, f` satisfy `Fits`. -/
def OK (j : ℕ) (y : F M) : Prop := ∃ s A e f, b.Fits j y s A e f

include b

theorem size_lb : 1 ≤ t.gen.size := b.torch.size.1

theorem size_pos : 0 < t.gen.size := zero_lt_one.trans_le b.size_lb

theorem beta_bounds : 0 ≤ beta p t ∧ beta p t ≤ p.P^2 := by
  unfold beta
  constructor
  · exact mul_nonneg (by money) b.size_pos.le
  · refine (mul_le_mul_of_nonneg_left b.torch.size.2 (by money)).trans ?_
    money

end Board
end OAI.NumberTheory.BSD.RADCOM.C14.Shelf
