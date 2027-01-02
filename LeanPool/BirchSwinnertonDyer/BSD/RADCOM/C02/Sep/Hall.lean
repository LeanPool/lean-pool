/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Box
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Sep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.ExtendGL
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Cell
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Solar

/-! # Halls: metric point spaces over slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil AR G
open OAI.NumberTheory.BSD.RADCOM.C02 (Cell)

/-- A family of bounded-metric point lattices over slot sets with a row cell structure, windows and
isometric permutations and mixings. -/
structure Hall where
  /-- The space of points over each slot set. -/
  Pt : Slots → Type 1
  [bt : ∀ i, BT (Pt i)]
  rate_one (i : Slots) : Axis.rate (Pt i) = 1
  /-- The row cell structure on the point spaces. -/
  rows : Cell Pt
  win {a b : ℝ} : a < b → rows.Win (fun _ => anchor a) (fun _ => anchor b)

  /-- The stacking, permutation and mixing operations on the point spaces. -/
  dist_perm (i j : Slots) (e : i ≃ j) (x y : Pt i) :
    dist (rows.perm i j e x) (rows.perm i j e y) = dist x y
  dist_mix (i : Slots) (g : i.GLQ) (x y : Pt i) :
    dist (rows.mix i g x) (rows.mix i g y) = dist x y
  dist_stack (k i : Slots) (x y : k → Pt i) :
    dist (rows.stack k i x) (rows.stack k i y) ^ 2 =
      (∑ a, dist (x a) (y a) ^ 2) / Fintype.card k
  perm_shift (i j : Slots) (e : i ≃ j) (x : Pt i) (s : ℝ) :
    rows.perm i j e (shift x s) = shift (rows.perm i j e x) s
  mix_shift (i : Slots) (g : i.GLQ) (x : Pt i) (s : ℝ) :
    rows.mix i g (shift x s) = shift (rows.mix i g x) s
  stack_shift (k i : Slots) (x : k → Pt i) (s : ℝ) :
    rows.stack k i (fun a => shift (x a) s) = shift (rows.stack k i x) s

attribute [instance] Hall.bt

namespace Hall
variable (H : Hall)

/-- A box realization `pt` is monotone on good boxes, sends unit boxes to `0` and commutes with the
hall's operations. -/
structure Realizes {E : Type} [Fintype E]
    (pt : ∀ i : Slots, QBox i E → H.Pt i) : Prop where
  mono {i : Slots} {x y : QBox i E} (hx : x.Good) (hy : y.Good) :
    x ≤ y → pt i x ≤ pt i y
  units (i : Slots) : pt i (QBox.units i E) = 0
  perm (i j : Slots) (e : i ≃ j) {x : QBox i E} (hx : x.Good) :
    pt j (x.perm e) = H.rows.perm i j e (pt i x)
  mix (i : Slots) (g : i.GLQ) {x : QBox i E} (hx : x.Good) :
    pt i (x.mix g) = H.rows.mix i g (pt i x)
  stack (k i : Slots) {x : k → QBox i E} (hx : ∀ a, (x a).Good) :
    pt (k.prod i) (QBox.stack k x) = H.rows.stack k i (fun a => pt i (x a))
  shift (i : Slots) (s : ℝ) {x : QBox i E} (hx : x.Good) :
    pt i (x.shift s) = shift (pt i x) s

/-- The `k`-fold stack of the point `y`. -/
abbrev rep (k : Slots) {i : Slots} (y : H.Pt i) : H.Pt (k.prod i) :=
  H.rows.stack k i (fun _ => y)

/-- The distance moved by the repeated point under mixing by `g`, extended to the factor `i`. -/
abbrev dp (k d i : Slots) (g : (k.prod d).GLQ) (x : H.Pt (d.prod i)) : ℝ :=
  let v := H.rows.perm (k.prod (d.prod i)) ((k.prod d).prod i)
    (Equiv.prodAssoc ..).symm (H.rep k x)
  dist v (H.rows.mix ((k.prod d).prod i) (extendGL (k.prod d) i g) v)

/-- The slot set with `n` elements. -/
abbrev fins (n : ℕ) [NeZero n] := Slots.of (Fin n)

/-- For `t` in `(0, 1]`, the scaled displacements of `z t` meet the request `r`. -/
def Separates (r : Request) (i : Slots) (z : ℝ → H.Pt ((fins r.D).prod i)) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    Meets r (fun k _ g => H.dp (fins k) (fins r.D) i g (z t) / t)

/-- The point stacking the anchors at the heights `u j` over the slots `i`. -/
abbrev diag (i : Slots) (u : i → ℝ) : H.Pt i :=
  H.rows.perm (i.prod (.of Unit)) i (Equiv.prodPUnit i)
    (H.rows.stack i (.of Unit) (fun j => anchor (u j)))

/-- `z` is a ray staying within bounded distance of a mixed diagonal ray. -/
def Literal (i : Slots) (z : ℝ → H.Pt i) : Prop :=
  IsRay z ∧ ∃ (u : i → ℝ) (g : i.GLQ) (C : ℝ),
    ∀ t : ℝ, 0 ≤ t →
      dist (z t) (H.rows.mix i g (H.diag i fun j => t * u j)) ≤ C

/-- A capped point with finitely many literal rays from its repetition, speed-bounded, whose join
separates the request `r`. -/
structure Witness (r : Request) where
  /-- The background slot set. -/
  i : Slots
  /-- The base point. -/
  y : H.Pt i
  capped : Capped y
  /-- The index set of the rays. -/
  rays : Slots
  /-- The rays, parametrized by time. -/
  z : rays → ℝ → H.Pt ((fins r.D).prod i)
  zero (a) : z a 0 = H.rep (fins r.D) y
  literal (a) : H.Literal _ (z a)
  bound (a) (t : ℝ) (ht : 0 ≤ t) :
    shift (z a 0) (-20*t) ≤ z a t ∧ z a t ≤ shift (z a 0) (20*t)
  separates : H.Separates r i
    (fun t => Finset.univ.sup' Finset.univ_nonempty (fun a => z a t))

end Hall

/-- Every hall realizing the boxes with distances `d` admits a witness for the request `r`. -/
def Wins (r : Request) {E : Type} [Fintype E]
    (d : ∀ i : Slots, QBox i E → QBox i E → ℝ) : Prop :=
  ∀ (H : Hall) (pt : ∀ i : Slots, QBox i E → H.Pt i),
    H.Realizes pt →
    (∀ (i : Slots) (x y : QBox i E), x.Good → y.Good → dist (pt i x) (pt i y) = d i x y) →
    Nonempty (H.Witness r)

end OAI.NumberTheory.BSD.RADCOM.Sep
