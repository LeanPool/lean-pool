/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib `azim_tau + y,e,r` Euler Disk Farkas LP Checker
  (`Kepler.Graphs.StaticCert.CheckerS7Azim`).

  Invoked via zero-collision escape encoding `tag = 5, D = 0` inside `CheckerS7ASpec`
  and `CheckerS7AKernel` (all existing `tag 0..7` encodings remain 100% untouched).
  Uses two 64-bit-stride GMP `Nat` column accumulators `(aP, aN)` with final total
  guards `tP < 2^64`, `tN < 2^64` (identical carry-free pattern to `DenseCore`).

  ZERO Mathlib, ZERO `PlaneGraphs`, ZERO `Graph`, ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Spec

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Fixed Integer-Scaled Constants (`SC = 10^6`) -/

/-- Integer scaling factor for bounds in the azimuth and tame-score certificate. -/
def azSC : Nat := 1000000
/-- Lower integer enclosure of twice pi at scale one million. -/
def azTwoPiLo : Nat := 6283185
/-- Upper integer enclosure of twice pi at scale one million. -/
def azTwoPiHi : Nat := 6283186
/-- Lower enclosure of pi plus the Flyspeck constant s₀ at scale one million. -/
def azPiS0Lo : Nat := 3692878
/-- Upper enclosure of pi plus the Flyspeck constant s₀ at scale one million. -/
def azPiS0Hi : Nat := 3692879
/-- Upper integer enclosure of twice the Flyspeck constant s₀. -/
def azTwoS0Hi : Nat := 1102572
/-- Scaled strict score threshold used to prune a peeling state. -/
def azTgtSC : Nat := 1540659
/-- Exclusive upper bound for one unsigned packed coefficient. -/
def azLim64 : Nat := 18446744073709551616
/-- Mask selecting the low 64 bits of a packed coefficient accumulator. -/
def azMask64 : Nat := 18446744073709551615

/-! ## §2 Indexing, Validation & 64-Bit-Stride Accumulation Primitives -/

/-- Triangular-table index of an unordered pair of distinct vertices. -/
@[inline] def azEIdx (u v : Nat) : Nat :=
  if Nat.ble u v then
    Nat.add (Nat.div (Nat.mul v (Nat.sub v 1)) 2) u
  else
    Nat.add (Nat.div (Nat.mul u (Nat.sub u 1)) 2) v

/-- Lower bound for excess triangle score at the supported closed vertex types. -/
def azTriExcessS7 (t q r5 r6 : Nat) : Nat :=
  let r := Nat.add r5 r6
  if Nat.beq t 5 && Nat.beq q 0 && Nat.beq r 1 then excessTCount
  else if Nat.beq t 2 && Nat.beq q 0 && Nat.beq r 1 then 1734
  else if Nat.beq t 4 && Nat.beq q 0 && Nat.beq r 1 then 535
  else 0

/-- Lower bound for excess triangle and quadrilateral score at a closed vertex. -/
def azTQExcessS7 (t q r5 r6 : Nat) : Nat :=
  let r := Nat.add r5 r6
  if Nat.beq t 3 && Nat.beq q 1 && Nat.beq r 1 then 3164
  else if Nat.beq t 2 && Nat.beq q 2 && Nat.beq r 1 then 7667
  else if Nat.beq t 2 && Nat.beq q 1 && Nat.beq r 2 then 2664
  else 0

/-- Scaled lower bound for the tame score of a face of the given size. -/
def azFaceLoSC (k : Nat) : Nat :=
  match k with
  | 4 => 205800
  | 5 => 481900
  | 6 => 712000
  | _ => 0

/-- Check that every vertex index lies strictly below the bound. -/
def azAllLt (nv : Nat) : List Nat → Bool
  | [] => true
  | v :: vs => Nat.blt v nv && azAllLt nv vs

/-- Check that cyclically consecutive vertices of a face are distinct. -/
def azNoAdjEq : List Nat → Nat → Bool
  | [], _ => true
  | [x], first => !Nat.beq x first
  | x :: y :: rest, first => !Nat.beq x y && azNoAdjEq (y :: rest) first

/-- Check bounds and consecutive-vertex distinctness of closed face cycles. -/
def azValidFinals (nv : Nat) : List (List Nat) → Bool
  | [] => true
  | f :: fs =>
    match f with
    | [] => false
    | first :: _ =>
      let k := listLenAux f 0
      Nat.ble 3 k && Nat.ble k 6 && azAllLt nv f && azNoAdjEq f first && azValidFinals nv fs

/-- Check the allowed lengths and vertex indices of open face boundaries. -/
def azValidHoles (nv : Nat) : List (List Nat) → Bool
  | [] => true
  | h :: hs =>
    let k := listLenAux h 0
    Nat.ble 2 k && Nat.ble k 15 && azAllLt nv h && azValidHoles nv hs

/-- Check the size and boundary constraints needed by the packed checker. -/
def azValidState (P : PeelState) : Bool :=
  Nat.blt 0 P.nv && Nat.ble P.nv 15 &&
  Nat.ble (listLenAux P.finals 0) 31 && Nat.ble (listLenAux P.holes 0) 15 &&
  azValidFinals P.nv P.finals && azValidHoles P.nv P.holes

/-- Counts and column offsets for the azimuth and tame-score certificate tableau. -/
structure AzMeta where
  /-- Number of vertices. -/
  nv : Nat
  /-- Number of faces. -/
  nf : Nat
  /-- Number of unfilled faces. -/
  nh : Nat
  /-- Number of undirected edges. -/
  ne : Nat
  /-- Number of oriented darts. -/
  nd : Nat
  /-- Number of darts on open boundary cycles. -/
  nhv : Nat
  /-- First column carrying an open-face auxiliary variable. -/
  khBase : Nat
  /-- First column carrying a vertex length variable. -/
  yBase : Nat
  /-- First column carrying an unordered-edge length variable. -/
  eBase : Nat
  /-- First column carrying a closed-face azimuth. -/
  afBase : Nat
  /-- First column carrying a closed-face rhazimuth. -/
  rfBase : Nat
  /-- First column carrying an open-face azimuth. -/
  ahBase : Nat
  /-- First column carrying an open-face rhazimuth. -/
  rhBase : Nat
  /-- Effective face-size bound after accounting for the placed faces. -/
  effMaxF : Nat
  /-- Starting dart indices in closed-face order. -/
  fOff : List Nat
  /-- Starting dart indices in open-face order. -/
  hOff : List Nat

/-- Compute starting dart indices for successive cycles and their total dart count. -/
def azBuildOff : List (List Nat) → Nat → Nat × List Nat
  | [], acc => (acc, [])
  | f :: fs, acc =>
    let (tot, rest) := azBuildOff fs (Nat.add acc (listLenAux f 0))
    (tot, acc :: rest)

/-- Determine the column layout and effective maximum face size of a peeling state. -/
def azBuildMeta (maxFace : Nat) (P : PeelState) : AzMeta :=
  let nv := P.nv
  let nf := listLenAux P.finals 0
  let nh := listLenAux P.holes 0
  let ne := Nat.div (Nat.mul nv (Nat.sub nv 1)) 2
  let (nd, fOff) := azBuildOff P.finals 0
  let (nhv, hOff) := azBuildOff P.holes 0
  let khBase := Nat.add nf nh
  let yBase := Nat.add khBase nh
  let eBase := Nat.add yBase nv
  let afBase := Nat.add eBase ne
  let rfBase := Nat.add afBase nd
  let ahBase := Nat.add rfBase nd
  let rhBase := Nat.add ahBase nhv
  let effMaxF := effSplitMaxFaceS7 maxFace (faceSqSum P.finals)
  ⟨nv, nf, nh, ne, nd, nhv, khBase, yBase, eBase, afBase, rfBase, ahBase, rhBase, effMaxF, fOff, hOff⟩

/-- Add a coefficient to a 64-bit tableau slot and update the coefficient total. -/
@[inline] def azAddSlot (a t col val : Nat) : Nat × Nat :=
  (Nat.add a (Nat.shiftLeft val (Nat.shiftLeft col 6)), Nat.add t val)

/-- Read a row argument from a list, returning none for an out-of-range index. -/
@[inline] def azGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => azGetOpt xs n

/-- Read a natural-number row argument with zero as the fallback. -/
@[inline] def azGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => azGetNat xs n

/-- Accumulate the coefficients of all darts at a vertex in one face. -/
def azAddFaceVertSlot (v off : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Bool → (Nat → Nat → Bool → Bool) → Bool
  | _, _, [], a, t, hit, cont => cont a t hit
  | j, mult, u :: us, a, t, hit, cont =>
    if Nat.beq u v then
      let (a', t') := azAddSlot a t (Nat.add off j) (Nat.mul mult azSC)
      azAddFaceVertSlot v off (Nat.add j 1) mult us a' t' true cont
    else
      azAddFaceVertSlot v off (Nat.add j 1) mult us a t hit cont

/-- Accumulate vertex sum over placed faces for `mode`:
`0 = a_pos, 1 = a_neg, 2 = r_pos, 3 = r_neg, 4 = tau_all, 5 = tau_tri, 6 = tau_tq`. -/
def azAccumFinalsV (m : AzMeta) (mode v mult : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool →
    (Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) → Bool
  | [], _, _, aP, aN, tP, tN, gp, gn, hit, cont => cont aP aN tP tN gp gn hit
  | _ :: _, [], _, _, _, _, _, _, _, _, _ => false
  | f :: fs, off :: offs, fi, aP, aN, tP, tN, gp, gn, hit, cont =>
    let k := listLenAux f 0
    if Nat.beq mode 4 then
      if natContains v f then
        let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn true cont
      else azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 5 then
      if Nat.beq k 3 && natContains v f then
        let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn true cont
      else azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 6 then
      if Nat.ble k 4 && natContains v f then
        let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn true cont
      else azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 0 then
      azAddFaceVertSlot v (Nat.add m.afBase off) 0 mult f aP tP hit fun aP tP hit =>
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 1 then
      azAddFaceVertSlot v (Nat.add m.afBase off) 0 mult f aN tN hit fun aN tN hit =>
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 2 then
      azAddFaceVertSlot v (Nat.add m.rfBase off) 0 mult f aP tP hit fun aP tP hit =>
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont
    else
      azAddFaceVertSlot v (Nat.add m.rfBase off) 0 mult f aN tN hit fun aN tN hit =>
        azAccumFinalsV m mode v mult fs offs (Nat.add fi 1) aP aN tP tN gp gn hit cont

/-- Accumulate vertex-incident angle or score coefficients over the open faces. -/
def azAccumHolesV (m : AzMeta) (mode v mult : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool →
    (Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool) → Bool
  | [], _, _, aP, aN, tP, tN, gp, gn, hit, cont => cont aP aN tP tN gp gn hit
  | _ :: _, [], _, _, _, _, _, _, _, _, _ => false
  | h :: hs, off :: offs, hi, aP, aN, tP, tN, gp, gn, hit, cont =>
    if Nat.beq mode 4 then
      if natContains v h then
        let (aP, tP) := azAddSlot aP tP (Nat.add m.nf hi) (Nat.mul mult azSC)
        azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn true cont
      else azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 0 then
      azAddFaceVertSlot v (Nat.add m.ahBase off) 0 mult h aP tP hit fun aP tP hit =>
        azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 1 then
      azAddFaceVertSlot v (Nat.add m.ahBase off) 0 mult h aN tN hit fun aN tN hit =>
        azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn hit cont
    else if Nat.beq mode 2 then
      azAddFaceVertSlot v (Nat.add m.rhBase off) 0 mult h aP tP hit fun aP tP hit =>
        azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn hit cont
    else
      azAddFaceVertSlot v (Nat.add m.rhBase off) 0 mult h aN tN hit fun aN tN hit =>
        azAccumHolesV m mode v mult hs offs (Nat.add hi 1) aP aN tP tN gp gn hit cont

/-- Add a common coefficient to consecutive slots of the positive accumulator. -/
def azAddRangeP (base c : Nat) : Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, a, t, cont => cont a t
  | n + 1, a, t, cont =>
    let (a', t') := azAddSlot a t base c
    azAddRangeP (Nat.add base 1) c n a' t' cont

/-! ## §3 Sparse Row Dispatch (Kinds `0..22`) -/

/-- Apply a face-dart row once its face, dart and column indices have been resolved. -/
def azApplyFaceRow (m : AzMeta) (kind k fi j off v vn vp mult : Nat)
    (aP aN tP tN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let ac := Nat.add (Nat.add m.afBase off) j
  let rc := Nat.add (Nat.add m.rfBase off) j
  let e1 := Nat.add m.eBase (azEIdx v vn)
  let e2 := Nat.add m.eBase (azEIdx v vp)
  if Nat.beq kind 9 then
    if Nat.beq k 3 then
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aP, tP) := azAddSlot aP tP ac (Nat.mul mult 626000)
      cont aP aN tP tN (Nat.add gp (Nat.mul mult 770000000000)) gn
    else false
  else if Nat.beq kind 10 then
    if Nat.beq k 3 then
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aN, tN) := azAddSlot aN tN ac (Nat.mul mult 259000)
      cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 320000000000))
    else false
  else if Nat.beq kind 11 then
    if Nat.beq k 3 then
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aN, tN) := azAddSlot aN tN ac (Nat.mul mult 507000)
      cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 724000000000))
    else false
  else if Nat.beq kind 12 then
    if Nat.beq k 3 then
      let c180 := Nat.mul mult 180000
      let c125 := Nat.mul mult 125000
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase v) c180
      let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase vn) c180
      let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase vp) c180
      let (aN, tN) := azAddSlot aN tN e1 c125
      let (aN, tN) := azAddSlot aN tN e2 c125
      cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 1581000000000))
    else false
  else if Nat.beq kind 13 then
    if Nat.beq k 3 then
      let c3639 := Nat.mul mult 363900
      let (aP, tP) := azAddSlot aP tP rc (Nat.mul mult azSC)
      let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase vn) c3639
      let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase vp) c3639
      let (aP, tP) := azAddSlot aP tP e1 c3639
      let (aP, tP) := azAddSlot aP tP e2 c3639
      let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase v) (Nat.mul mult 600000)
      cont aP aN tP tN (Nat.add gp (Nat.mul mult 2942000000000)) gn
    else false
  else if Nat.beq kind 14 then
    let clo := if Nat.beq k 3 then 287515 else 388079
    let rhs := if Nat.beq k 3 then 575030000000 else 776158000000
    let (aP, tP) := azAddSlot aP tP rc (Nat.mul mult azSC)
    let (aN, tN) := azAddSlot aN tN ac (Nat.mul mult azSC)
    let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase v) (Nat.mul mult clo)
    cont aP aN tP tN gp (Nat.add gn (Nat.mul mult rhs))
  else if Nat.beq kind 15 then
    let chi := if Nat.beq k 3 then 638816 else 1060169
    let rhs := if Nat.beq k 3 then 1277632000000 else 2120338000000
    let (aN, tN) := azAddSlot aN tN rc (Nat.mul mult azSC)
    let (aP, tP) := azAddSlot aP tP ac (Nat.mul mult azSC)
    let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase v) (Nat.mul mult chi)
    cont aP aN tP tN (Nat.add gp (Nat.mul mult rhs)) gn
  else if Nat.beq kind 16 then
    if Nat.beq k 4 then
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aP, tP) := azAddSlot aP tP ac (Nat.mul mult 757300)
      cont aP aN tP tN (Nat.add gp (Nat.mul mult 1433000000000)) gn
    else false
  else if Nat.beq kind 17 then
    if Nat.beq k 4 then
      let (aP, tP) := azAddSlot aP tP fi (Nat.mul mult azSC)
      let (aN, tN) := azAddSlot aN tN ac (Nat.mul mult 453000)
      cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 777000000000))
    else false
  else
    if Nat.blt 3 k then
      let c402 := Nat.mul mult 402000
      let (aP, tP) := azAddSlot aP tP ac (Nat.mul mult azSC)
      let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase vn) c402
      let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase vp) c402
      let (aP, tP) := azAddSlot aP tP e1 c402
      let (aP, tP) := azAddSlot aP tP e2 c402
      let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase v) (Nat.mul mult 315000)
      cont aP aN tP tN (Nat.add gp (Nat.mul mult 4215000000000)) gn
    else false

/-- Dispatch a sparse certificate row and accumulate its coefficients and bound. -/
def azApplyRow (P : PeelState) (m : AzMeta) (kind arg mult : Nat)
    (aP aN tP tN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  if Nat.beq mult 0 then false
  else if Nat.beq kind 0 then
    if Nat.blt arg m.nv then
      azAccumFinalsV m 0 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn h1 =>
        azAccumHolesV m 0 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 fun aP aN tP tN gp gn h2 =>
          if h2 then cont aP aN tP tN (Nat.add gp (Nat.mul mult 6283185000000)) gn else false
    else false
  else if Nat.beq kind 1 then
    if Nat.blt arg m.nv then
      azAccumFinalsV m 1 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn h1 =>
        azAccumHolesV m 1 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 fun aP aN tP tN gp gn h2 =>
          if h2 then cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 6283186000000)) else false
    else false
  else if Nat.beq kind 2 then
    if Nat.blt arg m.nv then
      azAccumFinalsV m 2 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn h1 =>
        azAccumHolesV m 2 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 fun aP aN tP tN gp gn h2 =>
          if h2 then
            let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase arg) (Nat.mul mult 2120329)
            cont aP aN tP tN (Nat.add gp (Nat.mul mult 2042527000000)) gn
          else false
    else false
  else if Nat.beq kind 3 then
    if Nat.blt arg m.nv then
      azAccumFinalsV m 3 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn h1 =>
        azAccumHolesV m 3 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 fun aP aN tP tN gp gn h2 =>
          if h2 then
            let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase arg) (Nat.mul mult 2120330)
            cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 2042526000000))
          else false
    else false
  else if Nat.beq kind 4 then
    if Nat.blt arg m.nv then
      let vc := vCountFinals P arg
      let hOcc := vCountHoles P arg
      let wv := minVertexWeightS7 m.effMaxF vc hOcc
      if Nat.blt (placedFaceSq vc) wv then
        azAccumFinalsV m 4 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn h1 =>
          azAccumHolesV m 4 arg mult P.holes m.hOff 0 aP aN tP tN gp gn h1 fun aP aN tP tN gp gn _ =>
            cont aP aN tP tN (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn
      else false
    else false
  else if Nat.beq kind 5 then
    if Nat.blt arg m.nv then
      let hOcc := vCountHoles P arg
      let vc := vCountFinals P arg
      let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
      if Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te then
        azAccumFinalsV m 5 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn hit =>
          if hit then cont aP aN tP tN (Nat.add gp (Nat.mul mult (Nat.mul te 100000000))) gn else false
      else false
    else false
  else if Nat.beq kind 6 then
    if Nat.blt arg m.nv then
      let hOcc := vCountHoles P arg
      let vc := vCountFinals P arg
      let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
      if Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe then
        azAccumFinalsV m 6 arg mult P.finals m.fOff 0 aP aN tP tN gp gn false fun aP aN tP tN gp gn hit =>
          if hit then cont aP aN tP tN (Nat.add gp (Nat.mul mult (Nat.mul tqe 100000000))) gn else false
      else false
    else false
  else if Nat.beq kind 7 then
    match azGetOpt P.finals arg with
    | none => false
    | some f =>
      let k := listLenAux f 0
      let off := azGetNat m.fOff arg
      let (aP, tP) := azAddSlot aP tP arg (Nat.mul mult azSC)
      azAddRangeP (Nat.add m.rfBase off) (Nat.mul mult azSC) k aN tN fun aN tN =>
        cont aP aN tP tN gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000)))
  else if Nat.beq kind 8 then
    match azGetOpt P.finals arg with
    | none => false
    | some f =>
      let k := listLenAux f 0
      let off := azGetNat m.fOff arg
      let (aN, tN) := azAddSlot aN tN arg (Nat.mul mult azSC)
      azAddRangeP (Nat.add m.rfBase off) (Nat.mul mult azSC) k aP tP fun aP tP =>
        cont aP aN tP tN (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn
  else if Nat.ble 9 kind && Nat.ble kind 18 then
    let fi := Nat.shiftRight arg 3
    let j := Nat.land arg 7
    match azGetOpt P.finals fi with
    | none => false
    | some f =>
      let k := listLenAux f 0
      if Nat.blt j k then
        let off := azGetNat m.fOff fi
        let v := azGetNat f j
        let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
        let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
        azApplyFaceRow m kind k fi j off v vn vp mult aP aN tP tN gp gn cont
      else false
  else if Nat.beq kind 19 then
    match azGetOpt P.holes arg with
    | none => false
    | some h =>
      let lh := listLenAux h 0
      let off := azGetNat m.hOff arg
      let (aP, tP) := azAddSlot aP tP (Nat.add m.nf arg) (Nat.mul mult azSC)
      let (aP, tP) := azAddSlot aP tP (Nat.add m.khBase arg) (Nat.mul mult azTwoS0Hi)
      azAddRangeP (Nat.add m.rhBase off) (Nat.mul mult azSC) lh aN tN fun aN tN =>
        cont aP aN tP tN gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub lh 2) 3692879000000)))
  else if Nat.beq kind 20 then
    let hi := Nat.shiftRight arg 4
    let j := Nat.land arg 15
    match azGetOpt P.holes hi with
    | none => false
    | some h =>
      if Nat.blt j (listLenAux h 0) then
        let off := azGetNat m.hOff hi
        let v := azGetNat h j
        let ac := Nat.add (Nat.add m.ahBase off) j
        let rc := Nat.add (Nat.add m.rhBase off) j
        let (aP, tP) := azAddSlot aP tP rc (Nat.mul mult azSC)
        let (aN, tN) := azAddSlot aN tN ac (Nat.mul mult azSC)
        let (aN, tN) := azAddSlot aN tN (Nat.add m.yBase v) (Nat.mul mult 287515)
        cont aP aN tP tN gp (Nat.add gn (Nat.mul mult 575030000000))
      else false
  else if Nat.beq kind 21 then
    let hi := Nat.shiftRight arg 4
    let j := Nat.land arg 15
    match azGetOpt P.holes hi with
    | none => false
    | some h =>
      if Nat.blt j (listLenAux h 0) then
        let off := azGetNat m.hOff hi
        let v := azGetNat h j
        let ac := Nat.add (Nat.add m.ahBase off) j
        let rc := Nat.add (Nat.add m.rhBase off) j
        let (aN, tN) := azAddSlot aN tN rc (Nat.mul mult azSC)
        let (aP, tP) := azAddSlot aP tP ac (Nat.mul mult azSC)
        let (aP, tP) := azAddSlot aP tP (Nat.add m.yBase v) (Nat.mul mult 2120330)
        cont aP aN tP tN (Nat.add gp (Nat.mul mult 4240660000000)) gn
      else false
  else if Nat.beq kind 22 then
    if Nat.blt 0 m.nh && Nat.ble m.nv 15 then
      azAddRangeP m.khBase (Nat.mul mult azSC) m.nh aN tN fun aN tN =>
        cont aP aN tP tN gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub 15 m.nv) 1000000000000)))
    else false
  else false

/-! ## §4 Column Closing (Exact Box Bounds & Zero Stray-Lane Check) -/

/-- Eliminate one signed coefficient using the appropriate bound of its variable. -/
@[inline] def azCloseOne (lo hi : Nat) (hasHi : Bool) (dShift : Nat)
    (aP aN gp gn : Nat) (cont : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let pos := Nat.land aP azMask64
  let neg := Nat.add (Nat.land aN azMask64) dShift
  let aP' := Nat.shiftRight aP 64
  let aN' := Nat.shiftRight aN 64
  if Nat.ble pos neg then
    cont aP' aN' (Nat.add gp (Nat.mul (Nat.sub neg pos) lo)) gn
  else if hasHi then
    cont aP' aN' gp (Nat.add gn (Nat.mul (Nat.sub pos neg) hi))
  else false

/-- Eliminate consecutive coefficients sharing the same variable bounds. -/
def azCloseConst (n lo hi : Nat) (hasHi : Bool) (dShift : Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | aP, aN, gp, gn, cont =>
    match n with
    | 0 => cont aP aN gp gn
    | n' + 1 =>
      azCloseOne lo hi hasHi dShift aP aN gp gn fun aP' aN' gp' gn' =>
        azCloseConst n' lo hi hasHi dShift aP' aN' gp' gn' cont

/-- Eliminate the tame-score coefficients using face size and the target score. -/
def azCloseTauF (dShift : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    azCloseOne (azFaceLoSC (listLenAux f 0)) azTgtSC true dShift aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseTauF dShift fs aP' aN' gp' gn' cont

/-- Eliminate dart coefficients using face-size bounds for the angle type. -/
def azCloseFaceDarts (isR : Bool) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    let k := listLenAux f 0
    let lo := if Nat.beq k 3 then 852000 else 1150000
    let hi := if isR then (if Nat.beq k 3 then 2226000 else 3693000)
              else (if Nat.beq k 3 then 1893000 else 3141593)
    azCloseConst k lo hi true 0 aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseFaceDarts isR fs aP' aN' gp' gn' cont

/-- Eliminate the remaining columns and check the final score contradiction. -/
def azFinish (P : PeelState) (m : AzMeta) (D : Nat) (aP aN tP tN gp gn : Nat) : Bool :=
  if Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64 then
    let dShift := Nat.mul D azSC
    azCloseTauF dShift P.finals aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.nh 0 azTgtSC true dShift aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.nh 0 0 false 0 aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.nv 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.ne 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
    azCloseFaceDarts false P.finals aP aN gp gn fun aP aN gp gn =>
    azCloseFaceDarts true P.finals aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.nhv 852000 azTwoPiHi true 0 aP aN gp gn fun aP aN gp gn =>
    azCloseConst m.nhv 852000 7386000 true 0 aP aN gp gn fun aP aN gp gn =>
      Nat.beq aP 0 && Nat.beq aN 0 &&
      Nat.ble (Nat.add gn (Nat.mul (Nat.mul azTgtSC D) azSC)) gp
  else false

/-! ## §5 Packed Stream Decoder & Entrypoint (`tag = 5, D = 0`) -/

/-- Replay the packed sparse row sequence and verify the resulting bound. -/
def azRunStream (fuel : Nat) (P : PeelState) (m : AzMeta) (D mb mMask : Nat)
    (stream : Nat) (aP aN tP tN gp gn : Nat) : Bool :=
  if Nat.beq stream 0 then
    azFinish P m D aP aN tP tN gp gn
  else
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let kind := Nat.land stream 31
      let s1 := Nat.shiftRight stream 5
      let arg := Nat.land s1 255
      let s2 := Nat.shiftRight s1 8
      let mult := Nat.land s2 mMask
      let s3 := Nat.shiftRight s2 mb
      azApplyRow P m kind arg mult aP aN tP tN gp gn fun aP' aN' tP' tN' gp' gn' =>
        azRunStream fuel' P m D mb mMask s3 aP' aN' tP' tN' gp' gn'

/-- Pure-`Init` kernel checker for `tag = 5, D = 0` open-hole `azim_tau + y,e,r` Farkas certificates.
`payload = body >>> 32`, layout: `(D : 32) ++ (mb : 6) ++ stream` of `(kind : 5, arg : 8, mult : mb)`. -/
def pruneAzimTauS7A (maxFace : Nat) (P : PeelState) (payload : Nat) : Bool :=
  let D := Nat.land payload 4294967295
  let r1 := Nat.shiftRight payload 32
  let mb := Nat.land r1 63
  let stream := Nat.shiftRight r1 6
  if Nat.blt 0 D && Nat.blt 0 mb && Nat.ble mb 32 && azValidState P then
    let m := azBuildMeta maxFace P
    let mMask := Nat.sub (Nat.shiftLeft 1 mb) 1
    azRunStream 1024 P m D mb mMask stream 0 0 0 0 0 0
  else false

end Kepler.Graphs.StaticCert
