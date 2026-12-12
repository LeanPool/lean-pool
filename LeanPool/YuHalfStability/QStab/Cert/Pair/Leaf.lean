/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Jet
public import LeanPool.YuHalfStability.QStab.Stage3.PairExpr

/-!
# C-B1: leaves and split trees of the pair certificate (core Lean only)

The kernel-checked part of the pair certificate (target `QStab.Sec9.PairBoxCert`, (M) Lemma 9.7 and Remark 9.8,
`refs/check/programs/induction.py`, `verify_pair`, l. 187-238). No Mathlib: the data files
`QStab/Cert/Pair/Data/*.lean` import only this file and are checked by `decide +kernel`.

* `Eval`: a case evaluator, i.e. the pair of expressions `(Z₁, E₁)`, `(Z₂, E₂)` or `(Y₃, E₃)` written once over an
  arbitrary `QStab.Sec9.Arith`; `evB1`/`evB2`/`evB3` are the Stage B evaluators (`QStab.Sec9.pair1/2/3` with the
  exact rational cell parameters `α, Λ, μ` as `ofRat n d`), `evC1`/`evC2`/`evC3` the Stage C evaluators
  (`QStab.Stage3.pair1/2/3` with the splitting `(L, U, V)`).
* `DBox`: a dyadic box, given for each axis `k` by its lower end `lo k` and half-width `h k` in units of
  `2⁻⁶⁴`, i.e. the real box `∏ₖ [lo k, lo k + 2 h k] / 2⁶⁴` with centre `(lo k + h k) / 2⁶⁴`.
* `checkLeaf ev b`: evaluates `ev` at the jet arithmetic `jetArith` on the input jets of `b` (value `[c ± h]`,
  derivative `h` with respect to the normalised coordinate of its own axis, `0` for the others) and, if the value
  test fails, at the ball arithmetic `ballArith` on the exact centre balls; it accepts iff both jets are `J.ok`
  and each of the two expressions passes the value test (`B.pos` of the jet value) or the mean-value test
  (`2^128 + R_c + Σₖ sup |∂ₖ| < M_c` for the centre ball `⟨M_c, R_c, ok⟩`, `ok = true`).
* `PTree`, `checkTree`: a bisection tree (`lf` leaf, `sp a t₀ t₁` bisection of axis `a ∈ {0,1,2}`, `t₀` lower
  half, `t₁` upper half); `checkTree` recomputes every box exactly (the half-width must be even and the axis
  must be `0`, `1` or `2`; invalid data gives `false`) and runs `checkLeaf` at every leaf.
* Cell data: `cqB k` (Stage B cell `k`, (M) Table 2 / `induction.py` `ROWS`, as in `QStab.Sec9.cell k`) and the
  root boxes `rootB12 k`, `rootB3 k` of the three cases ((M) Sec. 9.7.1).

The soundness proofs are in `QStab/Cert/Pair/LeafSound.lean`.
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Case evaluators -/

/-- A case evaluator: for an arithmetic `A` and the three coordinates of a point of the case box (`(u, v, δ)`
in Cases 1-2, `(l, u, δ)` in Case 3), the pair of expressions which must be positive. -/
abbrev Eval : Type 1 := (α : Type) → Arith α → α → α → α → α × α

/-- Exact rational cell parameters `α = aN/aD`, `Λ = lN/lD`, `μ = mN/mD`. -/
structure CellQ where
  /-- numerator of `α` -/
  aN : Int
  /-- denominator of `α` -/
  aD : Nat
  /-- numerator of `Λ` -/
  lN : Int
  /-- denominator of `Λ` -/
  lD : Nat
  /-- numerator of `μ` -/
  mN : Int
  /-- denominator of `μ` -/
  mD : Nat

/-- Exact rational splitting parameters `(L, U, V)` of Stage C (`QStab.Stage3.NMR`). -/
structure SplitQ where
  /-- numerator of `L` -/
  LN : Int
  /-- denominator of `L` -/
  LD : Nat
  /-- numerator of `U` -/
  UN : Int
  /-- denominator of `U` -/
  UD : Nat
  /-- numerator of `V` -/
  VN : Int
  /-- denominator of `V` -/
  VD : Nat

/-- Stage B, Case 1: `(Z₁, E₁)` at `(u, v, δ)` (`QStab.Sec9.pair1`). -/
def evB1 (q : CellQ) : Eval := fun _ A x y d =>
  pair1 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 2: `(Z₂, E₂)` at `(u, v, δ)` (`QStab.Sec9.pair2`). -/
def evB2 (q : CellQ) : Eval := fun _ A x y d =>
  pair2 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 3: `(Y₃, E₃)` at `(l, u, δ)` (`QStab.Sec9.pair3`). -/
def evB3 (q : CellQ) : Eval := fun _ A x y d =>
  pair3 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 1 (`QStab.Stage3.pair1` with splitting `(L, U, V)`). -/
def evC1 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair1 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 2 (`QStab.Stage3.pair2` with splitting `(L, U, V)`). -/
def evC2 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair2 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 3 (`QStab.Stage3.pair3` with splitting `(L, U, V)`). -/
def evC3 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair3 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-! ## Dyadic boxes, input jets and centre balls -/

/-- A dyadic box: axis `k` is `[lo k, lo k + 2 h k] / 2⁶⁴` (lower end `lo k`, half-width `h k`). -/
structure DBox where
  /-- lower end of axis 0 (units `2⁻⁶⁴`) -/
  lo0 : Nat
  /-- half-width of axis 0 (units `2⁻⁶⁴`) -/
  h0 : Nat
  /-- lower end of axis 1 -/
  lo1 : Nat
  /-- half-width of axis 1 -/
  h1 : Nat
  /-- lower end of axis 2 -/
  lo2 : Nat
  /-- half-width of axis 2 -/
  h2 : Nat

/-- The ball `[lo + h ± h]` (units `2⁻⁶⁴`): the value of an input coordinate on its axis interval. -/
def valB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), h, true⟩

/-- The exact ball `{lo + h}`: the centre of an axis interval. -/
def ctrB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), 0, true⟩

/-- The exact ball `{h}`: the derivative of an input coordinate with respect to its normalised coordinate. -/
def exB (h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 h, 0, true⟩

/-- Input jet of axis 0 on the box. -/
def DBox.jet0 (b : DBox) : J := ⟨valB b.lo0 b.h0, exB b.h0, B.zero, B.zero⟩

/-- Input jet of axis 1 on the box. -/
def DBox.jet1 (b : DBox) : J := ⟨valB b.lo1 b.h1, B.zero, exB b.h1, B.zero⟩

/-- Input jet of axis 2 on the box. -/
def DBox.jet2 (b : DBox) : J := ⟨valB b.lo2 b.h2, B.zero, B.zero, exB b.h2⟩

/-- Centre ball of axis 0. -/
def DBox.ctr0 (b : DBox) : B := ctrB b.lo0 b.h0

/-- Centre ball of axis 1. -/
def DBox.ctr1 (b : DBox) : B := ctrB b.lo1 b.h1

/-- Centre ball of axis 2. -/
def DBox.ctr2 (b : DBox) : B := ctrB b.lo2 b.h2

/-! ## The leaf test -/

/-- One expression passes, given its box jet `j` (with `J.ok j`) and its centre ball `c`: value test (`B.pos` of
the jet value) or mean-value test (`c.ok` and `2^128 + R_c + Σₖ sup |∂ₖ| < M_c`, i.e.
`inf F(c) > Σₖ sup |∂F/∂ξₖ|`). -/
def exprOK (j : J) (c : B) : Bool :=
  B.pos j.v ||
    (c.ok && Nat.blt (Nat.add (Nat.add 340282366920938463463374607431768211456 c.R) (J.dsum j)) c.M)

/-- The leaf test: both box jets are `J.ok`, and both expressions pass the value test, or (after the centre
pass) each expression passes the value test or the mean-value test. -/
def checkLeaf (ev : Eval) (b : DBox) : Bool :=
  let r := ev J jetArith b.jet0 b.jet1 b.jet2
  J.ok r.1 && J.ok r.2 &&
    ((B.pos r.1.v && B.pos r.2.v) ||
      (let s := ev B ballArith b.ctr0 b.ctr1 b.ctr2
       exprOK r.1 s.1 && exprOK r.2 s.2))

/-! ## Split trees -/

/-- A bisection tree: `lf` is a leaf, `sp a t₀ t₁` bisects axis `a` (`t₀`: lower half, `t₁`: upper half). -/
inductive PTree where
  /-- a leaf (checked by `checkLeaf`) -/
  | lf : PTree
  /-- bisection of axis `a`: lower half `t₀`, upper half `t₁` -/
  | sp : Nat → PTree → PTree → PTree

/-- Axis `a` can be bisected exactly: `a ∈ {0, 1, 2}` and its half-width is even. -/
def DBox.splitOK (b : DBox) : Nat → Bool
  | 0 => Nat.beq (b.h0 % 2) 0
  | 1 => Nat.beq (b.h1 % 2) 0
  | 2 => Nat.beq (b.h2 % 2) 0
  | _ => false

/-- Lower half of axis `a`: `[lo, lo + h]`. -/
def DBox.lower (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2, b.h2 / 2⟩

/-- Upper half of axis `a`: `[lo + h, lo + 2h]`. -/
def DBox.upper (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0 + b.h0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1 + b.h1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2 + b.h2, b.h2 / 2⟩

/-- The tree checker: every split is exact and every leaf passes `checkLeaf`. -/
def checkTree (ev : Eval) : PTree → DBox → Bool
  | .lf, b => checkLeaf ev b
  | .sp a t₀ t₁, b => b.splitOK a && checkTree ev t₀ (b.lower a) && checkTree ev t₁ (b.upper a)

/-! ## Stage B cell data and root boxes -/

/-- Root box of Cases 1-2: `[0, 1] × [0, 13/16] × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2628, 2654). -/
def root12 (lo2 h2 : Nat) : DBox :=
  ⟨0, 9223372036854775808, 0, 7493989779944505344, lo2, h2⟩

/-- Root box of Case 3: `[0, 19/32]² × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2672). -/
def root3 (lo2 h2 : Nat) : DBox :=
  ⟨0, 5476377146882523136, 0, 5476377146882523136, lo2, h2⟩

/-- Stage B cell parameters `(α, Λ, μ)` of `QStab.Sec9.cell k` (`induction.py` `ROWS`). -/
def cqB : Nat → CellQ
  | 0 => ⟨681, 1000, 1091, 1000, 20414, 100000⟩
  | 1 => ⟨667, 1000, 1127, 1000, 20498, 100000⟩
  | 2 => ⟨634, 1000, 1248, 1000, 20755, 100000⟩
  | 3 => ⟨609, 1000, 1227, 1000, 20877, 100000⟩
  | 4 => ⟨577, 1000, 1226, 1000, 20991, 100000⟩
  | 5 => ⟨559, 1000, 1207, 1000, 21050, 100000⟩
  | 6 => ⟨538, 1000, 1218, 1000, 21128, 100000⟩
  | 7 => ⟨524, 1000, 1227, 1000, 21161, 100000⟩
  | 8 => ⟨519, 1000, 1229, 1000, 21160, 100000⟩
  | _ => ⟨515, 1000, 1231, 1000, 21156, 100000⟩

/-- Stage B `δ`-ranges `[d₀, d₁]` of `QStab.Sec9.cell k` as `(d₀ · 2⁶⁴, (d₁ - d₀) · 2⁶³)` (exact: the `dᵢ` are
dyadic). -/
def dB : Nat → Nat × Nat
  | 0 => (270215977642229760, 38280596832649216)        -- [15/1024, 77/4096]
  | 1 => (342273571680157696, 94575592174780416)        -- [19/1024, 59/2048]
  | 2 => (526921156402348032, 207165582859042816)       -- [117/4096, 209/4096]
  | 3 => (936748722493063168, 412079365904400384)       -- [13/256, 391/4096]
  | 4 => (1756403854674493440, 454863562364420096)      -- [195/2048, 37/256]
  | 5 => (2661627379775963136, 378302368699121664)      -- [591/4096, 759/4096]
  | 6 => (3413728517546835968, 283726776524341248)      -- [379/2048, 221/1024]
  | 7 => (3976678470968147968, 112589990684262400)      -- [883/4096, 933/4096]
  | 8 => (4197354852709302272, 101330991615836160)      -- [233/1024, 977/4096]
  | _ => (4395513236313604096, 54043195528445952)       -- [61/256, 125/512]

/-- Stage B root box of Cases 1-2 for cell `k`. -/
def rootB12 (k : Nat) : DBox := root12 (dB k).1 (dB k).2

/-- Stage B root box of Case 3 for cell `k`. -/
def rootB3 (k : Nat) : DBox := root3 (dB k).1 (dB k).2

/-! ## Stage C cell data and root boxes

Index `k` as in `QStab.Stage3.loopCell`: `0..3` = `O0..O3`, `4..8` = `H0..H4`, `9..11` = `K0..K2`
(`QStab/Stage3/Defs.lean`). -/

/-- Stage C cell parameters `(α, Λ, μ)`. -/
def cqC : Nat → CellQ
  | 0 => ⟨719831, 1000000, 1057405, 1000000, 208056, 1000000⟩   -- O0
  | 1 => ⟨718862, 1000000, 1055607, 1000000, 208035, 1000000⟩   -- O1
  | 2 => ⟨715126, 1000000, 1066388, 1000000, 208196, 1000000⟩   -- O2
  | 3 => ⟨712478, 1000000, 1041637, 1000000, 207941, 1000000⟩   -- O3
  | 4 => ⟨7224611, 10000000, 10858751, 10000000, 2079883, 10000000⟩   -- H0
  | 5 => ⟨1444347, 2000000, 10802321, 10000000, 2080033, 10000000⟩   -- H1
  | 6 => ⟨7220611, 10000000, 10784061, 10000000, 2080049, 10000000⟩   -- H2
  | 7 => ⟨359599, 500000, 10885269, 10000000, 2080909, 10000000⟩   -- H3
  | 8 => ⟨895549, 1250000, 273297, 250000, 2081151, 10000000⟩   -- H4
  | 9 => ⟨720265194, 1000000000, 1120631830, 1000000000, 208115754, 1000000000⟩   -- K0
  | 10 => ⟨720011606, 1000000000, 1119401044, 1000000000, 208122260, 1000000000⟩   -- K1
  | _ => ⟨719566043, 1000000000, 1115474758, 1000000000, 208087250, 1000000000⟩   -- K2

/-- Stage C splitting parameters `(L, U, V)`. -/
def spC : Nat → SplitQ
  | 0 => ⟨662748, 1000000, -239823, 1000000, 112405, 1000000⟩   -- O0
  | 1 => ⟨662683, 1000000, -239778, 1000000, 112357, 1000000⟩   -- O1
  | 2 => ⟨662421, 1000000, -239601, 1000000, 112166, 1000000⟩   -- O2
  | 3 => ⟨662268, 1000000, -239498, 1000000, 112055, 1000000⟩   -- O3
  | 4 => ⟨207161, 312500, -601027, 2500000, 56537, 500000⟩   -- H0
  | 5 => ⟨828617, 1250000, -60099, 250000, 1130581, 10000000⟩   -- H1
  | 6 => ⟨1325789, 2000000, -2403967, 10000000, 282647, 2500000⟩   -- H2
  | 7 => ⟨3313299, 5000000, -600593, 2500000, 1128873, 10000000⟩   -- H3
  | 8 => ⟨3312193, 5000000, -240087, 1000000, 1127257, 10000000⟩   -- H4
  | 9 => ⟨662669329, 1000000000, -240137432, 1000000000, 112765709, 1000000000⟩   -- K0
  | 10 => ⟨662647636, 1000000000, -240067724, 1000000000, 112682851, 1000000000⟩   -- K1
  | _ => ⟨662551518, 1000000000, -240153924, 1000000000, 112755263, 1000000000⟩   -- K2

/-- Stage C dyadic `δ`-boxes `(lo₂, h₂)`: `[lo₂, lo₂ + 2h₂] / 2⁶⁴ ⊇ [d₀, d₁]` (`lo₂`, `2h₂` multiples of `2²⁶`). -/
def dC : Nat → Nat × Nat
  | 0 => (164637190825967616, 3901486417313792)    -- O0: [8925/10⁶, 9348/10⁶]
  | 1 => (172421716843167744, 5847617904836608)    -- O1: [9347/10⁶, 9981/10⁶]
  | 2 => (184098505835413504, 20937054565171200)   -- O2: [9980/10⁶, 12250/10⁶]
  | 3 => (225788147395461120, 22781728993050624)   -- O3: [12240/10⁶, 14710/10⁶]
  | 4 => (128589153829912576, 2548537627770880)    -- H0: [6970832/10⁹, 7247145/10⁹]
  | 5 => (133686210630516736, 861564433334272)     -- H1: [7247144/10⁹, 7340555/10⁹]
  | 6 => (135409320975138816, 3506790633308160)    -- H2: [7340554/10⁹, 7720761/10⁹]
  | 7 => (142422883719708672, 5443053158400000)    -- H3: [7720760/10⁹, 8310897/10⁹]
  | 8 => (153308971514462208, 5664663102554112)    -- H4: [8310896/10⁹, 8925060/10⁹]
  | 9 => (118718448850173952, 807659875860480)     -- K0: [6435740009/10¹², 6523306665/10¹²]
  | 10 => (120333768534786048, 1633166985003008)   -- K1: [6523306664/10¹², 6700374982/10¹²]
  | _ => (123600102437683200, 2494530393735168)    -- K2: [6700374981/10¹², 6970832506/10¹²]

/-- Stage C root box of Cases 1-2 for cell `k`. -/
def rootC12 (k : Nat) : DBox := root12 (dC k).1 (dC k).2

/-- Stage C root box of Case 3 for cell `k`. -/
def rootC3 (k : Nat) : DBox := root3 (dC k).1 (dC k).2

end QStab.Cert.Pair
