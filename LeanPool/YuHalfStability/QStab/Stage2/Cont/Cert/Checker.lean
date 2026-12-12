/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Iv

/-!
# C-B5 certificate: the kernel checker (computational, no Mathlib)

`checkCell t m₁ m₂ : Bool` checks every item of `CertAt ρ_a ρ_b ρ` (`QStab/Stage2/Cont/CertDefs.lean`) for the
correlation cell `[ρ_a, ρ_b] = [1/4 + 29 m₁/25600, 1/4 + 29 m₂/25600]`, given the J-table `t` (design:
`scratch/cb5/DESIGN.md`; soundness: `CheckerSound.lean`).

* `PD` (point data at an exact point `x = n/S ∈ [0, 1)`): enclosures of `F, φ, φ', φ'', F', D` at `x`,
  with derived `uAux = x F' - F`, `vAux = φ + x φ' - 2 F F'`, `K = x φ`.
* `XD` (x-data): the same quantities enclosed on a point, a box `[l, h] ⊆ [0, 1)` (monotone hulls of the
  endpoint data) or a tail box `[l, 1)` (only `x`, `F ∈ [F(l), F(1)]`, `D ∈ [1, D(l)]`).
* `RD` (ρ-data): enclosures of `F, M, Φ(M), p_*, λ, α, D` (and on the cell also of the ρ-derivatives
  `M', Φ(M)', p_*', λ', α'`), at the cell centre `ρ_m` (`centerRD`) or on the whole cell (`cellRD`, refined
  by the ρ-mean-value form about `ρ_m` in `refine`).
* Value tests `vt` (boxes inside `[0, 1)`) and `vtT` (tail boxes): `f(ρ, x) ∈ f(ρ_m, ·)|_X + ∂_ρ f · (ρ - ρ_m)`,
  with `f(ρ_m, ·)|_X` enclosed (A) naturally or by the x-mean-value form about (B) the midpoint, (C) the left
  or (D) the right endpoint. Natural tests for `Q_w''`, `(Ξ_±)'`; `Γ''` by `Gamma2_lower_bound_on_Icc`.
* Coverage: `bis` / `bisT` bisect each x-range (fuel-bounded) until the leaf test passes.
-/

@[expose] public section

namespace QStab.Cont.Cert

open Iv

/-! ## Constants -/

/-- `5/4` (exact). -/
def c54 : Iv := pt 23058430092136939520
/-- `5/2` (exact). -/
def c52 : Iv := pt 46116860184273879040
/-- `25/22` (enclosure). -/
def c2522 : Iv := cst 20962209174669945018 20962209174669945019
/-- `25/44` (enclosure). -/
def c2544 : Iv := cst 10481104587334972509 10481104587334972510
/-- `2` (exact). -/
def c2 : Iv := pt 36893488147419103232
/-- `3` (exact). -/
def c3 : Iv := pt 55340232221128654848
/-- `4` (exact). -/
def c4 : Iv := pt 73786976294838206464

/-- Multiplication by the rational weight `wn / wd`. -/
def wmul (wn wd : Nat) (a : Iv) : Iv := divNat (mulNat a wn) wd

/-! ## Point data -/

/-- Point data at `x = n/S`. -/
structure PD where
  /-- the point numerator -/
  n : Nat
  /-- `F(x)` -/
  f : Iv
  /-- `φ(x)` -/
  ph : Iv
  /-- `φ'(x)` -/
  pp : Iv
  /-- `φ''(x)` -/
  ppp : Iv
  /-- `F'(x)` -/
  fp : Iv
  /-- `D(x)` -/
  dd : Iv

/-- Point data from the elementary evaluators. -/
def pdOf (t : JT) (n : Nat) : PD :=
  let X := pt n
  let A := rs (sigM X)
  let B := rs (sigP X)
  let pp := dphiOf A B
  ⟨n, FI t X, phiOf A B, pp, ddphiOf A B, sqrt pp, DI X⟩

/-- `uAux(x) = x F'(x) - F(x)`. -/
def PD.u (p : PD) : Iv := sub (mul (pt p.n) p.fp) p.f

/-- `vAux(x) = φ(x) + x φ'(x) - 2 F(x) F'(x)`. -/
def PD.v (p : PD) : Iv := sub (add p.ph (mul (pt p.n) p.pp)) (dbl (mul p.f p.fp))

/-- `K(x) = x φ(x)`. -/
def PD.k (p : PD) : Iv := mul (pt p.n) p.ph

/-! ## x-data -/

/-- Enclosures over a set of abscissae. -/
structure XD where
  /-- `x` -/
  x : Iv
  /-- `F(x)` -/
  f : Iv
  /-- `φ(x)` -/
  ph : Iv
  /-- `φ'(x)` -/
  pp : Iv
  /-- `φ''(x)` -/
  ppp : Iv
  /-- `F'(x)` -/
  fp : Iv
  /-- `D(x)` -/
  dd : Iv
  /-- `uAux(x)` -/
  u : Iv
  /-- `vAux(x)` -/
  v : Iv

/-- x-data at a point. -/
def PD.xd (p : PD) : XD := ⟨pt p.n, p.f, p.ph, p.pp, p.ppp, p.fp, p.dd, p.u, p.v⟩

/-- x-data on the box `[a.n/S, b.n/S]` (monotone hulls; `D` is decreasing). -/
def boxXD (a b : PD) : XD :=
  ⟨cst (Int.ofNat a.n) (Int.ofNat b.n), hullUp a.f b.f, hullUp a.ph b.ph, hullUp a.pp b.pp,
   hullUp a.ppp b.ppp, hullUp a.fp b.fp, hullDn a.dd b.dd, hullUp a.u b.u, hullUp a.v b.v⟩

/-- x-data on the tail box `[a.n/S, 1)`: `F ∈ [F(l), F(1)]`, `D ∈ [D(1), D(l)] = [1, D(l)]`. -/
def tailXD (a : PD) (fs : Iv) : XD :=
  ⟨cst (Int.ofNat a.n) (Int.ofNat S), hullUp a.f fs, bad, bad, bad, bad,
   ⟨Int.ofNat S, a.dd.hi, a.dd.ok⟩, bad, bad⟩

/-! ## ρ-data -/

/-- Enclosures of the correlation-dependent quantities. -/
structure RD where
  /-- `ρ` -/
  r : Iv
  /-- `F(ρ)` -/
  f : Iv
  /-- `M(ρ)` -/
  M : Iv
  /-- `Φ(M(ρ))` -/
  PM : Iv
  /-- `p_*(ρ)` -/
  ps : Iv
  /-- `λ(ρ)` -/
  lam : Iv
  /-- `α(ρ)` -/
  al : Iv
  /-- `D(ρ)` -/
  dd : Iv
  /-- `M'(ρ)` -/
  dM : Iv
  /-- `Φ(M)'(ρ)` -/
  dPM : Iv
  /-- `p_*'(ρ)` -/
  dps : Iv
  /-- `λ'(ρ)` -/
  dlam : Iv
  /-- `α'(ρ)` -/
  dal : Iv

/-! ### Building blocks (each mirrors one real function; see `CheckerSound.lean`) -/

/-- `M = F^2`. -/
def MOf (f : Iv) : Iv := sq f
/-- `M' = 2 F F'`. -/
def dMOf (f fp : Iv) : Iv := dbl (mul f fp)
/-- `p_* = vAux / M'`. -/
def psOf (v dM : Iv) : Iv := mul v (inv dM)
/-- `λ = M' / φ`. -/
def lamOf (dM ph : Iv) : Iv := mul dM (inv ph)
/-- `α = F / ρ`. -/
def alOf (f r : Iv) : Iv := mul f (inv r)
/-- `F'' = φ'' / (2 F')`. -/
def ddFOf (ppp fp : Iv) : Iv := mul ppp (inv (dbl fp))
/-- `p_*' = ((φ''/F') (uAux - p_* F) - 2 p_* φ') / M'`. -/
def dpsOf (ppp fp u ps f pp dM : Iv) : Iv :=
  mul (sub (mul (mul ppp (inv fp)) (sub u (mul ps f))) (dbl (mul ps pp))) (inv dM)
/-- `λ' = (2 φ' + 2 F F'') / φ - λ φ' / φ`. -/
def dlamOf (pp f fpp ph lam : Iv) : Iv :=
  sub (mul (add (dbl pp) (dbl (mul f fpp))) (inv ph)) (mul (mul lam pp) (inv ph))
/-- `α' = uAux / ρ^2`. -/
def dalOf (u r : Iv) : Iv := mul u (inv (sq r))
/-- `Θ = F(x)^2 - M`. -/
def thOf (f M : Iv) : Iv := sub (sq f) M
/-- `Θ' = 2 F F'`. -/
def t1Of (f fp : Iv) : Iv := dbl (mul f fp)
/-- `R = F(x) - α x`. -/
def ROf (f al x : Iv) : Iv := sub f (mul al x)
/-- `R' = F'(x) - α`. -/
def R1Of (fp al : Iv) : Iv := sub fp al
/-- `Z = λ (D(x) - D(ρ))`. -/
def ZOf (lam ddx ddr : Iv) : Iv := mul lam (sub ddx ddr)

/-- ρ-data at the point `ρ = p.n/S` (derivative fields unused). -/
def centerRD (p : PD) : RD :=
  let r := pt p.n
  let M := MOf p.f
  let dM := dMOf p.f p.fp
  ⟨r, p.f, M, sub p.k M, psOf p.v dM, lamOf dM p.ph, alOf p.f r, p.dd, dM, bad, bad, bad, bad⟩

/-- Natural ρ-data on the cell `[a.n/S, b.n/S]` (monotone hulls of the endpoint data). -/
def cellRD (a b : PD) : RD :=
  let bx := boxXD a b
  let M := MOf bx.f
  let dM := dMOf bx.f bx.fp
  let ps := psOf bx.v dM
  let lam := lamOf dM bx.ph
  ⟨bx.x, bx.f, M, sub (hullUp a.k b.k) M, ps, lam, alOf bx.f bx.x, bx.dd,
   dM, mul ps dM, dpsOf bx.ppp bx.fp bx.u ps bx.f bx.pp dM,
   dlamOf bx.pp bx.f (ddFOf bx.ppp bx.fp) bx.ph lam, dalOf bx.u bx.x⟩

/-- ρ-mean-value refinement about the centre: `v(ρ) ∈ v(ρ_m) + v'(cell) · (ρ - ρ_m)`, intersected with the
natural enclosure (`d ∋ ρ - ρ_m`). -/
def refine (c m : RD) (d : Iv) : RD :=
  ⟨c.r, c.f, meet c.M (add m.M (mul c.dM d)), meet c.PM (add m.PM (mul c.dPM d)),
   meet c.ps (add m.ps (mul c.dps d)), meet c.lam (add m.lam (mul c.dlam d)),
   meet c.al (add m.al (mul c.dal d)), c.dd, c.dM, c.dPM, c.dps, c.dlam, c.dal⟩

/-! ## Value-test formulas: value, x-derivative, ρ-derivative -/

/-- `Γ = x φ(x) - (1 + p_*) F(x)^2 - Φ(M) + p_* M`. -/
def valG (r : RD) (z : XD) : Iv :=
  add (sub (sub (mul z.x z.ph) (mul (add one r.ps) (sq z.f))) r.PM) (mul r.ps r.M)
/-- `Γ' = vAux - 2 p_* F F'`. -/
def dxG (r : RD) (z : XD) : Iv := sub z.v (dbl (mul r.ps (mul z.f z.fp)))
/-- `∂_ρ Γ = -p_*' Θ`. -/
def drG (r : RD) (z : XD) : Iv := neg (mul r.dps (thOf z.f r.M))

/-- `l_M = Φ(M) + p_* Θ`. -/
def valL (r : RD) (z : XD) : Iv := add r.PM (mul r.ps (thOf z.f r.M))
/-- `l_M' = p_* Θ'`. -/
def dxL (r : RD) (z : XD) : Iv := mul r.ps (t1Of z.f z.fp)
/-- `∂_ρ l_M = p_*' Θ`. -/
def drL (r : RD) (z : XD) : Iv := mul r.dps (thOf z.f r.M)

/-- `Q_w = 5/4 - (1/5)(Θ - 5/2)^2 - w R^2 + Z`, `w = wn/wd`. -/
def valQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  add (sub (sub c54 (divNat (sq (sub (thOf z.f r.M) c52)) 5)) (wmul wn wd (sq (ROf z.f r.al z.x))))
    (ZOf r.lam z.dd r.dd)
/-- `Q_w' = Θ' - 2 w R R' - λ φ - 2 C_0 Θ Θ'`. -/
def dxQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  let t1 := t1Of z.f z.fp
  sub (sub (sub t1 (dbl (wmul wn wd (mul (ROf z.f r.al z.x) (R1Of z.fp r.al))))) (mul r.lam z.ph))
    (divNat (dbl (mul (thOf z.f r.M) t1)) 5)
/-- `∂_ρ Q_w = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'`. -/
def drQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  add (add (dbl (wmul wn wd (mul (mul (ROf z.f r.al z.x) r.dal) z.x))) (ZOf r.dlam z.dd r.dd))
    (divNat (dbl (mul (thOf z.f r.M) r.dM)) 5)

/-- `P_0 - Φ(M)/π_0 = (α x)(2F - α x) - M + Z - 250 Φ(M)/3`. -/
def valP (r : RD) (z : XD) : Iv :=
  let ax := mul r.al z.x
  sub (add (sub (mul ax (sub (dbl z.f) ax)) r.M) (ZOf r.lam z.dd r.dd)) (divNat (mulNat r.PM 250) 3)
/-- `P_0' = Θ' - 2 R R' - λ φ`. -/
def dxP (r : RD) (z : XD) : Iv :=
  sub (sub (t1Of z.f z.fp) (dbl (mul (ROf z.f r.al z.x) (R1Of z.fp r.al)))) (mul r.lam z.ph)
/-- `∂_ρ (P_0 - Φ(M)/π_0) = 2 R α' x + λ' (D(x) - D(ρ)) - 250 Φ(M)'/3`. -/
def drP (r : RD) (z : XD) : Iv :=
  sub (add (dbl (mul (mul (ROf z.f r.al z.x) r.dal) z.x)) (ZOf r.dlam z.dd r.dd))
    (divNat (mulNat r.dPM 250) 3)

/-- `Ξ_+ = k_0 Θ - R = (11/25)(F - 25/22)^2 - 25/44 - (11/25) M + α x`. -/
def valXm (r : RD) (z : XD) : Iv :=
  add (sub (sub (wmul 11 25 (sq (sub z.f c2522))) c2544) (wmul 11 25 r.M)) (mul r.al z.x)
/-- `(Ξ_+)' = ((22/25) F - 1) F' + α`. -/
def dxXm (r : RD) (z : XD) : Iv := add (mul (sub (wmul 22 25 z.f) one) z.fp) r.al
/-- `∂_ρ Ξ_+ = -k_0 M' + α' x`. -/
def drXm (r : RD) (z : XD) : Iv := add (neg (wmul 11 25 r.dM)) (mul r.dal z.x)

/-- `Ξ_- = k_0 Θ + R = (11/25)(F + 25/22)^2 - 25/44 - (11/25) M - α x`. -/
def valXp (r : RD) (z : XD) : Iv :=
  sub (sub (sub (wmul 11 25 (sq (add z.f c2522))) c2544) (wmul 11 25 r.M)) (mul r.al z.x)
/-- `(Ξ_-)' = ((22/25) F + 1) F' - α`. -/
def dxXp (r : RD) (z : XD) : Iv := sub (mul (add (wmul 22 25 z.f) one) z.fp) r.al
/-- `∂_ρ Ξ_- = -k_0 M' - α' x`. -/
def drXp (r : RD) (z : XD) : Iv := sub (neg (wmul 11 25 r.dM)) (mul r.dal z.x)

/-- `Q_w'' = Θ'' - 2 w (R'^2 + R F'') - λ φ' - 2 C_0 (Θ'^2 + Θ Θ'')`, `Θ'' = 2φ' + 2 F F''`. -/
def valQxx (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  let t1 := t1Of z.f z.fp
  let fpp := ddFOf z.ppp z.fp
  let t2 := add (dbl z.pp) (dbl (mul z.f fpp))
  sub (sub (sub t2 (dbl (wmul wn wd (add (sq (R1Of z.fp r.al)) (mul (ROf z.f r.al z.x) fpp)))))
      (mul r.lam z.pp))
    (divNat (dbl (add (sq t1) (mul (thOf z.f r.M) t2))) 5)

/-! ## Leaf tests -/

/-- Value test on the box `[a, b]` (midpoint data `m`) for `f` with value `val`, x-derivative `dx`,
ρ-derivative `dr`; `pos = true` certifies `f > 0`, `pos = false` certifies `f < 0`. -/
def vt (val dx dr : RD → XD → Iv) (pos : Bool) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  let bx := boxXD a b
  let DR := mul (dr cr bx) dR
  let good := fun (v : Iv) => cond pos (posB (add v DR)) (negB (add v DR))
  good (val cm bx) ||
  (let DX := dx cm bx
   good (add (val cm m.xd) (mul DX (cst (Int.subNatNat a.n m.n) (Int.subNatNat b.n m.n)))) ||
   good (add (val cm a.xd) (mul DX (cst 0 (Int.subNatNat b.n a.n)))) ||
   good (add (val cm b.xd) (mul DX (cst (Int.subNatNat a.n b.n) 0))))

/-- Value test on the tail box `[a, 1)` (natural enclosure only). -/
def vtT (val dr : RD → XD → Iv) (pos : Bool) (cm cr : RD) (dR : Iv) (fs : Iv) (a : PD) : Bool :=
  let bx := tailXD a fs
  let v := add (val cm bx) (mul (dr cr bx) dR)
  cond pos (posB v) (negB v)

/-- `Γ'' > 0` on the box `[a, b]` via `Gamma2_lower_bound_on_Icc`. -/
def testGxx (cr : RD) (a _m b : PD) : Bool :=
  let ph := cst cr.ps.hi cr.ps.hi
  let U := sub a.u (mul ph b.f)
  cr.ps.ok && nonnegB U &&
    posB (sub (mul (mul a.ppp (inv b.fp)) (cst U.lo U.lo)) (dbl (mul ph b.pp)))

/-- `Q_{7/5}'' > 0` on the box (natural over cell × box). -/
def testQxx (cr : RD) (a _m b : PD) : Bool := posB (valQxx 7 5 cr (boxXD a b))

/-- `(Ξ_±)' > 0` on the box (natural over cell × box). -/
def testKAd (cr : RD) (a _m b : PD) : Bool :=
  let bx := boxXD a b
  posB (dxXm cr bx) && posB (dxXp cr bx)

/-- On `[0, b]`: `l_M < 0` or `Γ > 0` on the whole box. -/
def testTPl (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt valL dxL drL false cm cr dR a m b || vt valG dxG drG true cm cr dR a m b

/-- `Q_w > 0` on the box. -/
def testQ (wn wd : Nat) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt (valQ wn wd) (dxQ wn wd) (drQ wn wd) true cm cr dR a m b

/-- `Ξ_± < 0` (`pos = false`) or `Ξ_± > 0` (`pos = true`) on the box. -/
def testKA (pos : Bool) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt valXm dxXm drXm pos cm cr dR a m b && vt valXp dxXp drXp pos cm cr dR a m b

/-! ## Coverage by bisection -/

/-- Bisect `[a, b]` until `test` passes (depth at most `fuel`). -/
def bis (t : JT) (test : PD → PD → PD → Bool) : Nat → PD → PD → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    let m := pdOf t (Nat.div (Nat.add a.n b.n) 2)
    test a m b || (bis t test n a m && bis t test n m b)

/-- Bisect the tail `[a, 1)`: tail test on `[a, 1)`, else `[a, m]` by `bis` and recurse on `[m, 1)`. -/
def bisT (t : JT) (testT : PD → Bool) (test : PD → PD → PD → Bool) : Nat → PD → Bool
  | 0, _ => false
  | n + 1, a =>
    let m := pdOf t (Nat.div (Nat.add a.n S) 2)
    testT a || (bis t test n a m && bisT t testT test n m)

/-! ## Scalar items -/

/-- Item (i) and the tail inequality of item (ii), from the refined cell data `cr`, `fs ∋ F(1)` and the
point data at `y_1^- ≤ 199/200 ≤ y_1^+`. -/
def scalarOK (cr : RD) (fs : Iv) (y1a y1b : PD) : Bool :=
  let ps := cr.ps
  let qlo := sub cr.M cr.PM
  let mu := wmul 11 25 (sqrt (mul cr.PM (inv (divNat qlo 5))))
  let cb0 := add (dbl (sqrt c3)) (dbl mu)
  let cb := divNat (add cb0 (sqrt (add (sq cb0) c4))) 2
  let t1 := mul ps (inv (divNat (mul (add one ps) qlo) 5))
  let t2 := mul (mul ps (sq cb)) (inv (sub one ps))
  let tail := add (sub (sub (hullUp y1a.k y1b.k) (mul (add one ps) (sq fs))) cr.PM) (mul ps cr.M)
  posB ps && posB (sub one ps) && posB cr.PM && posB qlo && posB (sub c2 (add t1 t2)) && posB tail

/-! ## The cell checker -/

/-- Bisection depth. -/
def depth : Nat := 24

/-- `⌊p S / q⌋`. -/
def flS (p q : Nat) : Nat := Nat.div (Nat.mul p S) q

/-- `⌈p S / q⌉`. -/
def ceS (p q : Nat) : Nat := Nat.div (Nat.add (Nat.mul p S) (Nat.sub q 1)) q

/-- All items of `CertAt` for the cell `[1/4 + 29 m₁/25600, 1/4 + 29 m₂/25600]`. -/
def checkCell (t : JT) (m1 m2 : Nat) : Bool :=
  let rlo := flS (Nat.add 6400 (Nat.mul 29 m1)) 25600
  let rhi := ceS (Nat.add 6400 (Nat.mul 29 m2)) 25600
  let rm := Nat.div (Nat.add rlo rhi) 2
  let dR := cst (Int.subNatNat rlo rm) (Int.subNatNat rhi rm)
  let cm := centerRD (pdOf t rm)
  let cr := refine (cellRD (pdOf t rlo) (pdOf t rhi)) cm dR
  let fs := FsupI t
  let p0 := pdOf t 0
  let pbL := pdOf t (flS (Nat.add 5888 (Nat.mul 29 m1)) 25600)
  let pbH := pdOf t (ceS (Nat.add 5888 (Nat.mul 29 m1)) 25600)
  let pcL := pdOf t (flS (Nat.add 6912 (Nat.mul 29 m2)) 25600)
  let pcH := pdOf t (ceS (Nat.add 6912 (Nat.mul 29 m2)) 25600)
  let pxL := pdOf t (flS 23 25)
  let pxH := pdOf t (ceS 23 25)
  scalarOK cr fs (pdOf t (flS 199 200)) (pdOf t (ceS 199 200)) &&
  bis t (testGxx cr) depth pbL (pdOf t (ceS 199 200)) &&
  bis t (testTPl cm cr dR) depth p0 pbH &&
  bisT t (vtT valP drP true cm cr dR fs) (vt valP dxP drP true cm cr dR) depth pxL &&
  bis t (testQxx cr) depth pbL pcH &&
  bis t (testQ 7 5 cm cr dR) depth p0 pbH &&
  bis t (testQ 7 5 cm cr dR) depth pcL pxH &&
  bisT t (vtT (valQ 21 500) (drQ 21 500) true cm cr dR fs) (testQ 21 500 cm cr dR) depth pxL &&
  bis t (testKAd cr) depth pbL pcH &&
  bis t (testKA false cm cr dR) depth p0 pbH &&
  bisT t (fun a => vtT valXm drXm true cm cr dR fs a && vtT valXp drXp true cm cr dR fs a)
    (testKA true cm cr dR) depth pcL

end QStab.Cont.Cert
