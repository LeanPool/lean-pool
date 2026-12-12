/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage3.PairExpr

/-!
# C-B1: relational parametricity of the generic pair formulas

The tuple formulas of `QStab/Stage2/PairExpr.lean` (`QStab.Sec9.NMR`, `pair1`, `pair2`, `pair3`) and of
`QStab/Stage3/PairExpr.lean` (`QStab.Stage3.NMR`, `pair1`, `pair2`, `pair3`, with splitting constants `L U V`)
are written once over an arbitrary `QStab.Sec9.Arith`. If a relation `R : α → β → Prop` between two arithmetics is
preserved by every operation (`ArithRel A B R`), then it is preserved by all these formulas: one lemma per generic
definition, each a direct term mirroring the definition. Used with
* `R x b := Bmem b x` (`realArith` vs `ballArith`, `BallSound.lean`): centre enclosures;
* `R := JEnc X` (`funArith` vs `jetArith`, `JetSound.lean`): box enclosures of values and derivatives;
* `R g x := g p = x` (`funArith` vs `realArith`): evaluation of the function-valued formulas.
-/

@[expose] public section

namespace QStab.Cert.Pair

open QStab.Sec9

/-- A relation between two arithmetics preserved by all operations. -/
structure ArithRel {α β : Type} (A : Arith α) (B : Arith β) (R : α → β → Prop) : Prop where
  ofRat : ∀ (n : Int) (d : Nat), R (A.ofRat n d) (B.ofRat n d)
  add : ∀ {a a' : α} {b b' : β}, R a b → R a' b' → R (A.add a a') (B.add b b')
  neg : ∀ {a : α} {b : β}, R a b → R (A.neg a) (B.neg b)
  mul : ∀ {a a' : α} {b b' : β}, R a b → R a' b' → R (A.mul a a') (B.mul b b')
  inv : ∀ {a : α} {b : β}, R a b → R (A.inv a) (B.inv b)
  sqrt : ∀ {a : α} {b : β}, R a b → R (A.sqrt a) (B.sqrt b)
  sq : ∀ {a : α} {b : β}, R a b → R (A.sq a) (B.sq b)

namespace ArithRel

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

theorem sub (h : ArithRel A B R) {a a' : α} {b b' : β} (ha : R a b) (ha' : R a' b') :
    R (A.sub a a') (B.sub b b') :=
  h.add ha (h.neg ha')

theorem div (h : ArithRel A B R) {a a' : α} {b b' : β} (ha : R a b) (ha' : R a' b') :
    R (A.div a a') (B.div b b') :=
  h.mul ha (h.inv ha')

theorem ofInt (h : ArithRel A B R) (n : Int) : R (A.ofInt n) (B.ofInt n) := h.ofRat n 1

theorem LG (h : ArithRel A B R) : R A.LG B.LG := h.ofRat _ _

theorem UG (h : ArithRel A B R) : R A.UG B.UG := h.ofRat _ _

theorem VG (h : ArithRel A B R) : R A.VG B.VG := h.ofRat _ _

theorem g0 (h : ArithRel A B R) : R A.g0 B.g0 := h.ofRat _ _

theorem g0sq (h : ArithRel A B R) : R A.g0sq B.g0sq := h.ofRat _ _

theorem twoVG (h : ArithRel A B R) : R A.twoVG B.twoVG := h.ofRat _ _

theorem fourLG (h : ArithRel A B R) : R A.fourLG B.fourLG := h.ofRat _ _

end ArithRel

/-! ## Tuples -/

/-- Componentwise relation of divided-difference tuples. -/
structure TupRel {α β : Type} (R : α → β → Prop) (a : Tup α) (b : Tup β) : Prop where
  t0 : R a.t0 b.t0
  t1 : R a.t1 b.t1
  t2 : R a.t2 b.t2
  t01 : R a.t01 b.t01
  t02 : R a.t02 b.t02
  t12 : R a.t12 b.t12
  t012 : R a.t012 b.t012

section Tuples

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

theorem tup_const (h : ArithRel A B R) {x : α} {y : β} (hx : R x y) :
    TupRel R (Tup.const A x) (Tup.const B y) :=
  ⟨hx, hx, hx, h.ofInt 0, h.ofInt 0, h.ofInt 0, h.ofInt 0⟩

theorem tup_add (h : ArithRel A B R) {a a' : Tup α} {b b' : Tup β} (ha : TupRel R a b)
    (ha' : TupRel R a' b') : TupRel R (Tup.add A a a') (Tup.add B b b') :=
  ⟨h.add ha.t0 ha'.t0, h.add ha.t1 ha'.t1, h.add ha.t2 ha'.t2, h.add ha.t01 ha'.t01,
    h.add ha.t02 ha'.t02, h.add ha.t12 ha'.t12, h.add ha.t012 ha'.t012⟩

theorem tup_neg (h : ArithRel A B R) {a : Tup α} {b : Tup β} (ha : TupRel R a b) :
    TupRel R (Tup.neg A a) (Tup.neg B b) :=
  ⟨h.neg ha.t0, h.neg ha.t1, h.neg ha.t2, h.neg ha.t01, h.neg ha.t02, h.neg ha.t12, h.neg ha.t012⟩

theorem tup_mul (h : ArithRel A B R) {a a' : Tup α} {b b' : Tup β} (ha : TupRel R a b)
    (ha' : TupRel R a' b') : TupRel R (Tup.mul A a a') (Tup.mul B b b') :=
  ⟨h.mul ha.t0 ha'.t0, h.mul ha.t1 ha'.t1, h.mul ha.t2 ha'.t2,
    h.add (h.mul ha.t0 ha'.t01) (h.mul ha.t01 ha'.t1),
    h.add (h.mul ha.t0 ha'.t02) (h.mul ha.t02 ha'.t2),
    h.add (h.mul ha.t1 ha'.t12) (h.mul ha.t12 ha'.t2),
    h.add (h.add (h.mul ha.t0 ha'.t012) (h.mul ha.t01 ha'.t12)) (h.mul ha.t012 ha'.t2)⟩

theorem tup_inv (h : ArithRel A B R) {c : Tup α} {c' : Tup β} (hc : TupRel R c c') :
    TupRel R (Tup.inv A c) (Tup.inv B c') :=
  have h0 := h.inv hc.t0
  have h1 := h.inv hc.t1
  have h2 := h.inv hc.t2
  have h12 := h.mul (h.mul (h.neg hc.t12) h1) h2
  ⟨h0, h1, h2, h.mul (h.mul (h.neg hc.t01) h0) h1, h.mul (h.mul (h.neg hc.t02) h0) h2, h12,
    h.mul (h.neg h0) (h.add (h.mul hc.t01 h12) (h.mul hc.t012 h2))⟩

theorem tup_sqrt (h : ArithRel A B R) {c : Tup α} {c' : Tup β} (hc : TupRel R c c') :
    TupRel R (Tup.sqrt A c) (Tup.sqrt B c') :=
  have h0 := h.sqrt hc.t0
  have h1 := h.sqrt hc.t1
  have h2 := h.sqrt hc.t2
  have h01 := h.div hc.t01 (h.add h0 h1)
  have h12 := h.div hc.t12 (h.add h1 h2)
  ⟨h0, h1, h2, h01, h.div hc.t02 (h.add h0 h2), h12,
    h.div (h.sub hc.t012 (h.mul h01 h12)) (h.add h0 h2)⟩

/-- The tuple arithmetic preserves the componentwise relation. -/
theorem tupArith_rel (h : ArithRel A B R) : ArithRel (tupArith A) (tupArith B) (TupRel R) where
  ofRat n d := tup_const h (h.ofRat n d)
  add ha ha' := tup_add h ha ha'
  neg ha := tup_neg h ha
  mul ha ha' := tup_mul h ha ha'
  inv ha := tup_inv h ha
  sqrt ha := tup_sqrt h ha
  sq ha := tup_mul h ha ha

end Tuples

/-! ## Stage 2 (`QStab.Sec9`) -/

section Stage2

theorem NMR_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {y : α} {y' : β} (hy : R y y') (w : Which) : R (NMR A y w) (NMR B y' w) := by
  have hone := h.ofInt 1
  have htwo := h.ofInt 2
  have hc := h.sqrt (h.sub hone (h.mul hy hy))
  have hh := h.mul (h.mul htwo hy) hc
  have hla := h.add (h.add h.LG (h.mul h.UG hh)) (h.mul (h.mul h.VG hh) hh)
  have heta := h.inv (h.add hone (h.mul hh hla))
  have ha := h.sub hone (h.div hy (h.add hone hc))
  cases w
  · exact h.mul (h.mul (h.mul htwo ha) (h.add hy (h.mul hc hla))) heta
  · exact h.mul heta
      (h.add
        (h.add
          (h.sub
            (h.add (h.ofInt (-2)) (h.div (h.mul h.g0 hy) (h.add hone hc)))
            (h.mul (h.mul (h.mul (h.ofInt 4) hc) hc) (h.add h.UG (h.mul (h.mul h.twoVG hy) hc))))
          (h.div (h.mul htwo (h.add hy (h.mul hc hla))) (h.add hone hc)))
        (h.mul (h.mul h.fourLG hc) hla))
  · exact h.mul (h.mul (h.mul (h.mul htwo hc) ha) (h.add hc (h.mul hy hla))) heta

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

theorem sqrtTup_rel (h : ArithRel A B R) {u w : α} {u' w' : β} (hu : R u u') (hw : R w w') :
    TupRel R (sqrtTup A u w) (sqrtTup B u' w') :=
  have hone := h.ofInt 1
  ⟨hu, hw, hone, h.div hone (h.add hu hw), h.div hone (h.add hone hu), h.div hone (h.add hone hw),
    h.div (h.ofInt (-1)) (h.mul (h.mul (h.add hu hw) (h.add hone hw)) (h.add hone hu))⟩

theorem idTup_rel (h : ArithRel A B R) {u w : α} {u' w' : β} (hu : R u u') (hw : R w w') :
    TupRel R (idTup A u w) (idTup B u' w') :=
  have hone := h.ofInt 1
  ⟨h.mul hu hu, h.mul hw hw, hone, hone, hone, hone, h.ofInt 0⟩

theorem idTup2_rel (h : ArithRel A B R) {y0 y1 : α} {y0' y1' : β} (h0 : R y0 y0') (h1 : R y1 y1') :
    TupRel R (idTup2 A y0 y1) (idTup2 B y0' y1') :=
  have hone := h.ofInt 1
  ⟨h0, h1, h1, hone, hone, hone, h.ofInt 0⟩

theorem s2of_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') : R (s2of A d) (s2of B d') :=
  h.mul (h.mul (h.ofInt 4) hd) (h.sub (h.ofInt 1) hd)

theorem wstar_rel (h : ArithRel A B R) {u d : α} {u' d' : β} (hu : R u u') (hd : R d d') :
    R (wstar A u d) (wstar B u' d') :=
  h.sqrt (h.add (h.mul hu hu) (h.mul hd (h.sub (h.ofInt 1) (h.mul hu hu))))

theorem tstar_rel (h : ArithRel A B R) {u d : α} {u' d' : β} (hu : R u u') (hd : R d d') :
    R (tstar A u d) (tstar B u' d') :=
  h.sqrt (h.sub (h.ofInt 1) (h.mul hd (h.sub (h.ofInt 1) (h.mul hu hu))))

theorem pair1_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {al la mu u v d : α} {al' la' mu' u' v' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hu : R u u') (hv : R v v') (hd : R d d') :
    R (pair1 A al la mu u v d).1 (pair1 B al' la' mu' u' v' d').1 ∧
      R (pair1 A al la mu u v d).2 (pair1 B al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.mul hu hu)
  have hphi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (hT.mul (idTup_rel h hu hw) (sqrtTup_rel h hu hw))
      (NMR_rel hT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .M)
  have hva := hphi (wstar_rel h hu hd)
  have hvb := hphi (tstar_rel h hu hd)
  have hZ := h.div (h.add hva.t012 hvb.t012) (h.ofInt 8)
  have hF := hva.t02
  have hsig := h.add (h.mul hal (h.sub h.g0 (h.mul hv (NMR_rel h hv .M))))
    (h.mul (h.mul (h.mul (h.sub hone hal) hu) hu)
      (h.sub h.g0 (h.mul (h.mul hv hu) (NMR_rel h (h.mul hv hu) .M))))
  exact ⟨hZ, h.sub
    (h.add (h.mul hZ hsig) (h.mul (h.mul (h.mul (h.mul (h.mul (h.mul hla hs2) hv) homega) homega) hZ) hZ))
    (h.div (h.mul (h.mul (h.mul hmu hv) hF) hF) h.g0sq)⟩

theorem pair2_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {al la mu u v d : α} {al' la' mu' u' v' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hu : R u u') (hv : R v v') (hd : R d d') :
    R (pair2 A al la mu u v d).1 (pair2 B al' la' mu' u' v' d').1 ∧
      R (pair2 A al la mu u v d).2 (pair2 B al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.mul hu hu)
  have hchi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (sqrtTup_rel h hu hw) (NMR_rel hT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .R)
  have hva := hchi (wstar_rel h hu hd)
  have hvb := hchi (tstar_rel h hu hd)
  have hZ := h.div (h.neg (h.add hva.t012 hvb.t012)) (h.ofInt 8)
  have hF := hva.t02
  have hsig := h.add (h.mul (h.mul hal hu) (NMR_rel h (h.mul hv hu) .R)) (h.mul (h.sub hone hal) (NMR_rel h hv .R))
  exact ⟨hZ, h.sub (h.mul hZ (h.add hsig (h.mul (h.mul (h.mul (h.mul hla hs2) homega) homega) hZ)))
    (h.mul hmu (h.sq (h.add hv (h.div hF h.g0))))⟩

theorem pair3_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {al la mu l u d : α} {al' la' mu' l' u' d' : β}
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hl : R l l') (hu : R u u') (hd : R d d') :
    R (pair3 A al la mu l u d).1 (pair3 B al' la' mu' l' u' d').1 ∧
      R (pair3 A al la mu l u d).2 (pair3 B al' la' mu' l' u' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hs2 := s2of_rel h hd
  have hz := h.sub (h.sub hone (h.mul hl hl)) (h.mul hu hu)
  have hlp := h.sqrt (h.add (h.mul hl hl) (h.mul hd hz))
  have hup := h.sqrt (h.add (h.mul hu hu) (h.mul hd hz))
  have hnt := NMR_rel hT (idTup2_rel h hl hlp) .N
  have hrt := NMR_rel hT (idTup2_rel h hu hup) .R
  have hP := h.add hnt.t1 (h.div (h.mul (h.mul hl hl) hnt.t01) (h.add hl hlp))
  have hQQ := h.add hrt.t1 (h.mul hu hrt.t01)
  have hY := h.add hP (h.div hQQ (h.add hu hup))
  have hK := h.div hY (h.mul (h.mul (h.ofInt 8) (h.sub hone hd)) hz)
  have htheta := h.sub hone (h.div (h.sub (h.mul hu hrt.t0) (h.mul (h.mul hl hl) hnt.t0)) (h.mul h.g0 hz))
  have hS := h.add (h.mul (h.mul hal hu) hrt.t0) (h.mul (h.mul (h.mul (h.sub hone hal) hl) hl) hnt.t0)
  exact ⟨hY, h.sub (h.mul hK (h.add hS (h.mul (h.mul (h.mul (h.mul hla hs2) hz) hz) hK)))
    (h.mul (h.mul hmu htheta) htheta)⟩

end Stage2

/-! ## Stage 3 (`QStab.Stage3`, splitting constants `L U V`) -/

section Stage3

theorem stage3_NMR_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {L U V y : α} {L' U' V' y' : β} (hL : R L L') (hU : R U U') (hV : R V V') (hy : R y y') (w : Which) :
    R (QStab.Stage3.NMR A L U V y w) (QStab.Stage3.NMR B L' U' V' y' w) := by
  have hone := h.ofInt 1
  have htwo := h.ofInt 2
  have hc := h.sqrt (h.sub hone (h.mul hy hy))
  have hh := h.mul (h.mul htwo hy) hc
  have hla := h.add (h.add hL (h.mul hU hh)) (h.mul (h.mul hV hh) hh)
  have heta := h.inv (h.add hone (h.mul hh hla))
  have ha := h.sub hone (h.div hy (h.add hone hc))
  cases w
  · exact h.mul (h.mul (h.mul htwo ha) (h.add hy (h.mul hc hla))) heta
  · exact h.mul heta
      (h.add
        (h.add
          (h.sub
            (h.add (h.ofInt (-2)) (h.div (h.mul (h.mul htwo hL) hy) (h.add hone hc)))
            (h.mul (h.mul (h.mul (h.ofInt 4) hc) hc) (h.add hU (h.mul (h.mul (h.mul htwo hV) hy) hc))))
          (h.div (h.mul htwo (h.add hy (h.mul hc hla))) (h.add hone hc)))
        (h.mul (h.mul (h.mul (h.ofInt 4) hL) hc) hla))
  · exact h.mul (h.mul (h.mul (h.mul htwo hc) ha) (h.add hc (h.mul hy hla))) heta

theorem stage3_pair1_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {L U V al la mu u v d : α} {L' U' V' al' la' mu' u' v' d' : β}
    (hL : R L L') (hU : R U U') (hV : R V V')
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hu : R u u') (hv : R v v') (hd : R d d') :
    R (QStab.Stage3.pair1 A L U V al la mu u v d).1 (QStab.Stage3.pair1 B L' U' V' al' la' mu' u' v' d').1 ∧
      R (QStab.Stage3.pair1 A L U V al la mu u v d).2
        (QStab.Stage3.pair1 B L' U' V' al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.mul (h.ofInt 2) hL
  have hLT := tup_const h hL
  have hUT := tup_const h hU
  have hVT := tup_const h hV
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.mul hu hu)
  have hphi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (hT.mul (idTup_rel h hu hw) (sqrtTup_rel h hu hw))
      (stage3_NMR_rel hT hLT hUT hVT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .M)
  have hva := hphi (wstar_rel h hu hd)
  have hvb := hphi (tstar_rel h hu hd)
  have hZ := h.div (h.add hva.t012 hvb.t012) (h.ofInt 8)
  have hF := hva.t02
  have hsig := h.add (h.mul hal (h.sub hg0 (h.mul hv (stage3_NMR_rel h hL hU hV hv .M))))
    (h.mul (h.mul (h.mul (h.sub hone hal) hu) hu)
      (h.sub hg0 (h.mul (h.mul hv hu) (stage3_NMR_rel h hL hU hV (h.mul hv hu) .M))))
  exact ⟨hZ, h.sub
    (h.add (h.mul hZ hsig) (h.mul (h.mul (h.mul (h.mul (h.mul (h.mul hla hs2) hv) homega) homega) hZ) hZ))
    (h.div (h.mul (h.mul (h.mul hmu hv) hF) hF) (h.mul hg0 hg0))⟩

theorem stage3_pair2_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {L U V al la mu u v d : α} {L' U' V' al' la' mu' u' v' d' : β}
    (hL : R L L') (hU : R U U') (hV : R V V')
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hu : R u u') (hv : R v v') (hd : R d d') :
    R (QStab.Stage3.pair2 A L U V al la mu u v d).1 (QStab.Stage3.pair2 B L' U' V' al' la' mu' u' v' d').1 ∧
      R (QStab.Stage3.pair2 A L U V al la mu u v d).2
        (QStab.Stage3.pair2 B L' U' V' al' la' mu' u' v' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.mul (h.ofInt 2) hL
  have hLT := tup_const h hL
  have hUT := tup_const h hU
  have hVT := tup_const h hV
  have hs2 := s2of_rel h hd
  have homega := h.sub hone (h.mul hu hu)
  have hchi := fun {w : α} {w' : β} (hw : R w w') =>
    hT.mul (sqrtTup_rel h hu hw)
      (stage3_NMR_rel hT hLT hUT hVT (hT.mul (sqrtTup_rel h hu hw) (tup_const h hv)) .R)
  have hva := hchi (wstar_rel h hu hd)
  have hvb := hchi (tstar_rel h hu hd)
  have hZ := h.div (h.neg (h.add hva.t012 hvb.t012)) (h.ofInt 8)
  have hF := hva.t02
  have hsig := h.add (h.mul (h.mul hal hu) (stage3_NMR_rel h hL hU hV (h.mul hv hu) .R))
    (h.mul (h.sub hone hal) (stage3_NMR_rel h hL hU hV hv .R))
  exact ⟨hZ, h.sub (h.mul hZ (h.add hsig (h.mul (h.mul (h.mul (h.mul hla hs2) homega) homega) hZ)))
    (h.mul hmu (h.sq (h.add hv (h.div hF hg0))))⟩

theorem stage3_pair3_rel {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop} (h : ArithRel A B R)
    {L U V al la mu l u d : α} {L' U' V' al' la' mu' l' u' d' : β}
    (hL : R L L') (hU : R U U') (hV : R V V')
    (hal : R al al') (hla : R la la') (hmu : R mu mu') (hl : R l l') (hu : R u u') (hd : R d d') :
    R (QStab.Stage3.pair3 A L U V al la mu l u d).1 (QStab.Stage3.pair3 B L' U' V' al' la' mu' l' u' d').1 ∧
      R (QStab.Stage3.pair3 A L U V al la mu l u d).2
        (QStab.Stage3.pair3 B L' U' V' al' la' mu' l' u' d').2 := by
  have hT := tupArith_rel h
  have hone := h.ofInt 1
  have hg0 := h.mul (h.ofInt 2) hL
  have hLT := tup_const h hL
  have hUT := tup_const h hU
  have hVT := tup_const h hV
  have hs2 := s2of_rel h hd
  have hz := h.sub (h.sub hone (h.mul hl hl)) (h.mul hu hu)
  have hlp := h.sqrt (h.add (h.mul hl hl) (h.mul hd hz))
  have hup := h.sqrt (h.add (h.mul hu hu) (h.mul hd hz))
  have hnt := stage3_NMR_rel hT hLT hUT hVT (idTup2_rel h hl hlp) .N
  have hrt := stage3_NMR_rel hT hLT hUT hVT (idTup2_rel h hu hup) .R
  have hP := h.add hnt.t1 (h.div (h.mul (h.mul hl hl) hnt.t01) (h.add hl hlp))
  have hQQ := h.add hrt.t1 (h.mul hu hrt.t01)
  have hY := h.add hP (h.div hQQ (h.add hu hup))
  have hK := h.div hY (h.mul (h.mul (h.ofInt 8) (h.sub hone hd)) hz)
  have htheta := h.sub hone (h.div (h.sub (h.mul hu hrt.t0) (h.mul (h.mul hl hl) hnt.t0)) (h.mul hg0 hz))
  have hS := h.add (h.mul (h.mul hal hu) hrt.t0) (h.mul (h.mul (h.mul (h.sub hone hal) hl) hl) hnt.t0)
  exact ⟨hY, h.sub (h.mul hK (h.add hS (h.mul (h.mul (h.mul (h.mul hla hs2) hz) hz) hK)))
    (h.mul (h.mul hmu htheta) htheta)⟩

end Stage3

end QStab.Cert.Pair
