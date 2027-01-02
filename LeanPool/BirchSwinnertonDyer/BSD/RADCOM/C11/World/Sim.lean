/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Realize
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Compare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Shape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Simultaneous realizations of horizontal degrees -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Diag C11

namespace Deg
open OAI.NumberTheory.HeckeWeil.AR

/-- On intervals of regular elements, common unique optima of `h` and `v` in `out` compute the value
of `d`. -/
structure PrefixCall {L : Type*} [Len L] [Preorder L] [Nonempty L]
    (d h v : Deg L ℝ) (out : L → Prop) : Prop where
  call {a b} : d.Reg a → d.Reg b → a ≤ b →
    let S := (· ∈ Set.Icc a b)
    let H := h.restrict S
    let V := v.restrict S
    ∀ {t}, H.lo t = H.hi t → V.lo t = V.hi t →
    ∀ {x}, H.Opt t x → V.Opt t x → out x →
      (d.restrict S).H t = H.H t

end Deg

namespace Realize

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Strict] [T.Strict]
  {G : QGroup} {F : W.Strong T} {L : Joint U T D}
  {P : Type} (r : Realize G F L P) {X : D.G.Ob}

section
variable {I : Type} [Fintype I]
  (A : (X.word I).Col) (m : I → WaveMode G ι P)

/-- The amplification by `A` of the word object of the modes `m`. -/
def ampObj : D.C.Ob :=
  D.amp A (r.wordObj m)

/-- The amplification by `A` of the word pack of the modes `m`. -/
def ampPack : Pack F L :=
  (r.wordPack m).amp A

/-- `x` is witnessed by the amplified all-blank pack. -/
def Out (x : D.G.Cut) : Prop :=
  (r.ampPack A (fun _ => .blank)).Wit x

/-- The degree on cuts given by the amplified object of the modes `m`. -/
def horizontal : Deg D.G.Cut ℝ :=
  D.D (r.ampObj A m)

/-- The horizontal degree restricted to the lattice of the column `A`. -/
abbrev horizontalLat : Deg A.total.Lat ℝ :=
  (r.horizontal A m).comap Subtype.val

end

/-- The prefix distance condition between H and V horizontal degrees for all regular pairs `a ≤ b`.
-/
structure Prefixes (w : Words X P) (v : Vis X) : Prop where
  prefixDistance {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → P) (A : (X.word I).Col) {a b} :
    (w.chart p).Reg A a → (w.chart p).Reg A b → a ≤ b →
    (r.horizontal A (fun i => .H (p i))).PrefixDistance
      (r.horizontal A (fun i => .V (p i) 1)) (v.mem A) (r.Out A) a b

variable [Zero P] (w : Words X P) (t : P → Z G → P)

/-- Horizontal degrees agree with the word charts at effective probes: regularity, degrees and
witnesses. -/
structure Agrees : Prop where
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (X.word I).Col) (m) {x} :
    (w.chart (WaveCfg.probes U t m)).Reg A x → (r.horizontal A m).Reg x
  eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (X.word I).Col) (m) {x} :
    (w.chart (WaveCfg.probes U t m)).Reg A x →
      (w.chart (WaveCfg.probes U t m)).deg A x = (r.horizontal A m).deg x
  wit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (X.word I).Col) (m : I → WaveMode G ι P) {x} :
    (∀ i, (m i).IsH) →
    (w.chart (WaveCfg.probes U t m)).Reg A x → (r.ampPack A m).Wit x

/-- A realization that is valid, agrees with the word family, has neutral objects and satisfies the
prefix call property. -/
structure Final : Prop where
  valid : r.Valid X
  agrees : r.Agrees w t
  neutral (m) : D.Neutral (r.obj m)
  prefixCall {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → P) (A : (X.word I).Col) :
    ((w.chart p).D A).PrefixCall
      (r.horizontal A (fun i => .H (p i))) (r.horizontal A (fun i => .V (p i) 1))
      (r.Out A)

variable [D.G.Complete] (β : ℝ) (c : Corr P) (v : Vis X)

/-- Every horizontal degree compares with the vertical chart degree with correction coefficient `c`.
-/
structure Compared : Prop where
  cmp {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (X.word I).Col) (m) :
    ((w.chart (WaveCfg.probes U t m)).lat A).Compare
      (r.horizontalLat A m) (v.lat A) β (c.on (WaveCfg.probes U t m) A)

/-- A simultaneous realization: valid, with valid visibility, agreement, prefix distances and
comparisons. -/
structure Sim : Prop where
  valid : r.Valid X
  vis : v.Valid w
  agrees : r.Agrees w t
  prefixes : r.Prefixes w v
  compared : r.Compared w t β c v

end Realize
end OAI.NumberTheory.BSD.RADCOM
