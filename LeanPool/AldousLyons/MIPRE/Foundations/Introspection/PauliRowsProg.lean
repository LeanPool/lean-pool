/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.PauliStageProg
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.BinaryBlockProg

/-! # Packing the Pauli register into consecutive field rows -/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.PauliStageProgram
open Cost Cost.PolyTimeFun

/-- Flatten the field registers into the fixed ordered list of encoded field rows. -/
def packRows : PolyTimeFun Fields (List BitStr) :=
  ap₂ append pointX (ap₂ append pointZ
    (seed.cons (ap₂ append direction (scalarX.cons (scalarZ.cons (const []))))))

@[simp] theorem packRows_apply (x z : List BitStr) (s : BitStr)
    (v : List BitStr) (rx rz : BitStr) :
    packRows (x, z, s, v, rx, rz) = x ++ (z ++ (s :: (v ++ [rx, rz]))) := rfl

/-- Reconstruct the field registers from the row list at the given dimension. -/
def unpackRows : PolyTimeFun (Unary × List BitStr) Fields :=
  let x := ap₂ take snd fst
  let rest := ap₂ drop snd fst
  let z := ap₂ take rest fst
  let rest := ap₂ drop rest fst
  let s := (headD []).comp rest
  let rest := tail.comp rest
  let v := ap₂ take rest fst
  let rest := ap₂ drop rest fst
  pack x z s v ((headD []).comp rest) ((headD []).comp (tail.comp rest))

theorem unpackRows_packRows (m : ℕ) (x z : List BitStr) (s : BitStr)
    (v : List BitStr) (rx rz : BitStr)
    (hx : x.length = m) (hz : z.length = m) (hv : v.length = m) :
    unpackRows (unary m, packRows (x, z, s, v, rx, rz)) = (x, z, s, v, rx, rz) := by
  simp [unpackRows, pack, hx, hz, hv]

/-- Input to a row query: widths, type, stage, prefix rows, vector rows. -/
abbrev RowInput := Parameters × Tag × ℕ × List BitStr × List BitStr

/-- Convert the two row lists to the register tuples expected by the staged sampler. -/
def rowInput : PolyTimeFun RowInput Input :=
  let m := snd.comp (snd.comp fst)
  let u := fst.comp (snd.comp (snd.comp snd))
  let x := snd.comp (snd.comp (snd.comp snd))
  fst.pair ((fst.comp snd).pair ((ap₂ unpackRows m u).pair (ap₂ unpackRows m x)))

/-- Execute the staged linear map and return its result as encoded field rows. -/
def linearRows : PolyTimeFun RowInput (List BitStr) :=
  packRows.comp (linear.comp ((fst.comp (snd.comp snd)).pair rowInput))

/-- Execute the staged marginal map and return its result as encoded field rows. -/
def marginalRows : PolyTimeFun RowInput (List BitStr) :=
  packRows.comp (marginal.comp ((fst.comp (snd.comp snd)).pair rowInput))

/-- Binary queries convert basis coordinates on entry and exit. -/
abbrev BinaryInput := Parameters × Tag × ℕ × BitStr × BitStr

/-- Split bit vectors into field rows using the supplied field width. -/
def binaryInput : PolyTimeFun BinaryInput RowInput :=
  let k := fst.comp fst
  let m := snd.comp (snd.comp fst)
  let count := ap₂ append m (ap₂ append m (ap₂ append m (const (unary 3))))
  let u := BinaryBlock.decodeBlocksProg.comp
    (count.pair (k.pair (fst.comp (snd.comp (snd.comp snd)))))
  let x := BinaryBlock.decodeBlocksProg.comp
    (count.pair (k.pair (snd.comp (snd.comp (snd.comp snd)))))
  fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair (u.pair x)))

/-- Return the staged linear image as a flat bit vector. -/
def linearBits : PolyTimeFun BinaryInput BitStr :=
  BinaryBlock.encodeBlocksProg.comp ((fst.comp fst).pair (linearRows.comp binaryInput))

/-- Return the staged marginal as a flat bit vector. -/
def marginalBits : PolyTimeFun BinaryInput BitStr :=
  BinaryBlock.encodeBlocksProg.comp ((fst.comp fst).pair (marginalRows.comp binaryInput))

end MIPRE.Introspection.PauliStageProgram
end

end
