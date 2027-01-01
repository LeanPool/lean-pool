/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32MetricPoly
public import LeanPool.ShortBinaryCodes.Peer32MetricPath
public import LeanPool.ShortBinaryCodes.Peer32MetricFast

/-! Evaluate the certificate paths and polynomial models by certified finite lookups. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Metric
open Sep32 Group32 Sharp32 Hyper32
open scoped Fin.CommRing
noncomputable section

/-- Evaluate the permutation of a path word using the packed tables. -/
def forward (w : PathWord) (x : I) : I :=
  let s := get mtab (fast w.u w.v x)
  let t := get ntab (fast w.x 0 s)
  let u := get mtab (fast w.y 0 t)
  let v := get ntab (fast w.z 0 u)
  let z := get mtab (fast w.t 0 v)
  fast w.a w.b z

theorem forward_eq (w : PathWord) (x : I) : forward w x = travel w x := by
  simp only [forward,fast_correct,forward_correct,backward_correct]
  rfl

/-- Evaluate one monomial by lookup. -/
def fastMon (i : Y) (x : C) (t : I) :=
  match x with
  | none => 0
  | some a => fast a i t

theorem fastMon_eq (i : Y) (x : C) (t : I) : fastMon i x t = mon i x t := by
  cases x
  · rfl
  · exact fast_correct _ _ _

/-- Evaluate the five-term sum by lookup and bitwise addition. -/
def fastPoly (c : Y → C) (x : I) : I :=
  fastMon 0 (c 0) x ^^^ fastMon 1 (c 1) x ^^^ fastMon 2 (c 2) x ^^^
    fastMon 3 (c 3) x ^^^ fastMon 4 (c 4) x

theorem fastPoly_eq (c : Y → C) (x : I) : fastPoly c x = poly c x := by
  simp only [fastPoly,fastMon_eq]
  rfl

end
end LeanPool.ShortBinaryCodes.General.Peer32.Metric
