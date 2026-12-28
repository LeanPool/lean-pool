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

public import LeanPool.ShortBinaryCodes.Min31Project
public import LeanPool.ShortBinaryCodes.Pad31Basic
public import LeanPool.ShortBinaryCodes.Force31

/-! Pair separation on a zero-padded optimal length-31 code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

open scoped Classical in
/-- The cardinality formulation and the pointwise formulation use the
same unordered pairs, represented by positions in strict increasing order. -/
theorem distinct_iff_pair {n : ℕ} (C : Space n) :
    DistinctSums C ↔ PairSumsDistinct C := by
  constructor
  · intro sep i j k l ij kl eq
    let a := coord C i + coord C j
    have e : coord C k + coord C l = a := LinearMap.ext (fun x => (eq x).symm)
    have r : (i,j) = (k,l) := Finset.card_le_one.mp (sep a) _
      (mem_filter.mpr ⟨mem_univ _,ij,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,kl,e⟩)
    exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
  · intro sep a
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨ip,ep⟩ := (mem_filter.mp hp).2
    obtain ⟨iq,eq⟩ := (mem_filter.mp hq).2
    have d := sep _ _ _ _ ip iq (fun x => LinearMap.congr_fun (ep.trans eq.symm) x)
    exact Prod.ext d.1 d.2

open scoped Classical in
/-- Every optimal binary code of length 31 has distinct pair sums after
adding one zero coordinate. Only distance and dimension are assumed. -/
theorem distinct_pad31 (D : Space 31) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 10) : DistinctSums (Pad31.pad D) := by
  have allowed := (Pad31.allowed_pad D).mpr (Base31.forced D hd hk)
  exact (distinct_iff_pair _).mpr ((length32_pair_criterion _ allowed).mp
    ((Pad31.finrank_pad D).trans hk))

end
end LeanPool.ShortBinaryCodes.General.LowDual
