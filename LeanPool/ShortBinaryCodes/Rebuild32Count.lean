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

public import LeanPool.ShortBinaryCodes.Rebuild32Cells

/-! Transfer exact incidence through the certified intersection mask. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

open scoped Classical in
theorem equivalence {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (w : Words C l q) (b : bitSpec m l q) (k : Module.finrank (ZMod 2) C = 10)
    (s : Finset I) (hs : s.Nonempty) :
    matchesTwo m (2 ^ 1024 - 1) s ↔ incidence C s := by
  have law := active_iff w b s hs
  change ExactlyTwo (active m s) ↔ ExactlyTwo (target C s)
  constructor
  · apply two_image (decode l q) (fun t h => ((law t).mp h).2)
      (fun i j hi hj => distinct_bits w k ((law i).mp hi).1 ((law j).mp hj).1)
    rintro x r
    obtain ⟨i,hi,rfl⟩ := decode_all w _ r.1.1
    exact ⟨i,(law _).mpr ⟨hi,r⟩,rfl⟩
  rintro ⟨u,v,ne,f⟩
  have gu := (f u).mpr (Or.inl rfl)
  have gv := (f v).mpr (Or.inr rfl)
  obtain ⟨i,hi,rfl⟩ := decode_all w _ gu.1.1
  obtain ⟨j,hj,rfl⟩ := decode_all w _ gv.1.1
  refine ⟨i,j,fun e => ne (congrArg (decode l q) e),fun t => ?_⟩
  constructor
  · intro r
    obtain ⟨ht,tg⟩ := (law _).mp r
    exact ((f _).mp tg).imp (distinct_bits w k ht hi) (distinct_bits w k ht hj)
  rintro (rfl|rfl)
  · exact (law _).mpr ⟨hi,gu⟩
  exact (law _).mpr ⟨hj,gv⟩

open scoped Classical in
theorem compute {C : Space 32} {m : I → ℕ} {l q : ℕ}
    (k : Module.finrank (ZMod 2) C = 10) (w : Words C l q) (b : bitSpec m l q) :
    statistic C = tally m 32 4 (2 ^ 1024 - 1) := by
  have hh : positions 32 = univ := by ext; simp [positions]
  rw [tally_eq m 32 le_rfl,hh,statistic]
  congr 1
  apply filter_congr
  intro s h
  have n : s.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp h).2];decide)
  exact (equivalence w b k s n).symm

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
