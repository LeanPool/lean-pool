/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.Corollaries

/-!
  Remarks.lean — the near-diagonal region of Csóka's problem.

  * `five_stakes`            five stakes of 1/5: P_p(∑ c_i ξ_i ≥ 0.4) = P(Bin(5, p) ≥ 2) at p = 0.38
  * `csoka_near_diagonal`    five equal stakes beat two half-stakes at bias 0.38 and threshold 0.4
-/

@[expose] public section

open Finset

namespace FullEMC

/-- Five equal stakes at `p = 0.38`, `t = 0.4`: the bet is won if and only if at least two of the
five events occur. -/
lemma five_stakes :
    muP (0.38 : ℝ) (univ.filter fun S : Finset (Fin 5) => (0.4 : ℝ) ≤ ∑ _i ∈ S, (1 / 5 : ℝ)) =
      1 - (0.62 : ℝ) ^ 5 - 5 * 0.38 * (0.62 : ℝ) ^ 4 := by
  have hf : (univ.filter fun S : Finset (Fin 5) => (0.4 : ℝ) ≤ ∑ _i ∈ S, (1 / 5 : ℝ)) =
      univ.filter fun S : Finset (Fin 5) => 2 ≤ #S := by
    ext S
    simp only [mem_filter, mem_univ, true_and, sum_const, nsmul_eq_mul]
    constructor
    · intro h
      by_contra hc
      have : (#S : ℝ) ≤ 1 := by exact_mod_cast (by omega : #S ≤ 1)
      linarith
    · intro h
      have : (2 : ℝ) ≤ #S := by exact_mod_cast h
      linarith
  rw [hf, muP, sum_filter, ← powerset_univ]
  rw [sum_powerset_apply_card (fun k => if 2 ≤ k then (0.38 : ℝ) ^ k * (1 - 0.38) ^ (5 - k) else 0)]
  simp [sum_range_succ, card_univ, Fintype.card_fin, Nat.choose]
  norm_num

/-- **The near-diagonal region of Csóka's problem**: at `(p, t) = (0.38, 0.4)` five stakes of
`1/5` beat two stakes of `1/2`, so
`π(p, t) > 1 - (1-p)²` there. -/
theorem csoka_near_diagonal : 1 - (1 - (0.38 : ℝ)) ^ 2 < piP 0.38 0.4 := by
  have hb : BddAbove {q | ∃ (n : ℕ) (c : Fin n → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      q = muP (0.38 : ℝ) (univ.filter fun S : Finset (Fin n) => (0.4 : ℝ) ≤ ∑ i ∈ S, c i)} := by
    refine ⟨1, ?_⟩
    rintro q ⟨n, c, _, _, rfl⟩
    exact muP_le_one (by norm_num) (by norm_num) _
  have hm : muP (0.38 : ℝ) (univ.filter fun S : Finset (Fin 5) => (0.4 : ℝ) ≤ ∑ _i ∈ S,
    (1 / 5 : ℝ)) ≤
      piP 0.38 0.4 := by
    refine le_csSup hb ⟨5, fun _ => 1 / 5, fun _ => by norm_num, ?_, rfl⟩
    rw [sum_const, card_univ, Fintype.card_fin]
    norm_num
  rw [five_stakes] at hm
  have : 1 - (1 - (0.38 : ℝ)) ^ 2 < 1 - (0.62 : ℝ) ^ 5 - 5 * 0.38 * (0.62 : ℝ) ^ 4 := by norm_num
  linarith

end FullEMC
