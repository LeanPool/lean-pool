/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GrothendieckTeichmullerGroup.PentagonGroup

/-!
# The pentagon implies the relation (I)

Let `f` be in the closed derived subgroup of `F̂₂`. If `f` satisfies the pentagon (III) in the
completion of `K(0, 5)`, then `f(x, y) f(y, x) = 1` (`relI_of_relIII`, `relI_of_relIIIPure`). This
is due to H. Furusho; for commutator group-like series it is a lemma of the article cited below.

## The proof

Under a suitable homomorphism to a group that contains `F̂₂`, defined on the subgroup of `M(0, 5)`
that fixes the fifth point, `x₁₂, x₃₄ ↦ x`, `x₂₃ ↦ y`, `x₄₅, x₅₁ ↦ 1`, and (III) becomes
`f(x, y) f(x, 1) f(1, x) f(y, x) f(1, 1) = 1`. To avoid a presentation of that subgroup, this file
writes down induced permutation representations.

* `sphereRel_ind`: from permutations `a`, `b`, `c` with the braid relations and `(c b a)⁴ = 1`, four
  permutations of five copies of the set with the relations of `M(0, 5)`.
* `sixS`, `sixT`: from any two permutations `X`, `Y`, permutations `s`, `t` of six copies with
  `s t s = t s t`, `(s t s)² = 1`, such that `s²`, `t²` act on the first copy by `X`, `Y`.
* `exists_projection`: the resulting action of the completion of `M(0, 5)`.

The lemmas `word_…` are equalities of positive words in the braid group on four strands.

## References

* H. Furusho, *Pentagon and hexagon equations*, Ann. of Math. 171 (2010), 545–556;
  arXiv:math/0702128
-/

@[expose] public section

namespace LeanPool.GrothendieckTeichmullerGroup

open Equiv
open scoped commutatorElement

universe u

/-! ### Identities in the braid group on four strands -/

section Words

variable {H : Type*} [Group H] {a b c : H}

lemma word_ya
    (hab : a * b * a = b * a * b)
    (hac : a * c = c * a) :
    c * b * a * a * b * c * a =
      a * c * b * a * a * b * c := by
  calc c * b * a * a * b * c * a
    _ = c * b * a * a * b * (c * a) := by simp only [mul_assoc]
    _ = c * b * a * a * b * (a * c) :=
      congr_arg (fun t => c * b * a * a * b * t) hac.symm
    _ = c * b * a * (a * b * a) * c := by simp only [mul_assoc]
    _ = c * b * a * (b * a * b) * c :=
      congr_arg (fun t => c * b * a * t * c) hab
    _ = c * (b * a * b) * a * b * c := by simp only [mul_assoc]
    _ = c * (a * b * a) * a * b * c :=
      congr_arg (fun t => c * t * a * b * c) hab.symm
    _ = (c * a) * b * a * a * b * c := by simp only [mul_assoc]
    _ = (a * c) * b * a * a * b * c :=
      congr_arg (fun t => t * b * a * a * b * c) hac.symm
    _ = _ := by simp only [mul_assoc]

lemma word_yb
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    c * b * a * a * b * c * b =
      b * c * b * a * a * b * c := by
  calc c * b * a * a * b * c * b
    _ = c * b * a * a * (b * c * b) := by simp only [mul_assoc]
    _ = c * b * a * a * (c * b * c) :=
      congr_arg (fun t => c * b * a * a * t) hbc
    _ = c * b * a * (a * c) * b * c := by simp only [mul_assoc]
    _ = c * b * a * (c * a) * b * c :=
      congr_arg (fun t => c * b * a * t * b * c) hac
    _ = c * b * (a * c) * a * b * c := by simp only [mul_assoc]
    _ = c * b * (c * a) * a * b * c :=
      congr_arg (fun t => c * b * t * a * b * c) hac
    _ = (c * b * c) * a * a * b * c := by simp only [mul_assoc]
    _ = (b * c * b) * a * a * b * c :=
      congr_arg (fun t => t * a * a * b * c) hbc.symm
    _ = _ := by simp only [mul_assoc]

lemma word_h2c
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    b * c * c * b * a * a * c =
      c * b * c * c * b * a * a := by
  calc b * c * c * b * a * a * c
    _ = b * c * c * b * a * (a * c) := by simp only [mul_assoc]
    _ = b * c * c * b * a * (c * a) :=
      congr_arg (fun t => b * c * c * b * a * t) hac
    _ = b * c * c * b * (a * c) * a := by simp only [mul_assoc]
    _ = b * c * c * b * (c * a) * a :=
      congr_arg (fun t => b * c * c * b * t * a) hac
    _ = b * c * (c * b * c) * a * a := by simp only [mul_assoc]
    _ = b * c * (b * c * b) * a * a :=
      congr_arg (fun t => b * c * t * a * a) hbc.symm
    _ = (b * c * b) * c * b * a * a := by simp only [mul_assoc]
    _ = (c * b * c) * c * b * a * a :=
      congr_arg (fun t => t * c * b * a * a) hbc
    _ = _ := by simp only [mul_assoc]

lemma word_h1b
    (hab : a * b * a = b * a * b)
    (hac : a * c = c * a) :
    a * b * c * c * b * a * b =
      b * a * b * c * c * b * a := by
  calc a * b * c * c * b * a * b
    _ = a * b * c * c * (b * a * b) := by simp only [mul_assoc]
    _ = a * b * c * c * (a * b * a) :=
      congr_arg (fun t => a * b * c * c * t) hab.symm
    _ = a * b * c * (c * a) * b * a := by simp only [mul_assoc]
    _ = a * b * c * (a * c) * b * a :=
      congr_arg (fun t => a * b * c * t * b * a) hac.symm
    _ = a * b * (c * a) * c * b * a := by simp only [mul_assoc]
    _ = a * b * (a * c) * c * b * a :=
      congr_arg (fun t => a * b * t * c * b * a) hac.symm
    _ = (a * b * a) * c * c * b * a := by simp only [mul_assoc]
    _ = (b * a * b) * c * c * b * a :=
      congr_arg (fun t => t * c * c * b * a) hab
    _ = _ := by simp only [mul_assoc]

lemma word_h1c
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * b * c * c * b * a * c =
      c * a * b * c * c * b * a := by
  calc a * b * c * c * b * a * c
    _ = a * b * c * c * b * (a * c) := by simp only [mul_assoc]
    _ = a * b * c * c * b * (c * a) :=
      congr_arg (fun t => a * b * c * c * b * t) hac
    _ = a * b * c * (c * b * c) * a := by simp only [mul_assoc]
    _ = a * b * c * (b * c * b) * a :=
      congr_arg (fun t => a * b * c * t * a) hbc.symm
    _ = a * (b * c * b) * c * b * a := by simp only [mul_assoc]
    _ = a * (c * b * c) * c * b * a :=
      congr_arg (fun t => a * t * c * b * a) hbc
    _ = (a * c) * b * c * c * b * a := by simp only [mul_assoc]
    _ = (c * a) * b * c * c * b * a :=
      congr_arg (fun t => t * b * c * c * b * a) hac
    _ = _ := by simp only [mul_assoc]

lemma word_h21
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * b * c * c * b * a * b * c * c * b * a * a * a =
      a * a * b * c * c * b * a * b * c * c * b * a * a := by
  calc a * b * c * c * b * a * b * c * c * b * a * a * a
    _ = a * b * c * c * (b * a * b) * c * c * b * a * a * a := by simp only [mul_assoc]
    _ = a * b * c * c * (a * b * a) * c * c * b * a * a * a :=
      congr_arg (fun t => a * b * c * c * t * c * c * b * a * a * a) hab.symm
    _ = a * b * c * c * a * b * (a * c) * c * b * a * a * a := by simp only [mul_assoc]
    _ = a * b * c * c * a * b * (c * a) * c * b * a * a * a :=
      congr_arg (fun t => a * b * c * c * a * b * t * c * b * a * a * a) hac
    _ = a * b * c * c * a * b * c * (a * c) * b * a * a * a := by simp only [mul_assoc]
    _ = a * b * c * c * a * b * c * (c * a) * b * a * a * a :=
      congr_arg (fun t => a * b * c * c * a * b * c * t * b * a * a * a) hac
    _ = a * b * c * c * a * b * c * c * (a * b * a) * a * a := by simp only [mul_assoc]
    _ = a * b * c * c * a * b * c * c * (b * a * b) * a * a :=
      congr_arg (fun t => a * b * c * c * a * b * c * c * t * a * a) hab
    _ = a * b * c * (c * a) * b * c * c * b * a * b * a * a := by simp only [mul_assoc]
    _ = a * b * c * (a * c) * b * c * c * b * a * b * a * a :=
      congr_arg (fun t => a * b * c * t * b * c * c * b * a * b * a * a) hac.symm
    _ = a * b * c * a * (c * b * c) * c * b * a * b * a * a := by simp only [mul_assoc]
    _ = a * b * c * a * (b * c * b) * c * b * a * b * a * a :=
      congr_arg (fun t => a * b * c * a * t * c * b * a * b * a * a) hbc.symm
    _ = a * b * c * a * b * c * (b * c * b) * a * b * a * a := by simp only [mul_assoc]
    _ = a * b * c * a * b * c * (c * b * c) * a * b * a * a :=
      congr_arg (fun t => a * b * c * a * b * c * t * a * b * a * a) hbc
    _ = a * b * (c * a) * b * c * c * b * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * b * (a * c) * b * c * c * b * c * a * b * a * a :=
      congr_arg (fun t => a * b * t * b * c * c * b * c * a * b * a * a) hac.symm
    _ = a * b * a * (c * b * c) * c * b * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * b * a * (b * c * b) * c * b * c * a * b * a * a :=
      congr_arg (fun t => a * b * a * t * c * b * c * a * b * a * a) hbc.symm
    _ = a * (b * a * b) * c * b * c * b * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * (a * b * a) * c * b * c * b * c * a * b * a * a :=
      congr_arg (fun t => a * t * c * b * c * b * c * a * b * a * a) hab.symm
    _ = a * a * b * a * c * (b * c * b) * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * a * c * (c * b * c) * c * a * b * a * a :=
      congr_arg (fun t => a * a * b * a * c * t * c * a * b * a * a) hbc
    _ = a * a * b * (a * c) * c * b * c * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * (c * a) * c * b * c * c * a * b * a * a :=
      congr_arg (fun t => a * a * b * t * c * b * c * c * a * b * a * a) hac
    _ = a * a * b * c * (a * c) * b * c * c * a * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * c * (c * a) * b * c * c * a * b * a * a :=
      congr_arg (fun t => a * a * b * c * t * b * c * c * a * b * a * a) hac
    _ = a * a * b * c * c * a * b * c * (c * a) * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * c * c * a * b * c * (a * c) * b * a * a :=
      congr_arg (fun t => a * a * b * c * c * a * b * c * t * b * a * a) hac.symm
    _ = a * a * b * c * c * a * b * (c * a) * c * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * c * c * a * b * (a * c) * c * b * a * a :=
      congr_arg (fun t => a * a * b * c * c * a * b * t * c * b * a * a) hac.symm
    _ = a * a * b * c * c * (a * b * a) * c * c * b * a * a := by simp only [mul_assoc]
    _ = a * a * b * c * c * (b * a * b) * c * c * b * a * a :=
      congr_arg (fun t => a * a * b * c * c * t * c * c * b * a * a) hab
    _ = _ := by simp only [mul_assoc]

lemma word_h32
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    b * c * c * b * a * a * c * c * b * a * a * b * b =
      b * b * c * c * b * a * a * c * c * b * a * a * b := by
  calc b * c * c * b * a * a * c * c * b * a * a * b * b
    _ = b * c * c * b * a * (a * c) * c * b * a * a * b * b := by simp only [mul_assoc]
    _ = b * c * c * b * a * (c * a) * c * b * a * a * b * b :=
      congr_arg (fun t => b * c * c * b * a * t * c * b * a * a * b * b) hac
    _ = b * c * c * b * (a * c) * a * c * b * a * a * b * b := by simp only [mul_assoc]
    _ = b * c * c * b * (c * a) * a * c * b * a * a * b * b :=
      congr_arg (fun t => b * c * c * b * t * a * c * b * a * a * b * b) hac
    _ = b * c * (c * b * c) * a * a * c * b * a * a * b * b := by simp only [mul_assoc]
    _ = b * c * (b * c * b) * a * a * c * b * a * a * b * b :=
      congr_arg (fun t => b * c * t * a * a * c * b * a * a * b * b) hbc.symm
    _ = b * (c * b * c) * b * a * a * c * b * a * a * b * b := by simp only [mul_assoc]
    _ = b * (b * c * b) * b * a * a * c * b * a * a * b * b :=
      congr_arg (fun t => b * t * b * a * a * c * b * a * a * b * b) hbc.symm
    _ = b * b * c * b * b * a * (a * c) * b * a * a * b * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * a * (c * a) * b * a * a * b * b :=
      congr_arg (fun t => b * b * c * b * b * a * t * b * a * a * b * b) hac
    _ = b * b * c * b * b * a * c * (a * b * a) * a * b * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * a * c * (b * a * b) * a * b * b :=
      congr_arg (fun t => b * b * c * b * b * a * c * t * a * b * b) hab
    _ = b * b * c * b * b * a * c * b * a * (b * a * b) * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * a * c * b * a * (a * b * a) * b :=
      congr_arg (fun t => b * b * c * b * b * a * c * b * a * t * b) hab.symm
    _ = b * b * c * b * b * (a * c) * b * a * a * b * a * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * (c * a) * b * a * a * b * a * b :=
      congr_arg (fun t => b * b * c * b * b * t * b * a * a * b * a * b) hac
    _ = b * b * c * b * b * c * (a * b * a) * a * b * a * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * c * (b * a * b) * a * b * a * b :=
      congr_arg (fun t => b * b * c * b * b * c * t * a * b * a * b) hab
    _ = b * b * c * b * b * c * b * a * (b * a * b) * a * b := by simp only [mul_assoc]
    _ = b * b * c * b * b * c * b * a * (a * b * a) * a * b :=
      congr_arg (fun t => b * b * c * b * b * c * b * a * t * a * b) hab.symm
    _ = b * b * c * b * (b * c * b) * a * a * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * b * (c * b * c) * a * a * b * a * a * b :=
      congr_arg (fun t => b * b * c * b * t * a * a * b * a * a * b) hbc
    _ = b * b * c * (b * c * b) * c * a * a * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * (c * b * c) * c * a * a * b * a * a * b :=
      congr_arg (fun t => b * b * c * t * c * a * a * b * a * a * b) hbc
    _ = b * b * c * c * b * c * (c * a) * a * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * c * b * c * (a * c) * a * b * a * a * b :=
      congr_arg (fun t => b * b * c * c * b * c * t * a * b * a * a * b) hac.symm
    _ = b * b * c * c * b * (c * a) * c * a * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * c * b * (a * c) * c * a * b * a * a * b :=
      congr_arg (fun t => b * b * c * c * b * t * c * a * b * a * a * b) hac.symm
    _ = b * b * c * c * b * a * c * (c * a) * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * c * b * a * c * (a * c) * b * a * a * b :=
      congr_arg (fun t => b * b * c * c * b * a * c * t * b * a * a * b) hac.symm
    _ = b * b * c * c * b * a * (c * a) * c * b * a * a * b := by simp only [mul_assoc]
    _ = b * b * c * c * b * a * (a * c) * c * b * a * a * b :=
      congr_arg (fun t => b * b * c * c * b * a * t * c * b * a * a * b) hac.symm
    _ = _ := by simp only [mul_assoc]

lemma word_cc
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    c * b * a * a * b * c * b * a * a * b =
      b * a * a * b * c * b * a * a * b * c := by
  calc c * b * a * a * b * c * b * a * a * b
    _ = c * b * a * a * (b * c * b) * a * a * b := by simp only [mul_assoc]
    _ = c * b * a * a * (c * b * c) * a * a * b :=
      congr_arg (fun t => c * b * a * a * t * a * a * b) hbc
    _ = c * b * a * (a * c) * b * c * a * a * b := by simp only [mul_assoc]
    _ = c * b * a * (c * a) * b * c * a * a * b :=
      congr_arg (fun t => c * b * a * t * b * c * a * a * b) hac
    _ = c * b * (a * c) * a * b * c * a * a * b := by simp only [mul_assoc]
    _ = c * b * (c * a) * a * b * c * a * a * b :=
      congr_arg (fun t => c * b * t * a * b * c * a * a * b) hac
    _ = (c * b * c) * a * a * b * c * a * a * b := by simp only [mul_assoc]
    _ = (b * c * b) * a * a * b * c * a * a * b :=
      congr_arg (fun t => t * a * a * b * c * a * a * b) hbc.symm
    _ = b * c * b * a * a * b * (c * a) * a * b := by simp only [mul_assoc]
    _ = b * c * b * a * a * b * (a * c) * a * b :=
      congr_arg (fun t => b * c * b * a * a * b * t * a * b) hac.symm
    _ = b * c * b * a * (a * b * a) * c * a * b := by simp only [mul_assoc]
    _ = b * c * b * a * (b * a * b) * c * a * b :=
      congr_arg (fun t => b * c * b * a * t * c * a * b) hab
    _ = b * c * (b * a * b) * a * b * c * a * b := by simp only [mul_assoc]
    _ = b * c * (a * b * a) * a * b * c * a * b :=
      congr_arg (fun t => b * c * t * a * b * c * a * b) hab.symm
    _ = b * (c * a) * b * a * a * b * c * a * b := by simp only [mul_assoc]
    _ = b * (a * c) * b * a * a * b * c * a * b :=
      congr_arg (fun t => b * t * b * a * a * b * c * a * b) hac.symm
    _ = b * a * c * b * a * a * b * (c * a) * b := by simp only [mul_assoc]
    _ = b * a * c * b * a * a * b * (a * c) * b :=
      congr_arg (fun t => b * a * c * b * a * a * b * t * b) hac.symm
    _ = b * a * c * b * a * (a * b * a) * c * b := by simp only [mul_assoc]
    _ = b * a * c * b * a * (b * a * b) * c * b :=
      congr_arg (fun t => b * a * c * b * a * t * c * b) hab
    _ = b * a * c * (b * a * b) * a * b * c * b := by simp only [mul_assoc]
    _ = b * a * c * (a * b * a) * a * b * c * b :=
      congr_arg (fun t => b * a * c * t * a * b * c * b) hab.symm
    _ = b * a * c * a * b * a * a * (b * c * b) := by simp only [mul_assoc]
    _ = b * a * c * a * b * a * a * (c * b * c) :=
      congr_arg (fun t => b * a * c * a * b * a * a * t) hbc
    _ = b * a * c * a * b * a * (a * c) * b * c := by simp only [mul_assoc]
    _ = b * a * c * a * b * a * (c * a) * b * c :=
      congr_arg (fun t => b * a * c * a * b * a * t * b * c) hac
    _ = b * a * c * a * b * (a * c) * a * b * c := by simp only [mul_assoc]
    _ = b * a * c * a * b * (c * a) * a * b * c :=
      congr_arg (fun t => b * a * c * a * b * t * a * b * c) hac
    _ = b * a * (c * a) * b * c * a * a * b * c := by simp only [mul_assoc]
    _ = b * a * (a * c) * b * c * a * a * b * c :=
      congr_arg (fun t => b * a * t * b * c * a * a * b * c) hac.symm
    _ = b * a * a * (c * b * c) * a * a * b * c := by simp only [mul_assoc]
    _ = b * a * a * (b * c * b) * a * a * b * c :=
      congr_arg (fun t => b * a * a * t * a * a * b * c) hbc.symm
    _ = _ := by simp only [mul_assoc]

lemma word_pow1
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    b * a * b * a * b * a * c * b * a * a * b * c =
      a * b * c * a * b * c * a * b * c * a * b * c := by
  calc b * a * b * a * b * a * c * b * a * a * b * c
    _ = b * a * b * (a * b * a) * c * b * a * a * b * c := by simp only [mul_assoc]
    _ = b * a * b * (b * a * b) * c * b * a * a * b * c :=
      congr_arg (fun t => b * a * b * t * c * b * a * a * b * c) hab
    _ = (b * a * b) * b * a * b * c * b * a * a * b * c := by simp only [mul_assoc]
    _ = (a * b * a) * b * a * b * c * b * a * a * b * c :=
      congr_arg (fun t => t * b * a * b * c * b * a * a * b * c) hab.symm
    _ = a * b * a * b * a * (b * c * b) * a * a * b * c := by simp only [mul_assoc]
    _ = a * b * a * b * a * (c * b * c) * a * a * b * c :=
      congr_arg (fun t => a * b * a * b * a * t * a * a * b * c) hbc
    _ = a * b * a * b * (a * c) * b * c * a * a * b * c := by simp only [mul_assoc]
    _ = a * b * a * b * (c * a) * b * c * a * a * b * c :=
      congr_arg (fun t => a * b * a * b * t * b * c * a * a * b * c) hac
    _ = a * b * a * b * c * a * b * (c * a) * a * b * c := by simp only [mul_assoc]
    _ = a * b * a * b * c * a * b * (a * c) * a * b * c :=
      congr_arg (fun t => a * b * a * b * c * a * b * t * a * b * c) hac.symm
    _ = a * b * a * b * c * (a * b * a) * c * a * b * c := by simp only [mul_assoc]
    _ = a * b * a * b * c * (b * a * b) * c * a * b * c :=
      congr_arg (fun t => a * b * a * b * c * t * c * a * b * c) hab
    _ = a * b * a * (b * c * b) * a * b * c * a * b * c := by simp only [mul_assoc]
    _ = a * b * a * (c * b * c) * a * b * c * a * b * c :=
      congr_arg (fun t => a * b * a * t * a * b * c * a * b * c) hbc
    _ = a * b * (a * c) * b * c * a * b * c * a * b * c := by simp only [mul_assoc]
    _ = a * b * (c * a) * b * c * a * b * c * a * b * c :=
      congr_arg (fun t => a * b * t * b * c * a * b * c * a * b * c) hac
    _ = _ := by simp only [mul_assoc]

lemma word_pow2
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * b * c * c * b * a * b * c * b * c * b * c =
      a * b * c * a * b * c * a * b * c * a * b * c := by
  calc a * b * c * c * b * a * b * c * b * c * b * c
    _ = a * b * c * c * (b * a * b) * c * b * c * b * c := by simp only [mul_assoc]
    _ = a * b * c * c * (a * b * a) * c * b * c * b * c :=
      congr_arg (fun t => a * b * c * c * t * c * b * c * b * c) hab.symm
    _ = a * b * c * c * a * b * (a * c) * b * c * b * c := by simp only [mul_assoc]
    _ = a * b * c * c * a * b * (c * a) * b * c * b * c :=
      congr_arg (fun t => a * b * c * c * a * b * t * b * c * b * c) hac
    _ = a * b * c * (c * a) * b * c * a * b * c * b * c := by simp only [mul_assoc]
    _ = a * b * c * (a * c) * b * c * a * b * c * b * c :=
      congr_arg (fun t => a * b * c * t * b * c * a * b * c * b * c) hac.symm
    _ = a * b * c * a * (c * b * c) * a * b * c * b * c := by simp only [mul_assoc]
    _ = a * b * c * a * (b * c * b) * a * b * c * b * c :=
      congr_arg (fun t => a * b * c * a * t * a * b * c * b * c) hbc.symm
    _ = a * b * c * a * b * c * (b * a * b) * c * b * c := by simp only [mul_assoc]
    _ = a * b * c * a * b * c * (a * b * a) * c * b * c :=
      congr_arg (fun t => a * b * c * a * b * c * t * c * b * c) hab.symm
    _ = a * b * c * a * b * c * a * b * (a * c) * b * c := by simp only [mul_assoc]
    _ = a * b * c * a * b * c * a * b * (c * a) * b * c :=
      congr_arg (fun t => a * b * c * a * b * c * a * b * t * b * c) hac
    _ = _ := by simp only [mul_assoc]

lemma word_pow3
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    a * b * c * a * b * c * a * b * c * a * b * c =
      c * b * a * c * b * a * c * b * a * c * b * a := by
  calc a * b * c * a * b * c * a * b * c * a * b * c
    _ = a * b * c * a * b * (c * a) * b * c * a * b * c := by simp only [mul_assoc]
    _ = a * b * c * a * b * (a * c) * b * c * a * b * c :=
      congr_arg (fun t => a * b * c * a * b * t * b * c * a * b * c) hac.symm
    _ = a * b * c * (a * b * a) * c * b * c * a * b * c := by simp only [mul_assoc]
    _ = a * b * c * (b * a * b) * c * b * c * a * b * c :=
      congr_arg (fun t => a * b * c * t * c * b * c * a * b * c) hab
    _ = a * (b * c * b) * a * b * c * b * c * a * b * c := by simp only [mul_assoc]
    _ = a * (c * b * c) * a * b * c * b * c * a * b * c :=
      congr_arg (fun t => a * t * a * b * c * b * c * a * b * c) hbc
    _ = a * c * b * c * a * b * (c * b * c) * a * b * c := by simp only [mul_assoc]
    _ = a * c * b * c * a * b * (b * c * b) * a * b * c :=
      congr_arg (fun t => a * c * b * c * a * b * t * a * b * c) hbc.symm
    _ = a * c * b * c * a * b * b * c * (b * a * b) * c := by simp only [mul_assoc]
    _ = a * c * b * c * a * b * b * c * (a * b * a) * c :=
      congr_arg (fun t => a * c * b * c * a * b * b * c * t * c) hab.symm
    _ = (a * c) * b * c * a * b * b * c * a * b * a * c := by simp only [mul_assoc]
    _ = (c * a) * b * c * a * b * b * c * a * b * a * c :=
      congr_arg (fun t => t * b * c * a * b * b * c * a * b * a * c) hac
    _ = c * a * b * c * a * b * b * c * a * b * (a * c) := by simp only [mul_assoc]
    _ = c * a * b * c * a * b * b * c * a * b * (c * a) :=
      congr_arg (fun t => c * a * b * c * a * b * b * c * a * b * t) hac
    _ = c * a * b * (c * a) * b * b * c * a * b * c * a := by simp only [mul_assoc]
    _ = c * a * b * (a * c) * b * b * c * a * b * c * a :=
      congr_arg (fun t => c * a * b * t * b * b * c * a * b * c * a) hac.symm
    _ = c * (a * b * a) * c * b * b * c * a * b * c * a := by simp only [mul_assoc]
    _ = c * (b * a * b) * c * b * b * c * a * b * c * a :=
      congr_arg (fun t => c * t * c * b * b * c * a * b * c * a) hab
    _ = c * b * a * (b * c * b) * b * c * a * b * c * a := by simp only [mul_assoc]
    _ = c * b * a * (c * b * c) * b * c * a * b * c * a :=
      congr_arg (fun t => c * b * a * t * b * c * a * b * c * a) hbc
    _ = c * b * a * c * b * c * b * (c * a) * b * c * a := by simp only [mul_assoc]
    _ = c * b * a * c * b * c * b * (a * c) * b * c * a :=
      congr_arg (fun t => c * b * a * c * b * c * b * t * b * c * a) hac.symm
    _ = c * b * a * c * b * c * b * a * (c * b * c) * a := by simp only [mul_assoc]
    _ = c * b * a * c * b * c * b * a * (b * c * b) * a :=
      congr_arg (fun t => c * b * a * c * b * c * b * a * t * a) hbc.symm
    _ = c * b * a * c * b * c * (b * a * b) * c * b * a := by simp only [mul_assoc]
    _ = c * b * a * c * b * c * (a * b * a) * c * b * a :=
      congr_arg (fun t => c * b * a * c * b * c * t * c * b * a) hab.symm
    _ = c * b * a * c * b * (c * a) * b * a * c * b * a := by simp only [mul_assoc]
    _ = c * b * a * c * b * (a * c) * b * a * c * b * a :=
      congr_arg (fun t => c * b * a * c * b * t * b * a * c * b * a) hac.symm
    _ = _ := by simp only [mul_assoc]

lemma word_mid
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    b * c * c * b * a * a * c * c * b * a * a * b =
      b * c * b * c * b * c * a * b * a * b * a * b := by
  calc b * c * c * b * a * a * c * c * b * a * a * b
    _ = b * c * c * b * a * (a * c) * c * b * a * a * b := by simp only [mul_assoc]
    _ = b * c * c * b * a * (c * a) * c * b * a * a * b :=
      congr_arg (fun t => b * c * c * b * a * t * c * b * a * a * b) hac
    _ = b * c * c * b * (a * c) * a * c * b * a * a * b := by simp only [mul_assoc]
    _ = b * c * c * b * (c * a) * a * c * b * a * a * b :=
      congr_arg (fun t => b * c * c * b * t * a * c * b * a * a * b) hac
    _ = b * c * (c * b * c) * a * a * c * b * a * a * b := by simp only [mul_assoc]
    _ = b * c * (b * c * b) * a * a * c * b * a * a * b :=
      congr_arg (fun t => b * c * t * a * a * c * b * a * a * b) hbc.symm
    _ = b * c * b * c * b * a * (a * c) * b * a * a * b := by simp only [mul_assoc]
    _ = b * c * b * c * b * a * (c * a) * b * a * a * b :=
      congr_arg (fun t => b * c * b * c * b * a * t * b * a * a * b) hac
    _ = b * c * b * c * b * a * c * (a * b * a) * a * b := by simp only [mul_assoc]
    _ = b * c * b * c * b * a * c * (b * a * b) * a * b :=
      congr_arg (fun t => b * c * b * c * b * a * c * t * a * b) hab
    _ = b * c * b * c * b * (a * c) * b * a * b * a * b := by simp only [mul_assoc]
    _ = b * c * b * c * b * (c * a) * b * a * b * a * b :=
      congr_arg (fun t => b * c * b * c * b * t * b * a * b * a * b) hac
    _ = _ := by simp only [mul_assoc]

lemma word_ab3
    (hab : a * b * a = b * a * b) :
    a * b * a * b * a * b =
      b * a * b * a * b * a := by
  calc a * b * a * b * a * b
    _ = (a * b * a) * b * a * b := by simp only [mul_assoc]
    _ = (b * a * b) * b * a * b :=
      congr_arg (fun t => t * b * a * b) hab
    _ = b * a * b * (b * a * b) := by simp only [mul_assoc]
    _ = b * a * b * (a * b * a) :=
      congr_arg (fun t => b * a * b * t) hab.symm
    _ = _ := by simp only [mul_assoc]

lemma word_da
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    c * b * a * c * b * a * c * b * a * c * b * a * a =
      a * c * b * a * c * b * a * c * b * a * c * b * a := by
  calc c * b * a * c * b * a * c * b * a * c * b * a * a
    _ = c * b * a * c * b * (a * c) * b * a * c * b * a * a := by simp only [mul_assoc]
    _ = c * b * a * c * b * (c * a) * b * a * c * b * a * a :=
      congr_arg (fun t => c * b * a * c * b * t * b * a * c * b * a * a) hac
    _ = c * b * a * (c * b * c) * a * b * a * c * b * a * a := by simp only [mul_assoc]
    _ = c * b * a * (b * c * b) * a * b * a * c * b * a * a :=
      congr_arg (fun t => c * b * a * t * a * b * a * c * b * a * a) hbc.symm
    _ = c * (b * a * b) * c * b * a * b * a * c * b * a * a := by simp only [mul_assoc]
    _ = c * (a * b * a) * c * b * a * b * a * c * b * a * a :=
      congr_arg (fun t => c * t * c * b * a * b * a * c * b * a * a) hab.symm
    _ = c * a * b * a * c * b * a * b * (a * c) * b * a * a := by simp only [mul_assoc]
    _ = c * a * b * a * c * b * a * b * (c * a) * b * a * a :=
      congr_arg (fun t => c * a * b * a * c * b * a * b * t * b * a * a) hac
    _ = c * a * b * a * c * b * a * b * c * (a * b * a) * a := by simp only [mul_assoc]
    _ = c * a * b * a * c * b * a * b * c * (b * a * b) * a :=
      congr_arg (fun t => c * a * b * a * c * b * a * b * c * t * a) hab
    _ = c * a * b * a * c * b * a * (b * c * b) * a * b * a := by simp only [mul_assoc]
    _ = c * a * b * a * c * b * a * (c * b * c) * a * b * a :=
      congr_arg (fun t => c * a * b * a * c * b * a * t * a * b * a) hbc
    _ = (c * a) * b * a * c * b * a * c * b * c * a * b * a := by simp only [mul_assoc]
    _ = (a * c) * b * a * c * b * a * c * b * c * a * b * a :=
      congr_arg (fun t => t * b * a * c * b * a * c * b * c * a * b * a) hac.symm
    _ = a * c * b * a * c * b * a * c * b * (c * a) * b * a := by simp only [mul_assoc]
    _ = a * c * b * a * c * b * a * c * b * (a * c) * b * a :=
      congr_arg (fun t => a * c * b * a * c * b * a * c * b * t * b * a) hac.symm
    _ = _ := by simp only [mul_assoc]

lemma word_db
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    c * b * a * c * b * a * c * b * a * c * b * a * b =
      b * c * b * a * c * b * a * c * b * a * c * b * a := by
  calc c * b * a * c * b * a * c * b * a * c * b * a * b
    _ = c * b * a * c * b * a * c * b * a * c * (b * a * b) := by simp only [mul_assoc]
    _ = c * b * a * c * b * a * c * b * a * c * (a * b * a) :=
      congr_arg (fun t => c * b * a * c * b * a * c * b * a * c * t) hab.symm
    _ = c * b * (a * c) * b * a * c * b * a * c * a * b * a := by simp only [mul_assoc]
    _ = c * b * (c * a) * b * a * c * b * a * c * a * b * a :=
      congr_arg (fun t => c * b * t * b * a * c * b * a * c * a * b * a) hac
    _ = (c * b * c) * a * b * a * c * b * a * c * a * b * a := by simp only [mul_assoc]
    _ = (b * c * b) * a * b * a * c * b * a * c * a * b * a :=
      congr_arg (fun t => t * a * b * a * c * b * a * c * a * b * a) hbc.symm
    _ = b * c * b * a * b * (a * c) * b * a * c * a * b * a := by simp only [mul_assoc]
    _ = b * c * b * a * b * (c * a) * b * a * c * a * b * a :=
      congr_arg (fun t => b * c * b * a * b * t * b * a * c * a * b * a) hac
    _ = b * c * b * a * b * c * (a * b * a) * c * a * b * a := by simp only [mul_assoc]
    _ = b * c * b * a * b * c * (b * a * b) * c * a * b * a :=
      congr_arg (fun t => b * c * b * a * b * c * t * c * a * b * a) hab
    _ = b * c * b * a * (b * c * b) * a * b * c * a * b * a := by simp only [mul_assoc]
    _ = b * c * b * a * (c * b * c) * a * b * c * a * b * a :=
      congr_arg (fun t => b * c * b * a * t * a * b * c * a * b * a) hbc
    _ = b * c * b * a * c * b * (c * a) * b * c * a * b * a := by simp only [mul_assoc]
    _ = b * c * b * a * c * b * (a * c) * b * c * a * b * a :=
      congr_arg (fun t => b * c * b * a * c * b * t * b * c * a * b * a) hac.symm
    _ = b * c * b * a * c * b * a * c * b * (c * a) * b * a := by simp only [mul_assoc]
    _ = b * c * b * a * c * b * a * c * b * (a * c) * b * a :=
      congr_arg (fun t => b * c * b * a * c * b * a * c * b * t * b * a) hac.symm
    _ = _ := by simp only [mul_assoc]

lemma word_dc
    (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    c * b * a * c * b * a * c * b * a * c * b * a * c =
      c * c * b * a * c * b * a * c * b * a * c * b * a := by
  calc c * b * a * c * b * a * c * b * a * c * b * a * c
    _ = c * b * (a * c) * b * a * c * b * a * c * b * a * c := by simp only [mul_assoc]
    _ = c * b * (c * a) * b * a * c * b * a * c * b * a * c :=
      congr_arg (fun t => c * b * t * b * a * c * b * a * c * b * a * c) hac
    _ = c * b * c * (a * b * a) * c * b * a * c * b * a * c := by simp only [mul_assoc]
    _ = c * b * c * (b * a * b) * c * b * a * c * b * a * c :=
      congr_arg (fun t => c * b * c * t * c * b * a * c * b * a * c) hab
    _ = c * (b * c * b) * a * b * c * b * a * c * b * a * c := by simp only [mul_assoc]
    _ = c * (c * b * c) * a * b * c * b * a * c * b * a * c :=
      congr_arg (fun t => c * t * a * b * c * b * a * c * b * a * c) hbc
    _ = c * c * b * c * a * b * c * b * a * c * b * (a * c) := by simp only [mul_assoc]
    _ = c * c * b * c * a * b * c * b * a * c * b * (c * a) :=
      congr_arg (fun t => c * c * b * c * a * b * c * b * a * c * b * t) hac
    _ = c * c * b * c * a * b * c * b * a * (c * b * c) * a := by simp only [mul_assoc]
    _ = c * c * b * c * a * b * c * b * a * (b * c * b) * a :=
      congr_arg (fun t => c * c * b * c * a * b * c * b * a * t * a) hbc.symm
    _ = c * c * b * c * a * b * c * (b * a * b) * c * b * a := by simp only [mul_assoc]
    _ = c * c * b * c * a * b * c * (a * b * a) * c * b * a :=
      congr_arg (fun t => c * c * b * c * a * b * c * t * c * b * a) hab.symm
    _ = c * c * b * (c * a) * b * c * a * b * a * c * b * a := by simp only [mul_assoc]
    _ = c * c * b * (a * c) * b * c * a * b * a * c * b * a :=
      congr_arg (fun t => c * c * b * t * b * c * a * b * a * c * b * a) hac.symm
    _ = c * c * b * a * c * b * (c * a) * b * a * c * b * a := by simp only [mul_assoc]
    _ = c * c * b * a * c * b * (a * c) * b * a * c * b * a :=
      congr_arg (fun t => c * c * b * a * c * b * t * b * a * c * b * a) hac.symm
    _ = _ := by simp only [mul_assoc]

end Words

/-- The relations of the braid group on four strands modulo `(σ₃σ₂σ₁)⁴`. -/
structure FourRel {H : Type*} [Group H] (a b c : H) : Prop where
  ab : a * b * a = b * a * b
  bc : b * c * b = c * b * c
  ac : a * c = c * a
  pow_four : (c * b * a) ^ 4 = 1

namespace FourRel

variable {H : Type*} [Group H] {a b c : H}

/-- The value of the loop `σ₄²`. -/
def w (a b c : H) : H := (c * b * a * a * b * c)⁻¹

/-- A conjugate of `w`. -/
def h₁ (a b c : H) : H := (a * b * c * c * b * a)⁻¹

/-- A conjugate of `w`. -/
def h₂ (a b c : H) : H := (b * c * c * b * a * a)⁻¹

/-- A conjugate of `w`. -/
def h₃ (a b c : H) : H := (c * c * b * a * a * b)⁻¹

lemma comm_inv {u v : H} (h : u * v = v * u) : u⁻¹ * v = v * u⁻¹ :=
  (show Commute u v from h).inv_left.eq

variable (h : FourRel a b c)
include h

lemma w_a : w a b c * a = a * w a b c := comm_inv (by
  have := word_ya h.ab h.ac
  simpa only [mul_assoc] using this)

lemma w_b : w a b c * b = b * w a b c := comm_inv (by
  have := word_yb h.bc h.ac
  simpa only [mul_assoc] using this)

lemma h₂_c : h₂ a b c * c = c * h₂ a b c := comm_inv (by
  have := word_h2c h.bc h.ac
  simpa only [mul_assoc] using this)

lemma h₁_b : h₁ a b c * b = b * h₁ a b c := comm_inv (by
  have := word_h1b h.ab h.ac
  simpa only [mul_assoc] using this)

lemma h₁_c : h₁ a b c * c = c * h₁ a b c := comm_inv (by
  have := word_h1c h.bc h.ac
  simpa only [mul_assoc] using this)

lemma h₃_a : h₃ a b c * a = a * h₃ a b c := by
  have h1 : h₃ a b c = c * w a b c * c⁻¹ := by rw [h₃, w]; group
  rw [h1]
  calc c * w a b c * c⁻¹ * a = c * w a b c * (c⁻¹ * a) := by rw [mul_assoc]
    _ = c * (w a b c * a) * c⁻¹ := by
      rw [← (show Commute a c from h.ac).inv_right.eq]; simp only [mul_assoc]
    _ = c * a * w a b c * c⁻¹ := by rw [h.w_a]; simp only [mul_assoc]
    _ = _ := by rw [← h.ac]; simp only [mul_assoc]

lemma h₂₁_a : h₂ a b c * h₁ a b c * a = a * (h₂ a b c * h₁ a b c) := by
  rw [h₂, h₁, ← mul_inv_rev]
  refine comm_inv ?_
  have := word_h21 h.ab h.bc h.ac
  simpa only [mul_assoc] using this

lemma h₃₂_b : h₃ a b c * h₂ a b c * b = b * (h₃ a b c * h₂ a b c) := by
  rw [h₃, h₂, ← mul_inv_rev]
  refine comm_inv ?_
  have := word_h32 h.ab h.bc h.ac
  simpa only [mul_assoc] using this

omit h in
lemma h₁_a : h₁ a b c * a = a * h₂ a b c := by rw [h₁, h₂]; group

omit h in
lemma h₂_b : h₂ a b c * b = b * h₃ a b c := by rw [h₂, h₃]; group

omit h in
lemma h₃_c : h₃ a b c * c = c * w a b c := by rw [h₃, w]; group

lemma c_w_h₃ : c * w a b c * h₃ a b c = w a b c * h₃ a b c * c := by
  have h1 := word_cc h.ab h.bc h.ac
  calc c * w a b c * h₃ a b c = (c * (c * b * a * a * b * c * b * a * a * b))⁻¹ := by
        rw [w, h₃]; group
    _ = (c * (b * a * a * b * c * b * a * a * b * c))⁻¹ := by rw [h1]
    _ = w a b c * h₃ a b c * c := by rw [w, h₃]; group

lemma four_word : c * b * a * c * b * a * c * b * a * c * b * a = 1 := by
  rw [← h.pow_four]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma prod_loops : w a b c * h₃ a b c * h₂ a b c * h₁ a b c = 1 := by
  have p3 := (word_pow3 h.ab h.bc h.ac).trans h.four_word
  have p1 := (word_pow1 h.ab h.bc h.ac).trans p3
  have p2 := (word_pow2 h.ab h.bc h.ac).trans p3
  have pm := word_mid h.ab h.bc h.ac
  have p4 := word_ab3 h.ab
  rw [w, h₃, h₂, h₁, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, inv_eq_one]
  calc _ = a * b * c * c * b * a * (b * c * c * b * a * a * c * c * b * a * a * b) *
        (c * b * a * a * b * c) := by simp only [mul_assoc]
    _ = a * b * c * c * b * a * b * c * b * c * b * c *
        (a * b * a * b * a * b) * (c * b * a * a * b * c) := by
      rw [pm]; simp only [mul_assoc]
    _ = b * a * b * a * b * a * c * b * a * a * b * c := by
      rw [p2, p4, one_mul]; simp only [mul_assoc]
    _ = 1 := p1

end FourRel

/-! ### The induced action on five copies -/

/-- The permutation `(p, v) ↦ (σ p, h_p v)`. -/
def mono {Z V : Type*} (σ : Perm Z) (h : Z → Perm V) : Perm (Z × V) := prodShear σ h

lemma mono_mul {Z V : Type*} (σ τ : Perm Z) (h k : Z → Perm V) :
    mono σ h * mono τ k = mono (σ * τ) fun p => h (τ p) * k p :=
  Equiv.ext fun _ => rfl

lemma mono_apply {Z V : Type*} (σ : Perm Z) (h : Z → Perm V) (p : Z) (v : V) :
    mono σ h (p, v) = (σ p, h p v) := rfl

section Five

open FourRel

variable {V : Type*} (a b c : Perm V)

/-- The images of the four half twists in the representation of `M(0, 5)` induced from the subgroup
that fixes the fifth point. -/
def ind : Fin 4 → Perm (Fin 5 × V) :=
  ![mono (swap 0 1) ![h₁ a b c, 1, a, a, a], mono (swap 1 2) ![a, h₂ a b c, 1, b, b],
    mono (swap 2 3) ![b, b, h₃ a b c, 1, c], mono (swap 3 4) ![c, c, c, w a b c, 1]]

variable {a b c}

lemma ind_ab (h : FourRel a b c) : ind a b c 0 * ind a b c 1 * ind a b c 0 =
    ind a b c 1 * ind a b c 0 * ind a b c 1 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show a * h₂ a b c * h₁ a b c =
          h₂ a b c * h₁ a b c * a from by rw [mul_assoc, h.h₂₁_a])
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show h₁ a b c * a =
          a * h₂ a b c from h₁_a)
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show a =
          a from rfl)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show a * b * a =
          b * a * b from h.ab)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show a * b * a =
          b * a * b from h.ab)

lemma ind_bc (h : FourRel a b c) : ind a b c 1 * ind a b c 2 * ind a b c 1 =
    ind a b c 2 * ind a b c 1 * ind a b c 2 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show a * b * a =
          b * a * b from h.ab)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show b * h₃ a b c * h₂ a b c =
          h₃ a b c * h₂ a b c * b from by rw [mul_assoc, h.h₃₂_b])
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show h₂ a b c * b =
          b * h₃ a b c from h₂_b)
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show b =
          b from rfl)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show b * c * b =
          c * b * c from h.bc)

lemma ind_cd (h : FourRel a b c) : ind a b c 2 * ind a b c 3 * ind a b c 2 =
    ind a b c 3 * ind a b c 2 * ind a b c 3 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show b * c * b =
          c * b * c from h.bc)
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show b * c * b =
          c * b * c from h.bc)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show c * w a b c * h₃ a b c =
          w a b c * h₃ a b c * c from h.c_w_h₃)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show h₃ a b c * c =
          c * w a b c from h₃_c)
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show c =
          c from rfl)

lemma ind_ac (h : FourRel a b c) : ind a b c 0 * ind a b c 2 =
    ind a b c 2 * ind a b c 0 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show h₁ a b c * b =
          b * h₁ a b c from h.h₁_b)
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show b =
          b from rfl)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show a * h₃ a b c =
          h₃ a b c * a from h.h₃_a.symm)
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show a =
          a from rfl)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show a * c =
          c * a from h.ac)

lemma ind_ad (h : FourRel a b c) : ind a b c 0 * ind a b c 3 =
    ind a b c 3 * ind a b c 0 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show h₁ a b c * c =
          c * h₁ a b c from h.h₁_c)
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show c =
          c from rfl)
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show a * c =
          c * a from h.ac)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show a * w a b c =
          w a b c * a from h.w_a.symm)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show a =
          a from rfl)

lemma ind_bd (h : FourRel a b c) : ind a b c 1 * ind a b c 3 =
    ind a b c 3 * ind a b c 1 := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V))
        (show a * c =
          c * a from h.ac)
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V))
        (show h₂ a b c * c =
          c * h₂ a b c from h.h₂_c)
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V))
        (show c =
          c from rfl)
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V))
        (show b * w a b c =
          w a b c * b from h.w_b.symm)
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V))
        (show b =
          b from rfl)

/-- The permutation `p ↦ p - 1`. -/
def rotDown : Perm (Fin 5) := ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩

/-- The rotation in the induced representation. -/
lemma ind_rot (h : FourRel a b c) : ind a b c 3 * ind a b c 2 * ind a b c 1 * ind a b c 0 =
    mono rotDown ![1, c * b * a, c * b * a, c * b * a, c * b * a] := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V)) h.prod_loops
  · rfl
  · rfl
  · rfl
  · rfl

lemma ind_rot' : ind a b c 0 * ind a b c 1 * ind a b c 2 * ind a b c 3 =
    mono rotDown.symm ![h₁ a b c * a * b * c, a * h₂ a b c * b * c, a * b * h₃ a b c * c,
      a * b * c * w a b c, 1] := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p <;> rfl

lemma ind_sphere (h : FourRel a b c) : ind a b c 3 * ind a b c 2 * ind a b c 1 * ind a b c 0 *
    (ind a b c 0 * ind a b c 1 * ind a b c 2 * ind a b c 3) = 1 := by
  have k0 : c * b * a * (h₁ a b c * a * b * c) = 1 := by rw [h₁]; group
  have k1 : c * b * a * (a * h₂ a b c * b * c) = 1 := by rw [h₂]; group
  have k2 : c * b * a * (a * b * h₃ a b c * c) = 1 := by rw [h₃]; group
  have k3 : c * b * a * (a * b * c * w a b c) = 1 := by rw [w]; group
  rw [ind_rot h, ind_rot']
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V)) k0
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V)) k1
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V)) k2
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V)) k3
  · rfl

lemma ind_pow (h : FourRel a b c) :
    (ind a b c 3 * ind a b c 2 * ind a b c 1 * ind a b c 0) ^ 5 = 1 := by
  rw [ind_rot h]
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  have h4 : (c * b * a) * ((c * b * a) * ((c * b * a) * (c * b * a))) = 1 := by
    rw [← h.pow_four]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  generalize c * b * a = d at *
  fin_cases p
  · exact congr_arg (fun g : Perm V => (((0 : Fin 5), g v) : Fin 5 × V)) h4
  · exact congr_arg (fun g : Perm V => (((1 : Fin 5), g v) : Fin 5 × V)) h4
  · exact congr_arg (fun g : Perm V => (((2 : Fin 5), g v) : Fin 5 × V)) h4
  · exact congr_arg (fun g : Perm V => (((3 : Fin 5), g v) : Fin 5 × V)) h4
  · exact congr_arg (fun g : Perm V => (((4 : Fin 5), g v) : Fin 5 × V)) h4

/-- The induced permutations satisfy the relations of `M(0, 5)`. -/
theorem sphereRel_ind (h : FourRel a b c) :
    SphereRel (ind a b c 0) (ind a b c 1) (ind a b c 2) (ind a b c 3) :=
  ⟨ind_ab h, ind_bc h, ind_cd h, ind_ac h, ind_ad h, ind_bd h,
    ind_sphere h, ind_pow h⟩

end Five

/-! ### Two permutations with the braid relation and given squares -/

section Six

variable {W : Type*} (X Y : Perm W)

/-- A permutation of six copies. With `sixT` it gives the representation induced from the subgroup
of index `6` of `⟨s, t | s t s = t s t, (s t)³ = 1⟩` generated by `s²`, `t²`. -/
def sixS : Perm (Fin 6 × W) :=
  mono ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩ ![1, X, 1, (X * Y)⁻¹, 1, Y]

/-- The second permutation of six copies. -/
def sixT : Perm (Fin 6 × W) :=
  mono ⟨![2, 4, 0, 5, 1, 3], ![2, 4, 0, 5, 1, 3], by decide, by decide⟩ ![1, 1, Y, 1, (Y * X)⁻¹, X]

lemma six_eq : sixS X Y * sixT X Y * sixS X Y =
    mono ⟨![5, 3, 4, 1, 2, 0], ![5, 3, 4, 1, 2, 0], by decide, by decide⟩
      ![1, X, Y, X⁻¹, Y⁻¹, 1] := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · rfl
  · rfl
  · rfl
  · exact congr_arg (fun g : Perm W => (((1 : Fin 6), g v) : Fin 6 × W))
      (show Y * (X * Y)⁻¹ = X⁻¹ by group)
  · exact congr_arg (fun g : Perm W => (((2 : Fin 6), g v) : Fin 6 × W))
      (show (X * Y)⁻¹ * X = Y⁻¹ by group)
  · exact congr_arg (fun g : Perm W => (((0 : Fin 6), g v) : Fin 6 × W))
      (show X * (Y * X)⁻¹ * Y = 1 by group)

lemma six_eq' : sixT X Y * sixS X Y * sixT X Y =
    mono ⟨![5, 3, 4, 1, 2, 0], ![5, 3, 4, 1, 2, 0], by decide, by decide⟩
      ![1, X, Y, X⁻¹, Y⁻¹, 1] := by
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · rfl
  · rfl
  · rfl
  · exact congr_arg (fun g : Perm W => (((1 : Fin 6), g v) : Fin 6 × W))
      (show (Y * X)⁻¹ * Y = X⁻¹ by group)
  · exact congr_arg (fun g : Perm W => (((2 : Fin 6), g v) : Fin 6 × W))
      (show X * (Y * X)⁻¹ = Y⁻¹ by group)
  · exact congr_arg (fun g : Perm W => (((0 : Fin 6), g v) : Fin 6 × W))
      (show Y * (X * Y)⁻¹ * X = 1 by group)

lemma six_sq : sixS X Y * sixT X Y * sixS X Y * (sixS X Y * sixT X Y * sixS X Y) = 1 := by
  rw [six_eq]
  refine Equiv.ext fun ⟨p, v⟩ => ?_
  fin_cases p
  · rfl
  · exact congr_arg (fun g : Perm W => (((1 : Fin 6), g v) : Fin 6 × W)) (inv_mul_cancel X)
  · exact congr_arg (fun g : Perm W => (((2 : Fin 6), g v) : Fin 6 × W)) (inv_mul_cancel Y)
  · exact congr_arg (fun g : Perm W => (((3 : Fin 6), g v) : Fin 6 × W)) (mul_inv_cancel X)
  · exact congr_arg (fun g : Perm W => (((4 : Fin 6), g v) : Fin 6 × W)) (mul_inv_cancel Y)
  · rfl

lemma fourRel_six : FourRel (sixS X Y) (sixT X Y) (sixS X Y) where
  ab := (six_eq X Y).trans (six_eq' X Y).symm
  bc := (six_eq' X Y).trans (six_eq X Y).symm
  ac := rfl
  pow_four := by
    rw [show 4 = 2 + 2 from rfl, pow_add, sq, six_sq, one_mul]

end Six

/-- For two permutations `X`, `Y` of `W` there are a set `U`, an embedding `W → U` and an action of
`M(0, 5)` on `U` such that `x₁₂, x₂₃, x₃₄, x₄₅, x₅₁` act on `W` by `X, Y, X, 1, 1`. -/
theorem exists_action {W : Type} [Finite W] (X Y : Perm W) :
    ∃ (U : Type) (_ : Finite U) (φ : M05 →* Perm U) (ι : W → U), Function.Injective ι ∧
      ∀ (i : ZMod 5) (v : W),
        φ (five (M05.sigma 0) (M05.sigma 1) (M05.sigma 2) (M05.sigma 3) i ^ 2) (ι v) =
          ι ((![X, Y, X, 1, 1] : Fin 5 → Perm W) i v) := by
  have hR := fourRel_six X Y
  have hq := six_sq X Y
  have h3 : ∀ v, sixS X Y (sixS X Y (0, v)) = (0, X v) := fun v => rfl
  have h4 : ∀ v, sixT X Y (sixT X Y (0, v)) = (0, Y v) := fun v => rfl
  generalize sixS X Y = s at *
  generalize sixT X Y = t at *
  have hS := sphereRel_ind hR
  let φ : M05 →* Perm (Fin 5 × (Fin 6 × W)) :=
    PresentedGroup.toGroup (f := ind s t s) (lift_sphereRels.2 hS)
  have hφ (i : Fin 4) : φ (M05.sigma i) = ind s t s i := PresentedGroup.toGroup.of _
  refine ⟨_, inferInstance, φ, fun v => (4, (0, v)), fun v v' h => ?_, fun i v => ?_⟩
  · exact congr_arg (fun u : Fin 5 × (Fin 6 × W) => u.2.2) h
  · have hB := hS.isSphereBraid
    rw [map_pow, map_five]
    simp only [hφ]
    fin_cases i
    · change ((4 : Fin 5), s (s (0, v))) = (4, (0, X v))
      rw [h3]
    · change ((4 : Fin 5), t (t (0, v))) = (4, (0, Y v))
      rw [h4]
    · change ((4 : Fin 5), s (s (0, v))) = (4, (0, X v))
      rw [h3]
    · change ((4 : Fin 5), FourRel.w s t s (0, v)) = (4, (0, v))
      have hw : FourRel.w s t s = 1 := by
        rw [FourRel.w, inv_eq_one]
        simpa only [mul_assoc] using hq
      rw [hw]
      rfl
    · have h5 := hB.mul_pow_three 1
      change (five _ _ _ _ 4 ^ 2 : Perm _) _ = _
      rw [show (1 : ZMod 5) + 3 = 4 from rfl] at h5
      rw [← h5]
      change ((4 : Fin 5), t (s (t (s (t (s (0, v))))))) = (4, (0, v))
      have h6 : t * s * t * (s * t * s) = 1 := by rw [← hR.ab, hq]
      exact congr_arg (fun g : Perm (Fin 6 × W) => ((4 : Fin 5), g (0, v))) h6

/-! ### The pentagon implies the relation (I) -/

section Equivariant

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The elements on which two continuous actions are compatible with an embedding form a closed
subgroup. -/
lemma isClosed_equivariant {U W : Type*} [TopologicalSpace (Perm U)] [DiscreteTopology (Perm U)]
    [TopologicalSpace (Perm W)] [DiscreteTopology (Perm W)] (A : G →ₜ* Perm U) (B : G →ₜ* Perm W)
    (ι : W → U) : ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      ∀ g, g ∈ H ↔ ∀ v, A g (ι v) = ι (B g v) := by
  refine ⟨{ carrier := {g | ∀ v, A g (ι v) = ι (B g v)}
            mul_mem' := fun {g h} hg hh v => ?_
            one_mem' := fun v => ?_
            inv_mem' := fun {g} hg v => ?_ }, ?_, fun g => Iff.rfl⟩
  · rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, hh, hg]
  · rw [map_one, map_one]; rfl
  · rw [map_inv, map_inv, Perm.inv_eq_iff_eq, hg, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  · change IsClosed {g | ∀ v, A g (ι v) = ι (B g v)}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun v => ?_
    exact (isClosed_discrete {u : Perm U × Perm W | u.1 (ι v) = ι (u.2 v)}).preimage
      ((map_continuous A).prodMk (map_continuous B))

end Equivariant

section RelI

variable {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π} (hb : IsFreeProfinite ![x, y])

/-- Let `x₁₂, x₂₃, x₃₄, x₄₅, x₅₁` act on a finite set `W` by `X, Y, X, 1, 1`. There are a finite
permutation representation of the completion of `M(0, 5)` and an embedding `ι` of `W` with which the
values `f(x_{i,i+1}, x_{j,j+1})` are compatible. -/
theorem exists_projection {W : Type} [Finite W] [TopologicalSpace (Perm W)]
    [DiscreteTopology (Perm W)] (X Y : Perm W) :
    ∃ (U : Type) (φ : M05Hat →* Perm U) (ι : W → U), Function.Injective ι ∧
      ∀ (i j : ZMod 5) (f : π) (v : W),
        φ (subst hb (M05Hat.s i ^ 2) (M05Hat.s j ^ 2) f) (ι v) =
          ι (subst hb ((![X, Y, X, 1, 1] : Fin 5 → Perm W) i)
            ((![X, Y, X, 1, 1] : Fin 5 → Perm W) j) f v) := by
  obtain ⟨U, _, φ, ι, hι, h⟩ := exists_action X Y
  let _ : TopologicalSpace (Perm U) := ⊥
  have : DiscreteTopology (Perm U) := ⟨rfl⟩
  let ψ : M05Hat →ₜ* Perm U :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv M05 (Perm U)).symm φ
  have hψ (g : M05) : ψ (M05Hat.eta g) = φ g :=
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ _
  have hs (i : ZMod 5) (v : W) : ψ (M05Hat.s i ^ 2) (ι v) =
      ι ((![X, Y, X, 1, 1] : Fin 5 → Perm W) i v) := by
    rw [M05Hat.s, ← map_five, ← map_pow, hψ]
    exact h i v
  refine ⟨U, ψ.toMonoidHom, ι, hι, fun i j f v => ?_⟩
  obtain ⟨H, hH, hmem⟩ := isClosed_equivariant
    (ψ.comp (subst hb (M05Hat.s i ^ 2) (M05Hat.s j ^ 2)))
    (subst hb ((![X, Y, X, 1, 1] : Fin 5 → Perm W) i) ((![X, Y, X, 1, 1] : Fin 5 → Perm W) j)) ι
  have htop : H = ⊤ := hb.eq_top_of_isClosed H hH fun k => (hmem _).2 fun v => by
    fin_cases k
    · change ψ (subst hb _ _ x) (ι v) = ι ((subst hb _ _ x : Perm W) v)
      rw [subst_x, subst_x, hs]
    · change ψ (subst hb _ _ y) (ι v) = ι ((subst hb _ _ y : Perm W) v)
      rw [subst_y, subst_y, hs]
  exact (hmem f).1 (htop.ge (Subgroup.mem_top f)) v

/-- The relation (I) holds if it holds for all pairs of permutations of finite sets. -/
lemma relI_of_perm {f : π} (h : ∀ (W : Type) [Finite W] [TopologicalSpace (Perm W)]
    [DiscreteTopology (Perm W)] (X Y : Perm W), subst hb X Y f * subst hb Y X f = 1) :
    RelI hb f := by
  by_contra hne
  obtain ⟨U, hU⟩ := exists_open_normal_notMem hne
  have hUo : IsOpen (U.toSubgroup : Set π) := U.isOpen'
  have hUn : U.toSubgroup.Normal := U.isNormal'
  have : Finite (π ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ hUo
  have : DiscreteTopology (π ⧸ U.toSubgroup) := QuotientGroup.discreteTopology hUo
  let _ : TopologicalSpace (Perm (π ⧸ U.toSubgroup)) := ⊥
  have : DiscreteTopology (Perm (π ⧸ U.toSubgroup)) := ⟨rfl⟩
  let ψ : π →ₜ* Perm (π ⧸ U.toSubgroup) :=
    { toMonoidHom := (MulAction.toPermHom (π ⧸ U.toSubgroup) (π ⧸ U.toSubgroup)).comp
        (QuotientGroup.mk' U.toSubgroup)
      continuous_toFun := (continuous_of_discreteTopology
        (f := MulAction.toPermHom (π ⧸ U.toSubgroup) (π ⧸ U.toSubgroup))).comp
          continuous_quotient_mk' }
  have h1 := h _ (ψ x) (ψ y)
  rw [← map_subst, ← map_subst, ← map_mul] at h1
  have h2 := congr_arg (fun g : Perm (π ⧸ U.toSubgroup) => g 1) h1
  change ((subst hb x y f * subst hb y x f : π) : π ⧸ U.toSubgroup) * 1 = 1 at h2
  rw [mul_one, QuotientGroup.eq_one_iff] at h2
  exact hU h2

variable {hb}

/-- **The pentagon implies (I)**, for `f` in the closed derived subgroup: apply to (III) the
homomorphism with `x₁₂, x₃₄ ↦ x`, `x₂₃ ↦ y`, `x₄₅, x₅₁ ↦ 1`. -/
theorem relI_of_relIII {f : π} (hf : f ∈ (commutator π).topologicalClosure)
    (h : RelIII hb M05Hat.s f) : RelI hb f := by
  refine relI_of_perm hb fun W _ _ _ X Y => ?_
  obtain ⟨U, φ, ι, hι, hφ⟩ := exists_projection hb X Y
  refine Equiv.ext fun v => hι ?_
  have h1 := congr_arg (fun g => φ g (ι v)) h
  simp only [map_mul, Perm.mul_apply, map_one, adj, hφ] at h1
  have e1 : subst hb X 1 f = 1 := subst_eq_one hb (Commute.one_right X) hf
  have e2 : subst hb 1 X f = 1 := subst_eq_one hb (Commute.one_left X) hf
  have e3 : subst hb (1 : Perm W) 1 f = 1 := subst_eq_one hb (Commute.one_left 1) hf
  change ι (subst hb X Y f (subst hb X 1 f (subst hb 1 X f (subst hb Y X f
    ((subst hb (1 : Perm W) 1 f : Perm W) v))))) = ι v at h1
  rw [e1, e2, e3] at h1
  exact h1

/-- The relation (I) follows from (III) in the completion of `K(0, 5)`. -/
theorem relI_of_relIIIPure {f : π} (hf : f ∈ (commutator π).topologicalClosure)
    (h : RelIIIPure hb f) : RelI hb f :=
  relI_of_relIII hf ((relIIIPure_iff hb f).1 h)

end RelI

end LeanPool.GrothendieckTeichmullerGroup
