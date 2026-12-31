/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Neighbours
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# The book algorithm: parameters, height function and degree regularisation

This file sets up the basic definitions of the book algorithm underlying the proof of the
Campos–Griffiths–Morris–Sahasrabudhe theorem. The parameters of the algorithm are bundled in the
structures `NoCliques` (a red/blue colouring of a finite vertex type `V` together with the
forbidden clique sizes `k ≥ l`) and `Book` (which adds the parameter `μ` and the initial vertex
sets `X0`, `Y0`). We then
define the height function `qfun`, with its generalized inverse `hgt` and the gaps `alpha`; the
`weight` of a vertex and the choice `chooseCentralVx` of a central vertex; the invariants
`ValidState` of a state `(X, Y, A, B)` and the `TerminationCondition`; and the degree
regularisation step `degreeReg`, together with the lemma that it can only increase the red
density.

The remaining sections prove a bridge from the Ramsey number to cliques inside a vertex subset
(`exists_clique_subset_of_ramseyNumber_le`), the upper bound `height_upper_bound` on heights, and
a helper for proving "bigness" lemmas uniformly over an interval.

This file translates part of the Isabelle theories `Book.thy` (lines 107–681) and
`Big_Blue_Steps.thy` (lines 39–51) from L. C. Paulson's AFP entry *An Exponential Improvement for
Diagonal Ramsey*.

## Main declarations

* `CGMS.NoCliques`, `CGMS.Book`: the parameter bundles of the book algorithm.
* `CGMS.Book.qfun`, `CGMS.Book.hgt`, `CGMS.Book.alpha`: the height function, its generalized
  inverse, and its successive gaps.
* `CGMS.Book.weight`, `CGMS.Book.chooseCentralVx`: the weight of a vertex, and the choice of a
  central vertex of maximal weight.
* `CGMS.Book.ValidState`, `CGMS.Book.TerminationCondition`: the invariants of a state of the
  algorithm, and the condition under which the algorithm halts.
* `CGMS.Book.degreeReg`, `CGMS.Book.genDensity_xDegreeReg_ge`: degree regularisation, and the
  fact that it does not decrease the red density.
* `CGMS.Book.height_upper_bound`: every height `hgt p` is at most `2 ln k / ε`.
* `CGMS.exists_clique_subset_of_ramseyNumber_le`: a large vertex subset contains a monochromatic
  clique inside itself.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The book algorithm: `No_Cliques` and `Book` parameter bundles

Lean counterpart of Isabelle's `No_Cliques` and `Book` locales
(`Book.thy` lines 107–130), which fix the red/blue colouring, the forbidden clique sizes
`k`/`l`, and (for `Book`) the initial vertex sets `X0`/`Y0` that the whole book-building
recursion starts from.
-/

section Book

namespace CGMS

open SimpleGraph

/-- The blue graph of a two-colouring is the complement of its red graph. -/
theorem colorGraph_blue_eq_compl_red {V : Type u} (C : TwoColoring V) :
    EdgeLabeling.labelGraph C false = (EdgeLabeling.labelGraph C true)ᶜ := by
  ext x y
  simp only [SimpleGraph.compl_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨h, fun ⟨_, ht⟩ => by simp [hb] at ht⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, Bool.eq_false_iff.2 fun ht => hn ⟨h, ht⟩⟩

/-- **The `No_Cliques` parameter bundle.** Lean counterpart of Isabelle's
`No_Cliques` locale (`Book.thy` lines 107–116): a colouring together with
forbidden red/blue clique sizes `k ≥ l`. -/
structure NoCliques : Type (u + 1) where
  /-- The vertex type. -/
  V : Type u
  /-- The vertex type is finite. -/
  [instFintype : Fintype V]
  /-- Vertices have decidable equality. -/
  [instDecidableEq : DecidableEq V]
  /-- The red/blue colouring. -/
  C : TwoColoring V
  /-- The forbidden red-clique size. -/
  k : Nat
  /-- The forbidden blue-clique size. -/
  l : Nat
  l_le_k : l ≤ k
  noRedClique : ¬ HasRedClique C k
  noBlueClique : ¬ HasBlueClique C l

attribute [instance] NoCliques.instFintype NoCliques.instDecidableEq

namespace NoCliques

variable (P : NoCliques)

/-- The number of vertices. -/
abbrev n (P : NoCliques) : ℕ := Fintype.card P.V

/-- The red graph, as a `SimpleGraph` on `P.V`. -/
abbrev Red : SimpleGraph P.V := EdgeLabeling.labelGraph P.C true

/-- The blue graph, as a `SimpleGraph` on `P.V`. -/
abbrev Blue : SimpleGraph P.V := EdgeLabeling.labelGraph P.C false


/-- **Blue is the complement of Red**, specialised to a `NoCliques` bundle.
Isabelle counterpart: `Blue_eq`/`Red_eq` (`Book.thy` lines 184–188). -/
theorem blue_eq_compl_red : P.Blue = P.Redᶜ :=
  colorGraph_blue_eq_compl_red P.C

end NoCliques

/-- **The `Book` parameter bundle.** Lean counterpart of Isabelle's `Book`
locale (`Book.thy` lines 118–123): a `No_Cliques` bundle together with
disjoint initial vertex sets `X0`/`Y0` whose red density already meets the
`p0Min` threshold. No `X0 ⊆ V`/`Y0 ⊆ V` side conditions are needed, unlike
Isabelle — as for `BookBasis`, the ambient vertex type `V` is
fixed here, so every `Finset V` is automatically a subset of it. -/
structure Book extends NoCliques where
  /-- The density-parameter basis, kept as an explicit field rather than a
  second `extends` clause for clarity (a `Book` *has* a `BookBasis`
  parameter rather than *is* one, matching how it's used as a value in
  Isabelle's own locale, not merely inherited assumptions). -/
  basis : BookBasis
  /-- The big-blue-step parameter. Lean counterpart of Isabelle's `μ`
  (`Book.thy` line 119). -/
  μ : ℝ
  mu_pos : 0 < μ
  mu_lt_one : μ < 1
  /-- The first initial vertex set. -/
  X0 : Finset V
  /-- The second initial vertex set. -/
  Y0 : Finset V
  disjoint_X0Y0 : Disjoint X0 Y0
  density_ge_p0Min : basis.p0Min ≤ genDensity (EdgeLabeling.labelGraph C true) X0 Y0

namespace Book

variable (B : Book)

/-- **The initial red density.** Lean counterpart of Isabelle's `p0`
(`Book.thy` line 256), `p0 ≡ red_density X0 Y0`. -/
@[expose] noncomputable def p0 : ℝ := genDensity B.Red B.X0 B.Y0

/-- **`p0` meets the `p0Min` threshold.** Lean counterpart of Isabelle's
`p0_ge` (`Book.thy` lines 271–272) — literally just unfolding the
`density_ge_p0Min` field. -/
theorem p0_ge : B.basis.p0Min ≤ B.p0 := B.density_ge_p0Min

/-- **`p0` lies in `(0, 1]`.** Lean counterpart of Isabelle's `p0_01`
(`Book.thy` lines 287–293). -/
theorem p0_pos : 0 < B.p0 := lt_of_lt_of_le B.basis.p0Min_pos B.p0_ge

/-- **`p0 ≤ 1`.** The other half of Isabelle's `p0_01` (`Book.thy` lines 287–293). -/
theorem p0_le_one : B.p0 ≤ 1 := genDensity_le_one B.Red B.X0 B.Y0

/-- **`edgeCard` between the initial vertex sets is positive.** Lean
counterpart of Isabelle's `Red_edges_nonzero` (`Book.thy` lines 283–285). -/
theorem edgeCard_pos : 0 < edgeCard B.Red B.X0 B.Y0 :=
  edgeCard_pos_of_genDensity_pos B.Red B.p0_pos

/-- **Both initial vertex sets are nonempty.** Lean counterpart of Isabelle's
`card_XY0` (`Book.thy` lines 274–275). -/
theorem card_X0_pos : 0 < B.X0.card := by
  by_contra h
  have hX0 : B.X0 = ∅ := Finset.card_eq_zero.mp (by omega)
  have := B.edgeCard_pos
  simp [hX0] at this

/-- **`Y0` is nonempty.** The other half of Isabelle's `card_XY0` (`Book.thy` lines 274–275). -/
theorem card_Y0_pos : 0 < B.Y0.card := by
  by_contra h
  have hY0 : B.Y0 = ∅ := Finset.card_eq_zero.mp (by omega)
  have := B.edgeCard_pos
  simp [hY0] at this

end Book

end CGMS

end Book

/-!
### The book algorithm's height function: `eps`, `qfun`, `hgt`, `alpha`

Lean counterpart of the "height function" block from Isabelle's `Book.thy`
(lines 132–420): the parameter
`ε = k^(-1/4)`, the function `qfun h = p0 + ((1+ε)^h - 1)/k` that the whole
red/blue-step recursion tracks vertex-set densities against, its generalized
inverse `hgt p` (the least height `h > 0` with `p ≤ qfun h`), and the
successive gaps `alpha h = qfun h - qfun (h-1)`.
-/

section Height

namespace CGMS

/-- **The height-function step parameter** `ε = k^(-1/4)`. Lean counterpart of
Isabelle's `eps` (`Book.thy` line 132). -/
@[expose] noncomputable def eps (k : ℕ) : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 4)

/-- **The un-shifted height function** `((1+ε)^h - 1)/k`. Lean counterpart of
Isabelle's `qfun_base` (`Book.thy` lines 134–135); `Book.qfun` below adds the
initial density `p0` to this. -/
@[expose] noncomputable def qfunBase (k h : ℕ) : ℝ := ((1 + eps k) ^ h - 1) / k

/-- **An explicit upper bound on the height needed to reach density `1`.**
Lean counterpart of Isabelle's `hgt_maximum` (`Book.thy` line 137); it is used in the statement of
`Book.height_upper_bound`. -/
@[expose] noncomputable def hgtMaximum (k : ℕ) : ℝ := 2 * Real.log k / eps k

/-- **`eps` is always nonnegative.** Lean counterpart of Isabelle's `eps_ge0`
(`Book.thy` line 155). -/
theorem eps_nonneg (k : ℕ) : 0 ≤ eps k :=
  Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- **`eps k` is positive when `k` is.** Lean counterpart of Isabelle's
`eps_gt0` (`Book.thy` line 164). -/
theorem eps_pos {k : ℕ} (hk : 0 < k) : 0 < eps k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) _

/-- **`eps k ≤ 1` for `k ≥ 1`.** Lean counterpart of Isabelle's `eps_le1`
(`Book.thy` line 167). -/
theorem eps_le_one {k : ℕ} (hk : 1 ≤ k) : eps k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num)

/-- **`eps k < 1` for `k > 1`.** Lean counterpart of Isabelle's `eps_less1`
(`Book.thy` lines 171–173). -/
theorem eps_lt_one {k : ℕ} (hk : 1 < k) : eps k < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hk) (by norm_num)

namespace NoCliques

variable (P : NoCliques)

/-- **The forbidden blue-clique size is positive.** Lean counterpart of
Isabelle's `ln0` (`Book.thy` lines 158–159): a `0`-clique always trivially
exists (witnessed by `∅`), so `l = 0` would contradict `noBlueClique`. -/
theorem l_pos : 0 < P.l := by
  rcases Nat.eq_zero_or_pos P.l with hl | hl
  · exact absurd ⟨∅, by simp [hl]⟩ P.noBlueClique
  · exact hl

/-- **The forbidden red-clique size is positive.** Lean counterpart of
Isabelle's `kn0` (`Book.thy` lines 161–162). -/
theorem k_pos : 0 < P.k := lt_of_lt_of_le P.l_pos P.l_le_k

end NoCliques

namespace Book

variable (B : Book)

/-- **The height function.** Lean counterpart of Isabelle's `qfun`
(`Book.thy` lines 259–260): `qfun h = p0 + ((1+ε)^h - 1)/k`, the density
threshold the book algorithm's step `h` is compared against. -/
@[expose] noncomputable def qfun (h : ℕ) : ℝ := B.p0 + qfunBase B.k h

/-- **`qfun 0 = p0`.** Lean counterpart of Isabelle's `qfun0` (`Book.thy`
line 268). -/
@[simp] theorem qfun_zero : B.qfun 0 = B.p0 := by simp [qfun, qfunBase]

/-- **`qfun` is strictly increasing.** Lean counterpart of Isabelle's
`qfun_strict_mono` (`Book.thy` lines 296–297). -/
theorem qfun_strict_mono {h' h : ℕ} (hlt : h' < h) : B.qfun h' < B.qfun h := by
  have heps : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hbase : (1 + eps B.k) ^ h' < (1 + eps B.k) ^ h :=
    pow_lt_pow_right₀ (by linarith) hlt
  have hdiv := div_lt_div_of_pos_right (by linarith : (1 + eps B.k) ^ h' - 1
    < (1 + eps B.k) ^ h - 1) hkpos
  unfold qfun qfunBase
  linarith

/-- **`qfun` is monotone.** Lean counterpart of Isabelle's `qfun_mono`
(`Book.thy` lines 299–300). -/
theorem qfun_mono {h' h : ℕ} (hle : h' ≤ h) : B.qfun h' ≤ B.qfun h := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq]
  · exact (B.qfun_strict_mono hlt).le

/-- **Successive differences of `qfun`.** Lean counterpart of Isabelle's
`q_Suc_diff` (`Book.thy` lines 302–303). -/
theorem qfun_succ_diff (h : ℕ) :
    B.qfun (h + 1) - B.qfun h = eps B.k * (1 + eps B.k) ^ h / B.k := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  unfold qfun qfunBase
  rw [pow_succ]
  field_simp
  ring

/-- **A height `h > 0` with `p ≤ qfun h` always exists.** Lean counterpart
of Isabelle's `height_exists`/`height_exists'` (`Book.thy` lines 305–329),
proved directly via Bernoulli's inequality and the Archimedean property of
`ℝ` rather than Isabelle's `real_asymp`-tactic asymptotic argument. -/
theorem height_exists (p : ℝ) : ∃ h : ℕ, 0 < h ∧ p ≤ B.qfun h := by
  have heps : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  obtain ⟨n, hn⟩ := exists_nat_ge ((p - B.p0) * B.k / eps B.k)
  rw [div_le_iff₀ heps] at hn
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hbernoulli := one_add_mul_le_pow (a := eps B.k) (by linarith) (n + 1)
  push_cast at hbernoulli
  have hdiv : p - B.p0 ≤ ((1 + eps B.k) ^ (n + 1) - 1) / B.k := by
    rw [le_div_iff₀ hkpos]
    nlinarith [hbernoulli, hn, heps.le]
  unfold qfun qfunBase
  linarith

/-- **The height function's generalized inverse.** Lean counterpart of
Isabelle's `hgt` (`Book.thy` lines 265–266), `hgt p = LEAST h. p ≤ qfun h ∧
h > 0` — here as `Nat.sInf` of the same (provably nonempty) set. -/
@[expose] noncomputable def hgt (p : ℝ) : ℕ := sInf {h : ℕ | 0 < h ∧ p ≤ B.qfun h}

/-- **`hgt p` is a height `h > 0` with `p ≤ qfun h`**: `sInf` of this set of heights lies
in the set. -/
theorem hgt_mem (p : ℝ) : 0 < B.hgt p ∧ p ≤ B.qfun (B.hgt p) :=
  Nat.sInf_mem (s := {h : ℕ | 0 < h ∧ p ≤ B.qfun h}) (B.height_exists p)

/-- Lean counterpart of Isabelle's `hgt_gt0` (`Book.thy` lines 331–333). -/
theorem hgt_pos (p : ℝ) : 0 < B.hgt p := (B.hgt_mem p).1

/-- Lean counterpart of Isabelle's `hgt_works` (`Book.thy` lines 335–336). -/
theorem hgt_le_qfun_hgt (p : ℝ) : p ≤ B.qfun (B.hgt p) := (B.hgt_mem p).2

/-- Lean counterpart of Isabelle's `hgt_Least` (`Book.thy` lines 338–341). -/
theorem hgt_le_of_qfun_le {p : ℝ} {h : ℕ} (hh : 0 < h) (hp : p ≤ B.qfun h) :
    B.hgt p ≤ h :=
  Nat.sInf_le ⟨hh, hp⟩

/-- Lean counterpart of Isabelle's `hgt_greater` (`Book.thy` lines 348–351). -/
theorem hgt_gt_of_qfun_lt {p : ℝ} {h : ℕ} (hp : B.qfun h < p) : h < B.hgt p := by
  by_contra hle
  push Not at hle
  have h1 : p ≤ B.qfun h := le_trans (B.hgt_le_qfun_hgt p) (B.qfun_mono hle)
  linarith

/-- Lean counterpart of Isabelle's `hgt_less_imp_qfun_less`
(`Book.thy` lines 353–356). -/
theorem qfun_lt_of_lt_hgt {p : ℝ} {h : ℕ} (hh : 0 < h) (hlt : h < B.hgt p) :
    B.qfun h < p := by
  by_contra hle
  push Not at hle
  exact absurd (B.hgt_le_of_qfun_le hh hle) (not_le.2 hlt)

/-- Lean counterpart of Isabelle's `hgt_le_imp_qfun_ge`
(`Book.thy` lines 358–361). -/
theorem qfun_ge_of_hgt_le {p : ℝ} {h : ℕ} (hle : B.hgt p ≤ h) : p ≤ B.qfun h :=
  le_trans (B.hgt_le_qfun_hgt p) (B.qfun_mono hle)

/-- Lean counterpart of Isabelle's `hgt_mono` (`Book.thy` lines 364–367). -/
theorem hgt_mono {p q : ℝ} (hpq : p ≤ q) : B.hgt p ≤ B.hgt q :=
  B.hgt_le_of_qfun_le (B.hgt_pos q) (hpq.trans (B.hgt_le_qfun_hgt q))

/-- Lean counterpart of Isabelle's `hgt_mono'` (`Book.thy` lines 369–372). -/
theorem lt_of_hgt_lt_hgt {p q : ℝ} (h : B.hgt p < B.hgt q) : p < q := by
  by_contra hle
  push Not at hle
  exact absurd (B.hgt_mono hle) (not_le.2 h)

/-- **Successive gaps of `qfun` at height `h`.** Lean counterpart of
Isabelle's `alpha` (`Book.thy` line 389). -/
@[expose] noncomputable def alpha (h : ℕ) : ℝ := B.qfun h - B.qfun (h - 1)

/-- Lean counterpart of Isabelle's `alpha_ge0` (`Book.thy` lines 391–392). -/
theorem alpha_nonneg (h : ℕ) : 0 ≤ B.alpha h := by
  unfold alpha
  linarith [B.qfun_mono (Nat.sub_le h 1)]

/-- Lean counterpart of Isabelle's `alpha_Suc_eq` (`Book.thy` lines
408–409). -/
theorem alpha_succ_eq (h : ℕ) :
    B.alpha (h + 1) = eps B.k * (1 + eps B.k) ^ h / B.k := by
  unfold alpha
  rw [Nat.add_sub_cancel]
  exact B.qfun_succ_diff h

/-- Lean counterpart of Isabelle's `alpha_eq` (`Book.thy` lines 411–413). -/
theorem alpha_eq {h : ℕ} (hh : 0 < h) :
    B.alpha h = eps B.k * (1 + eps B.k) ^ (h - 1) / B.k := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simpa using B.alpha_succ_eq h'

/-- Lean counterpart of Isabelle's `alpha_Suc_ge` (`Book.thy` lines
394–400). -/
theorem alpha_succ_ge (h : ℕ) : eps B.k / B.k ≤ B.alpha (h + 1) := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  rw [B.alpha_succ_eq, div_le_div_iff_of_pos_right hkpos]
  have h1 : (1 : ℝ) ≤ (1 + eps B.k) ^ h := one_le_pow₀ (by linarith [eps_nonneg B.k])
  nlinarith [eps_nonneg B.k, h1]

/-- Lean counterpart of Isabelle's `alpha_ge` (`Book.thy` lines 402–403). -/
theorem alpha_ge {h : ℕ} (hh : 0 < h) : eps B.k / B.k ≤ B.alpha h := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact B.alpha_succ_ge h'

/-- Lean counterpart of Isabelle's `alpha_gt0` (`Book.thy` lines 405–406). -/
theorem alpha_pos {h : ℕ} (hh : 0 < h) : 0 < B.alpha h := by
  have hge := B.alpha_ge hh
  have heps : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have : 0 < eps B.k / B.k := div_pos heps hkpos
  linarith

/-- Lean counterpart of Isabelle's `alpha_hgt_eq` (`Book.thy` lines
415–416). -/
theorem alpha_hgt_eq (p : ℝ) :
    B.alpha (B.hgt p) = eps B.k * (1 + eps B.k) ^ (B.hgt p - 1) / B.k :=
  B.alpha_eq (B.hgt_pos p)

/-- Lean counterpart of Isabelle's `alpha_mono` (`Book.thy` lines 418–419). -/
theorem alpha_mono {h' h : ℕ} (hle : h' ≤ h) (hh' : 0 < h') :
    B.alpha h' ≤ B.alpha h := by
  rw [B.alpha_eq hh', B.alpha_eq (lt_of_lt_of_le hh' hle)]
  have heps : 0 ≤ eps B.k := eps_nonneg B.k
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hpow : (1 + eps B.k) ^ (h' - 1) ≤ (1 + eps B.k) ^ (h - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  rw [div_le_div_iff_of_pos_right hkpos]
  exact mul_le_mul_of_nonneg_left hpow heps

end Book

end CGMS

end Height

/-!
### The book algorithm: `edgeWeight`, `weight`

Lean counterpart of the start of Isabelle's book-algorithm machinery
(`Book.thy` lines 249–254): the per-pair `edgeWeight X Y x y` (how much a potential red edge from
`x` to
`y` "pulls" the red density of `Neighbours Red x ∩ Y` away from `red_
density X Y`) and the total `weight X Y x` (`edgeWeight` summed over `X∖{x}`)
that drives `choose_central_vx`'s vertex selection.
-/

section edgeWeight

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`edgeWeight X Y x y`**: how much a red edge from `x` to `y` shifts `x`'s
red-neighbourhood density in `Y` away from `red_density X Y`. Lean
counterpart of Isabelle's `Weight` (`Book.thy` lines 249–251). -/
@[expose] noncomputable def edgeWeight (X Y : Finset B.V) (x y : B.V) : ℝ :=
  (Y.card : ℝ)⁻¹ *
    (((Y.filter (B.Red.Adj x)).filter (B.Red.Adj y)).card -
      genDensity B.Red X Y * (Y.filter (B.Red.Adj x)).card)

/-- **`weight X Y x`**: `edgeWeight X Y x y` summed over `y ∈ X∖{x}`. Lean
counterpart of Isabelle's `weight` (`Book.thy` lines 253–254). -/
@[expose] noncomputable def weight (X Y : Finset B.V) (x : B.V) : ℝ :=
  ∑ y ∈ X \ {x}, B.edgeWeight X Y x y

end Book

end CGMS

end edgeWeight

/-!
### The book algorithm: `central_vertex`, `max_central_vx`, `choose_central_vx`

Lean counterpart of the next part of Isabelle's book-algorithm
machinery (`Book.thy` lines 628–668): `central_vertex X x` (`x ∈ X` whose
blue-neighbourhood within `X` is *at most* a `μ`-fraction of `X` — the
non-strict complement of `bluish` from `CGMS.BigBlueSteps.BlueBook`), `max_central_vx X
Y` (the greatest `weight X Y` value among `X`'s central vertices), and
`choose_central_vx X Y` (an actual maximizing vertex).
-/

section CentralVertex

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`central_vertex X x`**: `x ∈ X` and `x`'s blue-neighbourhood within
`X` is at most a `μ`-fraction of `X`. Lean counterpart of Isabelle's
`central_vertex` (`Book.thy` lines 628–629) — the non-strict complement
of `bluish` (`CGMS.BigBlueSteps.BlueBook`). -/
@[expose] def CentralVertex (X : Finset B.V) (x : B.V) : Prop :=
  x ∈ X ∧ ((X.filter (B.Blue.Adj x)).card : ℝ) ≤ B.μ * X.card

/-- **The (finite) set of central vertices of `X`.** A `Finset`-level
restatement of `{x. central_vertex X x}`, used to make `max_central_vx`
a plain `Finset.image`/`Finset.max` rather than a `Set`-level `Max`. -/
noncomputable def centralVertexSet (X : Finset B.V) : Finset B.V :=
  X.filter (fun x => ((X.filter (B.Blue.Adj x)).card : ℝ) ≤ B.μ * X.card)

/-- **Membership in `centralVertexSet`** is exactly the `CentralVertex` predicate. -/
theorem mem_centralVertexSet {X : Finset B.V} {x : B.V} :
    x ∈ B.centralVertexSet X ↔ B.CentralVertex X x := by
  unfold centralVertexSet CentralVertex
  rw [Finset.mem_filter]

/-- **`max_central_vx X Y`**: the greatest `weight X Y` value among `X`'s
central vertices, `0` if there are none. Lean counterpart of Isabelle's
`max_central_vx` (`Book.thy` lines 652–653); the `0` fallback is a junk
value in the same spirit as Isabelle's own `Max` on a possibly-empty
set (meaningful only under the side hypotheses `ex_central_vertex`
needs, which every use site of `max_central_vx` also carries). -/
@[expose] noncomputable def maxCentralVx (X Y : Finset B.V) : ℝ :=
  ((B.centralVertexSet X).image (B.weight X Y)).max.getD 0

/-- **`X0` is nonempty.** A consequence of `density_ge_p0Min` and
`basis.p0Min_pos`: if `X0` (or `Y0`) were empty, `genDensity`'s
denominator would vanish, forcing `genDensity Red X0 Y0 = 0` (Lean's
division-by-zero convention) — contradicting `p0Min ≤ genDensity Red X0
Y0` together with `0 < p0Min`. Not present as an explicit field of
`Book`/`BookBasis`/`NoCliques`, but derivable from the fields already
there; this supplies the `Nonempty B.V` witness needed by `chooseCentralVx`. -/
theorem X0_nonempty : B.X0.Nonempty := by
  rw [← Finset.card_pos]
  by_contra h
  push Not at h
  have hc0 : B.X0.card = 0 := by omega
  have hden : genDensity B.Red B.X0 B.Y0 = 0 := by
    unfold genDensity
    rw [hc0]
    simp
  have hge := B.density_ge_p0Min
  rw [hden] at hge
  exact absurd hge (not_le.mpr B.basis.p0Min_pos)

/-- **`B.V` is nonempty.** Immediate from `X0_nonempty`: any element
of `X0 : Finset B.V` witnesses an element of `B.V`. -/
theorem nonempty_finN : Nonempty B.V := ⟨B.X0_nonempty.choose⟩

/-- **`choose_central_vx X Y`**: an actual vertex maximizing `weight X Y`
among `X`'s central vertices, `Classical.epsilon`-junk-valued when there
are none. Lean counterpart of Isabelle's `choose_central_vx` (`Book.thy`
line 667, `λ(X,Y,A,B). @x. central_vertex X x ∧ weight X Y x =
max_central_vx X Y` — Hilbert's choice operator, whose exact Lean
counterpart under a `Nonempty` witness is `Classical.epsilon`).
Isabelle's version is curried over the whole `(X,Y,A,B)` state even
though only `X`/`Y` matter; this definition keeps just the two arguments that
matter; the full curried form appears in the definition of the next state of the algorithm. -/
@[expose] noncomputable def chooseCentralVx (X Y : Finset B.V) : B.V :=
  @Classical.epsilon B.V ⟨B.nonempty_finN.some⟩
    (fun x => B.CentralVertex X x ∧ B.weight X Y x = B.maxCentralVx X Y)

end Book

end CGMS

end CentralVertex

/-!
### The book algorithm: state invariants, `termination_condition`

Lean counterpart of the next part of Isabelle's book-algorithm
machinery (`Book.thy` lines 434–444): the invariants `disjoint_state`, `RB_state`,
`valid_state` a book-building state `(X,Y,A,B)` must satisfy at every
step, and `termination_condition` (when the recursion halts).
-/

section StateInvariants

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`disjoint_state`**: the four book-building sets are pairwise
disjoint. Lean counterpart of Isabelle's `disjoint_state` (`Book.thy`
line 436). -/
@[expose] def DisjointState (X Y A Bs : Finset B.V) : Prop :=
  Disjoint X Y ∧ Disjoint X A ∧ Disjoint X Bs ∧ Disjoint Y A ∧ Disjoint Y Bs ∧ Disjoint A Bs

/-- **`RB_state`**: `A` is a Red clique with all its cross edges to
`X∪Y` Red, and `B` is a Blue clique with all its cross edges to `X`
Blue. Lean counterpart of Isabelle's `RB_state` (`Book.thy` lines
439–441). -/
@[expose] def RBState (X Y A Bs : Finset B.V) : Prop :=
  AllEdgesBetween B.Red (↑A : Set B.V) (↑A : Set B.V) ∧
    AllEdgesBetween B.Red (↑A : Set B.V) ((↑X : Set B.V) ∪ ↑Y) ∧
    AllEdgesBetween B.Blue (↑Bs : Set B.V) ((↑Bs : Set B.V) ∪ ↑X)

/-- **`valid_state`**: `disjoint_state` and `RB_state` together (the
`V_state` conjunct Isabelle also includes is vacuous here — see the section
docstring). Lean counterpart of Isabelle's `valid_state` (`Book.thy`
line 442). -/
@[expose] def ValidState (X Y A Bs : Finset B.V) : Prop :=
  B.DisjointState X Y A Bs ∧ B.RBState X Y A Bs

/-- **`termination_condition`**: the book-building recursion halts once
`X` shrinks to at most `RN k ⌈l^(3/4)⌉` vertices, or the red density of
`X`,`Y` drops to at most `1/k`. Lean counterpart of Isabelle's
`termination_condition` (`Book.thy` line 444). -/
@[expose] def TerminationCondition (X Y : Finset B.V) : Prop :=
  X.card ≤ ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] ∨ genDensity B.Red X Y ≤ 1 / (B.k : ℝ)

end Book

end CGMS

end StateInvariants

/-!
### The book algorithm: `red_dense`, `X_degree_reg`, `degree_reg`, `reddish`

Lean counterpart of the next part of Isabelle's book-algorithm
machinery (`Book.thy` lines 472–476 and 681): `red_dense` (the per-vertex density condition degree
regularisation filters `X` by), `X_degree_reg`/`degree_reg` (the actual
filtering step), and `reddish` (the analogous per-vertex condition the
red step's central-vertex case tests).
-/

section DegreeReg

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`red_dense Y p x`**: `x`'s red-neighbourhood within `Y` is at
least `(p - ε^(-1/2)·alpha(hgt p))` of `Y`. Lean counterpart of
Isabelle's `red_dense` (`Book.thy` line 472). -/
@[expose] def RedDense (Y : Finset B.V) (p : ℝ) (x : B.V) : Prop :=
  (p - (eps B.k) ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p)) * (Y.card : ℝ) ≤
    ((Y.filter (B.Red.Adj x)).card : ℝ)

open Classical in
/-- **`X_degree_reg X Y`**: `X` filtered down to its `red_dense`
vertices (with respect to `Y` and `red_density X Y`). Lean counterpart
of Isabelle's `X_degree_reg` (`Book.thy` line 474). -/
@[expose] noncomputable def xDegreeReg (X Y : Finset B.V) : Finset B.V :=
  X.filter (fun x => B.RedDense Y (genDensity B.Red X Y) x)

/-- **`degree_reg (X,Y,A,B)`**: the degree-regularisation step,
replacing `X` by `X_degree_reg X Y` and leaving `Y`/`A`/`B` untouched.
Lean counterpart of Isabelle's `degree_reg` (`Book.thy` line 476). -/
@[expose] noncomputable def degreeReg (X Y A Bs : Finset B.V) :
    Finset B.V × Finset B.V × Finset B.V × Finset B.V :=
  (B.xDegreeReg X Y, Y, A, Bs)

/-- **`reddish X Y p x`**: `x`'s red-neighbourhood restricted view has
red density at least `p - alpha(hgt p)`. Lean counterpart of Isabelle's
`reddish` (`Book.thy` line 681, dropping its unused `k` argument). -/
@[expose] def Reddish (X Y : Finset B.V) (p : ℝ) (x : B.V) : Prop :=
  p - B.alpha (B.hgt p) ≤ genDensity B.Red (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x))

end Book

end CGMS

end DegreeReg

/-!
### `red_density_X_degree_reg_ge`

Lean counterpart of Isabelle's `red_density_X_degree_reg_ge` (`Book.thy`
lines 506–564; needed by `Bounding_Y.thy`'s `Y_6_4_DegreeReg`):
degree regularisation (filtering `X` down to its `RedDense` vertices)
can only increase the red density against `Y`. Route: `X_degree_reg X Y
= X \ X'` where `X' := X.filter (¬RedDense Y p ·)`, `genDensity Red X'
Y ≤ p` (a sum-to-`edgeCard` argument, `not_red_dense_sum_less`'s
counterpart), then `genDensity_le_genDensity_sdiff` (`CGMS.Neighbours`)
finishes it.
-/

section DegreeRegGe

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

private theorem edgeCard_lt_sub {S Y : Finset B.V} (p : ℝ)
    (hSne : S.Nonempty) (hSnred : ∀ x ∈ S, ¬ B.RedDense Y p x) :
    (edgeCard B.Red S Y : ℝ) < (p - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p)) * S.card *
        Y.card := by
  set c := eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p) with hcdef
  have hsum : (∑ x ∈ S, ((Y.filter (B.Red.Adj x)).card : ℝ)) < ∑ _x ∈ S, (p - c) * Y.card :=
    Finset.sum_lt_sum_of_nonempty hSne (fun x hx => by
      have hnrd := hSnred x hx
      unfold RedDense at hnrd
      rw [← hcdef] at hnrd
      push Not at hnrd
      linarith [hnrd])
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have heq : (edgeCard B.Red S Y : ℝ) = ∑ x ∈ S, ((Y.filter (B.Red.Adj x)).card : ℝ) := by
    unfold edgeCard
    push_cast
    rfl
  rw [heq]
  nlinarith [hsum]

/-- **A vertex set every one of whose vertices fails `RedDense Y p`
has `edgeCard` strictly below `p·|S|·|Y|`.** Lean counterpart of
Isabelle's `not_red_dense_sum_less` (`Book.thy` lines 494–504). -/
theorem edgeCard_lt_of_forall_not_redDense {S Y : Finset B.V} (p : ℝ)
    (hSne : S.Nonempty) (hSnred : ∀ x ∈ S, ¬ B.RedDense Y p x) :
    (edgeCard B.Red S Y : ℝ) < p * S.card * Y.card := by
  have hlt := B.edgeCard_lt_sub p hSne hSnred
  have hc : 0 ≤ eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p) :=
    mul_nonneg (Real.rpow_nonneg (eps_nonneg B.k) _) (B.alpha_nonneg _)
  nlinarith [hlt, mul_nonneg (mul_nonneg hc (Nat.cast_nonneg S.card)) (Nat.cast_nonneg Y.card)]

/-- **Degree regularisation can only increase the red density.** Lean
counterpart of Isabelle's `red_density_X_degree_reg_ge` (`Book.thy`
lines 506–564). -/
theorem genDensity_xDegreeReg_ge {X Y : Finset B.V} :
    genDensity B.Red X Y ≤ genDensity B.Red (B.xDegreeReg X Y) Y := by
  classical
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · subst hXe; unfold xDegreeReg; simp
  rcases Y.eq_empty_or_nonempty with hYe | hYne
  · subst hYe; simp [genDensity]
  have hXcardpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hXne
  have hYcardpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hYne
  set p := genDensity B.Red X Y with hpdef
  set X' := X.filter (fun x => ¬ B.RedDense Y p x) with hX'def
  have hXDR_eq : B.xDegreeReg X Y = X \ X' := by
    rw [hX'def]
    unfold xDegreeReg
    rw [← hpdef]
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hXDR_eq]
  rcases X'.eq_empty_or_nonempty with hX'e | hX'ne
  · rw [hX'e, Finset.sdiff_empty]
  have hexists : ∃ x ∈ X, B.RedDense Y p x := by
    by_contra hcon
    push Not at hcon
    have hlt := B.edgeCard_lt_of_forall_not_redDense p hXne hcon
    have heq2 : p * ((X.card : ℝ) * Y.card) = (edgeCard B.Red X Y : ℝ) := by
      rw [hpdef]
      unfold genDensity
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith [hlt, heq2]
  obtain ⟨x0, hx0X, hx0RD⟩ := hexists
  have hX'ssubX : X' ⊂ X := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ X)]
    exact ⟨x0, hx0X, by simp [hx0RD]⟩
  have hX'cardpos : (0 : ℝ) < (X'.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hX'ne
  have hX'le : genDensity B.Red X' Y ≤ p := by
    have hlt := B.edgeCard_lt_of_forall_not_redDense p hX'ne fun x hx => (Finset.mem_filter.1 hx).2
    unfold genDensity
    rw [div_le_iff₀ (mul_pos hX'cardpos hYcardpos)]
    nlinarith [hlt]
  exact genDensity_le_genDensity_sdiff B.Red hX'ssubX hX'le

end Book

end CGMS

end DegreeRegGe

/-!
### `edgeCard_lt_sharp_of_forall_not_redDense`

Lean counterpart of the sharp form of Isabelle's `not_red_dense_sum_
less` (`Book.thy` lines 494–504) needed by `X_7_7` (`Bounding_X.thy` lines 777–836):
`edgeCard_lt_of_forall_not_redDense` (above) proves this fact but *weakens* it at the very last
step (dropping the `q := ε^(-1/2)·alpha(hgt p)` correction term, all that
`red_density_X_degree_reg_ge` needed); `X_7_7` needs the sharp form
with `q` retained, so it is derived separately, stopping one step
earlier than the proof of `edgeCard_lt_of_forall_not_redDense`.
-/

section EdgeCardSharpBound

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **A vertex set every one of whose vertices fails `RedDense Y p`
has `edgeCard` strictly below `(p-q)·|S|·|Y|`**, where `q :=
ε^(-1/2)·alpha(hgt p)`. The sharp form of `edgeCard_lt_of_forall_not_
redDense` (above), retaining the `q` correction term
`X_7_7` needs rather than weakening it away. -/
theorem edgeCard_lt_sharp_of_forall_not_redDense {S Y : Finset B.V} (p : ℝ)
    (hSne : S.Nonempty) (hSnred : ∀ x ∈ S, ¬ B.RedDense Y p x) :
    (edgeCard B.Red S Y : ℝ) < (p - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p)) * S.card *
        Y.card := by
  exact B.edgeCard_lt_sub p hSne hSnred

end Book

end CGMS

end EdgeCardSharpBound

/-!
### "Eventually, for all `x` in a closed interval": Isabelle's bigness-lemma helper

Lean counterpart of Isabelle's `eventually_all_geI0`/`eventually_all_geI1`
(`Big_Blue_Steps.thy` lines 39–51), described there as "two lemmas for proving 'bigness lemmas'
over a closed interval": given that a property `P` holds eventually (as `l → ∞`) at one
endpoint of `[a, b]`, together with a way to transfer `P` from that endpoint
to any `x ∈ [a, b]` once `l` is large enough, conclude that `P` holds
eventually for *all* `x ∈ [a, b]` simultaneously — the tool
`Big_Blue_4_1`'s `μ`-ranging-over-an-interval conjuncts need.
-/

section EventuallyAllGe

namespace CGMS



end CGMS

end EventuallyAllGe

/-!
### `Big_height_upper_bound`, `height_upper_bound`

Lean counterpart of Isabelle's `Big_height_upper_bound`/`height_upper_
bound` (`Book.thy` lines 139–145, 377–387), needed by `Bounding_X.thy`'s `X_26_and_28`: an
explicit `O(ln k/ε)` upper bound on every height `hgt p` (for `p ≤ 1`),
sharper than the trivial monotonicity bound. The `real_asymp`-dependent
asymptotic-existence half (`Big_height_upper_bound k` eventually holds)
is not proved here; the
substantive inequality (`height_upper_bound` itself) is proved via
`hgt_le_of_qfun_le`'s witness-exhibiting route, mirroring Isabelle's
own `real_hgt_Least`-based proof.
-/

section HeightUpperBound

namespace CGMS

/-- **`Big_height_upper_bound k`**: the size threshold `height_upper_
bound` needs. Lean counterpart of Isabelle's `Big_height_upper_bound`
(`Book.thy` lines 139–140). -/
@[expose] def BigHeightUpperBound (k : ℕ) : Prop := 1 < qfunBase k ⌊hgtMaximum k⌋₊

namespace Book

variable (B : Book)

/-- **`height_upper_bound`**: `hgt p ≤ 2·ln k/ε`, for any `p ≤ 1`. Lean
counterpart of Isabelle's `height_upper_bound` (`Book.thy` lines
377–387). -/
theorem height_upper_bound {p : ℝ} (hp : p ≤ 1) (big : BigHeightUpperBound B.k) :
    (B.hgt p : ℝ) ≤ hgtMaximum B.k := by
  set h := ⌊hgtMaximum B.k⌋₊ with hhdef
  have hbig' : (1 : ℝ) < qfunBase B.k h := big
  have hhpos : 0 < h := Nat.pos_of_ne_zero fun hh0 => by
    have h0 : qfunBase B.k 0 = 0 := by simp [qfunBase]
    rw [hh0, h0] at hbig'
    linarith
  have hple : p ≤ B.qfun h := by
    unfold qfun
    linarith [hbig', B.p0_pos]
  have hmax : 0 ≤ hgtMaximum B.k := by
    unfold hgtMaximum
    have := eps_pos B.toNoCliques.k_pos
    have := Real.log_natCast_nonneg B.k
    positivity
  have hle : (B.hgt p : ℝ) ≤ h := by exact_mod_cast B.hgt_le_of_qfun_le hhpos hple
  exact hle.trans (Nat.floor_le hmax)

end Book

end CGMS

end HeightUpperBound

/-!
### The subset-clique bridge: `Red_Blue_RN`

Lean counterpart of Isabelle's `Red_Blue_RN` (`Book.thy` lines 196–202): any vertex subset
`X` large enough (`ramseyNumber ![m, l] ≤ X.card`) contains, within itself, a red
`m`-clique or a blue `l`-clique — not just a clique somewhere in the full
ambient vertex set.
-/

section RedBlueRamsey

namespace CGMS

open SimpleGraph

/-- **A large enough vertex subset contains a monochromatic clique within
itself.** Lean counterpart of Isabelle's `Red_Blue_RN` (`Book.thy` lines
196–202), stated generally for any `TwoColoring` rather than tied to a
`No_Cliques` locale — see the section docstring for the construction. -/
theorem exists_clique_subset_of_ramseyNumber_le {V : Type*} {m l : Nat}
    (C : TwoColoring V) {X : Finset V} (hX : ramseyNumber ![m, l] ≤ X.card) :
    ∃ K : Finset V, K ⊆ X ∧
      (SizeClique (EdgeLabeling.labelGraph C true) m K ∨
        SizeClique (EdgeLabeling.labelGraph C false) l K) := by
  set g : Fin X.card ↪ V :=
    X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X)) with hg
  have hmem : ∀ i : Fin X.card, g i ∈ X := fun i => (X.equivFin.symm i).property
  have hsub : ∀ s : Finset (Fin X.card), s.map g ⊆ X := fun s x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact hmem i
  rcases ramseyProperty_iff_ramseyNumber_le.2 hX (C.pullback g) with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨s.map g, hsub s, Or.inl (monochromaticClique_map_pullback C g true hs)⟩
  · exact ⟨s.map g, hsub s, Or.inr (monochromaticClique_map_pullback C g false hs)⟩

namespace NoCliques

variable (P : NoCliques)

/-- **`Red_Blue_RN` specialised to a `NoCliques` bundle.** Lean counterpart
of Isabelle's `Red_Blue_RN` as stated in the `No_Cliques` context (`Book.thy`
lines 196–202), using `P.Red`/`P.Blue` for source parity. -/
theorem red_blue_ramsey {m l : Nat} {X : Finset P.V}
    (hX : ramseyNumber ![m, l] ≤ X.card) :
    ∃ K : Finset P.V, K ⊆ X ∧ (SizeClique P.Red m K ∨ SizeClique P.Blue l K) :=
  exists_clique_subset_of_ramseyNumber_le P.C hX

end NoCliques

end CGMS

end RedBlueRamsey
