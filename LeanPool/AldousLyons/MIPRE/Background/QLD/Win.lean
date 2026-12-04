/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Background.QLD.Game
public import LeanPool.AldousLyons.MIPRE.Foundations.CrossConsistency

/-!
# What winning the Pauli basis test implies

Blueprint `lem:qld-win`, the paper's `lem:qld-win-implications` (`qld-commutation.tex`). A
strategy succeeding with probability `1 - ε` satisfies one cross-party consistency relation per
subtest, each at error `O(ε)` --- and the blueprint's proof is exactly one sentence: "each item
is the definition of the value of the corresponding subtest, divided by the probability that the
subtest is selected".

This file makes that sentence mechanical, in two steps.

## Step one: every subtest is selected with probability at least `1/86`

`qldGame`'s question distribution is uniform over `TyEdge × Content`, so a question pair arising
from a *fixed* ordered type edge has probability at least `1/86` times the conditional
probability of its content (`le_qldGame_mu`). `subtest_le` is the consequence: for any edge
`(t, u)` of the type graph, the content-averaged conditional failure at that edge is at most
`86 ε`. The `86` is `card_adj`, the ordered pairs of the type graph, and it is where the
paper's "the probability of any of the subtests being executed is at least some universal
constant" becomes a number.

Nothing here is about which subtest it is: one lemma serves all seven, because the
distribution factors.

## Step two: each item is an agreement subtest

`BipartiteModel.xSqNorm_sum_le_condFail` turns "the decider accepts iff `f a = g b`" into a bound
on the cross-party deviation of the POVMs coarse-grained along `f` and `g`. So each item of the
lemma is: name `f` and `g`, check the decider against them, and compose with `subtest_le`. That
composition is `agree_subtest_le`, and the seven items below are its instances --- the
identity for the plain consistency check, a polynomial evaluation for the low-degree check, the
low-degree encoding for Pauli-basis consistency, a projection for the commutation check, and the
trace probe `prb` for the two commutation- and Magic-Square-consistency checks.

The Magic Square item itself is not of this shape --- it is a statement about the *value* of a
conditional Magic Square strategy, which is what `lem:ms-direct-anticomm` consumes --- and it is
in `MIPRE/Background/QLD/WinMS.lean`.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The strategy is a model
`M : BipartiteModel 𝒞 𝒜 ℬ` with `‖M.ψ‖ = 1` and two families of POVMs `PA`, `PB` in the players'
ordered algebras (`POVMIn _ 𝒜`, `POVMIn _ ℬ`); its value is `M.povmValue`, its conditional
failures `M.condFail`, and the cross-party deviation `M.xSqNorm a b = ‖(πA a - πB b) ψ‖²`. The
matrix statements on a unit vector `ψ : dA × dB → ℂ` are the instances at the tensor-product
model `BipartiteModel.tensor ψ` with the families `POVM.toIn`, through `povmValue_eq_tensor`,
`condFail_eq_tensor`, `xSqNorm_eq_tensor` and `xPovmDist_eq_tensor`. Nothing here uses
projectivity, so the families are arbitrary POVMs, and the projective strategies of the later
files apply these statements as they are. The combinatorial half --- the size of the sample
space, the readings, the gates, the format inversions --- mentions no state and is unchanged.
-/

@[expose] public section

noncomputable section

namespace MIPRE.QLD

open Finset MIPRE MIPRE.LIDT MIPRE.LCS.MagicSquare

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-! ## The size of the sample space -/

theorem card_TyEdge : Fintype.card TyEdge = 86 := by
  rw [Fintype.card_subtype]
  exact card_adj

omit [Field F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem card_Sample : Fintype.card (Sample F m) = 86 * Fintype.card (Content F m) := by
  rw [Fintype.card_prod, card_TyEdge]

omit [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem card_Content_pos : 0 < Fintype.card (Content F m) :=
  Fintype.card_pos_iff.mpr ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-! ## Every subtest is selected with probability at least `1/86` -/

/-- The question distribution in closed form: the fraction of samples that produce the pair. -/
theorem qldGame_mu_eq (hm : m ∣ Fintype.card F) (x y : Question F m) :
    (qldGame (d := d) hm).μ x y
      = (Fintype.card (Sample F m) : ℝ)⁻¹ *
        (#{sm : Sample F m | (sm.2.question hm sm.1.val.1, sm.2.question hm sm.1.val.2)
            = (x, y)} : ℝ) := by
  classical
  change ∑ sm : Sample F m, (Fintype.card (Sample F m) : ℝ)⁻¹ * _ = _
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_boole]

/-- **A subtest at a fixed edge of the type graph carries at least `1/86` of the mass.** The
sample space is an ordered type edge times the content, drawn independently and uniformly, so
conditioning on the edge costs exactly the `86` ordered pairs of `card_adj`. -/
theorem le_qldGame_mu (hm : m ∣ Fintype.card F) {t u : Ty} (htu : adj t u = true)
    (p : Question F m × Question F m) :
    (86 : ℝ)⁻¹ * ∑ _c ∈ univ.filter fun c : Content F m =>
        (c.question hm t, c.question hm u) = p, (Fintype.card (Content F m) : ℝ)⁻¹
      ≤ (qldGame (d := d) hm).μ p.1 p.2 := by
  classical
  set S : Finset (Content F m) :=
    univ.filter fun c => (c.question hm t, c.question hm u) = p with hS
  set T : Finset (Sample F m) :=
    univ.filter fun sm => (sm.2.question hm sm.1.val.1, sm.2.question hm sm.1.val.2) = p with hT
  -- embedding the contents of the fixed edge into the samples that produce `p`
  have hcard : (#S : ℝ) ≤ (#T : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
      (fun c => ((⟨(t, u), htu⟩ : TyEdge), c)) (fun c hc => ?_) fun a _ b _ h => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2⟩)
    · exact congrArg Prod.snd h
  have hL : (86 : ℝ)⁻¹ * ∑ _c ∈ S, (Fintype.card (Content F m) : ℝ)⁻¹
      = (86 : ℝ)⁻¹ * (Fintype.card (Content F m) : ℝ)⁻¹ * (#S : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hR : (Fintype.card (Sample F m) : ℝ)⁻¹ * (#T : ℝ)
      = (86 : ℝ)⁻¹ * (Fintype.card (Content F m) : ℝ)⁻¹ * (#T : ℝ) := by
    rw [card_Sample, Nat.cast_mul, mul_inv]; norm_num
  rw [qldGame_mu_eq hm, hL, hR]
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-- **The content-averaged conditional failure of a subtest is at most `86 ε`.** This is the
blueprint's "divided by the probability that the subtest is selected", with the probability
computed. The sum is over any set `S` of contents, since a rule gated on `γ` fires only on part
of the sample space; dropping the rest only decreases a sum of nonnegative terms. -/
theorem subtest_le {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
    {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
    (hM : ‖M.ψ‖ = 1) {ε : ℝ}
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) {t u : Ty} (htu : adj t u = true)
    (S : Finset (Content F m)) :
    ∑ c ∈ S, (Fintype.card (Content F m) : ℝ)⁻¹ *
        M.condFail (qldGame hm) PA PB (c.question hm t) (c.question hm u) ≤ 86 * ε := by
  classical
  have h := M.sum_condFail_le_of_pushforward (ι := Content F m) hM hfail
    (fun _ => (Fintype.card (Content F m) : ℝ)⁻¹)
    (fun c => (c.question hm t, c.question hm u))
    (c := (86 : ℝ)⁻¹) (by norm_num) fun p => le_qldGame_mu hm htu p
  rw [show (ε / (86 : ℝ)⁻¹) = 86 * ε from by field_simp] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun c _ _ => ?_) h
  exact mul_nonneg (by positivity) (M.condFail_nonneg hM _ _)

/-! ## Each item is an agreement subtest -/

/-- **The master estimate for the Pauli basis test.** A subtest that accepts only when two
post-processings of the answers agree gives, at error `172 ε`, cross-party closeness of the
coarse-grained measurements --- averaged over the verifier's content, which is the "on average
over ..." of every item of `lem:qld-win`.

`S` is the set of contents on which the rule fires: everything for the ungated rules, the
commuting or the anticommuting tuples for the four rules gated on `γ`. The weight is `1/#Content`
throughout, so for a gated rule this is the *unconditional* average with the gate's indicator
inside; the paper's conditional form is this divided by the gate's probability, which is where
`fact:omega-anticomm-prob` and the hypothesis `6md ≤ q` enter.

The `172` is `2 · 86`: the factor `2` of `BipartiteModel.xSqNorm_sum_le_condFail` and the
selection probability `1/86` of `subtest_le`. -/
theorem agree_subtest_le {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
    {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
    (hM : ‖M.ψ‖ = 1) {ε : ℝ}
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) {t u : Ty} (htu : adj t u = true)
    {C : Type*} [Fintype C] [DecidableEq C] (S : Finset (Content F m))
    (f g : Content F m → Answer F m d → C)
    (hD : ∀ c ∈ S, ∀ a b, (qldGame hm).D (c.question hm t) (c.question hm u) a b = true →
      f c a = g c b) :
    ∑ c ∈ S, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : C, M.xSqNorm (((PA (c.question hm t)).map (f c)).op o)
          (((PB (c.question hm u)).map (g c)).op o)
      ≤ 172 * ε := by
  classical
  have hstep : ∀ c ∈ S,
      (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : C, M.xSqNorm (((PA (c.question hm t)).map (f c)).op o)
          (((PB (c.question hm u)).map (g c)).op o)
      ≤ 2 * ((Fintype.card (Content F m) : ℝ)⁻¹ *
        M.condFail (qldGame hm) PA PB (c.question hm t) (c.question hm u)) := by
    intro c hc
    have h2 := M.xSqNorm_sum_le_condFail (G := qldGame hm) (MA := PA) (MB := PB)
      hM (f c) (g c) (hD c hc)
    have hk : (0 : ℝ) ≤ (Fintype.card (Content F m) : ℝ)⁻¹ := by positivity
    calc (Fintype.card (Content F m) : ℝ)⁻¹ *
          ∑ o : C, M.xSqNorm (((PA (c.question hm t)).map (f c)).op o)
            (((PB (c.question hm u)).map (g c)).op o)
        ≤ (Fintype.card (Content F m) : ℝ)⁻¹ *
            (2 * M.condFail (qldGame hm) PA PB (c.question hm t) (c.question hm u)) :=
          mul_le_mul_of_nonneg_left h2 hk
      _ = 2 * ((Fintype.card (Content F m) : ℝ)⁻¹ *
            M.condFail (qldGame hm) PA PB (c.question hm t) (c.question hm u)) := by ring
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [← Finset.mul_sum, show (172 : ℝ) * ε = 2 * (86 * ε) from by ring]
  exact mul_le_mul_of_nonneg_left (subtest_le hM hfail htu S) (by norm_num)

/-! ## The readings each rule compares

A rule of `fig:decider_pauli` compares a post-processing of Alice's answer with one of Bob's.
Each is named here, with `0` on answers of the wrong format --- which costs nothing, because the
format check rejects those before any rule runs, and `xSqNorm_sum_le_condFail` only needs
*accept implies agree*. -/

/-- The field element a point answer reports. -/
def rdVal : Answer F m d → F
  | .val a => a
  | _ => 0

/-- The value at `y` of an axis-parallel line answer, at the parameter of `y` on the line. -/
def rdAPoly (u₀ w y : Point F m) : Answer F m d → F
  | .apoly p => p.eval (MIPRE.LIDT.CL.lineParam u₀ w y)
  | _ => 0

/-- The value at `y` of a diagonal line answer. -/
def rdDPoly (u₀ w y : Point F m) : Answer F m d → F
  | .dpoly p => p.eval (MIPRE.LIDT.CL.lineParam u₀ w y)
  | _ => 0

/-- The low-degree encoding of a `(Pauli, W)` answer, evaluated at `y`: the paper's
`g_h(y)`. -/
def rdPauli (y : Point F m) : Answer F m d → F
  | .pauliAns h => MvPolynomial.eval y (MIPRE.LowDegree.ldEnc h)
  | _ => 0

/-- The bit a `(Pair, W)` or `Variable_j` answer reports. -/
def rdBit : Answer F m d → ZMod 2
  | .bit b => b
  | _ => 0

/-- The `W`-component of a `Pair` answer. -/
def rdBitPair (W : Bas) : Answer F m d → ZMod 2
  | .bitPair β => β W
  | _ => 0

/-- The trace probe `tr(a · r)` of a point answer: the two-outcome measurement the commutation
and Magic Square checks compare against. -/
def rdProbe (r : F) : Answer F m d → ZMod 2
  | .val a => prb a r
  | _ => 0

/-- The axis-parallel direction the seed selects. -/
def dirOf (hm : m ∣ Fintype.card F) (c : Content F m) : Point F m :=
  Pi.single (MIPRE.LIDT.CL.chi hm c.s) 1

/-- Bob's reading of an axis-parallel line answer, at the point the same content gives Alice. -/
def rdALineAt (hm : m ∣ Fintype.card F) (W : Bas) (c : Content F m) : Answer F m d → F :=
  rdAPoly (MIPRE.LIDT.CL.rep (dirOf hm c) (c.pt W)) (dirOf hm c) (c.pt W)

/-- Bob's reading of a diagonal line answer, at the point the same content gives Alice. -/
def rdDLineAt (hm : m ∣ Fintype.card F) (W : Bas) (c : Content F m) : Answer F m d → F :=
  rdDPoly (MIPRE.LIDT.CL.rep (MIPRE.LIDT.CL.zeroBelow (MIPRE.LIDT.CL.chi hm c.s) c.v) (c.pt W))
    (MIPRE.LIDT.CL.zeroBelow (MIPRE.LIDT.CL.chi hm c.s) c.v) (c.pt W)

/-! ## The commuting and anticommuting contents

Four rules are gated on `γ(ω)` and check nothing on the other value, so their statements carry
the gate as a restriction of the content average. -/

/-- The contents whose tuple is *commuting*, `γ(ω) = 0`. -/
def commSet : Finset (Content F m) := univ.filter fun c => gam c.omega = 0

/-- The contents whose tuple is *anticommuting*, `γ(ω) ≠ 0`. -/
def acommSet : Finset (Content F m) := univ.filter fun c => gam c.omega ≠ 0

omit [DecidableEq F] [NeZero m] in
theorem gam_eq_zero_of_mem_commSet {c : Content F m} (hc : c ∈ commSet) :
    gam c.omega = 0 := (Finset.mem_filter.mp hc).2

omit [DecidableEq F] [NeZero m] in
theorem gam_ne_zero_of_mem_acommSet {c : Content F m} (hc : c ∈ acommSet) :
    gam c.omega ≠ 0 := (Finset.mem_filter.mp hc).2

/-! ## The edges the rules live on -/

theorem adj_self' (t : Ty) : adj t t = true := adj_self t

theorem adj_point_aline (W : Bas) : adj (.point W) (.aline W) = true := by cases W <;> rfl

theorem adj_point_dline (W : Bas) : adj (.point W) (.dline W) = true := by cases W <;> rfl

theorem adj_point_pauli (W : Bas) : adj (.point W) (.pauli W) = true := by cases W <;> rfl

theorem adj_point_pairB (W : Bas) : adj (.point W) (.pairB W) = true := by cases W <;> rfl

theorem adj_pairB_pair (W : Bas) : adj (.pairB W) .pair = true := by cases W <;> rfl

theorem adj_pointX_var0 : adj (.point .X) (.var (v 0)) = true := by decide

theorem adj_pointZ_var4 : adj (.point .Z) (.var (v 4)) = true := by decide

/-! ## The items

Each is `agree_subtest_le` at a named edge with the two readings the rule compares. -/

section Items

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
  {ε : ℝ}

/-- The three components of an acceptance. -/
theorem of_accepts {x y : Question F m} {a b : Answer F m d}
    (h : accepts hm x y a b = true) :
    x.fmtOk a = true ∧ y.fmtOk b = true ∧ subtests hm x y a b = true := by
  rw [accepts, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Item 1, the consistency check.** At equal types the two players' measurements are
cross-party consistent at error `172 ε`, and so is any *common* reading of their answers: the
rule accepts only when the answers are equal, and equal answers have equal readings. That is the
data-processing inequality, and it comes for free from `agree_subtest_le` rather than as a
separate fact. -/
theorem item_consistency (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (t : Ty)
    {C : Type*} [Fintype C] [DecidableEq C] (φ : Answer F m d → C) :
    M.xPovmDist (fun _ : Content F m => (Fintype.card (Content F m) : ℝ)⁻¹)
        (fun c => (PA (c.question hm t)).map φ) (fun c => (PB (c.question hm t)).map φ)
      ≤ 172 * ε :=
  agree_subtest_le hM hfail (adj_self t) univ (fun _ => φ) (fun _ => φ)
    fun c _ a b h => by
      have hs := (of_accepts h).2.2
      rw [subtests, ite_eq_left rfl] at hs
      exact congrArg φ (of_decide_eq_true hs)

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- The parameter agreement a line-against-point acceptance yields. -/
theorem eval_eq_of_lowDeg {n : ℕ} {u₀ w y : Point F m} {p : LinePoly F n} {a : F}
    (h : lowDeg u₀ w y p a = true) : p.eval (MIPRE.LIDT.CL.lineParam u₀ w y) = a :=
  (of_decide_eq_true h).2 0

/-- **Item 2a, the low-degree check against an axis-parallel line.** The line polynomial,
evaluated at the parameter of the sampled point, agrees with the point answer, at error
`172 ε`. This is the seeded CL decider's own check (`lowDeg_eq_cl`). -/
theorem item_lowDeg_aline (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : F,
          M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.aline W))).map (rdALineAt hm W c)).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail (adj_point_aline W) univ (fun _ => rdVal) (rdALineAt hm W)
    fun c _ a b h => ?_
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨p, rfl⟩ := eq_apoly_of_fmtOk hfb
  have hs' : lowDeg (MIPRE.LIDT.CL.rep (dirOf hm c) (c.pt W)) (dirOf hm c) (c.pt W) p a'
      = true := by
    simpa [subtests, Question.ty, Content.question, pairTest, dirOf] using hs
  exact (eval_eq_of_lowDeg hs').symm

/-- **Item 2b, the low-degree check against a diagonal line.** -/
theorem item_lowDeg_dline (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : F,
          M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.dline W))).map (rdDLineAt hm W c)).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail (adj_point_dline W) univ (fun _ => rdVal) (rdDLineAt hm W)
    fun c _ a b h => ?_
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨p, rfl⟩ := eq_dpoly_of_fmtOk hfb
  have hs' : lowDeg
      (MIPRE.LIDT.CL.rep (MIPRE.LIDT.CL.zeroBelow (MIPRE.LIDT.CL.chi hm c.s) c.v) (c.pt W))
      (MIPRE.LIDT.CL.zeroBelow (MIPRE.LIDT.CL.chi hm c.s) c.v) (c.pt W) p a' = true := by
    simpa [subtests, Question.ty, Content.question, pairTest] using hs
  exact (eval_eq_of_lowDeg hs').symm

/-- **Item 3, Pauli basis consistency.** The low-degree encoding of the full `(Pauli, W)`
outcome, evaluated at the sampled point, agrees with the point answer. -/
theorem item_pauli_consistency (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : F,
          M.xSqNorm (((PA (c.question hm (.point W))).map rdVal).op o)
            (((PB (c.question hm (.pauli W))).map (rdPauli (c.pt W))).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail (adj_point_pauli W) univ (fun _ => rdVal)
    (fun c => rdPauli (c.pt W)) fun c _ a b h => ?_
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨h', rfl⟩ := eq_pauliAns_of_fmtOk hfb
  have hs' : MvPolynomial.eval (c.pt W) (MIPRE.LowDegree.ldEnc h') = a' := by
    simpa [subtests, Question.ty, Content.question, pairTest] using hs
  exact hs'.symm

/-- **Item 4, the commutation check**, on the commuting tuples: the `(Pair, W)` bit agrees with
the `W`-component of the `Pair` answer. On an anticommuting tuple the rule checks nothing, by
design, which is why the average is restricted. -/
theorem item_commutation (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c ∈ commSet, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : ZMod 2,
          M.xSqNorm (((PA (c.question hm (.pairB W))).map rdBit).op o)
            (((PB (c.question hm .pair)).map (rdBitPair W)).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail (adj_pairB_pair W) commSet (fun _ => rdBit)
    (fun _ => rdBitPair W) fun c hc a b h => ?_
  have hγ := gam_eq_zero_of_mem_commSet hc
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨b', rfl⟩ := eq_bit_of_fmtOk_pairB hfa
  obtain ⟨β, rfl⟩ := eq_bitPair_of_fmtOk hfb
  have hs' : b' = β W := by
    simpa [subtests, Question.ty, Content.question, pairTest, hγ] using hs
  exact hs'

/-- The trace probe of a point answer against the `W`-side qubit basis element of the
content. -/
def rdProbeAt (W : Bas) (c : Content F m) : Answer F m d → ZMod 2 :=
  rdProbe (c.omega.r W)

/-- **Item 5, commutation consistency**, on the commuting tuples: the trace probe of the point
answer agrees with the `(Pair, W)` bit. -/
theorem item_commutation_consistency (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ c ∈ commSet, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : ZMod 2,
          M.xSqNorm (((PA (c.question hm (.point W))).map (rdProbeAt W c)).op o)
            (((PB (c.question hm (.pairB W))).map rdBit).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail (adj_point_pairB W) commSet (rdProbeAt W)
    (fun _ => rdBit) fun c hc a b h => ?_
  have hγ := gam_eq_zero_of_mem_commSet hc
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨b', rfl⟩ := eq_bit_of_fmtOk_pairB hfb
  have hs' : prb a' (c.omega.r W) = b' := by
    simpa [subtests, Question.ty, Content.question, pairTest, hγ] using hs
  exact hs'

/-- **Item 7 for `X`, Magic Square consistency**, on the anticommuting tuples: the trace probe
of the `(Point, X)` answer agrees with the `Variable_1` bit --- `var 0` at this file's
`0`-indexing. -/
theorem item_ms_consistency_X (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) :
    ∑ c ∈ acommSet, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : ZMod 2,
          M.xSqNorm (((PA (c.question hm (.point .X))).map (rdProbeAt .X c)).op o)
            (((PB (c.question hm (.var (v 0)))).map rdBit).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail adj_pointX_var0 acommSet (rdProbeAt .X)
    (fun _ => rdBit) fun c hc a b h => ?_
  have hγ := gam_ne_zero_of_mem_acommSet hc
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨b', rfl⟩ := eq_bit_of_fmtOk_var hfb
  have hs' : prb a' c.omega.rX = b' := by
    simpa [subtests, Question.ty, Content.question, pairTest, hγ] using hs
  exact hs'

/-- **Item 7 for `Z`.** -/
theorem item_ms_consistency_Z (hM : ‖M.ψ‖ = 1)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) :
    ∑ c ∈ acommSet, (Fintype.card (Content F m) : ℝ)⁻¹ *
        ∑ o : ZMod 2,
          M.xSqNorm (((PA (c.question hm (.point .Z))).map (rdProbeAt .Z c)).op o)
            (((PB (c.question hm (.var (v 4)))).map rdBit).op o)
      ≤ 172 * ε := by
  refine agree_subtest_le hM hfail adj_pointZ_var4 acommSet (rdProbeAt .Z)
    (fun _ => rdBit) fun c hc a b h => ?_
  have hγ := gam_ne_zero_of_mem_acommSet hc
  obtain ⟨hfa, hfb, hs⟩ := of_accepts h
  obtain ⟨a', rfl⟩ := eq_val_of_fmtOk hfa
  obtain ⟨b', rfl⟩ := eq_bit_of_fmtOk_var hfb
  have hs' : prb a' c.omega.rZ = b' := by
    simpa [subtests, Question.ty, Content.question, pairTest, hγ] using hs
  exact hs'

end Items

end MIPRE.QLD

end

end
