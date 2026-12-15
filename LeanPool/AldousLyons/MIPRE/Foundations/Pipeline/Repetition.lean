/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Pipeline.Budget
public import LeanPool.AldousLyons.MIPRE.Foundations.GapCompression

/-!
# Parallel repetition of normal form verifiers, as a hypothesis

Blueprint `thm:parallel-repetition` (paper `parallel_amplification.tex`, `thm:repetition`, in
its direct rather than anchored form; ledger nodes `1.4`, `1.4.3`, `1.4.3.1`), stated as the
data the theorem provides: the structure `Repetition ℓ`. Its inhabitation is the theorem: the
game-level direct repetition theorem `thm:direct-repetition-q`
(`MIPRE.Repetition.quantumValue_repeat_le`, vendored) packaged at the level of verifiers — a
sampler running `k(n)` independent copies of the input sampler, a decider parsing a
self-delimiting `k(n)`-tuple of answers and running the input decider on every coordinate.
Nothing here proves it. The composition `MIPRE.GapCompression.ofPipeline` consumes an
instance at `ℓ = 7`.

The reading of the paper's statement in the vocabulary of `MIPRE.Verifier`:

* `ComputeParrepVerifier` takes `(𝒱, ℓ, λ, τ)`; the number of repetitions is
  `k(n) = (λn)^τ`, read as `2^{τ(|λ| + |n|)}` with `|·|` the bit length — the power of two just
  above `(λn)^τ` (`Nat.size`), which a program of the ambient model writes down by a walk over
  the bits of `λ` and `n`, where the paper's expression would need multiplication. The repeated
  decider parses each coordinate of an answer against a length `2^{β(|λ| + |n|)}` — the paper's
  `B_𝒟(n)`, read from the timeout-counter form of the decider there, and a further parameter
  `β` here — so the procedure is a polynomial-time function of the input programs and
  `(λ, τ, β)` (`compute`); the repeated sampler depends only on the input sampler and `(λ, τ)`
  (`sampler`).
* The complexity clause bounds the output at index `n` by a polynomial in `k(n)`, the parse
  length, the input's budget at `n`, the input's description length, the raw parameters and the
  input's cost on the dimension query (`Repetition.arg`; the paper's
  `poly(k(n), TIME_𝒮(n))` and `poly(k(n), B_𝒟(n))`), at a degree affine in the input's — the
  repeated decider runs the input decider through the universal machine, whose overhead is
  polynomial — and the answers it accepts by a polynomial in `k(n)` and the parse length alone.
* Completeness: a value-`1` PCC strategy for `𝒱_n` gives one for `𝒱^rep_n`.
* Soundness: `val*(𝒱_n) ≤ 1 - ε` gives `val*(𝒱^rep_n) ≤ exp(-c ε^13 k(n) / (B + 1))`, with
  `B = 2^{β(|λ| + |n|)}` the parse length: `thm:direct-repetition-q` with `log(|𝒜||ℬ|) ≤ 2(B + 1)`
  for answer alphabets of strings of length at most `B`, the constant `c` absorbing the
  factor `3`. The exponent `13` is the vendored theorem's.

Answer alphabets: `𝒱_n` is read with answers of length at most the parse length, so that the
repeated game is exactly the direct repetition of `𝒱_n` at that alphabet, and `𝒱^rep_n` with
answers of length at most its own bound, beyond which its decider rejects.
-/

@[expose] public section

namespace MIPRE

open Cost

namespace Repetition

/-- The number of repetitions `k(n) = 2^{τ(|λ| + |n|)}`, at least `(λn + 1)^τ`. -/
abbrev reps (lam tau n : ℕ) : ℕ := 2 ^ (tau * (Nat.size lam + Nat.size n))

/-- The length against which each coordinate of an answer is parsed: `2^{β(|λ| + |n|)}`, at
least `(λn + 1)^β` and at most `(λn + 1)^{6β}` for `λ, n ≥ 1`. -/
abbrev parseBound (lam beta n : ℕ) : ℕ := 2 ^ (beta * (Nat.size lam + Nat.size n))

/-- The argument of the polynomial bounding the running times of the output at index `n`: the
repetition count, the parse length, the input's budget and description length, the raw
parameters `λ, τ, β, n` (the paper's `poly(k(n), TIME_𝒮(n))` dominates them when `τ ≥ 1`; here
they are added, since `τ = 0` is allowed), and `10^{R.k}`, the input's time on the dimension
query — an input of fixed size `9`, which the output asks on every input of its own,
including the empty one, and whose cost at degree `R.k` no polynomial in the other quantities
dominates. -/
abbrev arg (lam tau beta n : ℕ) (R : Budget) (s : ℕ) : ℕ :=
  reps lam tau n + parseBound lam beta n + R.S + R.d + R.D + R.B + s + lam + tau + beta + n +
    10 ^ R.k

/-- The argument of the polynomial bounding the answers of the output at index `n`. -/
abbrev ansArg (lam tau beta n : ℕ) : ℕ := reps lam tau n + parseBound lam beta n

/-- The soundness bound `exp(-c ε^13 k / (B + 1))`. -/
noncomputable def soundBound (c ε : ℝ) (k B : ℕ) : ℝ :=
  Real.exp (-(c * ε ^ 13 * (k : ℝ) / ((B : ℝ) + 1)))

/-- The soundness bound is antitone in the constant. -/
theorem soundBound_anti {c c' ε : ℝ} (hc : c ≤ c') (hε : 0 ≤ ε) (k B : ℕ) :
    soundBound c' ε k B ≤ soundBound c ε k B := by
  unfold soundBound
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hB : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  refine div_le_div_of_nonneg_right ?_ hB.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hε _))
    (Nat.cast_nonneg _)

end Repetition

/-- **Parallel repetition of normal form verifiers** (blueprint `thm:parallel-repetition`) for
`ℓ`-level inputs: the data of the procedure `ComputeParrepVerifier` together with the
guarantees of the theorem. An instance of this structure is the theorem. -/
structure Repetition (ℓ : ℕ) where
  /-- The constant of the soundness exponent. -/
  c : ℝ
  c_pos : 0 < c
  /-- The polynomial bounding the running times and dimension of the output. -/
  bound : Polynomial ℕ
  /-- The polynomial bounding the length of the answers the output accepts, in `k(n)` and the
  parse length. -/
  ansBound : Polynomial ℕ
  /-- The degree multiplier of the output's running times. -/
  deg : ℕ
  /-- The repeated sampler, a function of the input sampler and `(λ, τ)`. -/
  sampler : CL.Sampler ℓ → ℕ → ℕ → CL.Sampler ℓ
  /-- Its program, computable from the input sampler's program and `(λ, τ)` in polynomial
  time. -/
  samplerProg : PolyTimeFun (Prog × ℕ × ℕ) Prog
  samplerProg_eq : ∀ (S : CL.Sampler ℓ) (lam tau : ℕ),
    samplerProg (S.prog, lam, tau) = (sampler S lam tau).prog
  /-- `ComputeParrepVerifier`: the repeated decider, from the input programs and `(λ, τ, β)`,
  in polynomial time. -/
  compute : PolyTimeFun ((Prog × Prog) × ℕ × ℕ × ℕ) Prog
  /-- The output on a normal form input, at parameters `(λ, τ, β)`. -/
  output : Verifier ℓ → ℕ → ℕ → ℕ → Verifier ℓ
  output_sampler : ∀ (V : Verifier ℓ) (lam tau beta : ℕ),
    (output V lam tau beta).sampler = sampler V.sampler lam tau
  output_decider : ∀ (V : Verifier ℓ) (lam tau beta : ℕ),
    (output V lam tau beta).decider.prog =
      compute ((V.sampler.prog, V.decider.prog), lam, tau, beta)
  /-- The complexity clause: within a polynomial of `k(n)`, the parse length, the input's
  budget and the input's description length, at degree `deg (k + 1)`, and answers within a
  polynomial of `k(n)` and the parse length. -/
  within : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (R : Budget), V.Within n R →
    (output V lam tau beta).Within n
      ⟨bound.eval (Repetition.arg lam tau beta n R V.size),
        bound.eval (Repetition.arg lam tau beta n R V.size),
        bound.eval (Repetition.arg lam tau beta n R V.size), deg * (R.k + 1),
        ansBound.eval (Repetition.ansArg lam tau beta n)⟩
  /-- **Completeness.** -/
  completeness : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ),
    V.HasPerfectPCC n (Repetition.parseBound lam beta n) →
    (output V lam tau beta).HasPerfectPCC n (ansBound.eval (Repetition.ansArg lam tau beta n))
  /-- **Soundness.** `val*(𝒱_n) ≤ 1 - ε` gives `val*(𝒱^rep_n) ≤ exp(-c ε^13 k(n) / (B + 1))`. -/
  soundness : ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    V.valStar n (Repetition.parseBound lam beta n) ≤ 1 - ε →
    (output V lam tau beta).valStar n (ansBound.eval (Repetition.ansArg lam tau beta n)) ≤
      Repetition.soundBound c ε (Repetition.reps lam tau n) (Repetition.parseBound lam beta n)

/-- **The soundness clause of parallel repetition in a value model**: the field `soundness` with
the value `val*` replaced by the model's. The field is the tensor-product case
(`Repetition.soundIn_tensor`); the commuting-operator case is what Phase 2 of
`planning/mipco-track.md` proves, from the vendored `commutingOperatorValue_repeat_le`. -/
def Repetition.SoundIn {ℓ : ℕ} (R : Repetition ℓ) (ω : ValueModel) : Prop :=
  ∀ (V : Verifier ℓ) (lam tau beta n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    V.val ω n (Repetition.parseBound lam beta n) ≤ 1 - ε →
    (R.output V lam tau beta).val ω n (R.ansBound.eval (Repetition.ansArg lam tau beta n)) ≤
      Repetition.soundBound R.c ε (Repetition.reps lam tau n) (Repetition.parseBound lam beta n)

/-- The soundness clause of parallel repetition is soundness in the tensor-product model. -/
theorem Repetition.soundIn_tensor {ℓ : ℕ} (R : Repetition ℓ) : R.SoundIn .tensor :=
  R.soundness

/-- **The same procedure with a smaller soundness constant.** Every clause survives: soundness
because the bound is antitone in the constant (`Repetition.soundBound_anti`). This is how one
procedure serves two value models whose repetition theorems have different constants: the
exponent `τ` of the compression is chosen against the smaller one. -/
def Repetition.withConst {ℓ : ℕ} (R : Repetition ℓ) (c : ℝ) (hc : 0 < c) (hle : c ≤ R.c) :
    Repetition ℓ :=
  { R with
    c := c
    c_pos := hc
    soundness := fun V lam tau beta n ε hε hε1 h =>
      (R.soundness V lam tau beta n ε hε hε1 h).trans (Repetition.soundBound_anti hle hε.le _ _) }

/-- Lowering the constant keeps soundness in every value model. -/
theorem Repetition.SoundIn.withConst {ℓ : ℕ} {R : Repetition ℓ} {ω : ValueModel}
    (h : R.SoundIn ω) (c : ℝ) (hc : 0 < c) (hle : c ≤ R.c) : (R.withConst c hc hle).SoundIn ω :=
  fun V lam tau beta n ε hε hε1 hV =>
    (h V lam tau beta n ε hε hε1 hV).trans (Repetition.soundBound_anti hle hε.le _ _)

end MIPRE

end
