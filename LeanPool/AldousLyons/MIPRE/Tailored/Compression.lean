/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Tailored.Verifier

/-!
# Tailored compression with a tensor-product value gap

`TailoredGapCompression ℓ` is the compression contract used by the formalized halting reduction.
Soundness preserves a non-strict one-half bound on `valStar`, the supremum over all
finite-dimensional tensor-product strategies. In Paper II (Bowen, Chapman and Vidick,
arXiv:2501.00173), Theorems 2.53 and 4.34 bound the entanglement requirements of synchronous
strategies. Remark 2.55 describes preservation of a strict one-half gap for the synchronous
quantum value of Definition 2.21. Definition 3.61 defines the paper's non-synchronous value.

The contract records the following tailored verifier data and guarantees.

* the verifiers are tailored, so the output has two components depending on `λ` only — the
  sampler `S^λ` and the answer-length calculator `L^λ` — and the compression procedure computes
  the linear-constraints processor;
* the answer-length calculator never fails on the sampler's questions (`len_total`, the paper's
  "never decodes to `error`", II:1863), which the halting protocol spends once (II:1965, item 3:
  when the machine has halted, the game accepts every well-formatted answer);
* the lengths it outputs are bounded (`len_bound`), in place of `output_rejects_long`: the
  canonical decider rejects every answer of another length;
* completeness transports perfect Z-aligned permutation strategies commuting along edges
  (`TailoredVerifier.HasPerfectZPC`);
* a tensor-product value at most `1/2` for the input game at index `2^n` gives the same bound
  for the output game at index `n`. The halting argument uses the search verifier in
  `Tailored/Halting/Search.lean` for its base case.

The level `ℓ` is a parameter: the fixed point of the halting protocol has input and output at
the same level, that of `S^λ`.
-/

@[expose] public section

namespace MIPRE.Tailored

open Cost

/-- Tailored compression preserving a non-strict one-half gap in the full tensor-product
value. Paper II's Theorems 2.53 and 4.34 give the synchronous entanglement guarantees. -/
structure TailoredGapCompression (ℓ : ℕ) where
  /-- The universal constant above which the guarantees hold. -/
  C₀ : ℕ
  /-- The compressed sampler `S^λ`, depending only on `λ`. -/
  sampler : ℕ → CL.Sampler ℓ
  /-- Its program, computable from `λ` in time polynomial in the length of `λ`. -/
  samplerProg : PolyTimeFun ℕ Prog
  samplerProg_eq : ∀ lam : ℕ, samplerProg lam = (sampler lam).prog
  /-- The compressed answer-length calculator `L^λ`, depending only on `λ`. -/
  len : ℕ → Decider
  /-- Its program, computable from `λ` in time polynomial in the length of `λ`. -/
  lenProg : PolyTimeFun ℕ Prog
  lenProg_eq : ∀ lam : ℕ, lenProg lam = (len lam).prog
  /-- `Compress`: from the three programs of a tailored verifier and `λ`, the program of the
  compressed linear-constraints processor, in polynomial time. -/
  compress : PolyTimeFun ((Prog × Prog × Prog) × ℕ) Prog
  /-- The output on any input is a tailored verifier with the compressed sampler, the
  compressed answer-length calculator and the compressed linear-constraints processor. -/
  output : Prog × Prog × Prog → ℕ → TailoredVerifier ℓ
  output_sampler : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).sampler = sampler lam
  output_len : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).len = len lam
  output_lp : ∀ (V : Prog × Prog × Prog) (lam : ℕ), (output V lam).lp.prog = compress (V, lam)
  /-- The polynomial `poly(n, λ)` bounding the running times of the output at index `n`, the
  dimension of the compressed sampler, and the lengths. -/
  bound : Polynomial ℕ
  /-- The degree, in the size of the input, of the running times of the output. -/
  deg : ℕ
  sampler_time : ∀ lam n : ℕ, (sampler lam).TimeBoundAt n (bound.eval (n + lam)) deg
  sampler_dim : ∀ lam n : ℕ, (sampler lam).dim n ≤ bound.eval (n + lam)
  len_time : ∀ lam n : ℕ, (len lam).TimeBoundAt n (bound.eval (n + lam)) deg
  lp_time : ∀ (V : Prog × Prog × Prog) (lam n : ℕ),
    (output V lam).lp.TimeBoundAt n (bound.eval (n + lam)) deg
  /-- The lengths are at most `poly(n, λ)`. -/
  len_bound : ∀ lam n : ℕ, LenBound (len lam) n (bound.eval (n + lam))
  /-- The answer-length calculator halts on every question of the sampler. -/
  len_total : ∀ lam n : ℕ, LenTotal (len lam) n ((sampler lam).dim n)
  /-- **Completeness.** For a `λ`-bounded input and `n ≥ C₀`: a perfect Z-aligned permutation
  strategy commuting along edges for `𝒱_{2^n}` gives one for `𝒱'_n`. -/
  completeness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.HasPerfectZPC (2 ^ n) → (output V.progs lam).HasPerfectZPC n
  /-- For a `λ`-bounded input and `n ≥ C₀`, preserve the non-strict one-half bound from
  index `2^n` to index `n`. Both values range over all finite-dimensional tensor-product
  strategies. -/
  soundness : ∀ (V : TailoredVerifier ℓ) (lam n : ℕ), V.IsBounded lam → C₀ ≤ n →
    V.valStar (2 ^ n) ≤ 1 / 2 → (output V.progs lam).valStar n ≤ 1 / 2

end MIPRE.Tailored

end
