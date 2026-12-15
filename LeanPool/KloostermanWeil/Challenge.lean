/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KloostermanWeil.Weil.ChineseRemainderAndCompletion
public import LeanPool.KloostermanWeil.Weil.Contracts
public import LeanPool.KloostermanWeil.Weil.PrimeKloosterman
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_weil1948_bound :
    KloostermanWeil.Weil1948PrimeKloostermanBound :=
  sorry

public theorem problem_kloostermanUnitSum_crt :
    ∀ {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
      (hcop : m.Coprime n) (a b : ZMod (m * n)),
      KloostermanWeil.kloostermanUnitSum (m * n) a b =
        KloostermanWeil.kloostermanUnitSum m
            (HMul.hMul (α := ZMod m) (↑(KloostermanWeil.crtLeftCoeff m n) : ZMod m)
              ((ZMod.chineseRemainder hcop : ZMod (m * n) → ZMod m × ZMod n) a).1)
            (HMul.hMul (α := ZMod m) (↑(KloostermanWeil.crtLeftCoeff m n) : ZMod m)
              ((ZMod.chineseRemainder hcop : ZMod (m * n) → ZMod m × ZMod n) b).1) *
          KloostermanWeil.kloostermanUnitSum n
            (HMul.hMul (α := ZMod n) (↑(KloostermanWeil.crtRightCoeff m n) : ZMod n)
              ((ZMod.chineseRemainder hcop : ZMod (m * n) → ZMod m × ZMod n) a).2)
            (HMul.hMul (α := ZMod n) (↑(KloostermanWeil.crtRightCoeff m n) : ZMod n)
              ((ZMod.chineseRemainder hcop : ZMod (m * n) → ZMod m × ZMod n) b).2) :=
  sorry

public theorem problem_centeredReducedIntervalSum_bound :
    ∀ {A q : ℕ} (hq : 0 < q),
      Squarefree q →
        ∀ (x : ZMod (KloostermanWeil.reducedModulus A q)) (L : ℕ),
          ‖@KloostermanWeil.centeredIntervalSum (KloostermanWeil.reducedModulus A q)
                { out := Nat.ne_of_gt (KloostermanWeil.reducedModulus_pos hq) :
                  NeZero (KloostermanWeil.reducedModulus A q) }
                (↑(KloostermanWeil.reducedNumerator A q) :
                  ZMod (KloostermanWeil.reducedModulus A q))
                x L‖ ≤
            2 ^ (KloostermanWeil.reducedModulus A q).primeFactors.card *
                √(↑(KloostermanWeil.reducedModulus A q) : ℝ) *
              (1 + Real.log (↑(KloostermanWeil.reducedModulus A q) : ℝ)) :=
  sorry
