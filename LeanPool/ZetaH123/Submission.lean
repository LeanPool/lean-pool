/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ZetaH123.H1
public import LeanPool.ZetaH123.Lem41
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem :
    ∀ (q d k : ℕ),
      Nat.Prime q →
        ∃ (kstar : Fin (d + 1) → ℕ),
          ZetaH123.H1.Admissible q d k kstar ∧
            (∀ (kk : Fin (d + 1) → ℕ),
                ZetaH123.H1.Admissible q d k kk →
                  ZetaH123.H1.F q d kk ≤ ZetaH123.H1.F q d kstar) ∧
              ∀ (kk : Fin (d + 1) → ℕ),
                ZetaH123.H1.Admissible q d k kk →
                  (∀ (kk' : Fin (d + 1) → ℕ),
                      ZetaH123.H1.Admissible q d k kk' →
                        ZetaH123.H1.F q d kk' ≤ ZetaH123.H1.F q d kk) →
                    kk = kstar :=
  _root_.ZetaH123.H1.main_theorem

public theorem problem_main :
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] (p f d k : ℕ),
      Nat.Prime p →
        1 ≤ f →
          1 ≤ d →
            0 < k →
              CharP Fq p →
                Fintype.card Fq = p ^ f →
                  ∃ (c : (Fin d → ℕ) → Fq),
                    (∀ (m : Fin d → ℕ),
                        ZetaH123.Lem41.Tindex p (Fintype.card Fq) d (k - 1) m → c m ≠ 0) ∧
                      ∀ (n : ℤ),
                        HahnSeries.coeff (ZetaH123.Lem41.Sdk Fq d k) n =
                          ∑ᶠ (m : Fin d → ℕ) (_ :
                            Membership.mem (γ := Set (Fin d → ℕ))
                              {m : Fin d → ℕ |
                                ZetaH123.Lem41.Tindex p (Fintype.card Fq) d (k - 1) m ∧
                                  HAdd.hAdd (α := ℤ) (↑(d * k) : ℤ)
                                      (↑(ZetaH123.Lem41.weight d m) : ℤ) =
                                    n}
                              m),
                            c m :=
  _root_.ZetaH123.Lem41.main
