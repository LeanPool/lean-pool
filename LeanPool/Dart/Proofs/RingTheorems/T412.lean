/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.RingProperties.P125.Def

/-! # Database of Ring Theory logic entry 000412 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000412`: *"ring is commutative AND ring is strongly `π`-regular `===>` ring is
Jacobson."*

All three properties are `SymmetricRingProperty`s and all three occurrences carry DART side code
`0`, so no sidedness is involved.

**Proof.** A commutative strongly `π`-regular ring has Krull dimension `0`: every prime is
maximal. Indeed let `P` be prime, `J ⊇ P` an ideal and `x ∈ J \ P`. Strong `π`-regularity
(`P45`, in the elementwise form `xⁿ = xⁿ⁺¹ y` with `n > 0`) gives `xⁿ (1 - x y) = 0 ∈ P`; since
`x ∉ P` and `n > 0`, `Ideal.IsPrime.pow_mem_iff_mem` gives `xⁿ ∉ P`, so `1 - x y ∈ P ⊆ J`, and
`1 = (1 - x y) + x y ∈ J` because `x ∈ J`. Hence `P` is maximal
(`Ideal.isMaximal_iff`), so `P.jacobson = P` (`Ideal.jacobson_eq_self_of_isMaximal`), which is
exactly `isJacobsonRing_iff_prime_eq`.

Note the argument only uses `π`-regularity in the weak sense that *some* power of `x` is divisible
by the next one — the "strong" one-sided witness is not needed beyond that, and commutativity does
the rest.

The zero ring is fine: it is commutative,
strongly `π`-regular, and vacuously Jacobson (it has no prime ideals). -/
@[dart_ring_theorem]
theorem T412 : P1 R ∧ P45 R → P125 R := by
  dsimp only [P1, P45, P125, SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, hsr⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine ⟨hcomm, ?_⟩
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  have hmax : P.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1), ?_⟩
    intro J x hPJ hxP hxJ
    obtain ⟨n, y, hn, hxy⟩ := hsr x
    have hzero : x ^ n * (1 - x * y) = 0 := by
      have : x ^ n * (x * y) = x ^ n := by
        rw [← mul_assoc, ← pow_succ, ← hxy]
      rw [mul_sub, mul_one, this, sub_self]
    have hmemP : (1 : R) - x * y ∈ P := by
      rcases hP.mem_or_mem (hzero ▸ P.zero_mem : x ^ n * (1 - x * y) ∈ P) with h | h
      · exact absurd ((hP.pow_mem_iff_mem n hn).mp h) hxP
      · exact h
    have : (1 : R) = (1 - x * y) + x * y := by ring
    rw [this]
    exact J.add_mem (hPJ hmemP) (J.mul_mem_right y hxJ)
  exact Ideal.jacobson_eq_self_of_isMaximal

end DartLean
