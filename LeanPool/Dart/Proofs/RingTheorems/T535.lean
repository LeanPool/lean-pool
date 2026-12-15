/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P167.Def
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension

/-! # Database of Ring Theory logic entry 000535 -/

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T535` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** A torch's unique-minimal-prime `P` (`Torch.IsTorch`'s second clause: `P` is prime and
`P ≤ Q` for every prime `Q`) is maximal once `ringKrullDim R = 0`, since dimension `0` means every
prime is maximal (`Ideal.isMaximal_of_isPrime` under `Ring.KrullDimLE 0 R`). Combined with
`P ≤ Q` for *every* prime `Q`, maximality of `P` forces `Q = P` for every maximal ideal `Q`
(`Ideal.IsMaximal.eq_of_le`), i.e. `P` is `R`'s unique maximal ideal, so `R` is local
(`IsLocalRing.of_unique_max_ideal`) — contradicting a torch's first clause `¬ IsLocalRing R`. -/
theorem T535_comm : ringKrullDim R = 0 → ¬ P167 R := by
  intro hd h
  obtain ⟨hcomm, hnl, ⟨P, hPp, hPmin, -, -, -⟩, -, -⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hKD : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hd.le
  have hPmax : P.IsMaximal := Ideal.isMaximal_of_isPrime P
  exact hnl (IsLocalRing.of_unique_max_ideal
    ⟨P, hPmax, fun J hJ => (hPmax.eq_of_le hJ.ne_top (hPmin J hJ.isPrime)).symm⟩)

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000535`: *"has Krull dimension (classical) 0 `===>` ring is not torch."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P167`'s first component (a torch is commutative); there `ringClassicalKrullDim`
is Mathlib's `ringKrullDim` (`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to
`T535_comm`. -/
@[dart_ring_theorem]
theorem T535 : ringClassicalKrullDim R = 0 → ¬ P167 R := by
  intro hd h
  let : CommRing R := @IsMulCommutative.instCommRing R _ h.1
  exact T535_comm ((ringClassicalKrullDim_eq_ringKrullDim R).symm.trans hd) h

end Ring

end DartLean
