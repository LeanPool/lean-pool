/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIPrimeUniformDimension
public import LeanPool.Dart.Proofs.RingTheorems.T29
public import LeanPool.Dart.Proofs.RingTheorems.T100046
public import LeanPool.Dart.Proofs.RingTheorems.T100188

/-! # `T100138` — a prime PI ring is left and right Goldie

**Citation** (`T100138/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS Math. Surveys and Monographs 65 (1999), Corollary 15.7A, p. 224
(Posner–Rowen), deduced there from Posner's theorem (central localization, central polynomials).

**Proof used here** (no central polynomials, no Posner localization): Posner's original route of
verifying the Goldie conditions directly, as in L. H. Rowen, *Ring Theory*, Vol. II, Academic
Press (1988), §6.1, Exercises 17 and 17′.
* finite left uniform dimension, in fact `udim ≤ d - 1` for an identity of degree `d`:
  `P51.P85_left_of_P9_of_P51` (`DartLean/Slop/PI/PIPrimeUniformDimension.lean`);
* left nonsingular: `T100188` (semiprime PI ⟹ nonsingular);
* finite uniform dimension + nonsingular ⟹ ACC on left annihilators: `T100046_mirror`.
The right-hand half is the same argument in `Rᵐᵒᵖ`, which is again prime and PI.

**Scope.**  `prime` cannot be weakened to `semiprime` (an
infinite product of fields is commutative, semiprime and not Goldie).  The helper file also
records the quantitative bound `udim R ≤ d - 1` (`P51.false_of_iSupIndep`), which DaRT cannot
express.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Left half of **T100138**: a prime PI ring is left Goldie. -/
theorem T100138_left (hp : P9 R) (hpi : P51 R) : P86.left R :=
  T100046_mirror ⟨P51.P85_left_of_P9_of_P51 hp hpi, T100188 ⟨(T29 hp), hpi⟩⟩

/-- **T100138** (Faith, *Rings and Things*, Cor. 15.7A, Posner–Rowen): a prime ring satisfying a
polynomial identity is left and right Goldie. -/
@[dart_ring_theorem]
theorem T100138 :
    P9 R ∧ P51 R → P86.left R ∧ P86.right R :=
  fun ⟨hp, hpi⟩ => ⟨T100138_left hp hpi, T100138_left (R := Rᵐᵒᵖ) (P9.symmetric hp)
    (P51.symmetric hpi)⟩

end DartLean
