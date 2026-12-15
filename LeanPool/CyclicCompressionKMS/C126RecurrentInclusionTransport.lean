/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FaithfulSector
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Rectangular recurrent-inclusion transport for C126

The fixed-projection square argument is imported from `C126FaithfulSector`.

`J : Matrix C R ℂ` is an isometric inclusion of a recurrent space into the
full catalyst space, `P = J J†`. `W` acts on the full catalyst, while `w`
acts on the recurrent space. The actual no-leakage equation is
`W J = (J ⊗ I_E) w`. Its construction from a stationary faithful mixture
is an OPEN upstream obligation; it is an explicit premise here.

The main theorem derives `(Pa ⊗ I_E) W P = W Pa` from the RESTRICTED
equation `(p ⊗ I_E) w = w p`, where `Pa = J p J†`.
Neither full-input fixedness nor charge invariance is used.
-/

@[expose] public section

open scoped ComplexOrder Kronecker
open Matrix

namespace C126RecurrentInclusionTransport

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

/-- The condition that the matrix is a Hermitian idempotent. -/
abbrev OrthogonalProjection {n : Type*} [Fintype n] (p : Op n) : Prop :=
  C126FaithfulSector.OrthogonalProjection p

/-- The tensor product of a rectangular matrix with the identity on the environment. -/
def lift {m n E : Type*} [DecidableEq E] (A : Matrix m n ℂ) :
    Matrix (m × E) (n × E) ℂ := A ⊗ₖ (1 : Op E)

/-- The extension of a matrix from the included subspace to the ambient space. -/
def extend {C R : Type*} [Fintype R] (J : Matrix C R ℂ) (X : Op R) : Op C :=
  J * X * Jᴴ

/-- The compression of an ambient matrix to the included subspace. -/
def compress {C R : Type*} [Fintype C] (J : Matrix C R ℂ) (X : Op C) : Op R :=
  Jᴴ * X * J

/-- The support matrix of the inclusion, equal to the projection for an isometric inclusion. -/
def support {C R : Type*} [Fintype R] (J : Matrix C R ℂ) : Op C := J * Jᴴ

/-- The dual channel on the restricted space, obtained by pulling back the lifted observable. -/
def restrictedDual {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (w : Matrix (R × E) R ℂ) (X : Op R) : Op R :=
  wᴴ * lift X * w

/-- The full-space pullback of a lifted observable, compressed by the recurrent support projection
on both sides. -/
def recurrentDual {C E : Type*} [Fintype C] [Fintype E] [DecidableEq E]
    (P : Op C) (W : Matrix (C × E) C ℂ) (X : Op C) : Op C :=
  P * (Wᴴ * lift X * W) * P

section TensorBookkeeping

variable {l m n E : Type*} [Fintype m] [Fintype E] [DecidableEq E]

theorem lift_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    lift (E := E) (A * B) = lift A * lift B := by
  unfold lift
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype m] [Fintype E] in
theorem lift_conjTranspose (A : Matrix m n ℂ) :
    (lift (E := E) A)ᴴ = lift Aᴴ := by
  simp only [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem lift_projection [Fintype n] (p : Op n) (hp : OrthogonalProjection p) :
    OrthogonalProjection (lift (E := E) p) := by
  constructor
  · rw [lift_conjTranspose, hp.1]
  · rw [← lift_mul, hp.2]

omit [Fintype m] [Fintype E] in
/-- Product-coordinate changes are explicit equivalences, not an implicit
identification of different tensor index types. -/
theorem lift_reindex {m' n' : Type*} (f : m ≃ m') (g : n ≃ n')
    (A : Matrix m n ℂ) :
    lift (E := E) (Matrix.reindex f g A) =
      Matrix.reindex (f.prodCongr (Equiv.refl E))
        (g.prodCongr (Equiv.refl E)) (lift A) := by
  ext i j
  rfl

omit [Fintype m] in
/-- In particular an inert reference may be grouped with the consumed output.
Both sides have precisely the indicated product index types. -/
theorem reassociate_identity {B T : Type*} [DecidableEq B] [DecidableEq T]
    (A : Matrix m n ℂ) :
    Matrix.reindex (Equiv.prodAssoc m B T) (Equiv.prodAssoc n B T)
        ((A ⊗ₖ (1 : Op B)) ⊗ₖ (1 : Op T)) =
      A ⊗ₖ (1 : Op (B × T)) := by
  rw [Matrix.kronecker_assoc, Matrix.one_kronecker_one]

end TensorBookkeeping

section InclusionAlgebra

variable {C R : Type*} [Fintype C] [Fintype R]
  [DecidableEq C] [DecidableEq R]

omit [Fintype C] [DecidableEq C] [DecidableEq R] in
theorem support_hermitian (J : Matrix C R ℂ) : (support J)ᴴ = support J := by
  simp only [support, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq C] in
theorem support_projection (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) :
    OrthogonalProjection (support J) := by
  refine ⟨support_hermitian J, ?_⟩
  change (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ
  calc
    (J * Jᴴ) * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ := by
      simp only [Matrix.mul_assoc]
    _ = J * Jᴴ := by rw [hJ, Matrix.mul_one]

omit [Fintype C] [DecidableEq C] [DecidableEq R] in
theorem extend_conjTranspose (J : Matrix C R ℂ) (X : Op R) :
    (extend J X)ᴴ = extend J Xᴴ := by
  simp only [extend, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

omit [DecidableEq C] in
theorem extend_mul (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (X Y : Op R) :
    extend J X * extend J Y = extend J (X * Y) := by
  unfold extend
  calc
    (J * X * Jᴴ) * (J * Y * Jᴴ) =
        J * X * (Jᴴ * J) * Y * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = J * (X * Y) * Jᴴ := by simp only [hJ, Matrix.mul_one, Matrix.mul_assoc]

omit [Fintype C] [DecidableEq C] [DecidableEq R] in
theorem extend_zero (J : Matrix C R ℂ) : extend J (0 : Op R) = 0 := by
  simp only [extend, Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype C] [DecidableEq C] in
theorem extend_one (J : Matrix C R ℂ) : extend J (1 : Op R) = support J := by
  simp only [extend, support, Matrix.mul_one]

omit [DecidableEq C] in
theorem extend_projection (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (p : Op R) (hp : OrthogonalProjection p) :
    OrthogonalProjection (extend J p) := by
  constructor
  · rw [extend_conjTranspose, hp.1]
  · rw [extend_mul J hJ, hp.2]

omit [DecidableEq C] in
theorem support_extend (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (X : Op R) :
    support J * extend J X = extend J X := by
  unfold support extend
  calc
    (J * Jᴴ) * (J * X * Jᴴ) = J * (Jᴴ * J) * X * Jᴴ := by
      simp only [Matrix.mul_assoc]
    _ = J * X * Jᴴ := by rw [hJ, Matrix.mul_one]

omit [DecidableEq C] in
theorem extend_support (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (X : Op R) :
    extend J X * support J = extend J X := by
  unfold support extend
  calc
    (J * X * Jᴴ) * (J * Jᴴ) = J * X * (Jᴴ * J) * Jᴴ := by
      simp only [Matrix.mul_assoc]
    _ = J * X * Jᴴ := by rw [hJ, Matrix.mul_one]

omit [DecidableEq C] in
theorem extend_mul_inclusion (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (X : Op R) :
    extend J X * J = J * X := by
  unfold extend
  calc
    (J * X * Jᴴ) * J = J * X * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = J * X := by rw [hJ, Matrix.mul_one]

omit [DecidableEq C] in
theorem compress_extend (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (X : Op R) :
    compress J (extend J X) = X := by
  unfold compress extend
  calc
    Jᴴ * (J * X * Jᴴ) * J = (Jᴴ * J) * X * (Jᴴ * J) := by
      simp only [Matrix.mul_assoc]
    _ = X := by simp only [hJ, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq C] [DecidableEq R] in
theorem extend_compress (J : Matrix C R ℂ) (X : Op C) :
    extend J (compress J X) = support J * X * support J := by
  simp only [extend, compress, support, Matrix.mul_assoc]

omit [DecidableEq C] [DecidableEq R] in
theorem extend_compress_of_supported (J : Matrix C R ℂ) (X : Op C)
    (hX : support J * X * support J = X) : extend J (compress J X) = X := by
  rw [extend_compress, hX]

omit [DecidableEq C] in
/-- One-sided zero products transport in their given order; no self-adjointness
is needed here. Applying this twice gives ordinary projection orthogonality. -/
theorem extend_orthogonal (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (p q : Op R) (hpq : p * q = 0) : extend J p * extend J q = 0 := by
  rw [extend_mul J hJ, hpq, extend_zero]

end InclusionAlgebra

section PhysicalTransport

variable {C R E : Type*} [Fintype C] [Fintype R] [Fintype E]
  [DecidableEq C] [DecidableEq R] [DecidableEq E]

omit [Fintype R] [DecidableEq C] in
theorem lift_inclusion_isometry (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) :
    (lift (E := E) J)ᴴ * lift (E := E) J = 1 := by
  rw [lift_conjTranspose, ← lift_mul, hJ]
  exact Matrix.one_kronecker_one

omit [Fintype R] [DecidableEq C] [DecidableEq R] in
theorem lift_compression (J : Matrix C R ℂ) (X : Op C) :
    (lift (E := E) J)ᴴ * lift (E := E) X * lift (E := E) J = lift (E := E) (compress J X) := by
  simp only [compress, lift_mul, lift_conjTranspose]

omit [DecidableEq C] in
theorem lifted_extend_mul_inclusion (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (X : Op R) :
    lift (E := E) (extend J X) * lift (E := E) J = lift (E := E) J * lift (E := E) X := by
  rw [← lift_mul, extend_mul_inclusion J hJ, lift_mul]

omit [DecidableEq C] [DecidableEq R] in
/-- The actual no-leakage premise determines exactly W on recurrent inputs.
There is no condition on its action on transient input vectors. -/
theorem physical_on_support (J : Matrix C R ℂ)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) :
    W * support J = lift (E := E) J * w * Jᴴ := by
  change W * (J * Jᴴ) = lift (E := E) J * w * Jᴴ
  rw [← Matrix.mul_assoc, hnoLeak]

/-- Isometry of the restricted dilation follows from the physical isometry
and the isometric inclusion, rather than being added as a separate premise. -/
theorem restricted_isometry (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (hW : Wᴴ * W = 1)
    (w : Matrix (R × E) R ℂ) (hnoLeak : W * J = lift (E := E) J * w) :
    wᴴ * w = 1 := by
  have hleft : (W * J)ᴴ * (W * J) = 1 := by
    calc
      (W * J)ᴴ * (W * J) = Jᴴ * (Wᴴ * W) * J := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hJ]
  have hright : (lift (E := E) J * w)ᴴ * (lift (E := E) J * w) = wᴴ * w := by
    calc
      (lift (E := E) J * w)ᴴ * (lift (E := E) J * w) =
          wᴴ * ((lift (E := E) J)ᴴ * lift (E := E) J) * w := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = wᴴ * w := by rw [lift_inclusion_isometry J hJ, Matrix.mul_one]
  have heq := congrArg (fun A : Matrix (C × E) R ℂ => Aᴴ * A) hnoLeak
  rw [hleft, hright] at heq
  exact heq.symm

omit [DecidableEq C] in
/-- The central rectangular transport identity, for any restricted observable
that intertwines. In particular it applies to a fixed restricted projection.
The right support factor on the left is essential. -/
theorem full_intertwining (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w)
    (X : Op R) (hX : lift (E := E) X * w = w * X) :
    lift (E := E) (extend J X) * W * support J = W * extend J X := by
  calc
    lift (E := E) (extend J X) * W * support J =
        lift (E := E) (extend J X) * (lift (E := E) J * w * Jᴴ) := by
          rw [Matrix.mul_assoc, physical_on_support J W w hnoLeak]
    _ = (lift (E := E) (extend J X) * lift (E := E) J) * w * Jᴴ := by
      simp only [Matrix.mul_assoc]
    _ = (lift (E := E) J * lift (E := E) X) * w * Jᴴ := by
      rw [lifted_extend_mul_inclusion J hJ]
    _ = lift (E := E) J * (lift (E := E) X * w) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = lift (E := E) J * (w * X) * Jᴴ := by rw [hX]
    _ = (lift (E := E) J * w) * X * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = (W * J) * X * Jᴴ := by rw [← hnoLeak]
    _ = W * extend J X := by simp only [extend, Matrix.mul_assoc]

omit [DecidableEq C] in
/-- The corresponding full-space recurrent-support no-leakage equation is
also a consequence of the actual rectangular inclusion equation. -/
theorem recurrent_no_leakage (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) :
    lift (E := E) (support J) * W * support J = W * support J := by
  have hidentity : lift (E := E) (1 : Op R) = 1 := Matrix.one_kronecker_one
  have hi : lift (E := E) (1 : Op R) * w = w * (1 : Op R) := by
    rw [hidentity, Matrix.one_mul, Matrix.mul_one]
  simpa only [extend_one] using full_intertwining J hJ W w hnoLeak 1 hi

omit [DecidableEq C] [DecidableEq R] in
/-- Derives the embedded restricted dual formula for every full-C observable.
Full-C transient excursions inside X are retained by `compress J X`.
No fixedness assumption is used in this channel-transport theorem. -/
theorem recurrent_dual_transport (J : Matrix C R ℂ)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (X : Op C) :
    recurrentDual (support J) W X =
      extend J (restrictedDual w (compress J X)) := by
  calc
    recurrentDual (support J) W X =
        (W * support J)ᴴ * lift (E := E) X * (W * support J) := by
          simp only [recurrentDual, Matrix.conjTranspose_mul, support_hermitian,
            Matrix.mul_assoc]
    _ = (lift (E := E) J * w * Jᴴ)ᴴ * lift (E := E) X * (lift (E := E) J * w * Jᴴ) := by
      simp only [physical_on_support J W w hnoLeak]
    _ = J * (wᴴ * ((lift (E := E) J)ᴴ * lift (E := E) X * lift (E := E) J) * w) * Jᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = extend J (restrictedDual w (compress J X)) := by
      rw [lift_compression]
      rfl

omit [DecidableEq C] in
/-- Exact supported fixedness; this is NOT W†(Pa⊗I)W = Pa on full C. -/
theorem embedded_restricted_fixed (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (p : Op R)
    (hfixed : restrictedDual w p = p) :
    recurrentDual (support J) W (extend J p) = extend J p := by
  rw [recurrent_dual_transport J W w hnoLeak, compress_extend J hJ, hfixed]

omit [DecidableEq C] in
/-- The compressed fixedness used by the frozen faithful-sector draft is now
derived from actual restricted fixedness and no leakage. -/
theorem compressed_fixedness (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (p : Op R)
    (hfixed : restrictedDual w p = p) :
    (W * support J)ᴴ * lift (E := E) (extend J p) * (W * support J) = extend J p := by
  have h := embedded_restricted_fixed J hJ W w hnoLeak p hfixed
  simpa only [recurrentDual, Matrix.conjTranspose_mul, support_hermitian,
    Matrix.mul_assoc] using h

end PhysicalTransport

section MainInductionInterfaces

variable {C R E : Type*} [Fintype C] [Fintype R] [Fintype E]
  [DecidableEq C] [DecidableEq R] [DecidableEq E]

/-- The required full-C sector equation, now from actual restricted projection
fixedness. The full physical W is constrained only by isometry and no leakage. -/
theorem sector_preserved_from_restricted_fixed
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (hW : Wᴴ * W = 1)
    (w : Matrix (R × E) R ℂ) (hnoLeak : W * J = lift (E := E) J * w)
    (p : Op R) (hp : OrthogonalProjection p) (hfixed : restrictedDual w p = p) :
    ((extend J p) ⊗ₖ (1 : Op E)) * W * support J = W * extend J p := by
  have hw : wᴴ * w = 1 := restricted_isometry J hJ W hW w hnoLeak
  have hsector : lift (E := E) p * w = w * p :=
    C126FaithfulSector.fixed_projection_intertwining w hw (lift (E := E) p) p
      (lift_projection p hp) hp hfixed
  exact full_intertwining J hJ W w hnoLeak p hsector

omit [DecidableEq C] in
/-- A full-C observable supported on P is fixed exactly when its actual
restricted representative is fixed. No full-input channel fixedness is added. -/
theorem supported_fixed_iff (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (X : Op C)
    (hX : support J * X * support J = X) :
    recurrentDual (support J) W X = X ↔
      restrictedDual w (compress J X) = compress J X := by
  constructor
  · intro hfixed
    have h := congrArg (compress J) hfixed
    rw [recurrent_dual_transport J W w hnoLeak, compress_extend J hJ] at h
    exact h
  · intro hfixed
    rw [recurrent_dual_transport J W w hnoLeak, hfixed,
      extend_compress_of_supported J X hX]

omit [DecidableEq C] in
/-- Actual restricted centrality transports to the supported fixed algebra
needed by the full-charge induction. This does not assume the desired
full-C centrality implication as a renamed premise. -/
theorem supported_fixed_centrality (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (p : Op R)
    (hcentral : ∀ Y : Op R, restrictedDual w Y = Y → p * Y = Y * p)
    (X : Op C) (hX : support J * X * support J = X)
    (hfixed : recurrentDual (support J) W X = X) :
    extend J p * X = X * extend J p := by
  have hrestricted := (supported_fixed_iff J hJ W w hnoLeak X hX).mp hfixed
  have hc := hcentral (compress J X) hrestricted
  have hext : extend J (compress J X) = X := extend_compress_of_supported J X hX
  calc
    extend J p * X = extend J p * extend J (compress J X) := by rw [hext]
    _ = extend J (p * compress J X) := extend_mul J hJ _ _
    _ = extend J (compress J X * p) := by rw [hc]
    _ = extend J (compress J X) * extend J p := (extend_mul J hJ _ _).symm
    _ = X * extend J p := by rw [hext]

end MainInductionInterfaces

end C126RecurrentInclusionTransport

-- Exact owned-theorem ordinary axiom audits.
