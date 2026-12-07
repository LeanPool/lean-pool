/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualFixedCoboundarySplitting
public import LeanPool.CyclicCompressionKMS.C126StationaryComplementaryOutput
public import Mathlib.Tactic.Abel

/-!
Current supervised status: focused kernel acceptance, before this comment-only
revision's complete cold validation. ActualErgodicSplitting is CONSTRUCTED below from faithful
trace/rank-nullity. Generic helper interfaces retain explicit S; final actual stationary-output
endpoints supply the constructed witness. Center span is explicitly given only in the named
given-span endpoints.

Original draft wording and failures remain frozen in the case acceptance
evidence. Any remaining historical draft-status comment describes that earlier
development; current exact scope and prerequisites are those stated here.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126ActualStationaryComplementCenter

open C126FaithfulSector C126FixedAlgebraKrausCommutant C126ActualFixedCoboundarySplitting
open C126StationaryComplementaryOutput

variable {n e : Type*}
variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

/-- Membership in the center of the ACTUAL fixed algebra, as an explicit
predicate on ambient matrices. The accepted fixed-algebra construction proves
that the actual fixed carrier is a star algebra under the hypotheses below. -/
def ActualFixedCenter (W : Matrix (n × e) n ℂ) (Y : Op n) : Prop :=
  dual W Y = Y ∧ ∀ A : Op n, dual W A = A → A * Y = Y * A

/-- Generic fixed/coboundary splitting interface. The theorem
actualErgodicSplitting immediately below constructs it from faithful stationarity
and the actual isometry. It is a direct-sum statement, not complementary-output
equality. Generic helpers accept S; actual endpoints supply that witness. -/
structure ActualErgodicSplitting (W : Matrix (n × e) n ℂ) : Prop where
  decompose : ∀ X : Op n, ∃ Y : Op n,
    dual W Y = Y ∧ ∃ Z : Op n, X = Y + (Z - dual W Z)
  fixed_coboundary_zero : ∀ Y Z : Op n,
    dual W Y = Y → Y = Z - dual W Z → Y = 0

/-- Actual splitting witness from the accepted faithful trace/rank-nullity proof. -/
theorem actualErgodicSplitting
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    ActualErgodicSplitting W where
  decompose := actual_fixed_coboundary_decompose σ hσ W hW hstationary
  fixed_coboundary_zero := actual_fixed_coboundary_zero σ hσ W hW hstationary

/-- The unique fixed representative modulo actual coboundaries. The splitting
is explicit input, so choosing this matrix does not claim mean-ergodic closure. -/
noncomputable def ergodicPart
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W) (X : Op n) : Op n :=
  Classical.choose (S.decompose X)

omit [DecidableEq n] in
theorem ergodicPart_spec
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W) (X : Op n) :
    dual W (ergodicPart W S X) = ergodicPart W S X ∧
      ∃ Z : Op n, X = ergodicPart W S X + (Z - dual W Z) :=
  Classical.choose_spec (S.decompose X)

omit [DecidableEq n] in
/-- The only uniqueness argument used below is the generic absence of a fixed
coboundary, i.e. absence of a Jordan chain at eigenvalue one. -/
theorem fixed_representatives_unique
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W)
    (X Y₁ Y₂ Z₁ Z₂ : Op n)
    (hY₁ : dual W Y₁ = Y₁) (hY₂ : dual W Y₂ = Y₂)
    (h₁ : X = Y₁ + (Z₁ - dual W Z₁))
    (h₂ : X = Y₂ + (Z₂ - dual W Z₂)) : Y₁ = Y₂ := by
  have h₁' : Y₁ = X - (Z₁ - dual W Z₁) := by rw [h₁]; abel
  have h₂' : Y₂ = X - (Z₂ - dual W Z₂) := by rw [h₂]; abel
  have hfixed : dual W (Y₁ - Y₂) = Y₁ - Y₂ := by
    rw [actual_dual_sub, hY₁, hY₂]
  have hdiff : Y₁ - Y₂ = (Z₂ - Z₁) - dual W (Z₂ - Z₁) := by
    rw [h₁', h₂', actual_dual_sub]
    abel
  exact sub_eq_zero.mp
    (S.fixed_coboundary_zero (Y₁ - Y₂) (Z₂ - Z₁) hfixed hdiff)

omit [DecidableEq n] in
theorem ergodicPart_eq_of_fixed_representative
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W)
    (X Y Z : Op n) (hY : dual W Y = Y)
    (hrep : X = Y + (Z - dual W Z)) : ergodicPart W S X = Y := by
  rcases (ergodicPart_spec W S X).2 with ⟨Z₀, hZ₀⟩
  exact (fixed_representatives_unique W S X Y (ergodicPart W S X) Z Z₀
    hY (ergodicPart_spec W S X).1 hrep hZ₀).symm

/-- Bimodularity of the actual ergodic part is DERIVED from actual T
bimodularity and uniqueness; it is not included in the splitting premise. -/
theorem ergodicPart_left_module
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (A X : Op n) (hA : dual W A = A) :
    ergodicPart W S (A * X) = A * ergodicPart W S X := by
  rcases (ergodicPart_spec W S X).2 with ⟨Z, hZ⟩
  apply ergodicPart_eq_of_fixed_representative W S (A * X)
    (A * ergodicPart W S X) (A * Z)
  · rw [actual_dual_left_module σ hσ W hW hstationary A
      (ergodicPart W S X) hA, (ergodicPart_spec W S X).1]
  · calc
      A * X = A * (ergodicPart W S X + (Z - dual W Z)) :=
        congrArg (fun Q => A * Q) hZ
      _ = A * ergodicPart W S X + (A * Z - dual W (A * Z)) := by
        rw [Matrix.mul_add, Matrix.mul_sub,
          actual_dual_left_module σ hσ W hW hstationary A Z hA]

theorem ergodicPart_right_module
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (X A : Op n) (hA : dual W A = A) :
    ergodicPart W S (X * A) = ergodicPart W S X * A := by
  rcases (ergodicPart_spec W S X).2 with ⟨Z, hZ⟩
  apply ergodicPart_eq_of_fixed_representative W S (X * A)
    (ergodicPart W S X * A) (Z * A)
  · rw [actual_dual_right_module σ hσ W hW hstationary
      (ergodicPart W S X) A hA, (ergodicPart_spec W S X).1]
  · calc
      X * A = (ergodicPart W S X + (Z - dual W Z)) * A :=
        congrArg (fun Q => Q * A) hZ
      _ = ergodicPart W S X * A + (Z * A - dual W (Z * A)) := by
        rw [Matrix.add_mul, Matrix.sub_mul,
          actual_dual_right_module σ hσ W hW hstationary Z A hA]

/-- An actual commutant element projects into the ACTUAL fixed center. -/
theorem ergodicPart_central_of_commutes
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (X : Op n)
    (hcommutes : ∀ A : Op n, dual W A = A → A * X = X * A) :
    ActualFixedCenter W (ergodicPart W S X) := by
  refine ⟨(ergodicPart_spec W S X).1, ?_⟩
  intro A hA
  calc
    A * ergodicPart W S X = ergodicPart W S (A * X) :=
      (ergodicPart_left_module σ hσ W hW hstationary S A X hA).symm
    _ = ergodicPart W S (X * A) := congrArg (ergodicPart W S) (hcommutes A hA)
    _ = ergodicPart W S X * A :=
      ergodicPart_right_module σ hσ W hW hstationary S X A hA

/-- The actual environmental matrix-entry observable, with row alpha and
column beta. There is no independent supplied Kraus family. -/
def actualNoiseObservable (W : Matrix (n × e) n ℂ) (α β : e) : Op n :=
  (krausSlice W β)ᴴ * krausSlice W α

theorem actualNoiseObservable_commutes
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (α β : e) (A : Op n) (hA : dual W A = A) :
    A * actualNoiseObservable W α β = actualNoiseObservable W α β * A := by
  have hβ := fixed_commutes_kraus_adjoint σ hσ W hW hstationary A hA β
  have hα := (fixed_iff_commutes_kraus σ hσ W hW hstationary A).mp hA α
  unfold actualNoiseObservable
  rw [← Matrix.mul_assoc, hβ, Matrix.mul_assoc, hα, ← Matrix.mul_assoc]

theorem actualNoiseObservable_ergodicPart_central
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (α β : e) :
    ActualFixedCenter W (ergodicPart W S (actualNoiseObservable W α β)) := by
  apply ergodicPart_central_of_commutes σ hσ W hW hstationary S
  intro A hA
  exact actualNoiseObservable_commutes σ hσ W hW hstationary α β A hA

omit [DecidableEq n] in
/-- Every actual stationary trace functional kills actual coboundaries. -/
theorem stationary_trace_ergodicPart
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W) (ρ X : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) :
    Matrix.trace (ρ * X) = Matrix.trace (ρ * ergodicPart W S X) := by
  rcases (ergodicPart_spec W S X).2 with ⟨Z, hZ⟩
  calc
    Matrix.trace (ρ * X) =
        Matrix.trace (ρ * (ergodicPart W S X + (Z - dual W Z))) :=
      congrArg (fun Q => Matrix.trace (ρ * Q)) hZ
    _ = Matrix.trace (ρ * ergodicPart W S X) := by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.trace_sub,
        hρ Z, sub_self, add_zero]

/-- The actual physical complementary output, directly from the actual W. -/
def actualComplement (W : Matrix (n × e) n ℂ) (ρ : Op n) : Matrix e e ℂ :=
  traceSystem (W * ρ * Wᴴ)

omit [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e] in
theorem actual_krausDilation (W : Matrix (n × e) n ℂ) :
    krausDilation (krausSlice W) = W := by
  apply Matrix.ext
  intro p d
  rcases p with ⟨c, a⟩
  rfl

omit [Fintype e] [DecidableEq n] [DecidableEq e] in
theorem actualComplement_eq_krausComplement
    (W : Matrix (n × e) n ℂ) (ρ : Op n) :
    actualComplement W ρ = krausComplement (krausSlice W) ρ := by
  calc
    actualComplement W ρ =
        traceSystem (krausDilation (krausSlice W) * ρ *
          (krausDilation (krausSlice W))ᴴ) := by
      rw [actual_krausDilation]
      rfl
    _ = krausComplement (krausSlice W) ρ :=
      traceSystem_dilation_eq_krausComplement (krausSlice W) ρ

omit [Fintype e] [DecidableEq n] [DecidableEq e] in
theorem actualComplement_entry
    (W : Matrix (n × e) n ℂ) (ρ : Op n) (α β : e) :
    actualComplement W ρ α β = Matrix.trace (ρ * actualNoiseObservable W α β) := by
  rw [actualComplement_eq_krausComplement]
  change Matrix.trace ((krausSlice W α * ρ) * (krausSlice W β)ᴴ) =
    Matrix.trace (ρ * ((krausSlice W β)ᴴ * krausSlice W α))
  calc
    Matrix.trace ((krausSlice W α * ρ) * (krausSlice W β)ᴴ) =
        Matrix.trace ((krausSlice W β)ᴴ * (krausSlice W α * ρ)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((krausSlice W β)ᴴ * krausSlice W α) * ρ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (ρ * ((krausSlice W β)ᴴ * krausSlice W α)) :=
      Matrix.trace_mul_comm _ _

omit [DecidableEq n] in
/-- Concrete actual complementary entries are expectations of actual central
observables on every stationary input. Positivity/normalization is unnecessary
for this linear identity; stationary densities are an immediate special case. -/
theorem actualComplement_entry_on_center
    (W : Matrix (n × e) n ℂ) (S : ActualErgodicSplitting W) (ρ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (α β : e) : actualComplement W ρ α β =
      Matrix.trace (ρ * ergodicPart W S (actualNoiseObservable W α β)) := by
  rw [actualComplement_entry]
  exact stationary_trace_ergodicPart W S ρ (actualNoiseObservable W α β) hρ

/-- Main conditional endpoint: the ACTUAL stationary complementary output
is determined by the stationary functional restricted to the ACTUAL center. -/
theorem actualComplement_eq_of_center_functionals_eq
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (ρ τ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (hτ : ∀ Z : Op n, Matrix.trace (τ * dual W Z) = Matrix.trace (τ * Z))
    (hcenter : ∀ Z : Op n, ActualFixedCenter W Z →
      Matrix.trace (ρ * Z) = Matrix.trace (τ * Z)) :
    actualComplement W ρ = actualComplement W τ := by
  apply Matrix.ext
  intro α β
  rw [actualComplement_entry_on_center W S ρ hρ,
    actualComplement_entry_on_center W S τ hτ]
  exact hcenter _
    (actualNoiseObservable_ergodicPart_central σ hσ W hW hstationary S α β)

section GivenCentralFamily

variable {ι : Type*} [Fintype ι]

/-- Only a SUPPLIED complete spanning family is used. Existence/minimality of
central projections is separate; no uncompiled existence packet is imported. -/
theorem actualComplement_eq_of_given_central_weights_eq
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (P : ι → Op n)
    (hspan : ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : ι → ℂ, Z = ∑ i, c i • P i)
    (ρ τ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (hτ : ∀ Z : Op n, Matrix.trace (τ * dual W Z) = Matrix.trace (τ * Z))
    (hweight : ∀ i, Matrix.trace (P i * ρ) = Matrix.trace (P i * τ)) :
    actualComplement W ρ = actualComplement W τ := by
  apply actualComplement_eq_of_center_functionals_eq σ hσ W hW hstationary S ρ τ hρ hτ
  intro Z hZ
  rcases hspan Z hZ with ⟨c, hc⟩
  calc
    Matrix.trace (ρ * Z) = Matrix.trace (ρ * (∑ i, c i • P i)) :=
      congrArg (fun Q => Matrix.trace (ρ * Q)) hc
    _ = Matrix.trace (τ * (∑ i, c i • P i)) := by
      simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.trace_mul_comm ρ (P i), Matrix.trace_mul_comm τ (P i), hweight i]
    _ = Matrix.trace (τ * Z) := congrArg (fun Q => Matrix.trace (τ * Q)) hc.symm

/-- A given finite center-spanning family yields the desired actual mixture
formula for all stationary inputs, with the SAME environment matrices B_i.
This purely linear draft does not assert B_i positivity; HAND_PROOF.md explains
how faithful stationary sector states identify B_i as physical outputs when
P_i are a complete family of nonzero orthogonal central projections. -/
theorem actualComplement_expansion_given_center_span
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (S : ActualErgodicSplitting W) (P : ι → Op n)
    (hspan : ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : ι → ℂ, Z = ∑ i, c i • P i) :
    ∃ B : ι → Matrix e e ℂ, ∀ ρ : Op n,
      (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
      actualComplement W ρ = ∑ i, Matrix.trace (P i * ρ) • B i := by
  classical
  let c : e → e → ι → ℂ := fun α β => Classical.choose
    (hspan (ergodicPart W S (actualNoiseObservable W α β))
      (actualNoiseObservable_ergodicPart_central σ hσ W hW hstationary S α β))
  let B : ι → Matrix e e ℂ := fun i α β => c α β i
  refine ⟨B, ?_⟩
  intro ρ hρ
  apply Matrix.ext
  intro α β
  have hexp : ergodicPart W S (actualNoiseObservable W α β) =
      ∑ i, c α β i • P i := Classical.choose_spec
    (hspan (ergodicPart W S (actualNoiseObservable W α β))
      (actualNoiseObservable_ergodicPart_central σ hσ W hW hstationary S α β))
  rw [actualComplement_entry_on_center W S ρ hρ, hexp]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change c α β i * Matrix.trace (ρ * P i) = Matrix.trace (P i * ρ) * c α β i
  rw [Matrix.trace_mul_comm ρ (P i), mul_comm]

/-- Actual stationary output equality with NO supplied splitting premise. -/
theorem actual_stationary_complement_eq_of_center_functionals_eq
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (ρ τ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (hτ : ∀ Z : Op n, Matrix.trace (τ * dual W Z) = Matrix.trace (τ * Z))
    (hcenter : ∀ Z : Op n, ActualFixedCenter W Z →
      Matrix.trace (ρ * Z) = Matrix.trace (τ * Z)) :
    actualComplement W ρ = actualComplement W τ :=
  actualComplement_eq_of_center_functionals_eq σ hσ W hW hstationary
    (actualErgodicSplitting σ hσ W hW hstationary) ρ τ hρ hτ hcenter

/-- The center-span premise remains explicit; actual splitting is discharged. -/
theorem actual_stationary_complement_eq_of_given_weights_eq
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : ι → Op n)
    (hspan : ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : ι → ℂ, Z = ∑ i, c i • P i)
    (ρ τ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (hτ : ∀ Z : Op n, Matrix.trace (τ * dual W Z) = Matrix.trace (τ * Z))
    (hweight : ∀ i, Matrix.trace (P i * ρ) = Matrix.trace (P i * τ)) :
    actualComplement W ρ = actualComplement W τ :=
  actualComplement_eq_of_given_central_weights_eq σ hσ W hW hstationary
    (actualErgodicSplitting σ hσ W hW hstationary) P hspan ρ τ hρ hτ hweight

/-- Actual stationary linear expansion; given span, no assumed splitting.
Physical coefficient positivity/trace-one is NOT asserted. -/
theorem actual_stationary_complement_expansion_given_center_span
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (P : ι → Op n)
    (hspan : ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : ι → ℂ, Z = ∑ i, c i • P i) :
    ∃ B : ι → Matrix e e ℂ, ∀ ρ : Op n,
      (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
      actualComplement W ρ = ∑ i, Matrix.trace (P i * ρ) • B i :=
  actualComplement_expansion_given_center_span σ hσ W hW hstationary
    (actualErgodicSplitting σ hσ W hW hstationary) P hspan

end GivenCentralFamily

end C126ActualStationaryComplementCenter

-- Future guarded compilation must audit these owned results and their complete
-- dependency closure. Merely requesting these prints is not an executed audit.

-- Complete ordinary owned-result audit requests.
