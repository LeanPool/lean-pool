/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Time
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Generator

/-! # Spins: invertible matrix families with scores -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil.G
open OAI.NumberTheory.HeckeWeil.T (Gen)
open scoped Kronecker

open scoped Classical in
/-- For each index `y`, a pair of square matrices over `K` (intended inverses) and a real score on
the basis. -/
structure Spin (A : frame) (K : Type) where
  /-- The square matrix over `K` at each index `y`. -/
  mat : ∀ y, Matrix (A y) (A y) K
  /-- The intended inverse of `mat y` at each index `y`. -/
  inv : ∀ y, Matrix (A y) (A y) K
  /-- The real score of each basis element at index `y`. -/
  score : ∀ y, A y → ℝ

open scoped Classical in
/-- A spin with rational coefficients. -/
abbrev Blend (A : frame) := Spin A ℚ

namespace Spin

variable {A B : frame} {K L : Type} [Field K] [Field L]

open scoped Classical in
/-- The two matrices are mutually inverse at every index and the scores are uniformly bounded. -/
structure Valid (x : Spin A K) : Prop where
  mi (y : Y) [DecidableEq (A y)] : x.mat y * x.inv y = 1
  im (y : Y) [DecidableEq (A y)] : x.inv y * x.mat y = 1
  bound : ∃ b, ∀ y i, |x.score y i| ≤ b

open scoped Classical in
/-- A valid spin whose matrix and inverse entries lie in one finite set. -/
structure Light (x : Spin A K) : Prop extends x.Valid where
  entries : ∃ s : Finset K, ∀ y i j, x.mat y i j ∈ s ∧ x.inv y i j ∈ s

open scoped Classical in
/-- The Kronecker product of two spins, with scores added. -/
def tensor (x : Spin A K) (z : Spin B K) : Spin (A ▣ B) K where
  mat y := x.mat y ⊗ₖ z.mat y
  inv y := x.inv y ⊗ₖ z.inv y
  score y p := x.score y p.1 + z.score y p.2

open scoped Classical in
/-- The spin obtained by applying the field homomorphism `f` to all matrix entries. -/
def map (x : Spin A K) (f : K →+* L) : Spin A L where
  mat y := (x.mat y).map f
  inv y := (x.inv y).map f
  score := x.score

open scoped Classical in
/-- The spin with all scores multiplied by `c`. -/
def dilate (x : Spin A K) (c : ℝ) : Spin A K :=
  { x with score := fun y i => c * x.score y i }

open scoped Classical in
/-- The spin with identity matrices and zero scores. -/
def trivial (A : frame) (K : Type) [Field K] : Spin A K where
  mat _ := 1
  inv _ := 1
  score _ _ := 0

open scoped Classical in
/-- The generator over `L` at coordinate `i` built from the matrix of `x` mapped by `f` and the
scores of `x`. -/
def lane (x : Spin A K) (f : K →+* L) (i : Coord) : Gen L (input A i) where
  X := input A i
  view := .atom 0 _
  sep := fun _ _ h => h _ rfl
  s := x.score i.toY
  hs := .site 0 fun _ _ h => congrArg _ (h rfl)
  mat := (x.mat i.toY).map f

open scoped Classical in
/-- The generator `lane` of the spin dilated by `t`. -/
def act (x : Spin A K) (f : K →+* L) (t : ℝ) (i : Coord) : Gen L (input A i) :=
  (x.dilate t).lane f i

open scoped Classical in
theorem Valid.mk_mi (x : Spin A K) [dec : ∀ y : Y, DecidableEq (A y)]
    (hmi : ∀ y, x.mat y * x.inv y = 1) (bound : ∃ b, ∀ y i, |x.score y i| ≤ b) :
    x.Valid := by
  have mi (y) [d : DecidableEq (A y)] : x.mat y * x.inv y = 1 := by
    obtain rfl : d = dec y := Subsingleton.elim _ _
    exact hmi y
  exact ⟨mi, fun y _ => mul_eq_one_comm.mp (mi y), bound⟩

open scoped Classical in
theorem Valid.tensor {x : Spin A K} {z : Spin B K} (hx : x.Valid) (hz : z.Valid) :
    (x.tensor z).Valid := by
  let : ∀ y, DecidableEq ((A ▣ B) y) := fun y =>
    inferInstanceAs (DecidableEq (A y × B y))
  apply mk_mi
  · intro y
    dsimp [Spin.tensor]
    rw [← Matrix.mul_kronecker_mul, hx.mi, hz.mi, Matrix.one_kronecker_one]
  · obtain ⟨a, ha⟩ := hx.bound
    obtain ⟨b, hb⟩ := hz.bound
    exact ⟨a + b, fun y p => (abs_add_le _ _).trans (add_le_add (ha y p.1) (hb y p.2))⟩

open scoped Classical in
theorem Light.tensor {x : Spin A K} {z : Spin B K} (hx : x.Light) (hz : z.Light) :
    (x.tensor z).Light := by
  obtain ⟨s, hs⟩ := hx.entries
  obtain ⟨t, ht⟩ := hz.entries
  refine ⟨hx.toValid.tensor hz.toValid, Finset.image₂ (· * ·) s t, fun y i j => ?_⟩
  obtain ⟨a,b⟩ := hs y i.1 j.1
  obtain ⟨c,d⟩ := ht y i.2 j.2
  exact ⟨Finset.mem_image₂_of_mem a c, Finset.mem_image₂_of_mem b d⟩

open scoped Classical in
theorem Valid.map {x : Spin A K} (hx : x.Valid) (f : K →+* L) :
    (x.map f).Valid := by
  refine mk_mi _ (fun y => ?_) hx.bound
  dsimp [Spin.map]
  rw [← Matrix.map_mul, hx.mi]
  exact Matrix.map_one _ f.map_zero f.map_one

open scoped Classical in
theorem Light.map {x : Spin A K} (hx : x.Light) (f : K →+* L) :
    (x.map f).Light := by
  obtain ⟨s,hs⟩ := hx.entries
  refine ⟨hx.toValid.map f, s.image f, fun y i j => ?_⟩
  exact ⟨Finset.mem_image_of_mem _ (hs y i j).1, Finset.mem_image_of_mem _ (hs y i j).2⟩

open scoped Classical in
theorem Valid.dilate {x : Spin A K} (hx : x.Valid) (c : ℝ) :
    (x.dilate c).Valid := by
  obtain ⟨a,ha⟩ := hx.bound
  refine ⟨hx.mi, hx.im, |c| * a, fun y i => ?_⟩
  dsimp [Spin.dilate]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha _ _) (abs_nonneg _)

open scoped Classical in
theorem Light.dilate {x : Spin A K} (hx : x.Light) (c : ℝ) :
    (x.dilate c).Light :=
  ⟨hx.toValid.dilate _, hx.entries⟩

open scoped Classical in
theorem light_trivial (A : frame) (K : Type) [Field K] : (trivial A K).Light := by
  refine ⟨.mk_mi _ (fun y => one_mul _) ⟨0,fun _ _ => le_of_eq (abs_zero)⟩,
          {0,1}, fun y i j => ?_⟩
  dsimp [Spin.trivial, Matrix.one_apply]
  split <;> simp

end Spin
end OAI.NumberTheory.BSD.RADCOM.CT
