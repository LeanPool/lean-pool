/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Ground

/-! # Local algebras as Galois-equivariant functions on embeddings -/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

open scoped Classical in
private def equivariant (K : Type) [Field K] (_ : NumberField K) (r : Row) :
    Subalgebra (Ground r) (Emb K → Air r) where
  carrier := {x | ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)}
  add_mem' := by intro x y hx hy g a; simp [hx g, hy g]
  mul_mem' := by intro x y hx hy g a; simp [hx g, hy g]
  algebraMap_mem' := by
    intro c g a
    exact (g.commutes c).symm

open scoped Classical in
/-- The block of a number field above one rational place. -/
def B (K : Type) [Field K] [NumberField K] (r : Row) : Type :=
  equivariant K inferInstance r

namespace B
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

open scoped Classical in
/-- The underlying function from embeddings of `K` to the field `Air r`. -/
def ap (x : B K r) : Emb K → Air r := x.val

open scoped Classical in
instance : CoeFun (B K r) (fun _ => Emb K → Air r) := ⟨ap⟩

open scoped Classical in
lemma equiv (x : B K r) (g : GalAir r) (a : Emb K) :
    x (airLoc r g • a) = g (x a) := x.property g a

open scoped Classical in
@[ext] lemma ext {x y : B K r} (h : ∀ a, x a = y a) : x = y :=
  Subtype.ext (funext h)

open scoped Classical in
@[no_expose] instance : NormedCommRing (B K r) :=
  inferInstanceAs (NormedCommRing (equivariant K inferInstance r))

open scoped Classical in
@[no_expose] instance : NormedAlgebra (Ground r) (B K r) :=
  inferInstanceAs (NormedAlgebra (Ground r) (equivariant K inferInstance r))
variable {p : Nat.Primes}

-- Concrete specializations of the same instance to support instance search after reduction.
open scoped Classical in
instance : NormedAlgebra ℝ (B K none) :=
  instNormedAlgebraGround (r:=none)

open scoped Classical in
instance : NormedAlgebra ℚ_[p] (B K (some p)) :=
  instNormedAlgebraGround (r:=some p)

open scoped Classical in
/-- The element of `B K r` given by a Galois-equivariant function on embeddings. -/
def mk (x : Emb K → Air r)
    (h : ∀ (g : GalAir r) (a : Emb K), x (airLoc r g • a) = g (x a)) : B K r :=
  ⟨x, h⟩

open scoped Classical in
@[simp] lemma mk_apply (x : Emb K → Air r) (h) (a) : mk x h a = x a := by rfl

variable (x y : B K r) (a : Emb K)

open scoped Classical in
@[simp] lemma zero_apply : (0:B K r) a = 0 := by rfl
open scoped Classical in
@[simp] lemma add_apply : (x+y) a = x a + y a := by rfl
open scoped Classical in
@[simp] lemma sub_apply : (x-y) a = x a - y a := by rfl
open scoped Classical in
@[simp] lemma neg_apply : (-x) a = -x a := by rfl
open scoped Classical in
@[simp] lemma one_apply : (1:B K r) a = 1 := by rfl
open scoped Classical in
@[simp] lemma mul_apply : (x*y) a = x a * y a := by rfl

open scoped Classical in
/-- The ring homomorphism evaluating an element of `B K r` at the embedding `a`. -/
@[expose] def eval (r : Row) (a : Emb K) : B K r →+* Air r where
  toFun x := x a
  map_zero' := zero_apply a
  map_one' := one_apply a
  map_add' x y := add_apply x y a
  map_mul' x y := mul_apply x y a

open scoped Classical in
@[simp] lemma eval_apply : eval r a x = x a := by rfl

open scoped Classical in
instance : Nontrivial (B K r) := (eval r (Classical.arbitrary _)).domain_nontrivial
open scoped Classical in
instance : NormOneClass (B K r) := by
  constructor
  change ‖(1 : Emb K → Air r)‖ = 1
  exact norm_one
open scoped Classical in
instance : CharZero (B K r) := (eval r (Classical.arbitrary _)).charZero

open scoped Classical in
@[simp] lemma natCast_apply (n : ℕ) : (n : B K r) a = n := map_natCast (eval r a) n
open scoped Classical in
@[simp] lemma intCast_apply (n : ℤ) : (n : B K r) a = n := map_intCast (eval r a) n
open scoped Classical in
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : B K r) a = ofNat(n) :=
  natCast_apply a n

open scoped Classical in
@[simp] lemma pow_apply (n : ℕ) : (x^n) a = x a ^ n := map_pow (eval r a) x n

open scoped Classical in
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (eval r a) _ _
open scoped Classical in
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → B K r) :
    (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := map_prod (eval r a) _ _

open scoped Classical in
lemma norm_le_iff {x : B K r} {b : ℝ} : ‖x‖ ≤ b ↔ ∀ a, ‖x a‖ ≤ b :=
  pi_norm_le_iff_of_nonempty x.ap

open scoped Classical in
lemma norm_apply_le : ‖x a‖ ≤ ‖x‖ := norm_le_iff.mp le_rfl a

open scoped Classical in
@[simp] lemma algebraMap_apply (c : Ground r) :
    (algebraMap (Ground r) (B K r) c) a = algebraMap _ _ c := by rfl
open scoped Classical in
@[simp] lemma smul_apply (c : Ground r) : (c • x) a = c • x a := by rfl

open scoped Classical in
@[simp] lemma algebraMap_apply_none (c : ℝ) :
    (algebraMap ℝ (B K none) c) a = algebraMap _ _ c := by rfl
open scoped Classical in
@[simp] lemma smul_apply_none (c : ℝ) (x : B K none) : (c • x) a = c • x a := by rfl
open scoped Classical in
lemma eval_apply_none (x : B K none) : eval none a x = x a := rfl

open scoped Classical in
@[simp] lemma algebraMap_apply_some (c : ℚ_[p]) :
    (algebraMap ℚ_[p] (B K (some p)) c) a = algebraMap _ _ c := by rfl
open scoped Classical in
@[simp] lemma smul_apply_some (c : ℚ_[p]) (x : B K (some p)) : (c • x) a = c • x a := by rfl
open scoped Classical in
lemma eval_apply_some (x : B K (some p)) : eval (some p) a x = x a := rfl

open scoped Classical in
instance : IsUltrametricDist (B K (some p)) := by
  constructor
  intro x y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  apply norm_le_iff.mpr
  intro a
  rw [sub_apply]
  have h := IsUltrametricDist.dist_triangle_max (x a) (y a) (z a)
  simp only [dist_eq_norm] at h
  exact h.trans (max_le_max ((x-y).norm_apply_le a) ((y-z).norm_apply_le a))

open scoped Classical in
instance : MeasurableSpace (B K r) := borel _
open scoped Classical in
instance : BorelSpace (B K r) := ⟨rfl⟩

open scoped Classical in
@[fun_prop] lemma continuous_ap : Continuous (fun x : B K r => x a) :=
  (continuous_apply a).comp continuous_subtypeVal

open scoped Classical in
/-- The diagonal embedding of `K` into `B K r`, sending `y` to `a ↦ liftAir r (a y)`. -/
def diag (r : Row) : K →+* B K r where
  toFun y := mk (fun a => liftAir r (a y)) (by exact fun g _ => lift_airLoc _ g _)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp; rfl
  map_mul' _ _ := by ext; simp; rfl

open scoped Classical in
@[simp] lemma diag_apply (r : Row) (x : K) (a : Emb K) :
    diag r x a = liftAir r (a x) := by rfl

open scoped Classical in
/-- The ring homomorphism `B K r →+* B L r` induced by `f`, given by restricting embeddings of `L`
along `f`. -/
def map (r : Row) (f : K →+* L) : B K r →+* B L r where
  toFun x := mk (fun b => x (b.comp f)) (by exact fun g b => x.equiv g (b.comp f))
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp; rfl
  map_mul' _ _ := by ext; simp; rfl

variable (f : K →+* L)

open scoped Classical in
@[simp] lemma map_apply (x : B K r) (b : Emb L) :
    map r f x b = x (b.comp f) := by rfl
open scoped Classical in
@[simp] lemma map_diag (r : Row) (x : K) : map r f (diag r x) = diag r (f x) := by ext; simp
open scoped Classical in
@[simp] lemma map_norm (x : B K r) : ‖map r f x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [norm_le_iff]; intro b; simpa using x.norm_apply_le (b.comp f)
  · rw [norm_le_iff]; intro a
    obtain ⟨b,rfl⟩ := a.extend f
    exact (map r f x).norm_apply_le b

open scoped Classical in
lemma map_isometry (r : Row) (f : K →+* L) : Isometry (map r f) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, map_norm, ← dist_eq_norm]

open scoped Classical in
@[fun_prop] lemma continuous_map (r : Row) (f : K →+* L) : Continuous (map r f) :=
  (map_isometry r f).continuous

open scoped Classical in
lemma unit_iff : IsUnit x ↔ ∀ a, x a ≠ 0 := by
  refine ⟨fun h a => (h.map (eval r a)).ne_zero, fun h => ?_⟩
  rw [isUnit_iff_exists_inv]; refine ⟨
    mk (fun a => (x a)⁻¹) (by intro g a; simp only [x.equiv, map_inv₀]), ?_⟩
  ext a
  simp [h]

end B
end OAI.NumberTheory.RankCircuits.LT
