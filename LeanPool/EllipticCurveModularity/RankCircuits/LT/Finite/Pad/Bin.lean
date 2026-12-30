/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Amp.Routes

/-! # Products of local algebras over finitely many primes -/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

/-- The product of the local algebras `B K p` over the primes `p` in the finite set `s`. -/
def Bin (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :=
  (p : s) → B K (some p.val)

namespace Bin

@[no_expose] instance : NormedCommRing (Bin K s) := by unfold Bin; infer_instance

instance : ProperSpace (Bin K s) := inferInstanceAs (ProperSpace ((p : s) → B K (some p.val)))

/-- The ring homomorphism projecting onto the component at the prime `p`. -/
def atRow (p : s) : Bin K s →+* B K (some p.val) := Pi.evalRingHom (fun p : s => B K (some p.val)) p

/-- The element of `Bin K s` with the given components. -/
def pack (f : (p : s) → B K (some p.val)) : Bin K s := f

@[simp] lemma at_pack (p : s) (f : (p : s) → B K (some p.val)) :
    atRow p (pack f) = f p := by rfl

lemma ext {x y : Bin K s} (h : ∀ p, atRow p x = atRow p y) : x = y :=
  funext h

@[fun_prop] lemma continuous_atRow (p : s) : Continuous (atRow (K := K) p) :=
  continuous_apply p

lemma continuous_by {X : Type*} [TopologicalSpace X] {u : X → Bin K s}
    (h : ∀ p, Continuous (fun x => atRow p (u x))) : Continuous u :=
  continuous_pi h

lemma norm_le (x : Bin K s) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ p, ‖atRow p x‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

lemma norm_lt (x : Bin K s) {r : ℝ} (hr : 0 < r) :
    ‖x‖ < r ↔ ∀ p, ‖atRow p x‖ < r :=
  pi_norm_lt_iff hr

variable (s) in
/-- The ring homomorphism restricting an adele to its components at the primes in `s`. -/
def read : Ade K →+* Bin K s :=
  RingHom.pi fun p => Ade.get (some p.val)

@[simp] lemma at_read (p : s) (x : Ade K) : atRow p (read s x) = x (some p.val) := by rfl

@[fun_prop] lemma continuous_read (s : Finset Nat.Primes) : Continuous (read (K := K) s) :=
  continuous_by fun _ => Ade.continuous_get _

variable (s) in
/-- The componentwise ring homomorphism `Bin K s →+* Bin L s` induced by `i`. -/
def map (i : K →+* L) : Bin K s →+* Bin L s :=
  RingHom.pi fun p => (B.map _ i).comp (atRow p)

@[simp] lemma at_map (i : K →+* L) (p : s) (x : Bin K s) :
    atRow p (map s i x) = B.map _ i (atRow p x) := by rfl

lemma map_isometry (s : Finset Nat.Primes) (i : K →+* L) : Isometry (map s i) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have h {r : ℝ} (hr : 0 ≤ r) : ‖map s i (x-y)‖ ≤ r ↔ ‖x-y‖ ≤ r := by
    rw [norm_le _ hr, norm_le (x-y) hr]
    simp_rw [at_map, (B.map_isometry _ i).norm_map_of_map_zero (map_zero _)]
  exact le_antisymm ((h (norm_nonneg _)).mpr le_rfl) ((h (norm_nonneg _)).mp le_rfl)

@[fun_prop] lemma continuous_map (s : Finset Nat.Primes) (i : K →+* L) :
    Continuous (map s i) :=
  (map_isometry s i).continuous

variable (s) in
/-- The diagonal embedding of `K` into `Bin K s`. -/
def diag : K →+* Bin K s := (read s).comp Ade.diag

@[simp] lemma at_diag (p : s) (x : K) : atRow p (diag s x) = B.diag _ x := by
  simp [diag]

lemma map_diag (s : Finset Nat.Primes) (i : K →+* L) (x : K) :
    map s i (diag s x) = diag s (i x) :=
  ext fun _ => by simp

end Bin

/-- The product of the primes in `s`. -/
def pitch (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

variable (K s)

lemma tendsto_pitch : Tendsto (fun n : ℕ => (pitch s : Bin K s)^n) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((Bin.norm_lt _ zero_lt_one).mpr fun p => ?_)
  rw [map_natCast, ← map_natCast (algebraMap (Ground (some p.val)) _), norm_algebraMap']
  change ‖(pitch s : Padic p.val.val)‖ < 1
  exact Padic.norm_natCast_lt_one_iff.mpr (Finset.dvd_prod_of_mem _ p.property)

lemma pitch_unit : IsUnit (pitch s : Bin K s) := by
  rw [← map_natCast (Bin.diag s)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p _ => p.prop.ne_zero))).map _

end Pad

end OAI.NumberTheory.RankCircuits.LT
