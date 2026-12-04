/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.RingProperties.P10.Def

/-! # Database of Ring Theory logic entry 000224 -/

@[expose] public section

universe u

namespace DartLean

namespace T224


variable {R : Type u} [Ring R]

/-- **Stephenson's criterion**, the elementwise form of distributivity of the (left) ideal
lattice: for all `x y : R` there is `s : R` with `(1 - s) * y ∈ Rx` and `s * x ∈ Ry`.

Applying distributivity to `I = R(x+y)`, `J = Rx`, `K = Ry` writes `x + y = a*(x+y) + b*(x+y)`
with `a*(x+y) = c*x` and `b*(x+y) = d*y`; then `s := b` works, with explicit witnesses
`(1 - b) * y = (c + b - 1) * x` and `b * x = (d - b) * y`. -/
theorem stephenson (hd : P104.left R) (x y : R) :
    ∃ s : R, (1 - s) * y ∈ Ideal.span {x} ∧ s * x ∈ Ideal.span {y} := by
  have hmem : x + y ∈ (Ideal.span {x + y} : Ideal R) ⊓
      ((Ideal.span {x} : Ideal R) ⊔ Ideal.span {y}) :=
    ⟨Ideal.subset_span rfl,
      Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)⟩
  rw [hd (Ideal.span {x + y}) (Ideal.span {x}) (Ideal.span {y}), Submodule.mem_sup] at hmem
  obtain ⟨p, ⟨hp1, hp2⟩, q, ⟨hq1, hq2⟩, hpq⟩ := hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hq1
  obtain ⟨d, hdd⟩ := Submodule.mem_span_singleton.mp hq2
  simp only [smul_eq_mul] at ha hb hc hdd
  have hac : a * x + a * y = c * x := by rw [← mul_add, ha, hc]
  have hbd : b * x + b * y = d * y := by rw [← mul_add, hb, hdd]
  have hsum : (a + b) * (x + y) = x + y := by rw [add_mul, ha, hb, hpq]
  have e2 : (1 - a - b) * x + (1 - a - b) * y = 0 := by
    rw [← mul_add,
      show (1 - a - b) * (x + y) = (x + y) - (a + b) * (x + y) by noncomm_ring, hsum, sub_self]
  have e2' : y - b * y = a * y - x + a * x + b * x := by
    rw [show (1 - a - b) * x + (1 - a - b) * y
        = (y - b * y) - (a * y - x + a * x + b * x) by noncomm_ring] at e2
    exact sub_eq_zero.mp e2
  have hac' : a * y = c * x - a * x := by
    rw [show a * y = (a * x + a * y) - a * x by noncomm_ring, hac]
  have key1 : (c + b - 1) * x = (1 - b) * y := by
    rw [show (1 - b) * y = y - b * y by noncomm_ring, e2', hac']
    noncomm_ring
  have key2 : (d - b) * y = b * x := by
    rw [show b * x = (b * x + b * y) - b * y by noncomm_ring, hbd]
    noncomm_ring
  exact ⟨b, Submodule.mem_span_singleton.mpr ⟨c + b - 1, key1⟩,
    Submodule.mem_span_singleton.mpr ⟨d - b, key2⟩⟩

/-- Distributive + left nonsingular forces every square-zero element to vanish.

Given `x * x = 0` and a nonzero left ideal `K`, pick `0 ≠ k ∈ K`.  Stephenson's criterion for
the pair `(k * x, k)` gives `s` with `(1 - s) * k ∈ R(k*x)` and `s * (k * x) ∈ Rk`.  The first
puts `(1 - s) * k` in `leftAnnihilator {x} ⊓ K`, so it is `0` and `k = s * k`; then
`k * x = s * (k * x) ∈ K` also lies in `leftAnnihilator {x}`, so `k * x = 0`; then `k` itself lies
    in
`leftAnnihilator {x} ⊓ K`, so `k = 0` — contradiction.  Hence `leftAnnihilator {x}` is essential and
nonsingularity gives `x = 0`. -/
theorem sq_eq_zero_imp (hd : P104.left R) (hns : P73.left R) (x : R) (hx : x * x = 0) :
    x = 0 := by
  refine hns x ?_
  intro K hK hcon
  obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK
  have hzero : ∀ z : R, z * x = 0 → z ∈ K → z = 0 := by
    intro z hz1 hz2
    have hmem : z ∈ leftAnnihilator {x} ⊓ K := ⟨mem_leftAnnihilator_singleton.mpr hz1, hz2⟩
    rw [hcon] at hmem
    simpa using hmem
  obtain ⟨s, h1, h2⟩ := stephenson hd (k * x) k
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp h2
  simp only [smul_eq_mul] at hv hw
  have h3 : (1 - s) * k = 0 := by
    refine hzero _ ?_ (Submodule.smul_mem K (1 - s) hkK)
    rw [← hv, show v * (k * x) * x = v * (k * (x * x)) by noncomm_ring, hx, mul_zero, mul_zero]
  have hks : k = s * k := by
    rw [show (1 - s) * k = k - s * k by noncomm_ring] at h3
    exact sub_eq_zero.mp h3
  have hkxK : k * x ∈ K := by
    rw [show k * x = s * (k * x) by rw [← mul_assoc, ← hks], ← hw]
    exact Submodule.smul_mem K w hkK
  have hkx0 : k * x = 0 :=
    hzero _ (by rw [mul_assoc, hx, mul_zero]) hkxK
  exact hk0 (hzero _ hkx0 hkK)

end T224

variable {R : Type u} [Ring R]

/-- DART `LOG_000224`: "ring is distributive on the right AND ring is nonsingular on the right
`<==>` ring is distributive on the right AND ring is reduced".

`P104` (distributive) and `P73` (nonsingular) are plain `RingProperty`s, so per this repo's
left-handed convention they appear as `.left`; `P10` (reduced) is symmetric.

The reverse direction does not use distributivity at all: *every* reduced ring is left
nonsingular (`isLeftNonsingular_of_isReduced` in `DartLean/Slop/Annihilators/Singular.lean`,
    shared with
`T43` = `LOG_000043`).  The forward direction is the real content and goes through Stephenson's
elementwise criterion for a distributive ideal lattice. -/
@[dart_ring_theorem]
theorem T224 : P104.left R ∧ P73.left R ↔ P104.left R ∧ P10 R := by
  refine ⟨fun ⟨hd, hns⟩ => ⟨hd, ?_⟩, fun ⟨hd, hred⟩ => ⟨hd, ?_⟩⟩
  · exact DartLean.DuoDistributive.isReduced_of_sq (T224.sq_eq_zero_imp hd hns)
  · exact isLeftNonsingular_of_isReduced hred

end DartLean
