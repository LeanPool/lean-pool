/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000227 -/

@[expose] public section

universe u

namespace DartLean

namespace T227

variable {R : Type u} [Ring R]

/-- The left ideal `{s | s * x ∈ Ry}`. -/
def transporter (x y : R) : Ideal R where
  carrier := {s : R | s * x ∈ Ideal.span {y}}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, add_mul] at *
    exact Submodule.add_mem _ hp hq
  smul_mem' c p hp := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *
    exact Submodule.smul_mem _ c hp

@[simp]
theorem mem_transporter {x y s : R} : s ∈ transporter x y ↔ s * x ∈ Ideal.span {y} := Iff.rfl

/-- **Stephenson's criterion holds in a left Bezout, left quasi-duo ring.**

Write `Rx + Ry = Rd` (Bezout), `x = a * d`, `y = b * d`, `d = u * x + v * y`.  Then
`(1 - a*u) * x = (a*v) * y` and `(1 - b*v) * y = (b*u) * x`, so the two transporter ideals
`A = {s | s*x ∈ Ry}` and `B = {t | t*y ∈ Rx}` contain `1 - a*u, b*u` and `1 - b*v, a*v`
respectively.  If `A ⊔ B ≠ ⊤` it sits inside a maximal left ideal `m`, which quasi-duo makes
two-sided; then `b ∉ m` (else `1 = (1 - b*v) + b*v ∈ m`), so `1 = μ + c*b` with `μ ∈ m`, hence
`u = μ*u + c*(b*u) ∈ m`, hence `1 = (1 - a*u) + a*u ∈ m` — contradiction. -/
theorem criterion (hb : P67.left R) (hq : P96.left R) (x y : R) :
    ∃ s : R, (1 - s) * y ∈ Ideal.span {x} ∧ s * x ∈ Ideal.span {y} := by
  -- Bezout: `span {x, y}` is principal.
  have hfg : (Ideal.span ({x, y} : Set R)).FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨d, hd⟩ := hb.isPrincipal_of_FG (Ideal.span ({x, y} : Set R)) hfg
  have hxd : x ∈ Ideal.span ({x, y} : Set R) := Ideal.subset_span (by simp)
  have hyd : y ∈ Ideal.span ({x, y} : Set R) := Ideal.subset_span (by simp)
  have hdxy : d ∈ Ideal.span ({x, y} : Set R) := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  rw [hd] at hxd hyd
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxd
  obtain ⟨b, hbb⟩ := Submodule.mem_span_singleton.mp hyd
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hdxy
  simp only [smul_eq_mul] at ha hbb huv
  -- The two key identities.
  have hx1 : (1 - a * u) * x = (a * v) * y := by
    have : x = (a * v) * y + (a * u) * x := by
      rw [show (a * v) * y + (a * u) * x = a * (u * x + v * y) by noncomm_ring, huv, ha]
    rw [sub_mul, one_mul]
    exact sub_eq_of_eq_add this
  have hy1 : (1 - b * v) * y = (b * u) * x := by
    have : y = (b * u) * x + (b * v) * y := by
      rw [show (b * u) * x + (b * v) * y = b * (u * x + v * y) by noncomm_ring, huv, hbb]
    rw [sub_mul, one_mul]
    exact sub_eq_of_eq_add this
  set A := transporter x y with hA
  set B := transporter y x with hB
  -- Membership facts.
  have hmA1 : 1 - a * u ∈ A := by
    rw [hA, mem_transporter, hx1]
    exact Submodule.mem_span_singleton.mpr ⟨a * v, rfl⟩
  have hmA2 : b * u ∈ A := by
    rw [hA, mem_transporter, ← hy1]
    exact Submodule.mem_span_singleton.mpr ⟨1 - b * v, rfl⟩
  have hmB1 : 1 - b * v ∈ B := by
    rw [hB, mem_transporter, hy1]
    exact Submodule.mem_span_singleton.mpr ⟨b * u, rfl⟩
  -- `A ⊔ B = ⊤`.
  have htop : A ⊔ B = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (A ⊔ B) hne
    have hAm : A ≤ m := le_trans le_sup_left hle
    have hBm : B ≤ m := le_trans le_sup_right hle
    have h1 : 1 - a * u ∈ m := hAm hmA1
    have h2 : b * u ∈ m := hAm hmA2
    have h3 : 1 - b * v ∈ m := hBm hmB1
    -- `m` is two-sided (quasi-duo).
    have hts : ∀ z ∈ m, ∀ r : R, z * r ∈ m := hq m hm
    have hone : ∀ z ∈ m, (1 : R) - z ∈ m → False := by
      intro z hz hsub
      exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr (by
        have := Submodule.add_mem m hsub hz
        simpa using this))
    have hbnm : b ∉ m := fun hbm => hone (b * v) (hts b hbm v) h3
    -- `m` maximal and `b ∉ m` give `1 = μ + c * b`.
    have hlt : m < m ⊔ Ideal.span {b} := by
      refine lt_of_le_of_ne le_sup_left fun hcon => hbnm ?_
      have : b ∈ m ⊔ Ideal.span {b} := Submodule.mem_sup_right (Ideal.subset_span rfl)
      rwa [← hcon] at this
    have hsup : m ⊔ Ideal.span {b} = ⊤ := hm.out.2 _ hlt
    have hmem1 : (1 : R) ∈ m ⊔ Ideal.span {b} := hsup ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmem1
    obtain ⟨μ, hμ, w, hw, hsum⟩ := hmem1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    simp only [smul_eq_mul] at hc
    have hu : u ∈ m := by
      have hexp : u = μ * u + c * (b * u) := by
        rw [show c * (b * u) = (c * b) * u by noncomm_ring, hc, ← add_mul, hsum, one_mul]
      rw [hexp]
      exact Submodule.add_mem m (hts μ hμ u) (Submodule.smul_mem m c h2)
    exact hone (a * u) (Submodule.smul_mem m a hu) h1
  -- Extract `s`.
  have hone : (1 : R) ∈ A ⊔ B := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hone
  obtain ⟨s, hs, t, ht, hst⟩ := hone
  refine ⟨s, ?_, hs⟩
  rw [show (1 : R) - s = t by rw [← hst]; abel]
  exact ht

/-- Stephenson's criterion implies distributivity of the (left) ideal lattice. -/
theorem distributive_of_criterion
    (hc : ∀ x y : R, ∃ s : R, (1 - s) * y ∈ Ideal.span {x} ∧ s * x ∈ Ideal.span {y}) :
    P104.left R := by
  intro I J K
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  rintro z ⟨hzI, hzJK⟩
  replace hzJK : z ∈ J ⊔ K := hzJK
  rw [Submodule.mem_sup] at hzJK
  obtain ⟨j, hj, k, hk, rfl⟩ := hzJK
  obtain ⟨s, h1, h2⟩ := hc j k
  have hjJ : Ideal.span ({j} : Set R) ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)
  have hkK : Ideal.span ({k} : Set R) ≤ K := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk)
  refine Submodule.mem_sup.mpr ⟨(1 - s) * (j + k), ⟨Submodule.smul_mem I _ hzI, ?_⟩,
    s * (j + k), ⟨Submodule.smul_mem I _ hzI, ?_⟩, by noncomm_ring⟩
  · rw [mul_add]
    exact Submodule.add_mem J (Submodule.smul_mem J _ hj) (hjJ h1)
  · rw [mul_add]
    exact Submodule.add_mem K (hkK h2) (Submodule.smul_mem K _ hk)

end T227

variable {R : Type u} [Ring R]

/-- DART `LOG_000227`: "ring is Bezout on the right AND ring is quasi-duo on the right ===>
ring is distributive on the right".

All three of `P67` (Bezout), `P96` (quasi-duo) and `P104` (distributive) are plain
`RingProperty`s, so per this repo's left-handed convention they appear as `.left`: left Bezout
and left quasi-duo imply that the lattice of *left* ideals is distributive. -/
@[dart_ring_theorem]
theorem T227 : P67.left R ∧ P96.left R → P104.left R := by
  rintro ⟨hb, hq⟩
  exact T227.distributive_of_criterion (T227.criterion hb hq)

end DartLean
