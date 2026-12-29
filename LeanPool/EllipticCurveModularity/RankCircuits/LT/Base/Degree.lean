/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Split

/-! # Completions of degree one and two -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Spot

variable {v : Spot K r} {a : Emb K}

open scoped Classical in
private lemma exists_hom (h : of r a = v) :
    ∃ i : v.F →ₐ[Ground r] Air r, ∀ x, i (v.read x) = x a := by
  obtain ⟨g,hg⟩ := of_eq.mp (v.of_rep.trans h.symm)
  exact ⟨g.toAlgHom.comp {v.embed with commutes' := v.embed_algebraMap}, fun x =>
    show g (v.embed _) = _ by rw [embed_read, ← x.equiv, hg]⟩

open scoped Classical in
/-- The `Ground r`-algebra embedding of `v.F` into `Air r` determined by the embedding `a`
representing the place `v`. -/
def lift (h : of r a = v) : v.F →ₐ[Ground r] Air r := (exists_hom h).choose

open scoped Classical in
lemma lift_read (h : of r a = v) (x : B K r) :
    lift h (v.read x) = x a := (exists_hom h).choose_spec x
open scoped Classical in
lemma lift_diag (h : of r a = v) (x : K) :
    lift h (v.diag x) = liftAir r (a x) := by rw [← read_diag, lift_read, B.diag_apply]

open scoped Classical in
lemma lift_injective (v : Spot K r) :
    Function.Injective (fun a : v.fiber => lift ((v.mem_fiber _).mp a.property)) :=
  fun _ _ e => Subtype.ext (Emb.ext fun x => (liftAir r).injective (by
    simpa [lift_diag] using DFunLike.congr_fun e (v.diag x)))

variable (v)

open scoped Classical in
lemma finrank : Module.finrank (Ground r) v.F = v.deg := by
  have l (w : Spot K r) : w.deg ≤ Module.finrank (Ground r) w.F := by
    simpa only [Fintype.card_coe, AlgHom.card, deg] using Fintype.card_le_of_injective _
        (lift_injective w)
  have e : ∑ w : Spot K r, w.deg = ∑ w : Spot K r, Module.finrank (Ground r) w.F := by
    rw [sum_deg, ← B.finrank K r, (B.split r).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact ((Finset.sum_eq_sum_iff_of_le (fun w _ => l w)).mp e v (Finset.mem_univ _)).symm

open scoped Classical in
/-- The ring isomorphism between `v.F` and the ground field for a place of degree one. -/
def ground (h : v.deg = 1) : v.F ≃+* Ground r :=
  (RingEquiv.ofBijective (algebraMap (Ground r) v.F)
    ⟨(algebraMap (Ground r) v.F).injective,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=Algebra.linearMap (Ground r) v.F) (by rw [Module.finrank_self, v.finrank, h])).mp
        (algebraMap (Ground r) v.F).injective⟩).symm

open scoped Classical in
lemma ground_symm (h : v.deg = 1) (x : Ground r) :
    (v.ground h).symm x = algebraMap _ _ x := by rfl

open scoped Classical in
lemma norm_ground (h : v.deg = 1) (x : v.F) : ‖v.ground h x‖ = ‖x‖ := by
  obtain ⟨x,rfl⟩ := (v.ground h).symm.surjective x
  rw [RingEquiv.apply_symm_apply, ground_symm]; simp

open scoped Classical in
lemma deg_one_iff (a : Emb K) :
    (of r a).deg = 1 ↔ ∀ g, airLoc r g • a = a := by
  rw [deg, Finset.card_eq_one]
  constructor
  · rintro ⟨b,h⟩ g
    have h1 : a = b := Finset.mem_singleton.mp (by rw [← h]; simp)
    exact (Finset.mem_singleton.mp (by rw [← h, mem_fiber, of_smul])).trans h1.symm
  · intro h
    refine ⟨a, ?_⟩
    ext c
    rw [mem_fiber, Finset.mem_singleton]
    constructor
    · intro he
      obtain ⟨g,rfl⟩ := of_eq.mp he.symm
      exact h g
    · rintro rfl; rfl

open scoped Classical in
lemma deg_rat (v : Spot ℚ r) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le) v.deg_pos

open scoped Classical in
instance : Unique (Spot ℚ r) :=
  { default := Classical.arbitrary _
    uniq := by
      intro v
      suffices ∀ w, v = w by exact this _
      intro w
      obtain ⟨a,rfl⟩ := of_surjective v
      obtain ⟨b,rfl⟩ := of_surjective w
      have : a.hom = b.hom := Subsingleton.elim _ _
      rw [show a = b from Emb.ext (DFunLike.congr_fun this)] }

open scoped Classical in
lemma finrank_arch (v : Spot K none) : Module.finrank ℝ v.F = v.deg := v.finrank

section
variable (v : Spot K none)

open scoped Classical in
private def into : v.F →ₐ[ℝ] ℂ := {v.embed with commutes' := v.embed_algebraMap}

open scoped Classical in
lemma arch_cases : v.deg = 1 ∨ v.deg = 2 := by
  have h : v.deg ≤ 2 := by
    simpa [finrank_arch] using
      LinearMap.finrank_le_finrank_of_injective (f:=v.into.toLinearMap) v.into.injective
  have := v.deg_pos
  omega

open scoped Classical in
/-- The ring isomorphism `v.F ≃+* ℝ` for a real-row place of degree one. -/
def real (h : v.deg = 1) : v.F ≃+* ℝ := v.ground h

open scoped Classical in
lemma real_def (h : v.deg = 1) : v.real h = v.ground h := by rfl
open scoped Classical in
lemma norm_real (h : v.deg = 1) (x : v.F) : ‖v.real h x‖ = ‖x‖ := v.norm_ground h x

open scoped Classical in
/-- The ring isomorphism `v.F ≃+* ℂ` for a real-row place of degree two. -/
def cplx (h : v.deg = 2) : v.F ≃+* ℂ :=
  RingEquiv.ofBijective v.embed ⟨v.embed.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=v.into.toLinearMap) (by simp [finrank_arch,h])).mp v.into.injective⟩

open scoped Classical in
lemma cplx_apply (h : v.deg = 2) (x : v.F) : v.cplx h x = v.embed x := by rfl

open scoped Classical in
@[simp] lemma norm_cplx (h : v.deg = 2) (x : v.F) : ‖v.cplx h x‖ = ‖x‖ := v.norm_embed x

open scoped Classical in
lemma real_isometry (h : v.deg = 1) : Isometry (v.real h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_real, ← dist_eq_norm]

open scoped Classical in
lemma cplx_isometry (h : v.deg = 2) : Isometry (v.cplx h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_cplx, ← dist_eq_norm]

open scoped Classical in
lemma deg_one_arch (a : Emb K) :
    (of none a).deg = 1 ↔ conjInf • a = a := by
  rw [deg_one_iff]
  refine ⟨fun h => h Complex.conjAe, fun h g => ?_⟩
  rcases galAir_arch g with rfl|rfl
  · simp
  · exact h
end
end Spot

open scoped Classical in
/-- Every place of `K` over the real row has degree two, that is, `K` is totally complex. -/
@[expose] def AllComplex (K : Type) [Field K] [NumberField K] :=
  ∀ v : Spot K none, v.deg = 2

open scoped Classical in
lemma allComplex_iff : AllComplex K ↔ ∀ a : Emb K, conjInf • a ≠ a := by
  constructor
  · intro h a e
    have := (Spot.deg_one_arch a).mpr e
    rw [h] at this
    contradiction
  · intro h v
    refine v.arch_cases.resolve_left ?_
    obtain ⟨a,rfl⟩ := Spot.of_surjective v
    exact mt (Spot.deg_one_arch a).mp (h _)

end OAI.NumberTheory.RankCircuits.LT
