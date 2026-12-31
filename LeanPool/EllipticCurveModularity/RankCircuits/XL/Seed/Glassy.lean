/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Post

import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Current
import Mathlib.Data.ZMod.QuotientGroup

/-! # Unramified primes of number fields -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

open North Filter

open scoped Classical in
/-- The image in the absolute Galois group of the local Frobenius at `p`. -/
def fr (p : Nat.Primes) : GQ := loc p (frob p)

open scoped Classical in
/-- The inertia group at `p` fixes every embedding of `K`, that is, `K` is unramified at `p`. -/
def Glassy (K : Type) [Field K] (p : Nat.Primes) : Prop :=
  ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

open scoped Classical in
/-- `K` is unramified at every prime outside `S`. -/
def ClearSky (K : Type) [Field K] (S : Finset Nat.Primes) : Prop :=
  ∀ p ∉ S, Glassy K p

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : Nat.Primes}

namespace Glassy

open scoped Classical in
lemma below (h : Glassy L p) (i : K →+* L) : Glassy K p := by
  intro g hg a
  obtain ⟨a,rfl⟩ := a.extend i
  rw [← Emb.smul_comp, h g hg]

open scoped Classical in
lemma e (h : Glassy K p) (v : V K) (hv : v.p = p) : v.e = 1 := by
  obtain ⟨a,rfl⟩ := send hv
  rw [← (post_spec p).inertia_count, show {b | ∃ g ∈ inertia p, loc p g • a = b} = {a} from
    Set.ext fun _ ↦ ⟨by rintro ⟨g,hg,rfl⟩; exact h g hg _, by
      rintro rfl; exact ⟨1, (inertia p).one_mem, by simp⟩⟩, Set.ncard_singleton]

open scoped Classical in
lemma count (h : Glassy K p) (v : V K) (hv : v.p = p) :
    Set.ncard {a | post p a = v} = v.f := by
  rw [(post_spec p).count v hv,h.e v hv,one_mul]

open scoped Classical in
lemma fiber (h : Glassy K p) (a b : Emb K) :
    post p a = post p b ↔ ∃ z : ℤ, fr p ^ z • a = b := by
  rw [(post_spec p).fiber]
  constructor
  · rintro ⟨g,rfl⟩
    let f := MulAction.toPermHom GQ (Emb K)
    let j := f.comp (loc p)
    let H := (Subgroup.zpowers (f (fr p))).comap j
    have top : H = ⊤ := by
      apply (froben_frob p).generates
      · apply isClosed_iff_frequently.mpr
        intro x hx
        obtain ⟨y,hy,e⟩ := (hx.and_eventually (eventually_all.mpr fun a : Emb K ↦
          (continuous_loc p).continuousAt.eventually (a.eventually_smul (loc p x)))).exists
        change j x ∈ Subgroup.zpowers (f (fr p))
        rw [show j x = j y from Equiv.ext fun a ↦ (e a).symm]
        exact hy
      · intro x hx
        change j x ∈ Subgroup.zpowers (f (fr p))
        rw [show j x = 1 from Equiv.ext (h x hx)]
        exact one_mem _
      · exact Subgroup.mem_zpowers _
    have mem : g ∈ H := by rw [top]; trivial
    obtain ⟨z,e⟩ : j g ∈ Subgroup.zpowers (f (fr p)) := mem
    beta_reduce at e
    rw [← map_zpow] at e
    exact ⟨z,congrArg (fun u ↦ u a) e⟩
  · rintro ⟨z,rfl⟩
    exact ⟨frob p ^ z, by rw [map_zpow]; rfl⟩

open scoped Classical in
lemma period (h : Glassy K p) (a : Emb K) (n : ℕ) :
    fr p ^ n • a = a ↔ (post p a).f ∣ n := by
  have eq : MulAction.orbit (Subgroup.zpowers (fr p)) a = {b | post p b = post p a} :=
    Set.ext fun b ↦ by
      refine Iff.trans ?_ (eq_comm.trans (h.fiber ..)).symm
      constructor
      · rintro ⟨⟨g,z,rfl⟩,rfl⟩; exact ⟨z,rfl⟩
      · rintro ⟨z,rfl⟩; exact ⟨⟨_,z,rfl⟩,rfl⟩
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd,MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, eq,h.count _ (post_p ..)]

open scoped Classical in
lemma fixes (h : Glassy K p) (a : Emb K) :
    fr p ^ (post p a).f • a = a :=
  (h.period ..).mpr dvd_rfl

open scoped Classical in
lemma fixed (h : Glassy K p) (a : Emb K) :
    fr p • a = a ↔ (post p a).f = 1 := by
  simpa using h.period a 1

end Glassy

open scoped Classical in
open IntermediateField in
lemma eventual_unit (x : QB) (hx : x ≠ 0) :
    ∀ᶠ p in cofinite, ‖via p x‖ = 1 := by
  let E := ℚ⟮x⟯
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := NumberField.of_module_finite ℚ E
  let y : E := ⟨x,mem_adjoin_simple_self ℚ x⟩
  have ne : y ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have : ∀ᶠ p in cofinite, p ∉ (divisor y).support.image V.p :=
    (Finset.finite_toSet _).compl_mem_cofinite
  refine this.mono fun p hp ↦ (post_unit p E.val.toRingHom ne).mp ?_
  exact of_not_not (fun h ↦ hp (Finset.mem_image.mpr
    ⟨_,Finsupp.mem_support_iff.mpr h,post_p ..⟩))

open scoped Classical in
lemma glassy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Glassy K p := by
  obtain ⟨x,h⟩ := Emb.generator K
  have ok (a : Emb K) : ∀ᶠ p in cofinite, ‖via p (a x)‖ ≤ 1 := by
    by_cases e : a x = 0
    · simp [e]
    · exact (eventual_unit _ e).mono fun _ ↦ le_of_eq
  have distinct (a b : Emb K) : ∀ᶠ p in cofinite, a ≠ b → ‖via p (a x-b x)‖ = 1 := by
    by_cases e : a = b
    · simp [e]
    · exact (eventual_unit _ (sub_ne_zero.mpr (h.ne e))).mono fun _ u _ ↦ u
  filter_upwards [eventually_all.mpr ok, eventually_all.mpr
    (fun a ↦ eventually_all.mpr (distinct a))] with p u v g hg a
  by_contra ne
  have := v _ _ ne
  rw [map_sub,Emb.smul_apply,via_loc] at this
  exact ((mem_inertia_iff p).mp hg _ (u a)).ne this

variable {S T : Finset Nat.Primes}

open scoped Classical in
omit [NumberField K] in
lemma ClearSky.mono (h : ClearSky K S) (sub : S ⊆ T) : ClearSky K T :=
  fun p hp ↦ h p (mt (@sub _) hp)

open scoped Classical in
lemma ClearSky.below (h : ClearSky L S) (i : K →+* L) : ClearSky K S :=
  fun p hp ↦ (h p hp).below i

open scoped Classical in
lemma off_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ S : Finset α, ∀ a ∉ S, P a :=
  have f : Set.Finite {a | ¬P a} := h
  ⟨f.toFinset,fun _ ha ↦ of_not_not fun n ↦ ha (f.mem_toFinset.mpr n)⟩

open scoped Classical in
lemma clears (K : Type) [Field K] [NumberField K] : ∃ S, ClearSky K S :=
  off_finset (glassy K)

end OAI.NumberTheory.RankCircuits.XL.Seed
