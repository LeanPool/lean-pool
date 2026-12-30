/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Flute.Dual
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Flute.Reprise

/-! # The adelic additive character -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Ade

open scoped Classical in
lemma late_ψ (x : Ade K) : ∀ᶠ r in cofinite, B.ψ (x r) = 1 := by
  rw [cofinite_row]
  exact (cofinite_row.mp x.late).mono fun _ h => B.ψ_of_norm_le_one (B.mem_int.mp h)

open scoped Classical in
/-- The global additive character of the adeles, the product of the local characters. -/
@[no_expose] def ψ : AddChar (Ade K) ℂ where
  toFun x := ∏ᶠ r, B.ψ (x r)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [add_apply, AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.late_ψ y.late_ψ

open scoped Classical in
lemma ψ_rows (x : Ade K) : ψ x = ∏ᶠ r, B.ψ (x r) := by rfl

open scoped Classical in
lemma ψ_iso (f : K ≃+* L) (x : Ade K) : ψ (map f.toRingHom x) = ψ x := by
  simp only [ψ_rows,map_apply,B.ψ_iso]

open scoped Classical in
lemma norm_ψ (x : Ade K) : ‖ψ x‖ = 1 := by
  obtain ⟨s,hs⟩ := (Flute.head x.late_ψ).exists
  rw [ψ_rows, hs]
  simp [norm_prod, B.norm_ψ]

open scoped Classical in
@[fun_prop] lemma continuous_ψ : Continuous (ψ (K:=K)) := by
  refine Flute.continuous_finprod (fun r => B.continuous_ψ.comp (continuous_ap r)) ?_
  intro x
  filter_upwards [(tendsto.mp (tendsto_id (x:=𝓝 x))).2,
    tendsto_snd.eventually (eventually_cofinite_ne (none : Row))] with yr h e
  rcases yr with ⟨y,(_|p)⟩
  · exact False.elim (e rfl)
  · exact B.ψ_of_norm_le_one (B.mem_int.mp h)

open scoped Classical in
lemma ψ_diag (x : K) : ψ (diag x) = 1 := by
  obtain ⟨s,hs,h,h0⟩ := ((Flute.head (diag x).late_ψ).and
    ((Flute.after_head (diag x).late_ψ).and (eventually_ge_atTop ({none}:Finset Row)))).exists
  rw [ψ_rows,hs]
  simp only [diag_apply, B.ψ_diag] at h ⊢
  exact Ground.prod_ψ s (h0 (by simp)) _ (fun p hp => Ground.ψ_some_one.mp (h _ hp))

open scoped Classical in
lemma ψ_send (x : B K r) : ψ (send r x) = B.ψ x := by
  rw [ψ_rows, finprod_eq_single _ r, send_apply]
  intro q h
  rw [send_apply_of_ne h, AddChar.map_zero_eq_one]

open scoped Classical in
lemma zero_of_ψ (x : Ade K) (h : ∀ y, ψ (x * y) = 1) : x = 0 := by
  refine ext fun r => ?_
  rw [zero_apply]
  refine B.zero_of_ψ _ fun y => ?_
  have : x * send r y = send r (x r * y) :=
    ext fun q => by
      rw [mul_apply]
      by_cases e : q = r
      · subst q; simp
      · simp [send_apply_of_ne e]
  simpa only [this,ψ_send] using h (send r y)

open scoped Classical in
lemma ψ_principal_aux
    (hc : ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + diag a ∈ s)
    (x : Ade K) (h : ∀ a, ψ (x * diag a) = 1) : ∃ a, x = diag a :=
  Flute.self_dual diag hc ψ continuous_ψ ψ_diag zero_of_ψ x h

end Ade

open scoped Classical in
/-- The additive character of the local field at the place `v`. -/
abbrev Place.ψ (v : Place K) : AddChar v.F ℂ := v.spot.ψ

open scoped Classical in
lemma Place.ψ_send (v : Place K) (x : v.F) : Ade.ψ (v.send x) = v.ψ x := by
  rw [v.send_def,Ade.ψ_send,Spot.ψ_send]

open scoped Classical in
lemma Ade.late_place_ψ (x : Ade K) :
    ∀ᶠ v : Place K in cofinite, v.ψ (v.read x) = 1 := by
  rw [Place.cofinite_iff, cofinite_row]
  exact (cofinite_row.mp (Place.cofinite_iff.mp x.late_place)).mono fun _ h v =>
    v.ψ_of_norm_le_one (Spot.mem_int.mp (h v))

open scoped Classical in
lemma Ade.ψ_places (x : Ade K) :
    ψ x = ∏ᶠ v : Place K, v.ψ (v.read x) := by
  rw [Flute.places x.late_place_ψ, ψ_rows]
  simp_rw [B.ψ_spots]
  rfl

end OAI.NumberTheory.RankCircuits.LT
