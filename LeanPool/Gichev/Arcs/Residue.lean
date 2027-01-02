/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Perfect

/-!
# The codimension-one residue functional
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable (d : SectionData n f g a b)
include d
theorem codim (hm : m = n - 1 + (n - 1))
    (R : Form →ₗ[ℝ] QuotientSpace n)
    (hk : ∀ p : Form, p.IsHomogeneous m → (R p = 0 ↔ p ∈ relations f g)) :
    ∃ L : Dual ℝ (QuotientSpace n), ∀ p : Form, p.IsHomogeneous m →
        (L (R p) = 0 ↔ Lost f g (Plane a b) p) := by
  let h := Plane a b
  let U := (R.comp (LinearMap.mulLeft ℝ h)).comp (Slice.low 1 m).subtype
  have hn := d.hn
  have hd : finrank ℝ U.range + 1 = n * n := by
    have hu := U.finrank_range_add_finrank_ker
    cases m with
    | zero =>
      have hz : finrank ℝ (Slice.low 1 0) = 0 := by
        rw [Slice.low, ite_eq_right (by decide : ¬1 ≤ 0)];exact finrank_bot _ _
      have hn1 : n = 1 := by omega
      have hh : n * n = 1 := by rw [hn1]
      omega
    | succ i =>
      have eqlow : Slice.low 1 (i + 1) = slice i := by simp [Slice.low]
      let V := (R.comp (LinearMap.mulLeft ℝ h)).comp (slice i).subtype
      have hr : U.range = V.range := by
        dsimp only [U, V]; rw [eqlow]
      rw [hr]
      have hv : V.ker = (Slice.mult i d.hf d.hg).range := by
        ext1 z
        rw [LinearMap.mem_ker, ← rel_low d.hf d.hg z.property]
        change R (h * z.val) = 0 ↔ _
        rw [hk _ (by simpa only [add_comm 1 i] using
          (plane_degree a b).mul (show z.val.IsHomogeneous i from z.property))]
        exact ⟨d.reg _, fun hv => (relations f g).mul_mem_left _ hv⟩
      have he := V.finrank_range_add_finrank_ker
      rw [hv, LinearMap.finrank_range_of_inj
        (Slice.mult_injective (by omega) d.hf d.hg d.f0 d.g0 d.fg)] at he
      have := previous_size hn hm
      omega
  have dq := U.range.finrank_quotient_add_finrank
  have dim : finrank ℝ (QuotientSpace n) = n * n := by rw [finrank_pi, Fintype.card_fin]
  let e : (QuotientSpace n ⧸ U.range) ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self];omega)
  refine ⟨e.toLinearMap.comp U.range.mkQ, fun p hp => ?_⟩
  change e (Submodule.Quotient.mk (R p)) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
  have aux (w : Slice.low 1 m) : U w = R p ↔ p - h * w.val ∈ relations f g := by
    rw [← hk _ (hp.sub (by rw [mul_comm];exact Slice.low_mul w (plane_degree a b))),
      map_sub, sub_eq_zero, eq_comm]
    rfl
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, (aux w).mp hw⟩
  · intro h'
    obtain ⟨u, v, w, he⟩ := lost_slices d.hf d.hg (plane_degree a b) hp h'
    refine ⟨w, (aux w).mpr (Ideal.mem_span_pair.mpr ⟨u.val, v.val, ?_⟩)⟩
    unfold h; linear_combination he

end ForgetDB.Harmonics.Signed.Gichev.ELK
