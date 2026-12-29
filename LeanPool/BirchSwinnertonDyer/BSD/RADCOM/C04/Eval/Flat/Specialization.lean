/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Flat

/-! # Local flatness from evaluations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {v : W.Place} [W.Strict] {A B X Y : W.C.Ob} {f : W.C.Arr} {R : W.G.Cut} {s t : ℝ}

/-! ## Flatness service -/

theorem ev_point (ω : v.Ev) : Point v ω.len where
  loc := fun _ => ω.local_full
  cross := ω.crosses
  bundle := fun _ _ => ω.len_bundle_mul
  tape := fun _ => ω.len_tape

theorem flat_iff : v.Flat s X ↔ ∀ ω : v.Ev, FlatAt v ω.len s X :=
  ⟨fun h ω => ⟨h.killed, fun _ ky => h.len_mul ky ω⟩,
   fun h => ⟨(h (Classical.ofNonempty)).killed, fun ky ω => (h ω).length ky⟩⟩

theorem detect (hx : v.Local X) {U} (u : U ≤ X.full)
    (z : ∀ ω : v.Ev, ω.len U = 0) : U = ⊥ := by
  have a := v.integral_len hx u
  simp_rw [z] at a
  rw [MeasureTheory.integral_zero, eq_div_iff v.pos.ne', zero_mul] at a
  by_contra ne
  have t := hx.tor.strict (show ⊥ ≤ X.full from bot_le) u (bot_lt_iff_ne_bot.mpr ne)
  rw [W.charge.zero, ← a] at t
  exact lt_irrefl _ t

theorem mono_flat (hx : v.Flat s X) (m : f.Mono) (k : v.Killed s f.tgt) :
    (X.id * f).Mono := by
  have ks := k.of_mono ⟨rfl,rfl⟩ m
  have l : v.Local (X.id * f).src := by
    rw [src_mul, src_id]
    exact ks.isLocal.mul_left _
  refine detect l (by wt) (fun ω => ?_)

  have t := ω.len.arr_add_ker _ (ω.local_full l)
  have val : ω.len f.im = ω.len.obj f.src :=
    ω.len.arr_of_mono m (ω.local_full ks.isLocal)
  rw [LocLen.arr, im_mul, im_id,
    (ev_point ω).full_mul (flat_iff.mp hx ω) k (by wt), val,
    src_mul, src_id, hx.len_mul ks] at t
  linarith

theorem exact_flat (hx : v.Flat s X) {g : W.C.Arr} (e : Exact f g)
    (k : v.Killed s g.tgt) : Exact (X.id * f) (X.id * g) := by
  obtain ⟨u,w,mid,ep,m,rfl⟩ := g.exists_epi_mono_fact
  rw [tgt_comp] at k
  have hu : Exact f u :=
    ⟨e.mid.trans (src_comp ..), e.eq.trans (m.ker_comp mid)⟩
  rw [id_mul_comp _ mid]
  exact (hu.id_mul_of_epi ep X).post (mono_flat hx m k) (by wt)

theorem flat_mul (hx : v.Flat s X) (hy : v.Flat s Y) :
    v.Flat s (X*Y) where
  killed := hx.killed.mul_right _
  len_mul := by
    intro Z kz ω
    rw [mul_assoc, hx.len_mul (kz.mul_left Y), hy.len_mul kz, hx.len_mul hy.killed]
    ring

instance evalFlat : OAI.NumberTheory.BSD.RADCOM.EvalFlatTheory where
  ops _ := {
    flat_spec_quot := fun hs a =>
      flat_iff.mpr fun ω => (ev_point ω).flat_Q hs a
    flat_red := fun hs a =>
      flat_iff.mpr fun ω => (ev_point ω).flat_red hs a
    iso := fun h hf i =>
      flat_iff.mpr fun ω => (ev_point ω).flat_iso (flat_iff.mp h ω) hf i
    mul := flat_mul
    mono_id_mul := fun h _ => mono_flat h
    exact_id_mul := fun h _ _ he _ => exact_flat h he
    len_full_mul := fun h _ k _ u ω =>
      (ev_point ω).full_mul (flat_iff.mp h ω) k u
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
