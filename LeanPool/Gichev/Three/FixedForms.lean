/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.PairRange

/-!
# Uniqueness of the index in the absence of a common ray
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

variable {k l : ℕ} {C E : ℂ} {D : ℤ}

lemma angular_loop (l : ℕ) (C : ℂ) : Loop (fun x => piece l C (phase x)) := by
  obtain ⟨b, a, _, e⟩ := piece_wave l C
  rw [funext e]
  exact Loop.mul (F:=fun _ => b) ⟨continuous_const, rfl⟩ (rot_loop l a)

lemma normalized_unique (hk : k > 0) (hl : l > 0) (sep : Separate k l C) :
    ∃! D, PairRange k l 1 C D := by
  let M := fun x => piece l C (phase x)
  have f := sn_loop k
  have g : Loop M := angular_loop l C
  have ct : Continuous (w (sn k) M) :=
    joined_cont (f.1.comp (by fun_prop : Continuous (fun t : I => 2 * π * t)))
      (g.1.comp (by fun_prop : Continuous (fun t : I => 2 * π * t)))
  have ed : w (sn k) M 1 = w (sn k) M 0 := by simp [w, f.2, g.2]
  have nz (t) : w (sn k) M t ≠ 0 := fun h =>
    sep (2 * π * t) (congrArg Complex.re h) (congrArg Complex.im h)
  let γ : Boundary := ⟨⟨w (sn k) M, ct⟩, ed, nz⟩
  have W : Winds (w (sn k) M) γ.degree := Winds.of_boundary γ
  refine ⟨γ.degree, ?_, ?_⟩
  · have hu : Leading (piece k 1) k 1 := shell_leading (F:=fun _ => 1) hk analyticAt_const
    have hv : Leading (piece l C) l C := shell_leading (F:=fun _ => C) hl analyticAt_const
    refine ⟨_, _, hu, hv, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have rp : 0 < r := hr
    let V := fun x => r ^ l * M x
    have Vg : Loop V := Loop.mul (F:=fun _ => r ^ l) ⟨continuous_const, rfl⟩ g
    have Z (x) (hx : sn k x = 0) : V x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ rp.ne') (sep x hx)
    have R (x) (hx : sn k x = 0) : 0 < V x * M x := by
      unfold V;rw [mul_assoc];exact mul_pos (pow_pos rp _) (mul_self_pos.mpr (sep x hx))
    have U := (normalize rp Vg Z).mpr ((replaceY f Vg g R).mpr W)
    have first (x) : piece k 1 (rayPt r x) = r ^ k * sn k x := by
      rw [piece_on_ray, show piece k 1 (phase x) = sn k x by simpa using piece_real x 1 k]
    convert U using 1
    funext t
    apply Complex.ext
    · exact first _
    exact piece_on_ray r _ l C
  rintro d ⟨u, v, hu, hv, hd⟩
  exact ((leading_loop hk hl sep hu hv hd).unique W ct ed)

/-- For fixed initial forms without a shared ray the spectrum is a singleton. -/
theorem separate_unique (hk : k > 0) (hl : l > 0) (hc : C ≠ 0)
    (h : ¬SharedRay k l C E) : ∃! D, PairRange k l C E D := by
  obtain ⟨x, hx⟩ := first_ray hk C
  obtain ⟨a, ha, e⟩ := real_on_ray hc hx
  have sep : Separate k l (phase x ^ l * E) := by
    intro t ht hj
    apply h
    refine ⟨t + x, ?_, ?_⟩
    · rw [piece, phase_add, mul_pow, mul_assoc, e]
      change piece k a (phase t) = 0
      rw [piece_real, ht, mul_zero]
    rw [piece, phase_add, mul_pow, mul_assoc]
    exact hj
  obtain ⟨d, hd, un⟩ := normalized_unique hk hl sep
  have invol (z : ℤ) : orient a (orient a z) = z := by unfold orient;split <;> simp
  refine ⟨orient a d, (fix_axis hk hl ha e).mpr (by rwa [invol]), fun y hy => ?_⟩
  have hh := un _ ((fix_axis hk hl ha e).mp hy)
  rw [←hh, invol]

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
