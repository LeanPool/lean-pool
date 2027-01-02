/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SameRay

/-!
# Uniform degree thresholds for the allowed local indices
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

variable {E : ℂ}

lemma simple_data (hl : 0 < l) (E : ℂ) : ∃ M, Band l M ∧ Initial M l E := by
  let M : Data := fun j x => if j = l then piece l E (phase x) else 0
  refine ⟨M, ⟨?_, by simp [M, hl.ne], fun j hj => by simp [M, hj.ne']⟩,
    fun j hj => by simp [M, hj.ne], by simp [M]⟩
  intro j
  by_cases h : j = l
  · subst j
    rw [show M l = fun x => piece l E (phase x) by funext t; simp [M]]
    exact piece_wave l E
  rw [show M j = fun _ => 0 by funext t; simp [M, h]]
  exact zero_wave _

lemma separate_band (hk : k > 0) (sep : Separate k l E)
    (h : Band n M) (ini : Initial M l E) :
    Index k (series n M) D ↔ Winds (w (sn k) (fun x => piece l E (phase x))) D := by
  let A (x) := piece l E (phase x)
  have ss : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 → 0 < series n M r x * A x := by
    apply finite_rays hk
    · intro r x j p
      have per := (regular h r).2
      unfold A
      rw [wave_period (piece_wave l E), ←zsmul_eq_mul, per.zsmul]
      exact p
    intro x hx
    have e : M l x = A x := ini.2 x
    have fi : First M x l := ⟨e.trans_ne (sep x hx), fun i hi => ini.1 i hi x⟩
    have t := (h.first fi).mul_const (A x)
    rw [e] at t
    filter_upwards [t.eventually (eventually_gt_nhds (mul_self_pos.mpr (sep x hx))),
      self_mem_nhdsWithin] with r hr rp
    change 0 < series n M r x / r ^ l * A x at hr
    rw [div_mul_eq_mul_div] at hr
    exact (div_pos_iff_of_pos_right (pow_pos (show 0 < r from rp) _)).mp hr
  have main : ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (w (fun x => r ^ k * sn k x) (series n M r)) D ↔
      Winds (w (sn k) A) D := by
    filter_upwards [ss, self_mem_nhdsWithin] with r s p
    have v : Loop (series n M r) := ⟨(regular h r).1, by simpa using (regular h r).2 0⟩
    exact (normalize (show 0 < r from p) v (fun x e => left_ne_zero_of_mul (s x e).ne')).trans
      (replaceY (sn_loop _) v (angular_loop _ _) s)
  exact (eventually_congr main).trans eventually_const

lemma separate_all (hk : k > 0) (hl : l > 0) (sep : Separate k l E) :
    ∀ᶠ n in atTop, ∀ D, Occurs n k l 1 E D ↔ PairRange k l 1 E D := by
  obtain ⟨d, ⟨u, v, h₁, h₂, hd⟩, _⟩ := normalized_unique hk hl sep
  have hw := leading_loop hk hl sep h₁ h₂ hd
  filter_upwards [eventually_gt_atTop l, eventually_ge_atTop k] with n ln kn D
  constructor
  · intro H
    obtain ⟨M, h, t, i⟩ := lower hl ln.le H
    have w' := (separate_band hk sep h t).mp i
    have z := (sn_loop k)
    have m := angular_loop l E
    have ct : Continuous (w (sn k) (fun x => piece l E (phase x))) :=
      joined_cont (z.1.comp (by fun_prop)) (m.1.comp (by fun_prop))
    have cl : w (sn k) (fun x => piece l E (phase x)) 1 =
      w (sn k) (fun x => piece l E (phase x)) 0 := by
      have he : piece l E (phase (2 * π)) = piece l E (phase 0) := m.2
      simp [w, z.2, he]
    rw [w'.unique hw ct cl]
    exact ⟨_, _, h₁, h₂, hd⟩
  rintro ⟨u', v', h₁', h₂', hd'⟩
  obtain ⟨M, H, ini⟩ := simple_data hl E
  have b := extend_band H ln
  have t := extend_initial ini ln
  exact lift hk kn hl ln.le b t (top_active _ _) ((separate_band hk sep b t).mpr
    (leading_loop hk hl sep h₁' h₂' hd'))

theorem shared_all (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) :
    ∀ᶠ n in atTop, ∀ D, Occurs n k l 1 B D ↔ PairRange k l 1 B D := by
  let R : Finset ℤ := Finset.Icc (-↑(k.gcd l)) (k.gcd l)
  have S := (eventually_all_finset R).mpr (fun d _ => shared_one hk hl hb d)
  filter_upwards [S, eventually_ge_atTop l] with n H ln D
  by_cases h : D ∈ R
  · exact H _ h
  have out : ¬ Allowed (k.gcd l) D := by
    intro t;apply h;apply mem_Icc.mpr
    rcases t with rfl|e
    · simp
    have b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left l hk) e
    omega
  change _ ↔ Planar k l B D
  rw [planar_spectrum hk hl hb]
  apply iff_of_false _ out
  intro z
  obtain ⟨M, h, t, i⟩ := lower hl ln z
  exact out (divisor_law hk hl hb (as_jets h t k) i)

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
