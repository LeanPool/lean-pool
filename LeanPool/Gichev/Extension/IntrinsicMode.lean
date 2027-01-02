/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.WholeSphere

/-!
# Leading terms and local degree in intrinsic polar coordinates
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

variable {E : ℂ} {f g : Form}

/-- Intrinsic in the chosen polar coordinate. The limit uses geodesic distance. -/
def Lead (l : ℕ) (g : Form) (E : ℂ) :=
  ∀ t, Tendsto (fun s => eval (polarPoint s t) g / s ^ l)
    (𝓝[>] (0 : ℝ)) (𝓝 (piece l E (phase t)))

lemma initial_iff (h : Band n M) (v : Models n g M) (hl : 0 < l) (ln : l ≤ n) :
    Lead l g E ↔ Initial M l E := by
  unfold Lead
  unfold Models at v
  simp_rw [v]
  constructor
  · intro j
    have low (i : ℕ) (hi : i < l) : ∀ t, M i t = 0 := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro t
        by_cases z : i = 0
        · rw [z];exact h.start t
        have lim := series_limit n M i t (by omega) (by omega) (fun u hu => ih u hu (by omega) t)
        have L : Tendsto (fun r : ℝ => r ^ (l - i)) (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_pow (Nat.sub_pos_of_lt hi).ne'] using
            ((show Continuous (fun x : ℝ => x ^ (l - i)) by fun_prop).continuousWithinAt
              (x:=(0 : ℝ)) (s:=Set.Ioi 0)).tendsto
        apply tendsto_nhds_unique lim
        have P := (j t).mul L
        rw [mul_zero] at P
        apply P.congr'
        filter_upwards [self_mem_nhdsWithin] with r hr
        have rp : 0 < r := hr
        rw [show r ^ l = r ^ (l - i) * r ^ i by rw [←pow_add, Nat.sub_add_cancel hi.le]]
        field_simp
    exact ⟨low, fun t => tendsto_nhds_unique
      (series_limit n M l t hl ln (fun i hi => low i hi t)) (j t)⟩
  intro j t
  rw [← j.2 t]
  exact series_limit n M l t hl ln (fun i hi => j.1 i hi t)

/-- All sufficiently small positive polar circles have winding number `D`. -/
def Degree (f g : Form) (D : ℤ) := ∀ᶠ s in 𝓝[>] (0 : ℝ), Winds (polarTrace f g s) D

lemma transport (h : Band n M) (u : Single n k f) (v : Models n g M) :
    Degree f g D ↔ Index k (series n M) D := by
  have E : ∀ᶠ s in 𝓝[>] (0 : ℝ), Winds (polarTrace f g s) D ↔
      Winds (w (fun t => s ^ k * sn k t) (series n M s)) D := by
    filter_upwards [rad_positive n k, self_mem_nhdsWithin] with s hs rp
    let V := series n M s
    have eq : polarTrace f g s = w (fun t => rad n k s * sn k t) V := by
      funext t
      exact Complex.ext (u _ _) (v _ _)
    rw [eq]
    by_cases nz : ∀ x, sn k x = 0 → V x ≠ 0
    · have l : Loop V := ⟨(regular h s).1, by simpa using (regular h s).2 0⟩
      apply replaceX l
        ((show Loop (fun _ => rad n k s) from ⟨continuous_const, rfl⟩).mul (sn_loop k))
        ((show Loop (fun _ => s ^ k) from ⟨continuous_const, rfl⟩).mul (sn_loop k))
      intro x hx
      have hn : sn k x ≠ 0 := fun e => nz x e hx
      have sp : 0 < s := rp
      rw [mul_mul_mul_comm]
      exact mul_pos (mul_pos hs (pow_pos sp _)) (mul_self_pos.mpr hn)
    push Not at nz
    obtain ⟨x, hx, h0⟩ := nz
    have ne (c : ℝ) : ¬Winds (w (fun t => c * sn k t) V) D := by
      intro hw
      let i : ℤ := ⌊x / (2 * π)⌋
      let t : I := ⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have e : x = 2 * π * t + i * (2 * π) := by
        change x = 2 * π * (x / (2 * π) - i) + i * (2 * π)
        rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
      rw [e, sn, mul_add, show (k : ℝ) * (i * (2 * π)) = ↑((k : ℤ) * i) * (2 * π) by push_cast;ring,
        sin_add_int_mul_two_pi] at hx
      have per : Function.Periodic V (2 * π) := (regular h s).2
      rw [e, ←zsmul_eq_mul, per.zsmul i (2 * π * t)] at h0
      apply hw.1 t
      simp only [w, sn, hx, h0, mul_zero]
      rfl
    exact iff_of_false (ne _) (ne _)
  exact eventually_congr E

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
