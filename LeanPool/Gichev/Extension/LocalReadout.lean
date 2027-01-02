/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PolynomialRays

/-!
# Computing a local index from ray data
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Prescribe
variable {k l : ℕ} {B : ℝ} {D : ℤ} {s : ℕ → ℝ}

theorem reads (hk : k > 0) (hl : l > 0) (hs : Fits k l B s) :
    ∃ d : ℤ, balance k s = d * 2 ∧
      LocalDegree (couple (piece k 1) (corrected l B (select k s))) d := by
  let V (r x : ℝ) := corrected l B (select k s) (rayPt r x)
  have H : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ d : ℤ, balance k s = d * 2 ∧
      Winds (w (fun x => r ^ k * sn k x) (V r)) d := by
    filter_upwards [signs hk hl hs, self_mem_nhdsWithin] with r h hr
    have per : Function.Periodic (V r) (2 * π) := fun x =>
      congrArg (corrected l B (select k s)) (rayPt_periodic r x)
    have v : Loop (V r) := ⟨(corr_cont _ _ _).comp (show Continuous (rayPt r) by
      unfold rayPt phase; fun_prop), by simpa using per 0⟩
    have n : ∀ x, sn k x = 0 → V r x ≠ 0 := by
      intro x hx
      obtain ⟨j, hj, m, rfl⟩ := all_rays hk hx
      rw [← zsmul_eq_mul, per.zsmul m _]
      exact left_ne_zero_of_mul (h j (mem_range.mpr hj)).ne'
    have cf : Continuous (w (sn k) (V r)) := joined_cont
      (by unfold sn; fun_prop) (v.1.comp (by fun_prop))
    have cl : w (sn k) (V r) 1 = w (sn k) (V r) 0 := by simp [w, v.2, (sn_loop k).2]
    let γ : Boundary := ⟨⟨_, cf⟩, cl,
      fun t e => n _ (congrArg Complex.re e) (congrArg Complex.im e)⟩
    have hw : Winds (w (sn k) (V r)) γ.degree := Winds.of_boundary γ
    refine ⟨_, ?_, (normalize (show 0 < r from hr) v n).mpr hw⟩
    rw [crossing hk v hw, balance]
    congr 1
    apply sum_congr rfl
    intro j hj
    change _ = _ * sgn (corrected l B (select k s) (rayPt r (ray k j)))
    rw [sgn_of_mul (h j hj)]
    rcases (hs j (mem_range.mp hj)).1 with h|h <;> simp [h, sgn]
  obtain ⟨r, d, he, _⟩ := H.exists
  refine ⟨d, he, ?_⟩
  filter_upwards [H] with ρ hρ
  obtain ⟨d', he', h'⟩ := hρ
  have ed : (d : ℝ) = d' := by linarith
  rw [show d = d' by exact_mod_cast ed]
  convert h' using 1
  funext t
  have first (x : ℝ) : piece k 1 (rayPt ρ x) = ρ ^ k * sn k x := by
    rw [piece_on_ray, show piece k 1 (phase x) = sn k x by simpa using piece_real x 1 k]
  apply Complex.ext <;> simp [couple, ringPt, w, first, V]

end Prescribe
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
