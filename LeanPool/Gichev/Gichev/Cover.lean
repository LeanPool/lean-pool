/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Geometry

/-!
# Covering nearby zeros by cones about the limiting rays
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division
open Real Angular.Cartesian
open Angular (Coeff mode wave radialPart harmonic q signed_path along base_endpoint)
variable {n : ℕ} {f : Form} {A : Fin n → Coeff} {j : Fin n}

variable {z : Sphere} {t : ℝ}

theorem swing (z : Sphere) (s t : ℝ) : ray z (-s) (t + π) = ray z s t := by
  have he : polarPoint (-s) (t + π) = polarPoint s t := by simp [polarPoint]
  unfold ray
  congr 1
  exact Subtype.ext (congrArg coords.symm he)

theorem swing' (z : Sphere) (s t : ℝ) : ray z (-s) (t - π) = ray z s t := by
  simpa using (swing z (-s) (t - π)).symm

/-- All solutions in a narrow cone lie on its one graph, if that direction occurs. -/
theorem cone (h : Represents n (Law.inFrame frames z f) A) (hj : First A j)
    (φ : Directions f z → ℝ → ℝ) (hg : ∀ i, Graph (alongRay f z) i.val (φ i))
    (ht : t ∈ Set.Ico (0 : ℝ) π) :
    ∀ᶠ w in 𝓝 ((0 : ℝ), t), w.1 ≠ 0 → alongRay f z w.1 w.2 = 0 →
      ∃ i, φ i w.1 = w.2 := by
  by_cases hm : mode (A j) (j.val + 1) t = 0
  · let i : Directions f z := ⟨t, ht, (graph_mode h hj).mpr hm⟩
    exact (hg i).2.2.mono fun w h₁ hs he => ⟨i, (h₁ hs).mp he⟩
  have hn : Function.uncurry (profile A j) (0, t) ≠ 0 := by
    change profile A j 0 t ≠ 0
    rw [profile_zero hj]
    exact mul_ne_zero (base_endpoint _ _) hm
  filter_upwards [(profile_cont A j).continuousAt.eventually_ne hn,
    continuous_fst.continuousAt.eventually sin_ne] with w hw hs h₁ hz
  rw [ray_eval, profile_eq h hj] at hz
  exact False.elim (mul_ne_zero (pow_ne_zero _ (hs h₁)) hw hz)

theorem ray_cover (h : Represents n (Law.inFrame frames z f) A) (hj : First A j)
    (φ : Directions f z → ℝ → ℝ) (hg : ∀ i, Graph (alongRay f z) i.val (φ i)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (-π) π, s ≠ 0 → alongRay f z s t = 0 →
      ∃ i, ray z s t = ray z s (φ i s) ∨ ray z s t = ray z (-s) (φ i (-s)) := by
  apply uniform_compact isCompact_Icc
  intro t ht
  rcases lt_or_ge t 0 with ht₀|ht₀
  · have hh : t + π ∈ Set.Ico (0 : ℝ) π := ⟨by linarith [ht.1], by linarith⟩
    have hc : Tendsto (fun w : ℝ × ℝ => (-w.1, w.2 + π)) (𝓝 (0, t)) (𝓝 (0, t + π)) := by
      simpa using (show Continuous (fun w : ℝ × ℝ => (-w.1, w.2 + π)) by fun_prop).tendsto (0, t)
    filter_upwards [hc.eventually (cone h hj φ hg hh)] with w hw hs hz
    obtain ⟨i, hi⟩ := hw (neg_ne_zero.mpr hs) (by simpa [alongRay, swing] using hz)
    exact ⟨i, Or.inr (by rw [hi, swing])⟩
  rcases lt_or_ge t π with htπ|htπ
  · filter_upwards [cone h hj φ hg ⟨ht₀, htπ⟩] with w hw hs hz
    obtain ⟨i, hi⟩ := hw hs hz
    exact ⟨i, Or.inl (by rw [hi])⟩
  · have hh : t - π ∈ Set.Ico (0 : ℝ) π := ⟨by linarith, by linarith [ht.2, pi_pos]⟩
    have hc : Tendsto (fun w : ℝ × ℝ => (-w.1, w.2 - π)) (𝓝 (0, t)) (𝓝 (0, t - π)) := by
      simpa using (show Continuous (fun w : ℝ × ℝ => (-w.1, w.2 - π)) by fun_prop).tendsto (0, t)
    filter_upwards [hc.eventually (cone h hj φ hg hh)] with w hw hs hz
    obtain ⟨i, hi⟩ := hw (neg_ne_zero.mpr hs) (by simpa [alongRay, swing'] using hz)
    exact ⟨i, Or.inr (by rw [hi, swing'])⟩

end ForgetDB.Harmonics.Signed.Gichev
