/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Contact

/-!
# The divisor law for normalized germs
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

variable {k l : ℕ} {D : ℤ} {V : ℝ → ℝ → ℝ} {M : ℕ → ℝ → ℝ}

/-- Minimal radial hypotheses after the first coordinate has been
straightened. They allow flat remainders away from the zero rays. -/
structure Jets (k l : ℕ) (B : ℝ) (V : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ) : Prop where
  waves : ∀ i, Wave i (M i)
  low : ∀ i < l, ∀ x, M i x = 0
  leading : ∀ x, M l x = B * sn l x
  regular : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (V r) ∧ Function.Periodic (V r) (2 * π)
  detects : ∀ x, sn k x = 0 → (∀ i, M i x = 0) →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), V r x = 0
  firstLimit : ∀ x, sn k x = 0 → ∀ i, First M x i →
    Tendsto (fun r => V r x / r ^ i) (𝓝[>] (0 : ℝ)) (𝓝 (M i x))

/-- The pair `(r^k sin(kx), V r x)` winds `D` times for all sufficiently small `r > 0`. -/
def Index (k : ℕ) (V : ℝ → ℝ → ℝ) (D : ℤ) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (w (fun x => r ^ k * sn k x) (V r)) D

lemma normalize {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ} (g : Loop G)
    (nz : ∀ x, sn k x = 0 → G x ≠ 0) :
    Winds (w (fun x => r ^ k * sn k x) G) D ↔ Winds (w (sn k) G) D := by
  apply replaceX g ((show Loop (fun _ => r ^ k) from ⟨continuous_const, rfl⟩).mul (sn_loop k))
    (sn_loop k)
  intro x hx
  have hn : sn k x ≠ 0 := fun h => nz _ h hx
  rw [mul_assoc, ←sq]
  positivity

lemma trace_nonzero {r : ℝ} (hk : k > 0) (per : Function.Periodic (V r) (2 * π))
    (hw : Winds (w (fun x => r ^ k * sn k x) (V r)) D) :
    ∀ x, sn k x = 0 → V r x ≠ 0 := by
  intro x hx
  obtain ⟨j, hj, n, rfl⟩ := all_rays hk hx
  rw [←zsmul_eq_mul, per.zsmul n _]
  intro hv
  let t : I := ⟨j / ((2 : ℝ) * k), by
    constructor
    · positivity
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) * k), one_mul]
    exact_mod_cast hj.le⟩
  have h : 2 * π * t = ray k j := by
    change 2 * π * (j / (2 * (k : ℝ))) = _
    unfold ray;field_simp
  apply hw.1 t
  unfold w
  simp only [h, ray_zero hk j, hv, mul_zero]
  rfl

variable {B : ℝ}
lemma stabilized (hk : k > 0) (J : Jets k l B V M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 → ∀ i, First M x i → 0 < V r x * M i x := by
  have G : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 →
      Function.Periodic (V r) (2 * π) → ∀ i, First M x i → 0 < V r x * M i x := by
    apply finite_rays hk
    · intro r x n h per i hi
      have hh : First M x i := by
        simpa only [First, wave_period (J.waves _)] using hi
      rw [wave_period (J.waves _), ←zsmul_eq_mul, per.zsmul n _]
      exact h per _ hh
    intro x hx
    by_cases h : ∃ i, First M x i
    · obtain ⟨i, hi⟩ := h
      have hi' := (J.firstLimit x hx i hi).mul_const (M i x)
      filter_upwards [hi'.eventually (eventually_gt_nhds (mul_self_pos.mpr hi.1)),
        self_mem_nhdsWithin] with r hr hpos
      intro _ j hj
      have eq : i = j := by
        rcases lt_trichotomy i j with hij|hij|hij
        · exact absurd (hj.2 i hij) hi.1
        · exact hij
        exact absurd (hi.2 j hij) hj.1
      subst j
      change 0 < V r x / r ^ i * M i x at hr
      rw [div_mul_eq_mul_div] at hr
      exact (div_pos_iff_of_pos_right (pow_pos (show 0 < r from hpos) _)).mp hr
    exact Eventually.of_forall fun _ _ i hi => absurd ⟨i, hi⟩ h
  filter_upwards [G, J.regular] with r h hr
  exact fun x hx => h _ hx hr.2

theorem divisor_law (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (J : Jets k l B V M) (I0 : Index k V D) : Allowed (k.gcd l) D := by
  classical
  have hf (x) (hx : sn k x = 0) : ∃ i, First M x i := by
    have e : ∃ i, M i x ≠ 0 := by
      by_contra! h
      obtain ⟨r, ⟨⟨_, per⟩, hw⟩, hr⟩ :=
        ((J.regular.and I0).and (J.detects _ hx h)).exists
      exact trace_nonzero hk per hw _ hx hr
    exact ⟨Nat.find e, Nat.find_spec e, fun _ hi => not_not.mp (Nat.find_min e hi)⟩
  obtain ⟨r, ⟨⟨⟨c, per⟩, hw⟩, sign⟩, hr⟩ :=
    (((J.regular.and I0).and (stabilized hk J)).and self_mem_nhdsWithin).exists
  have g : Loop (V r) := ⟨c, by simpa using per 0⟩
  exact classify hk hl c per J.waves J.low ⟨_, hb, J.leading⟩ hf sign
    ((normalize hr g (trace_nonzero hk per hw)).mp hw)
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
