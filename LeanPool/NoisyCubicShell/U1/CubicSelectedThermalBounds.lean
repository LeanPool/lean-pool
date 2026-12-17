/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLaw

/-! # Cubic Selected Thermal Bounds -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

theorem cubicShort_sub {r s : ℕ} {p q : Site} (hp : cubicShort r p) (hq : cubicShort s q) :
    cubicShort (r + s) (p - q) := by
  rw [sub_eq_add_neg]
  exact cubicShort_add hp (cubicShort_negate hq)

/-- With sufficient seat margin, a spurious short displacement cannot appear
between any two boxed signed observations after period reduction. -/
theorem cubicProjection_not_near (N M r : ℕ) (hN : 3 * M + 2 * r < N) (p q : Site)
    (hp : cubicShort r p) (hq : cubicShort r q) (hfar : ¬cubicShort (3 * M) (p - q)) :
    ¬torusPhysicalNear N (3 * M) (torusProject N p) (torusProject N q) :=
  by
  rintro ⟨d, hd, he⟩
  have h : torusProject N d = torusProject N (p - q) :=
    by
    rw [map_sub]
    apply add_left_cancel (a := -torusProject N p)
    rw [← he]
    abel
  have hEq :=
    torusShort_injective N (3 * M) (r + r) (by omega) _ _ hd (cubicShort_sub hp hq) h
  exact hfar (hEq ▸ hd)

/-- The selected one-site fault bound in any finite lattice observation vector. -/
theorem selectedThermal_point_fault {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (q : W → Site) (w : W) :
    finiteEventMass (selectedThermalAtom u hu hs q) (fun v => v w ≠ 0) ≤
      157464 * u / (1 - 157464 * u) :=
  by
  let f (v : W → Bit) : ℝ := if v w ≠ 0 then 1 else 0
  have ht := selectedThermalExpect_tendsto u hu hs q f
  have hSmall : 157464 * u < 1 := by linarith only [hs, hu]
  have h : (∑ v, selectedThermalAtom u hu hs q v * f v) ≤ 157464 * u / (1 - 157464 * u) :=
    by
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro j
    let N := cubicSelectedPeriod j
    let ell := cubicWrapCutoff N
    let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
    have he := native_thermal_point_fault N ell hEll (torusProject N (q w)) u hu hSmall
    refine
      (show
            selectedThermalExpect u q f j =
              finiteEventMass (torusNativeGasMass N ell u)
                (fun G => torusGasFill N ell hEll G (torusProject N (q w)) ≠ 0)
            from ?_).le.trans
        he
    unfold selectedThermalExpect torusThermalExpectation finiteEventMass f
    apply sum_congr rfl
    intro G _
    by_cases h0 : torusGasFill N ell hEll G (torusProject N (q w)) = 0 <;> simp [h0, N, ell]
  refine
    (show
          finiteEventMass (selectedThermalAtom u hu hs q) (fun v => v w ≠ 0) =
            ∑ v, selectedThermalAtom u hu hs q v * f v
          from ?_).le.trans
      h
  unfold finiteEventMass f
  exact sum_congr rfl fun v _ => by by_cases h0 : v w = 0 <;> simp [h0]

/-- Selected native center/remote covariance for any bounded remote observer;
the exact original lattice distance controls the limit without uniformity issues. -/
theorem selectedThermal_covariance {Z W : Type*} [Fintype Z] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (Q : Z → Site) (z : Z) (a : W → Z) (M : ℕ)
    (hfar : ∀ w, ¬cubicShort (3 * M) (Q z - Q (a w))) (g : (W → Bit) → ℝ)
    (hg : ∀ y, |g y| ≤ 1) :
    |fCovariance (selectedThermalAtom u hu hs Q) (fun v => bitSign (v z))
          (fun v => g (fun w => v (a w)))| ≤
      2 * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  let X (v : Z → Bit) := bitSign (v z)
  let Y (v : Z → Bit) := g (fun w => v (a w))
  let f (v : Z → Bit) := X v * Y v
  have hU : u ≤ 1 := by linarith only [hu, hs]
  have ht :=
    ((selectedThermalExpect_tendsto u hu hs Q f).sub
        ((selectedThermalExpect_tendsto u hu hs Q X).mul
          (selectedThermalExpect_tendsto u hu hs Q Y))).abs
  change |fCovariance (selectedThermalAtom u hu hs Q) X Y| ≤ _
  unfold fCovariance fExpectation
  apply le_of_tendsto ht
  obtain ⟨r, hr⟩ := finite_observations_bounded Q
  filter_upwards [cubicSelectedPeriod_tendsto.eventually
      (eventually_ge_atTop (3 * M + 2 * r + 1))] with
    j hj
  let N := cubicSelectedPeriod j
  let ell := cubicWrapCutoff N
  let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
  have hN : 3 * M + 2 * r < N := by dsimp [N]; omega
  have hFar (w : W) :=
    cubicProjection_not_near N M r hN (Q z) (Q (a w)) (hr z) (hr (a w)) (hfar w)
  exact
    native_thermal_covariance N ell hEll (torusProject N (Q z))
      (fun w => torusProject N (Q (a w))) M hFar u hu hU hs g hg

end
end U1.Chi
