/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzoNativeWindow

/-! Supports the binary-movie formalization, beginning with `perGuard`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open A62U12.Family A62U12.Bridge A62U12.Accuracy
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (b : X → Bool)
/-- Reference gain expressed as mass per unit of guard-window width. -/
def perGuard (k : ℕ) (u v z c : ℝ) := (gain k u v z c).toReal/u
theorem gain_finite (k : ℕ) (u v z c : ℝ) : gain k u v z c ≠ ⊤ := by
  unfold gain theta;finiteness
theorem perGuard_pos (k : ℕ) {u v z c : ℝ} (hu : 0 < u) (hv : u < v) (hz : 0 < z) :
    0<perGuard k u v z c := div_pos (ENNReal.toReal_pos (gain_pos k hu hv hz).ne'
      (gain_finite k u v z c)) hu
/-- Guard width times the integrated, flank-selected Palm exit density in the specified bin. -/
def nativeBin (k : ℕ) (u v z : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (l r : ℝ) :=
  u*(∫ t in l..r,successDensity (palmPass C b (fun j _ => nearGate (reversedRival C) b u v z k j)
        (fun j _ => near_bounds (reversedRival C) b hu hv hz k j)) (fun _ e => nearGate C b u v z k
          e) t)
theorem nativeBin_nn (k : ℕ) {u v z : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) {l r : ℝ} (hl : 0 ≤
    l)
    (hr : l ≤ r) :
    0≤nativeBin C b k u v z hu hv hz l r := by
  apply mul_nonneg hu;apply intervalIntegral.integral_nonneg hr;intro t ht
  exact (success_le_exit _ _ (fun _ e => near_bounds C b hu hv hz k e) t (hl.trans ht.1)).1
theorem tv_native_contrast (Q : Measure Film) (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut :
    v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (hsw : s < Real.log 2) (hl : 2 * s ≤ hi c) :
    let L:=reach k v z;let R:=outerR k u v z c;let m:=perGuard k u v z c
    let read:=readWindow id (-L) (L+R)
    eventTV ((idealFilm k c hc).map read) (Q.map read)≤ENNReal.ofReal (u*m*s/16) →
    matchesHalves C b Q k u v z L R (hi c-s) (hi c) → matchesHalves C b Q k u v z L R (hi c) (hi
      c+s) →
    nativeBin C b k u v z hu.le hv.le hz.le (hi c-s) (hi c) ≤ u*m*s/16 ∧
      9*(u*m*s)/16≤nativeBin C b k u v z hu.le hv.le hz.le (hi c) (hi c+s) := by
  intro L R m read tv left right
  have vp:=hu.trans hv
  have hL : 0≤L := by dsimp [L,reach];positivity
  have hR : 0≤R := by dsimp [R,outerR];change 0≤L+u+hi c+Real.log 2;linarith
  obtain ⟨ea,la⟩ := ordinary_tv_evidence k c hc u v z s hu hv hcut hz hshort hs hsw _ _ tv
  have a := native_window_of_halves C b Q k hu.le hv.le hz.le hL hR
    (by linarith : 0 ≤ hi c - s) (by linarith) left
  have q := native_window_of_halves C b Q k hu.le hv.le hz.le hL hR
    (by linarith : 0 ≤ hi c) (by linarith) right
  change _=ENNReal.ofReal (nativeBin C b k u v z hu.le hv.le hz.le (hi c-s) (hi c)) at a
  change _=ENNReal.ofReal (nativeBin C b k u v z hu.le hv.le hz.le (hi c) (hi c+s)) at q
  rw [a] at ea;rw [q] at la
  have hm : 0<m := perGuard_pos k hu hv hz
  have coef : u*m=(gain k u v z c).toReal := by dsimp [m,perGuard];field_simp
  have num : ENNReal.ofReal (u*m)=gain k u v z c := by
    rw [coef,ENNReal.ofReal_toReal (gain_finite k u v z c)]
  rw [←num,←ENNReal.ofReal_mul (mul_pos hu hm).le,←ENNReal.ofReal_add (nativeBin_nn C b k hu.le
    hv.le hz.le (by linarith) (by linarith)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by
      have nn := nativeBin_nn C b k hu.le hv.le hz.le (l := hi c) (r := hi c + s)
        (by linarith) (by linarith)
      positivity)] at la
  exact ⟨(ENNReal.ofReal_le_ofReal_iff
    (by positivity)).mp ea,by linarith [mul_pos (mul_pos hu hm) hs]⟩
theorem window_peak_inverse (Q : Measure Film) (k c hc u v z s K) (hu : 0 < u) (hv : u < v) (hcut :
    v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (hsw : s < Real.log 2) (hs1 : s ≤ 1) (hl : 2 *
        s ≤ hi c)
    (hK : 1 ≤ K) (peak : ∀ i, exits C i ≤ K / s ^ 2) (o : X) (ho : b o = false) (i : Inside b) :
    let L:=reach k v z;let R:=outerR k u v z c;let m:=perGuard k u v z c
    let read:=readWindow id (-L) (L+R)
    eventTV ((idealFilm k c hc).map read) (Q.map read)≤ENNReal.ofReal (u*m*s/16) →
    matchesHalves C b Q k u v z L R (hi c-s) (hi c) → matchesHalves C b Q k u v z L R (hi c) (hi
      c+s) →
    6*(3+(2/u)*(2+Real.log K))*Real.sqrt s≤(hi c)^2*m/2 →
    (hi c)^2*m/(4*s)≤dissipation C := by
  intro L R m read tv e f small
  obtain ⟨a,q⟩ := tv_native_contrast C b Q k c hc u v z s hu hv hcut hz hshort hs hsw hl tv e f
  apply native_guard_inverse C b hK peak hu hs hs1 (perGuard_pos k hu hv
    hz) hl small o ho i _ _ _ _ _ a q
  · exact fun j _ => physical_guard C b hu.le hv.le hz.le k j
  · exact fun _ e => near_bounds C b hu.le hv.le hz.le k e
end A62U12.Ideal
