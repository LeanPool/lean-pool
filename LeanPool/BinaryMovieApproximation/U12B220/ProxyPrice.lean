/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.SelectedChart
public import LeanPool.BinaryMovieApproximation.U12B134.Proxy
public import LeanPool.BinaryMovieApproximation.U12B216.NativeFamily

/-! The native finite mirrored price is transferred to the exact
same observed proxy gate, with true observable rate and original
entropy contraction from the original raw competitor. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Path
open A62U12.Ideal hiding Film
open U12B105 U12B134 U12B182 U12B203 U12B206 U12B209 U12B213 U12B216
open scoped ENNReal Topology
noncomputable section




open scoped Classical in
/-- Mean count passing both flank tests and the central duration test, divided by the ingress
rate. -/
def observedBin (V : Measure Film) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) (rate : ℝ) : ℝ :=
  wholeMean V (2*k-1) (2*k) (symmetricBinGate hk G D)/rate

open scoped Classical in
theorem observedBin_bounds (V : Measure Film) (fin : Integrable trueCount V)
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {D : Set ℝ} (mD : MeasurableSet D) :
    observedBin V hk G D (∫ f,trueCount f ∂V)∈Icc 0 1 := by
  let r := ∫ f,trueCount f ∂V
  let N := wholeMean V (2*k-1) (2*k) (symmetricBinGate hk G D)
  have h : 0≤N ∧ N≤r := measured_whole_bounded V fin _ _ (symmetricBinGate_measurable hk mG mD)
  change N/r∈Icc 0 1
  rcases (h.1.trans h.2).eq_or_lt with eq|pos
  · rw [←eq,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨div_nonneg h.1 pos.le,(div_le_one pos).mpr h.2⟩

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Rate estimated from the grid ingress probability divided by the sampling interval. -/
def seenRate (P : Measure (ℝ → X)) (visible : X → Bool) (h : ℝ) : ℝ :=
  (P.map (rivalGridWord visible h)).real ingress/h

open scoped Classical in
theorem seenRate_native (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h) :
    (∑ i : Inside d,entering (retimedRival C h h0) d i)=seenRate P (opp d) h :=
  (stationary_cross_rates (retimedRival C h h0) d).symm.trans (proxy_visible_flux C (opp d) P lp h0)

open scoped Classical in
theorem proxy_observedBin_bounds (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h h0)) (Q.map Subtype.val))
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {D : Set ℝ} (mD : MeasurableSet D) :
    observedBin (Q.map (U12B213.colorFilm (opp d))) hk G D (seenRate P (opp d) h)∈Icc 0 1 := by
  have F := actual_native_proxy_mass C (opp d) P Q lp h0 lq
  unfold seenRate
  rw [←F.2]
  exact observedBin_bounds _ F.1 hk mG mD

open scoped Classical in
theorem native_proxy_bin_price (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h h0)) (Q.map Subtype.val))
    (seed : X) {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w) :
    let q := seenRate P (opp d) h
    let V := Q.map (U12B213.colorFilm (opp d))
    let x := observedBin V hk G (Ioc a (a+w)) q
    let y := observedBin V hk G (Ioc b (b+w)) q
    0<q→x<y→0<x ∧ q*bernPrice y x≤(k:ℝ)*dissipation C := by
  dsimp only
  intro pos inc
  let D := retimedRival C h h0
  let q := seenRate P (opp d) h
  have R : (∑ i : Inside d,entering D d i)=q := seenRate_native C d P lp h0
  have r0 : 0<(∑ i : Inside d,entering D d i) := R.symm ▸ pos
  have X := native_selected_bin_normalized D Q lq seed d hk mG
    (measurableSet_Ioc (a:=a) (b:=a+w)) r0
  have Y := native_selected_bin_normalized D Q lq seed d hk mG
    (measurableSet_Ioc (a:=b) (b:=b+w)) r0
  have p := original_selected_two_bin_price D Q lq seed d hk r0 mG a0 ab w0
  dsimp only at p X Y
  rw [X,Y] at p
  change (_/(∑ i : Inside d,entering D d i))<(_/(∑ i : Inside d,entering D d i)) →
    0<(_/(∑ i : Inside d,entering D d i)) ∧
      (∑ i : Inside d,entering D d i)*bernPrice (_/(∑ i : Inside d,entering D d i))
        (_/(∑ i : Inside d,entering D d i))≤(k:ℝ)*dissipation D at p
  simp only [R] at p
  have s := p inc
  exact ⟨s.1,s.2.trans (mul_le_mul_of_nonneg_left (native_poisson_proxy_entropy_contracts C h0)
    (Nat.cast_nonneg k))⟩

end
end U12B220
