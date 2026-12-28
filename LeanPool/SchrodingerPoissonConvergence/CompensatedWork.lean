/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.CubicWork
public import LeanPool.SchrodingerPoissonConvergence.RelativeCharge

/-! # An exact compensator for the leading live Ψ–χ feedback -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac Stage1Native.SharedAction
noncomputable section

/-- The leading onsite matter-force difference. -/
def leadingMatterForce (a b u v : ℂ) : ℂ :=
  -38 * (↑b.re : ℂ) * u - 38 * (↑v.re : ℂ) * (a + u)

/-- The reciprocal density term in the leading regulator-force difference. -/
def leadingRegulatorForce (a u : ℂ) : ℂ :=
  -19 * (↑(normSq (a + u) - normSq a) : ℂ)

private theorem relative_phase_rotate (z a b u v : ℂ) (hz : normSq z = 1) :
    leadingRelativePotential (z * a) b (z * u) v = leadingRelativePotential a b u v := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have hp : realPair (z * a) (z * u) = realPair a u := by
    unfold realPair
    rw [show star (z * a) * (z * u) = (star z * z) * (star a * u) by rw [star_mul]; ring, hu,
      one_mul]
  simp only [leadingRelativePotential, hp, normSq_mul, hz, one_mul]

private theorem pair_sub_right (a b c : ℂ) :
    realPair a (b - c) = realPair a b - realPair a c := by
  rw [realPair_comm a, realPair_sub_left, realPair_comm b, realPair_comm c]

private theorem pair_div_time (a b : ℂ) (h : ℝ) :
    realPair a (b / (h : ℂ) ^ 2) = realPair a b / h ^ 2 := by
  rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm b,
    realPair_real_mul_right, div_eq_mul_inv, mul_comm]

private theorem pair_twice (a b : ℂ) : realPair (2 * a) b = 2 * realPair a b := by
  rw [realPair_comm, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realPair_real_mul_right,
    realPair_comm b a]

private theorem half_endpoints (a b : ℂ) :
    (a + b) / 2 + (a - b) / 2 = a ∧ (a + b) / 2 - (a - b) / 2 = b := by
  constructor <;> ring

/-- The leading potential at the literal endpoint layers gives a
    centered work cancellation. The Ψ endpoint phases are aligned without
    changing their relative potential. -/
theorem phase_aligned_onsite_work (z ap am bp bm up um vp vm : ℂ)
    (hz : normSq z = 1) :
    let a := (star z * ap + z * am) / 2
    let b := (bp + bm) / 2
    let u := (star z * up + z * um) / 2
    let v := (vp + vm) / 2
    let da := (star z * ap - z * am) / 2
    let db := (bp - bm) / 2
    let du := (star z * up - z * um) / 2
    let dv := (vp - vm) / 2
    leadingRelativePotential ap bp up vp - leadingRelativePotential am bm um vm =
      -realPair (2 * du) (leadingMatterForce a b u v) -
      realPair (2 * dv) (leadingRegulatorForce a u) +
      2 * (19 * db.re * normSq u + 38 * v.re * realPair da u) +
      2 * (19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du)) := by
  have hz' : normSq (star z) = 1 := by
    simpa only [normSq_eq_norm_sq, norm_star] using hz
  let a := (star z * ap + z * am) / 2
  let b := (bp + bm) / 2
  let u := (star z * up + z * um) / 2
  let v := (vp + vm) / 2
  let da := (star z * ap - z * am) / 2
  let db := (bp - bm) / 2
  let du := (star z * up - z * um) / 2
  let dv := (vp - vm) / 2
  obtain ⟨ha₁, ha₂⟩ := half_endpoints (star z * ap) (z * am)
  obtain ⟨hb₁, hb₂⟩ := half_endpoints bp bm
  obtain ⟨hu₁, hu₂⟩ := half_endpoints (star z * up) (z * um)
  obtain ⟨hv₁, hv₂⟩ := half_endpoints vp vm
  have hw := leading_reciprocal_centered_work a b u v da db du dv
  change a + da = star z * ap at ha₁
  change a - da = z * am at ha₂
  change b + db = bp at hb₁
  change b - db = bm at hb₂
  change u + du = star z * up at hu₁
  change u - du = z * um at hu₂
  change v + dv = vp at hv₁
  change v - dv = vm at hv₂
  rw [ha₁, hb₁, hu₁, hv₁, ha₂, hb₂, hu₂, hv₂,
    relative_phase_rotate _ _ _ _ _ hz', relative_phase_rotate _ _ _ _ _ hz] at hw
  change leadingRelativePotential ap bp up vp - leadingRelativePotential am bm um vm =
      -realPair (2 * du) (leadingMatterForce a b u v) -
      realPair (2 * dv) (leadingRegulatorForce a u) +
      2 * (19 * db.re * normSq u + 38 * v.re * realPair da u) +
      2 * (19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du))
  rw [pair_twice, pair_twice]
  unfold leadingMatterForce leadingRegulatorForce
  linarith only [hw]

/-- Actual relative interaction at one layer and site. -/
def onsiteCompensator (live ref : History) (n : ℕ) (i : CubicSite) : ℝ :=
  leadingRelativePotential ((ref n).1 i) ((ref n).2 i - 19)
    ((live n).1 i - (ref n).1 i) ((live n).2 i - (ref n).2 i)

private theorem combine_pair_work (h : ℝ) (wψ wχ du Lψ Lχ Sψ Sχ : ℂ) :
    (realPair wψ Sψ + realPair wχ Sχ) / h ^ 2 -
      realPair (2 * du) Lψ - realPair wχ Lχ =
    realPair wψ (Sψ / (h : ℂ) ^ 2 - Lψ) +
      realPair wχ (Sχ / (h : ℂ) ^ 2 - Lχ) + realPair (wψ - 2 * du) Lψ := by
  simp only [pair_sub_right, pair_div_time, realPair_sub_left, add_div]
  ring

/-- Exact local balance after adding both endpoint onsite potentials to the
    native error link energy. The leading onsite forces are subtracted
    inside the midpoint residuals. The term with `Wψ - 2du` keeps the
    discrepancy between the native work test and the phase-aligned one.
    Both actual error inputs, including their consistency defects, are used. -/
theorem compensated_live_onsite_balance (h : ℝ) (hh : h ≠ 0) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (p0 c0 p1 c1 : Profile CubicSite) (ref : History)
    (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    let A := fun j x => (ref j).1 x
    let B := fun j x => (ref j).2 x - 19
    let a := centeredAlignedMean z A n i
    let b := centeredAlignedMean 1 B n i
    let u := centeredAlignedMean z P n i
    let v := centeredAlignedMean 1 C n i
    let da := centeredAlignedIncrement z A n i
    let db := centeredAlignedIncrement 1 B n i
    let du := centeredAlignedIncrement z P n i
    let dv := centeredAlignedIncrement 1 C n i
    let Wψ := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
    let Wχ := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
    let E := fun j => linkEnergy infiniteC19 h z (P j) (P (j + 1)) i +
      linkEnergy infiniteC19 h 1 (C j) (C (j + 1)) i +
      onsiteCompensator live ref j i + onsiteCompensator live ref (j + 1) i
    E (n + 1) - E n =
      (∑ d : C19Neighbor, pairFlux infiniteC19 Wψ (P (n + 1)) i d) +
      (∑ d : C19Neighbor, pairFlux infiniteC19 Wχ (C (n + 1)) i d) +
      realPair (Wψ i) (matterErrorInput h live ref n i / (h : ℂ) ^ 2 - leadingMatterForce a b u v) +
      realPair (Wχ i) (regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 - leadingRegulatorForce a
        u) +
      realPair (Wψ i - 2 * du) (leadingMatterForce a b u v) +
      2 * (19 * db.re * normSq u + 38 * v.re * realPair da u) +
      2 * (19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du)) := by
  intro live P C A B a b u v da db du dv Wψ Wχ E
  have hz : normSq z = 1 := by rw [normSq_eq_norm_sq, carrier.unit, one_pow]
  let e j := linkEnergy infiniteC19 h z (P j) (P (j + 1)) i +
    linkEnergy infiniteC19 h 1 (C j) (C (j + 1)) i
  let fluxψ := ∑ d : C19Neighbor, pairFlux infiniteC19 Wψ (P (n + 1)) i d
  let fluxχ := ∑ d : C19Neighbor, pairFlux infiniteC19 Wχ (C (n + 1)) i d
  let R := onsiteCompensator live ref
  let Lψ := leadingMatterForce a b u v
  let Lχ := leadingRegulatorForce a u
  let Sψ := matterErrorInput h live ref n i
  let Sχ := regulatorErrorInput h live ref n i
  let refWork := 19 * db.re * normSq u + 38 * v.re * realPair da u
  let cubic := 19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du)
  have hb : e (n + 1) - e n = fluxψ + fluxχ + (realPair (Wψ i) Sψ + realPair (Wχ i) Sχ) / h ^ 2 :=
    live_coupled_link_energy_balance h hh z mu carrier p0 c0 p1 c1 ref n i
  have hw : R (n + 2) i - R n i =
      -realPair (2 * du) Lψ - realPair (2 * dv) Lχ + 2 * refWork + 2 * cubic := by
    have hmid (f : ℕ → Profile CubicSite) : centeredAlignedMean 1 f n i =
        (f (n + 2) i + f n i) / 2 := by simp only [centeredAlignedMean, star_one, one_mul]
    have hinc (f : ℕ → Profile CubicSite) : centeredAlignedIncrement 1 f n i =
        (f (n + 2) i - f n i) / 2 := by simp only [centeredAlignedIncrement, star_one, one_mul]
    dsimp only [Lψ, Lχ, refWork, cubic, a, b, u, v, da, db, du, dv]
    rw [hmid B, hmid C, hinc B, hinc C]
    exact phase_aligned_onsite_work z (A (n + 2) i) (A n i) (B (n + 2) i) (B n i)
      (P (n + 2) i) (P n i) (C (n + 2) i) (C n i) hz
  have htest : 2 * dv = Wχ i := by
    dsimp only [dv, Wχ, centeredAlignedIncrement, rotatingTest]
    simp only [star_one, one_mul, sub_self, zero_mul, add_zero]
    ring
  rw [htest] at hw
  change E (n + 1) - E n = fluxψ + fluxχ +
    realPair (Wψ i) (Sψ / (h : ℂ) ^ 2 - Lψ) + realPair (Wχ i) (Sχ / (h : ℂ) ^ 2 - Lχ) +
    realPair (Wψ i - 2 * du) Lψ + 2 * refWork + 2 * cubic
  calc
    _ = (e (n + 1) - e n) + (R (n + 2) i - R n i) := by
      change ((e (n + 1) + R (n + 1) i + R (n + 2) i) - (e n + R n i + R (n + 1) i)) = _
      ring
    _ = fluxψ + fluxχ + (((realPair (Wψ i) Sψ + realPair (Wχ i) Sχ) / h ^ 2 -
          realPair (2 * du) Lψ) - realPair (Wχ i) Lχ) + 2 * refWork + 2 * cubic := by
      rw [hb, hw]
      ring
    _ = _ := by rw [combine_pair_work]; ring

end
end C19SchrodingerPoisson
