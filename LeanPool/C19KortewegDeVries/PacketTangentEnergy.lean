/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.SlowCertificate

/-! # Conserved centered energy of the occupied tangent -/

@[expose] public section

namespace C19KdV.Packet

open C19Jeans C19Bogoliubov C19Core.CoarseGraining
noncomputable section

/-- Difference of two real modal layers. -/
def difference (u v : Components ℝ) : Components ℝ :=
  ⟨u.matterRadial-v.matterRadial, u.matterAngular-v.matterAngular,
    u.chiRadial-v.chiRadial, u.chiAngular-v.chiAngular⟩

/-- Midpoint of two real modal layers. -/
def midpoint (u v : Components ℝ) : Components ℝ :=
  ⟨(u.matterRadial+v.matterRadial)/2, (u.matterAngular+v.matterAngular)/2,
    (u.chiRadial+v.chiRadial)/2, (u.chiAngular+v.chiAngular)/2⟩

/-- Squared unweighted modal norm. -/
def modeNormSq (u : Components ℝ) : ℝ :=
  u.matterRadial^2 + u.matterAngular^2 + u.chiRadial^2 + u.chiAngular^2

/-- The time-even mass form in the co-rotating live Jeans rows. -/
def modeMass (u v : Components ℝ) : ℝ :=
  carrierCos seed*(u.matterRadial*v.matterRadial+u.matterAngular*v.matterAngular) +
    u.chiRadial*v.chiRadial+u.chiAngular*v.chiAngular

/-- The symmetric on-site plus C19 phase and radial stiffness. -/
def modeStiffness (k : ℝ) (u v : Components ℝ) : ℝ :=
  (matterSpatial seed k + 2*occupation seed)*u.matterRadial*v.matterRadial +
    matterSpatial seed k*u.matterAngular*v.matterAngular +
    (chiSpatial seed k + chiRadial seed)*u.chiRadial*v.chiRadial +
    chiSpatial seed k*u.chiAngular*v.chiAngular +
    realMix seed k*(u.matterRadial*v.chiRadial+u.chiRadial*v.matterRadial) +
    phaseMix seed k*(u.matterAngular*v.chiAngular+u.chiAngular*v.matterAngular)

/-- The centered tangent energy between adjacent temporal layers. -/
def modeEnergy (k : ℝ) (u v : Components ℝ) : ℝ :=
  modeMass (difference v u) (difference v u) + timeStep^2*modeStiffness k v u

/-- A scalar remainder in each of the exact co-rotating live rows. -/
def rowDefect (k : ℝ) (u v w : Components ℝ) : Components ℝ :=
  let p := (carrier seed).im
  let h2 := timeStep^2
  let c := carrierCos seed
  ⟨c*(w.matterRadial-2*v.matterRadial+u.matterRadial) -
      p*(w.matterAngular-u.matterAngular) +
      h2*((matterSpatial seed k+2*occupation seed)*v.matterRadial +
        realMix seed k*v.chiRadial),
    p*(w.matterRadial-u.matterRadial) + c*(w.matterAngular-2*v.matterAngular+u.matterAngular) +
      h2*(matterSpatial seed k*v.matterAngular+phaseMix seed k*v.chiAngular),
    w.chiRadial-2*v.chiRadial+u.chiRadial +
      h2*((chiSpatial seed k+chiRadial seed)*v.chiRadial+realMix seed k*v.matterRadial),
    w.chiAngular-2*v.chiAngular+u.chiAngular +
      h2*(chiSpatial seed k*v.chiAngular+phaseMix seed k*v.matterAngular)⟩

/-- The skew carrier coupling cancels in the discrete energy balance. -/
theorem centered_energy_work (k : ℝ) (u v w : Components ℝ) :
    modeEnergy k v w - modeEnergy k u v =
      let f := rowDefect k u v w
      f.matterRadial*(w.matterRadial-u.matterRadial) +
        f.matterAngular*(w.matterAngular-u.matterAngular) +
        f.chiRadial*(w.chiRadial-u.chiRadial) + f.chiAngular*(w.chiAngular-u.chiAngular) := by
  unfold modeEnergy modeMass modeStiffness difference rowDefect
  dsimp only
  ring

theorem native_mode_energy_conserved {k : ℝ} {history : ℕ → Components ℝ} {n : ℕ}
    (h : RippleRows seed k history n) :
    modeEnergy k (history (n+1)) (history (n+2)) = modeEnergy k (history n) (history (n+1)) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  change (rowDefect k (history n) (history (n+1)) (history (n+2))).matterRadial = 0 at h1
  change (rowDefect k (history n) (history (n+1)) (history (n+2))).matterAngular = 0 at h2
  change (rowDefect k (history n) (history (n+1)) (history (n+2))).chiRadial = 0 at h3
  change (rowDefect k (history n) (history (n+1)) (history (n+2))).chiAngular = 0 at h4
  apply sub_eq_zero.mp
  rw [centered_energy_work]
  dsimp only
  rw [h1,h2,h3,h4]
  ring

theorem mode_stiffness_nonneg {k : ℝ} (hk : 0 ≤ k) (u : Components ℝ) :
    0 ≤ modeStiffness k u u := by
  let a := matterAmplitude seed
  let b := chiAmplitude seed
  have ha : a^2 = occupation seed := matter_sq seed_background
  have hb : b^2 = seed := chi_sq seed_background
  have he : modeStiffness k u u =
      2*(a*u.matterRadial+b*u.chiRadial)^2 +
      2*seed*(wellSlope seed-1)*u.chiRadial^2 +
      k*(gamma*((b*u.matterRadial+a*u.chiRadial)^2+
        (b*u.matterAngular+a*u.chiAngular)^2)+2*(u.chiRadial^2+u.chiAngular^2)) := by
    unfold modeStiffness matterSpatial chiSpatial chiRadial realMix phaseMix
    change (gamma*seed*k+2*occupation seed)*u.matterRadial*u.matterRadial+
      gamma*seed*k*u.matterAngular*u.matterAngular+
      ((2+gamma*occupation seed)*k+2*seed*wellSlope seed)*u.chiRadial*u.chiRadial+
      (2+gamma*occupation seed)*k*u.chiAngular*u.chiAngular+
      a*b*(2+gamma*k)*(u.matterRadial*u.chiRadial+u.chiRadial*u.matterRadial)+
      a*b*(gamma*k)*(u.matterAngular*u.chiAngular+u.chiAngular*u.matterAngular) = _
    linear_combination -(2*u.matterRadial^2+gamma*k*(u.chiRadial^2+u.chiAngular^2))*ha -
      (2*u.chiRadial^2+gamma*k*(u.matterRadial^2+u.matterAngular^2))*hb
  rw [he]
  have hg : 0 ≤ gamma := by norm_num [gamma]
  positivity [seed_background.positive, sub_pos.mpr seed_well_slope]

/-- Half-step energy splits into an increment form and a positive midpoint form. -/
theorem mode_energy_midpoint (k : ℝ) (u v : Components ℝ) :
    modeEnergy k u v =
      let d := difference v u
      let m := midpoint u v
      modeMass d d - timeStep^2/4*modeStiffness k d d + timeStep^2*modeStiffness k m m := by
  unfold modeEnergy midpoint modeMass modeStiffness difference
  dsimp only
  ring

private theorem axis_stiffness_upper {k : ℝ} (hk : k ∈ Set.Icc 0 24) (u : Components ℝ) :
    modeStiffness k u u ≤ 920*modeNormSq u := by
  have ha10 : matterAmplitude seed < 10 := by
    have he : (matterAmplitude seed)^2 < 10^2 := by
      rw [matter_sq seed_background]
      norm_num [occupation, calibrationWell, seed]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 10) he
  have hb12 : chiAmplitude seed = 12 := by
    change Real.sqrt 144 = 12
    rw [show (144:ℝ) = 12^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 12)]
  have ha : 0 ≤ matterAmplitude seed := Real.sqrt_nonneg _
  have hk0 := hk.1
  have hk24 := hk.2
  have hm0 : 0 ≤ realMix seed k := by
    unfold realMix gamma
    rw [hb12]
    positivity
  have hp0 : 0 ≤ phaseMix seed k := by
    unfold phaseMix gamma
    rw [hb12]
    positivity
  have hm : realMix seed k ≤ 260 := by
    unfold realMix gamma
    rw [hb12]
    have h := mul_le_mul_of_nonneg_left hk24 (by positivity : 0 ≤ (2:ℝ)/361)
    have h2 : matterAmplitude seed*12 ≤ (120:ℝ) := by linarith
    nlinarith only [mul_le_mul h2 (show 2+(2:ℝ)/361*k ≤ 2+2/361*24 by linarith)
      (by positivity : 0 ≤ 2+(2:ℝ)/361*k) (by norm_num : (0:ℝ) ≤ 120)]
  have hp : phaseMix seed k ≤ 20 := by
    unfold phaseMix gamma
    rw [hb12]
    have h := mul_le_mul_of_nonneg_left hk24 (by positivity : 0 ≤ (2:ℝ)/361)
    have h2 : matterAmplitude seed*12 ≤ (120:ℝ) := by linarith
    nlinarith only [mul_le_mul h2 h (by positivity : 0 ≤ (2:ℝ)/361*k)
      (by norm_num : (0:ℝ) ≤ 120)]
  have h1 : matterSpatial seed k + 2*occupation seed ≤ 200 := by
    norm_num [matterSpatial, gamma, seed, occupation, calibrationWell]
    linarith
  have h2 : matterSpatial seed k ≤ 20 := by
    norm_num [matterSpatial, gamma, seed]
    linarith
  have h3 : chiSpatial seed k + chiRadial seed ≤ 650 := by
    norm_num [chiSpatial, chiRadial, seed, gamma, occupation, calibrationWell, wellSlope]
    linarith
  have h4 : chiSpatial seed k ≤ 65 := by
    norm_num [chiSpatial, seed, gamma, occupation, calibrationWell]
    linarith
  have hz1 : 2*u.matterRadial*u.chiRadial ≤ u.matterRadial^2+u.chiRadial^2 := by
    nlinarith only [sq_nonneg (u.matterRadial-u.chiRadial)]
  have hz2 : 2*u.matterAngular*u.chiAngular ≤ u.matterAngular^2+u.chiAngular^2 := by
    nlinarith only [sq_nonneg (u.matterAngular-u.chiAngular)]
  have hb1 := (mul_le_mul_of_nonneg_left hz1 hm0).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  have hb2 := (mul_le_mul_of_nonneg_left hz2 hp0).trans
    (mul_le_mul_of_nonneg_right hp (by positivity))
  unfold modeStiffness modeNormSq
  nlinarith only [hb1,hb2,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg u.matterRadial),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg u.matterAngular),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg u.chiRadial),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg u.chiAngular),
    sq_nonneg u.matterRadial,sq_nonneg u.matterAngular,sq_nonneg u.chiRadial,
    sq_nonneg u.chiAngular]

private theorem mode_mass_lower (u : Components ℝ) :
    (2/3 : ℝ)*modeNormSq u ≤ modeMass u u := by
  have hc : (2/3 : ℝ) ≤ carrierCos seed := by
    norm_num [carrierCos,timeStep,restRate,seed,occupation,calibrationWell]
  unfold modeNormSq modeMass
  nlinarith only [mul_le_mul_of_nonneg_right hc
    (add_nonneg (sq_nonneg u.matterRadial) (sq_nonneg u.matterAngular)),
    sq_nonneg u.chiRadial, sq_nonneg u.chiAngular]

/-- Uniform control of the centered increments on the full axis stencil range.
At zero pitch this leaves the genuine constant phase mode free. -/
theorem axis_tangent_energy_coercive {k : ℝ} (hk : k ∈ Set.Icc 0 24)
    (u v : Components ℝ) :
    modeNormSq (difference v u)/40 + timeStep^2*modeStiffness k (midpoint u v) (midpoint u v)
      ≤ modeEnergy k u v := by
  rw [mode_energy_midpoint]
  dsimp only
  have hm := mode_mass_lower (difference v u)
  have hs := axis_stiffness_upper hk (difference v u)
  have hn : 0 ≤ modeNormSq (difference v u) := by unfold modeNormSq; positivity
  norm_num [timeStep] at *
  linarith only [hm,hs,hn]
/-- Ordinary scalar pairing with a four-component row defect. -/
def dotMode (a b : Components ℝ) : ℝ :=
  a.matterRadial*b.matterRadial+a.matterAngular*b.matterAngular+
    a.chiRadial*b.chiRadial+a.chiAngular*b.chiAngular

private theorem dot_mode_bound (a b : Components ℝ) :
    dotMode a b ≤ Real.sqrt (modeNormSq a)*Real.sqrt (modeNormSq b) := by
  let av : Fin 4 → ℝ := ![a.matterRadial,a.matterAngular,a.chiRadial,a.chiAngular]
  let bv : Fin 4 → ℝ := ![b.matterRadial,b.matterAngular,b.chiRadial,b.chiAngular]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ av bv
  have hc : (dotMode a b)^2 ≤ modeNormSq a * modeNormSq b := by
    simpa [Fin.sum_univ_four, av, bv, dotMode, modeNormSq, add_assoc] using h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by unfold modeNormSq; positivity),
    Real.sq_sqrt (by unfold modeNormSq; positivity)]
  exact hc

/-- An arbitrary forcing of the frozen occupied tangent can accumulate only
linearly in energy amplitude, with a constant uniform in axis pitch. -/
theorem forced_axis_energy_step {k : ℝ} (hk : k ∈ Set.Icc 0 24) (u v w : Components ℝ) :
    Real.sqrt (modeEnergy k v w) ≤ Real.sqrt (modeEnergy k u v) +
      Real.sqrt 40*Real.sqrt (modeNormSq (rowDefect k u v w)) := by
  let f := rowDefect k u v w
  have inc (a b : Components ℝ) : modeNormSq (difference b a) ≤ 40*modeEnergy k a b := by
    have h := axis_tangent_energy_coercive hk a b
    have hp := mode_stiffness_nonneg hk.1 (midpoint a b)
    have hn := mul_nonneg (sq_nonneg timeStep) hp
    linarith only [h,hn]
  have hE (a b : Components ℝ) : 0 ≤ modeEnergy k a b := by
    have hn : 0 ≤ modeNormSq (difference b a) := by unfold modeNormSq; positivity
    linarith only [inc a b,hn]
  have work : modeEnergy k v w - modeEnergy k u v =
      dotMode f (difference w v) + dotMode f (difference v u) := by
    rw [centered_energy_work]
    unfold dotMode difference f
    dsimp only
    ring
  have bnd (a b : Components ℝ) : dotMode f (difference b a) ≤
      (Real.sqrt 40*Real.sqrt (modeNormSq f))*Real.sqrt (modeEnergy k a b) := by
    have h := Real.sqrt_le_sqrt (inc a b)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 40)] at h
    have h1 := (dot_mode_bound f (difference b a)).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    convert h1 using 1
    ring
  let A := Real.sqrt (modeEnergy k v w)
  let B := Real.sqrt (modeEnergy k u v)
  let C := Real.sqrt 40*Real.sqrt (modeNormSq f)
  have hs : A^2-B^2 ≤ C*(A+B) := by
    change Real.sqrt (modeEnergy k v w)^2 - Real.sqrt (modeEnergy k u v)^2 ≤ _
    rw [Real.sq_sqrt (hE v w), Real.sq_sqrt (hE u v), work]
    have h1 := bnd v w
    have h2 := bnd u v
    change dotMode f (difference w v) ≤ C*A at h1
    change dotMode f (difference v u) ≤ C*B at h2
    change dotMode f (difference w v)+dotMode f (difference v u) ≤ C*(A+B)
    linarith only [h1,h2]
  change A ≤ B+C
  by_contra! h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 < A := by linarith [Real.sqrt_nonneg (modeEnergy k u v)]
  have hp : 0 < A+B := add_pos_of_pos_of_nonneg hA (Real.sqrt_nonneg _)
  have hprod := mul_pos (sub_pos.mpr h) hp
  nlinarith only [hprod, hs]

/-- Slow-time work is the sum of the actual row defects. No exponential
amplification appears in the frozen tangent estimate. -/
theorem forced_axis_energy_accumulation {k : ℝ} (hk : k ∈ Set.Icc 0 24)
    (z : ℕ → Components ℝ) (n : ℕ) :
    Real.sqrt (modeEnergy k (z n) (z (n+1))) ≤ Real.sqrt (modeEnergy k (z 0) (z 1)) +
      ∑ j ∈ Finset.range n, Real.sqrt 40*Real.sqrt
        (modeNormSq (rowDefect k (z j) (z (j+1)) (z (j+2)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := forced_axis_energy_step hk (z n) (z (n+1)) (z (n+2))
    rw [Finset.sum_range_succ]
    linarith
end

end C19KdV.Packet
