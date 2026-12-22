/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.Balance

/-! # C19 light deflection · Reflection -/

@[expose] public section

/-! ## Polar -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Pair the forces supplied by one link in the first state with the second state. -/
def linkPair (x y : Q) (i j : CubicSite) :=
  dotR (pullC x i j 0) (y.chi i 0) + dotR (pullP x i j 0) (y.psi i 0)

/-- Component-zero work pairing between two distinct states. -/
def polarization (x y : Q) (i : CubicSite) :=
  dotR (onC x i 0) (y.chi i 0)/2 + dotR (onP x i 0) (y.psi i 0)/2 +
    ∑ d : C19Neighbor, c19Weight d *
      ((linkPair x y i (nb i d) + linkPair x y (nb i d) i)/2 - linkPair x y i i)

/-- Regulator pairing from the linear spatial difference alone. -/
def directPair (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, c19Weight d *
    ((dotR (x.chi (nb i d) 0) (y.chi i 0) + dotR (x.chi i 0) (y.chi (nb i d) 0))/2 -
      dotR (x.chi i 0) (y.chi i 0))

/-- Work pairing left after subtracting the direct regulator term. -/
def nonlinearPair (x y : Q) (i : CubicSite) := polarization x y i - directPair x y i
/-- Part of the nonlinear pairing antisymmetric under exchange of time layers. -/
def drift (x y : Q) (i : CubicSite) := nonlinearPair x y i - nonlinearPair y x i

theorem directSymm (x y : Q) (i : CubicSite) : directPair x y i = directPair y x i := by
  have sym (a b) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  unfold directPair
  apply Finset.sum_congr rfl
  intro d _
  rw [sym (x.chi (nb i d) 0),sym (x.chi i 0) (y.chi (nb i d) 0),sym (x.chi i 0) (y.chi i 0)]
  ring

theorem driftEq (x y : Q) (i : CubicSite) :
    drift x y i = polarization x y i - polarization y x i := by
  rw [drift,nonlinearPair,nonlinearPair,directSymm x y]
  ring

private theorem dotDiff (a b c : ℂ) : dotR a (b-c) = dotR a b - dotR a c := by
  simp [dotR,mul_sub]

theorem polarWork (q : History) (n : ℕ) (i : CubicSite) :
    localWork q n 0 i = polarization (q (n+1)) (q (n+2)) i -
      polarization (q (n+1)) (q n) i := by
  simp only [localWork,polarization,linkPair,feed,dc,dp,dotDiff]
  rw [add_sub_add_comm,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp only [sub_div]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- A signed two-layer bookkeeping quantity. No positivity is assumed. -/
def balanceMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  moment q b D n - ∑ i ∈ D, arm b i * polarization (q n) (q (n+1)) i
/-- Boundary moment plus twice the first moment of nonlinear drift. -/
def crossingCost (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  boundaryMoment q b D n + 2 * ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i

theorem polarStep {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (n : ℕ) :
    (∑ i ∈ D, reading q n 0 i sideways) + crossingCost q b D n =
      2 * (balanceMoment q b D (n+1) - balanceMoment q b D n) := by
  have t := momentStep hq b D n
  unfold exchange localMoment at t
  simp only [polarWork,mul_sub,Finset.sum_sub_distrib] at t
  simp only [balanceMoment,crossingCost,driftEq,mul_sub,Finset.sum_sub_distrib]
  linarith only [t]

theorem polarWindow {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (N : ℕ) :
    window q D N 0 sideways + ∑ n ∈ Finset.range N, crossingCost q b D n =
      2*(balanceMoment q b D N - balanceMoment q b D 0) := by
  rw [window,← Finset.sum_add_distrib]
  simp_rw [polarStep hq b D]
  rw [← Finset.mul_sum,Finset.sum_range_sub]

end LightDeflection.Dynamic

end

/-! ## Calibration -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Carrier phase at a site and integer time layer. -/
def waveAngle (e : ℝ) (n : ℕ) (i : CubicSite) :=
  LeanDirac.latticePhase (Wave.scale e direction) i - n*Wave.phaseStep direction e

theorem angleDiff (e : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    waveAngle e n i - waveAngle e n (nb i d) = e*forward d := by
  have h (j : CubicSite) : waveAngle e n j = e*(depth j:ℝ) - n*Wave.phaseStep direction e := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,depth]
    ring
  rw [h,h,stepDepth,forward]
  push_cast
  ring

private theorem waveProduct (a : Launch) (x y : ℝ) :
    dotR (Wave.carrier (mode a) x 0) (Wave.carrier (mode a) y 0) =
      a.amp^2*Real.cos (x-y) := by
  simp [dotR,Wave.carrier,Wave.profile,Wave.tangent,mode,Complex.mul_re,Real.cos_sub]
  ring

theorem planeFeed (a : Launch) (e : ℝ) (n : ℕ) (i j : CubicSite) :
    feed (beam a e) n 0 i j = 2*a.amp^2*Real.sin (Wave.phaseStep direction e)*
      Real.sin (waveAngle e (n+1) i - waveAngle e (n+1) j) := by
  have w : W (beam a e (n+1)) j = 0 := by
    funext k; fin_cases k <;> simp [wedge,beam,Wave.history,c3Zero,
      LeanDirac.c3Zero]
  have z : feed (beam a e) n 0 i j =
      dotR ((beam a e (n+1)).chi j 0) ((beam a e (n+2)).chi i 0) -
      dotR ((beam a e (n+1)).chi j 0) ((beam a e n).chi i 0) := by
    simp [feed,pullC,pullP,w,adj_formula,dc,dotR,mul_sub]
  have eq (m : ℕ) (p : CubicSite) : (beam a e m).chi p 0 =
      Wave.carrier (mode a) (waveAngle e m p) 0 := rfl
  have t : waveAngle e (n+1) j - waveAngle e (n+2) i =
      Wave.phaseStep direction e - (waveAngle e (n+1) i - waveAngle e (n+1) j) := by
    unfold waveAngle; push_cast; ring
  have t' : waveAngle e (n+1) j - waveAngle e n i =
      -(Wave.phaseStep direction e + (waveAngle e (n+1) i - waveAngle e (n+1) j)) := by
    unfold waveAngle; push_cast; ring
  rw [z,eq,eq,eq,waveProduct,waveProduct,t,t',Real.cos_neg,Real.cos_sub,Real.cos_add]
  ring

theorem planeCurrent (a : Launch) (e : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current (beam a e) n 0 i d = c19Weight d * (2*a.amp^2*Real.sin (Wave.phaseStep direction e)) *
      Real.sin (e*forward d) := by
  rw [current,planeFeed,planeFeed,← neg_sub (waveAngle e (n+1) i) (waveAngle e (n+1) (nb i d)),
    angleDiff,Real.sin_neg]
  ring

theorem planeDirection (a : Launch) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ n i,
      reading (beam a e) n 0 i sideways = 0 ∧ 0 < reading (beam a e) n 0 i forward := by
  have z : Wave.phaseStep direction 0 = 0 := by simp [Wave.phaseStep]
  have pos : 0 < Wave.tick * Wave.freq direction := by
    have p := Wave.freq_sq direction
    rw [show Wave.inner3 direction direction = 2 by norm_num [Wave.inner3,direction]] at p
    have r : 0 < Wave.freq direction := by
      have h : 0 ≤ Wave.freq direction := Real.sqrt_nonneg _
      nlinarith
    exact mul_pos (by change (0:ℝ) < 1/19; norm_num) r
  have slope := (Wave.phase_derivative direction).tendsto_slope_zero_right
  have upper := (Wave.phase_derivative direction).continuousAt.eventually
    (gt_mem_nhds (show Wave.phaseStep direction 0 < Real.pi by rw [z]; exact Real.pi_pos))
  filter_upwards [slope.eventually (lt_mem_nhds pos),self_mem_nhdsWithin,
    upper.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show (0:ℝ) < Real.pi/2 by positivity) : Set.Iio (Real.pi/2) ∈ 𝓝 (0:ℝ))
      |> mem_nhdsWithin_of_mem_nhds] with e he hp hu hs
  change 0 < e at hp
  change e < Real.pi/2 at hs
  simp only [zero_add,z,sub_zero,smul_eq_mul] at he
  have h := Real.sin_pos_of_pos_of_lt_pi (pos_of_mul_pos_right he (inv_nonneg.mpr hp.le)) hu
  intro n i
  have refl (d) : forward (flipDir d) = forward d ∧ sideways (flipDir d) = -sideways d := by
    have r : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    unfold forward sideways
    rw [r.1,r.2]
    constructor <;> ring
  constructor
  · let f := fun d => sideways d * current (beam a e) n 0 i d
    have eq : (∑ d, f d) = -∑ d, f d := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv flipDir _ _ fun d => by
        simp only [f,planeCurrent,keepWeight,(refl d).1,(refl d).2,neg_mul,neg_neg]
    exact eq_zero_of_neg_eq eq.symm
  · unfold reading
    have lit := a.lit
    apply Finset.sum_pos'
    · intro d _
      rw [planeCurrent]
      have bound : |forward d| ≤ 2 := by
        fin_cases d <;> norm_num [forward,c19Coord, LeanDirac.c19Coord]
      have wt : 0 < c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
      rcases lt_trichotomy (forward d) 0 with neg | zero | pos
      · have t := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg hp neg))
          (by nlinarith [(abs_le.mp bound).1])
        rw [Real.sin_neg] at t
        exact mul_nonneg_of_nonpos_of_nonpos neg.le (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (by linarith))
      · rw [zero,zero_mul]
      · have t := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp pos) (by nlinarith [(abs_le.mp bound).2])
        positivity
    · refine ⟨3,Finset.mem_univ _,?_⟩
      rw [planeCurrent,
        show forward 3 = 1 by norm_num [forward,c19Coord, LeanDirac.c19Coord],mul_one]
      have wt : 0 < c19Weight 3 := by norm_num [c19Weight, LeanDirac.c19Weight]
      have t := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
      positivity

/-- An uncut plane carrier is an explicit obstruction to assigning finite
total incident work over infinite detector time. -/
theorem infiniteCarrier (a : Launch) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, ¬ Summable (fun n => reading (beam a e) n 0 i forward) := by
  filter_upwards [planeDirection a] with e h
  intro i sum
  have eq (n : ℕ) : reading (beam a e) n 0 i forward = reading (beam a e) 0 0 i forward := by
    simp only [reading,planeCurrent]
  have l : Tendsto (fun _ : ℕ => reading (beam a e) 0 0 i forward) atTop (𝓝 0) :=
    sum.tendsto_atTop_zero.congr (fun n => eq n)
  exact (h 0 i).2.ne (tendsto_nhds_unique l tendsto_const_nhds)

end LightDeflection.Dynamic

end

/-! ## Orientation -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Spatial inversion about a point on the launch plane. -/
def invertAt (c : ℤ) (i : CubicSite) : CubicSite := ![0,c,c] - i
/-- Pull a state back through the spatial inversion about the specified depth. -/
def inversion (c : ℤ) (x : Q) : Q := ⟨x.psi ∘ invertAt c,x.chi ∘ invertAt c⟩
/-- History with every layer spatially inverted. -/
def backwards (c : ℤ) (q : History) : History := inversion c ∘ q

/-- Involutive permutation exchanging each direction with its reverse. -/
def revPerm : Equiv.Perm C19Neighbor :=
  ⟨c19Reverse,c19Reverse,by decide,by decide⟩

theorem invertedNeighbor (c : ℤ) (i : CubicSite) (d : C19Neighbor) :
    invertAt c (nb i d) = nb (invertAt c i) (c19Reverse d) := by
  funext k
  change ![0,c,c] k - (i k + c19Coord k d) = ![0,c,c] k - i k + c19Coord k (c19Reverse d)
  rw [c19_reverse_coord]
  ring

theorem invertedLap (c : ℤ) (f : CubicSite → C3) (i : CubicSite) :
    lap (f ∘ invertAt c) i = lap f (invertAt c i) := by
  funext k
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  apply Fintype.sum_equiv revPerm
  intro d
  simp only [Function.comp_apply,show revPerm d = c19Reverse d by rfl,weightBack,
    ← show nb = infiniteGeometry.neighbor from rfl,invertedNeighbor]

theorem reversedFree (c : ℤ) {q : History} (h : Stage1.FreelyEvolves Wave.tick q) :
    Stage1.FreelyEvolves Wave.tick (backwards c q) := by
  intro n
  have eq (x y : Q) : inversion c (advance Wave.tick x y) =
      advance Wave.tick (inversion c x) (inversion c y) := by
    have hw (i) : lap (W (inversion c y)) i = lap (W y) (invertAt c i) :=
      invertedLap c (W y) i
    have hc (i) : lap (inversion c y).chi i = lap y.chi (invertAt c i) := invertedLap _ _ _
    rw [advance_formula, advance_formula]
    apply congrArg₂ (fun p r => (⟨p,r⟩ : Q)) <;> funext i
    · rw [hw]; rfl
    · rw [hw,hc]; rfl
  have step : backwards c q (n+2) = advance Wave.tick (backwards c q n) (backwards c q (n+1)) := by
    simp only [backwards,Function.comp_apply,forced h n,eq]
  rw [step]
  exact native _ _ _

theorem reversedReading (c : ℤ) (q : History) (n : ℕ) (i : CubicSite) :
    reading (backwards c q) n 0 i forward = -reading q n 0 (invertAt c i) forward := by
  rw [reading,reading,← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv revPerm
  intro d
  have f (i j) : feed (backwards c q) n 0 i j = feed q n 0 (invertAt c i) (invertAt c j) := rfl
  have v : forward (c19Reverse d) = -forward d := by
    rw [forward,forward,c19_reverse_coord,c19_reverse_coord]; push_cast; ring
  rw [show revPerm d = c19Reverse d by rfl,current,current,f,f,invertedNeighbor,v,weightBack]
  ring

/-- Keep the regulator wave on the patch and set the exterior to vacuum. -/
def truncateWave (q : History) (A : Patch) (n : ℕ) : Q :=
  ⟨fun _ => 0,fun i => if i ∈ A then (q n).chi i else vacuum.chi i⟩
/-- Splice a restricted two-layer wave preparation into the point-source background. -/
def releaseWave (q : History) (A : Patch) (c : ℤ) (s : ℝ) :=
  cross c (evolve Wave.tick (truncateWave q A 0) (truncateWave q A 1)) (Stage2.history s)

theorem onePlane (a : Launch) (e : ℝ) (c : ℤ) {A : Patch} (flat : ∀ i ∈ A, depth i = c)
    (s : ℝ) :
    releaseWave (backwards c (beam a e)) A c s = packet a e A c s := by
  have eq (n) : truncateWave (backwards c (beam a e)) A n = prepared a e A n := by
    apply congrArg₂ (fun p r => (⟨p,r⟩ : Q)) rfl
    funext i
    by_cases hi : i ∈ A
    · have d := flat i hi
      have ang : waveAngle e n (invertAt c i) = waveAngle e n i := by
        simp only [waveAngle, LeanDirac.latticePhase, Wave.scale, direction, invertAt,
          Nat.succ_eq_add_one, Nat.reduceAdd, Pi.sub_apply, Int.cast_sub, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, mul_zero, Int.cast_zero, zero_sub, mul_neg, zero_mul,
          neg_zero, Matrix.cons_val_one, mul_one, zero_add, Matrix.cons_val, sub_left_inj]
        rw [← d,depth]; push_cast; ring
      simp only [ite_eq_left hi]
      change Wave.carrier (mode a) (waveAngle e n (invertAt c i)) =
          Wave.carrier (mode a) (waveAngle e n i)
      rw [ang]
    · simp only [ite_eq_right hi]
  rw [releaseWave,eq,eq]
  rfl

private theorem reverseSigns (c : ℤ) {q : History}
    (h : Stage1.FreelyEvolves Wave.tick q)
    (pos : ∀ n i, 0 < reading q n 0 i forward) :
    Stage1.FreelyEvolves Wave.tick (backwards c q) ∧
    ∀ n i, 0 < reading q n 0 i forward ∧ reading (backwards c q) n 0 i forward < 0 := by
  refine ⟨reversedFree c h,fun n i => ⟨pos n i,?_⟩⟩
  rw [reversedReading]
  exact neg_neg_of_pos (pos n _)

theorem oppositeInputs (a : Launch) (c : ℤ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves Wave.tick (backwards c (beam a e)) ∧
      ∀ n i, 0 < reading (beam a e) n 0 i forward ∧
        reading (backwards c (beam a e)) n 0 i forward < 0 := by
  filter_upwards [planeDirection a] with e he
  exact reverseSigns c (q:=beam a e) (Wave.native_wave (mode a) e) (fun n i => (he n i).2)

end LightDeflection.Dynamic

end

/-! ## Two Planes -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Two-site preparation consisting of the leading site and its predecessor. -/
def tandem (j : CubicSite) : Patch := {j,back j}

theorem tandemTip (j : CubicSite) : isolated (tandem j) j := by
  refine ⟨by simp [tandem],?_⟩
  intro l h ne
  have eq : l = back j := by simpa [tandem,ne] using h
  rw [eq,retreat]

theorem tandemSymmetry (j : CubicSite) : reflected (lateral j) (tandem j) = tandem j := by
  have r : lateral (back j) = lateral j := by
    rw [back,lateralStep,show skew 14 = 0 by rfl,add_zero]
  simp [reflected,tandem,fixedMirror r,fixedMirror (j:=j) rfl]

/-- Cross-time correlation fixed entirely by the two preparation layers. -/
def initialPair (q : History) (i l : CubicSite) :=
  (dotR ((q 0).chi l 0) ((q 1).chi i 0) - dotR ((q 0).chi i 0) ((q 1).chi l 0))/2

theorem carrierPair (a : Launch) (e : ℝ) (i l : CubicSite) :
    initialPair (beam a e) i l =
      a.amp^2 * Real.sin (Wave.phaseStep direction e) *
        Real.sin (e * ((depth i:ℝ) - (depth l:ℝ))) := by
  have prod (u v) : dotR ((beam a e 0).chi u 0) ((beam a e 1).chi v 0) =
      a.amp^2 * Real.cos (waveAngle e 0 u - waveAngle e 1 v) := by
    change dotR (Wave.carrier (mode a) (waveAngle e 0 u) 0)
      (Wave.carrier (mode a) (waveAngle e 1 v) 0) = _
    simp [dotR,Wave.carrier,Wave.profile,Wave.tangent,mode,Complex.mul_re,Real.cos_sub]
    ring
  have ang (u v) : waveAngle e 0 u - waveAngle e 1 v =
      Wave.phaseStep direction e + e*((depth u:ℝ) - depth v) := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,depth]
    ring
  rw [initialPair,prod,prod,ang,ang,← neg_sub (depth i:ℝ) (depth l:ℝ),mul_neg,
    ← sub_eq_add_neg,Real.cos_sub,Real.cos_add]
  ring

theorem preservePair (q : History) (j : CubicSite) (s : ℝ) :
    halfLink (releaseWave q (tandem j) (depth j) s) 0 j 14 = initialPair q j (back j) := by
  have h : depth (back j) ≤ depth j := by rw [retreat]; omega
  rw [halfLink,show c19Weight 14 = 1 by norm_num [c19Weight, LeanDirac.c19Weight],one_mul]
  simp [initialPair,← show back j = nb j 14 by rfl,releaseWave,cross,
    Stage1.InfiniteDynamics.evolve,join,h,
    truncateWave,tandem]

theorem invertedPair (q : History) (c : ℤ) (i l : CubicSite) :
    initialPair (backwards c q) i l = initialPair q (invertAt c i) (invertAt c l) := rfl

private theorem pairSigns (q r : History) (j : CubicSite) (s : ℝ)
    (p : 0 < initialPair q j (back j)) (n : initialPair r j (back j) < 0) :
    0 < halfLink (releaseWave q (tandem j) (depth j) s) 0 j 14 ∧
    halfLink (releaseWave r (tandem j) (depth j) s) 0 j 14 < 0 := by
  rw [preservePair,preservePair]
  exact ⟨p,n⟩

theorem orientationTest (a : Launch) {e : ℝ} (j : CubicSite) (s : ℝ)
    (phase : 0 < Wave.phaseStep direction e) (small : Wave.phaseStep direction e < Real.pi)
    (wave : 0 < 2 * e) (band : 2 * e < Real.pi) :
    0 < halfLink (runHead a e (tandem j) j s) 0 j 14 ∧
    halfLink (releaseWave (backwards (depth j) (beam a e)) (tandem j) (depth j) s) 0 j 14 < 0 := by
  suffices p : 0 < initialPair (beam a e) j (back j) ∧
      initialPair (backwards (depth j) (beam a e)) j (back j) < 0 from
    pairSigns _ _ j s p.1 p.2
  rw [invertedPair,carrierPair,carrierPair]
  have rev : ∀ i, depth (invertAt (depth j) i) = 2 * depth j - depth i := by
    intro i; simp [invertAt,depth]; ring
  rw [rev,rev,retreat]
  push_cast
  rw [show e*((depth j:ℝ)-(depth j-2)) = 2*e by ring,
    show e*((2*(depth j:ℝ)-depth j)-(2*depth j-(depth j-2))) = -(2*e) by ring,Real.sin_neg,mul_neg]
  have p := mul_pos (mul_pos (sq_pos_of_ne_zero a.lit)
    (Real.sin_pos_of_pos_of_lt_pi phase small)) (Real.sin_pos_of_pos_of_lt_pi wave band)
  exact ⟨p,neg_neg_of_pos p⟩

end LightDeflection.Dynamic

end

/-! ## Matched -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem tipInput (q : History) {A : Patch} {j : CubicSite} (h : isolated A j) (s : ℝ) :
    Starting (releaseWave q A (depth j) s) j s ((q 1).chi j 0) := by
  refine ⟨free _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    simp [same,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · intro i hi
    simp [same,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · funext i
    by_cases hi : depth i ≤ depth j
    · funext k; fin_cases k <;> simp [wedge,releaseWave,cross,
      Stage1.InfiniteDynamics.evolve,join,truncateWave,hi]
    · simpa [W, Stage1.InfiniteDynamics.W,releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,
      hi] using axialArea (gravityAxial s 1 i)
  · intro i hi
    by_cases ij : i = j
    · subst i
      simp [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,truncateWave,h.1]
    · have na : i ∉ A := fun h' => by have := h.2 i h' ij; omega
      by_cases l : depth i ≤ depth j
      · simp [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,l,truncateWave,na,ij,vacuum]
      · simpa [releaseWave,cross,Stage1.InfiniteDynamics.evolve,join,l,
        ij] using (gravityAxial s 1 i).1

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

private theorem firstEmpty (t : Starting q j s u) {i : CubicSite}
    (hi : depth i = depth j + 3) (v : C19Neighbor → ℝ) :
    reading q 0 0 i v = 0 := by
  unfold reading
  apply Finset.sum_eq_zero
  intro d _
  have a := toAxial (t.now i (by omega)) (gravityAxial s 1 i)
  have b := toAxial (t.now (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega))
    (gravityAxial s 1 _)
  rw [current,quiet (q:=q) (n:=0) a,quiet (q:=q) (n:=0) b]
  ring

theorem equalPrefix (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) :
    (∀ v, window q (screen j) 2 0 v = window r (screen j) 2 0 v) ∧
    carried q (screen j) sideways = carried r (screen j) sideways := by
  have f (v) : window q (screen j) 2 0 v = window r (screen j) 2 0 v := by
    unfold window
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    have h := (Finset.mem_filter.mp hd).2
    have h' := endDepth j h
    rw [Finset.mem_range] at hn
    interval_cases n
    · rw [firstEmpty a h',firstEmpty b h']
    · rw [readTwo a hb h,readTwo b hb h,exitExact a hb h,exitExact b hb h,
        otherExact a hb h,otherExact b hb h]
  refine ⟨f,?_⟩
  rw [carried,carried,f,add_right_inj,halfScreen,halfScreen]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have h := (Finset.mem_filter.mp hd).2
  rw [echoSite a hb h,echoSite b hb h]

/-- Release the inverted carrier from the given finite patch. -/
def oppositeRun (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  releaseWave (backwards (depth j) (beam a e)) A (depth j) s

theorem sameHead (a : Launch) (e : ℝ) (j : CubicSite) :
    (backwards (depth j) (beam a e) 1).chi j 0 = (beam a e 1).chi j 0 := by
  have ang : waveAngle e 1 (invertAt (depth j) j) = waveAngle e 1 j := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,invertAt,depth]
    ring
  change Wave.carrier (mode a) (waveAngle e 1 (invertAt (depth j) j)) 0 =
    Wave.carrier (mode a) (waveAngle e 1 j) 0
  rw [ang]

theorem matched (a : Launch) (e : ℝ) {A : Patch} (h : isolated A j)
    (hb : Bath (Stage2.history s)) :
    let x := runHead a e A j s
    let y := oppositeRun a e A j s
    (∀ v, window x (screen j) 2 0 v = window y (screen j) 2 0 v) ∧
    carried x (screen j) sideways = carried y (screen j) sideways := by
  have t := tipInput (backwards (depth j) (beam a e)) h s
  rw [sameHead] at t
  exact equalPrefix (initial a e h s) t hb

theorem fullContrast {D : Patch} (eq : carried q D sideways = carried r D sideways)
    (p : Summable (squareCost q D sideways)) (n : Summable (squareCost r D sideways)) :
    passed q D sideways (integrated q D sideways) ∧
    passed r D sideways (integrated r D sideways) ∧
    integrated q D sideways - integrated r D sideways =
      ∑' m, (outstanding q D sideways m - outstanding r D sideways m) := by
  have a := p.of_norm_bounded (f:=outstanding q D sideways) (fun m => (costBound _ _ _ m).1)
  have b := n.of_norm_bounded (f:=outstanding r D sideways) (fun m => (costBound _ _ _ m).1)
  refine ⟨(energyEstimate p 0).1,(energyEstimate n 0).1,?_⟩
  rw [integrated,integrated,eq,a.tsum_sub b]
  ring

end LightDeflection.Dynamic

end

/-! ## Straight Partner -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Work on the straight last link of the alternative route, minus
work on the slanted last link of the route through the tip. -/
def imbalance (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  response2 (endSite j d) (nb j d) (lead j) s - via j d s
/-- First variation of the imbalance between straight and alternate paths. -/
def imbalanceRate (j : CubicSite) (d : C19Neighbor) :=
  2 * alternate * (c19SliceKernel (nb j d) - c19SliceKernel (lead j))

theorem swappedRate (i m h : CubicSite) :
    workRate i h m - workRate i m h =
    2 * alternate * (c19SliceKernel h - c19SliceKernel m) := by
  unfold workRate P1 R1 alternate
  ring

theorem imbalanceDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (imbalance j d) (imbalanceRate j d) 0 := by
  have k : -1 ≤ skew d := (show ∀ t, rise t = 1 → -1 ≤ skew t by decide) d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  have a := n (endSite j d) (by rw [endSite,lateralStep,leadSide]; omega)
  have b := n (lead j) (by rw [leadSide]; omega)
  have c := n (nb j d) (by rw [lateralStep]; omega)
  have t := (workDerivative _ _ _ a c b).sub (viaDerivative hj hd)
  rw [viaRate,swappedRate] at t
  exact t

private theorem strictRight {f g : ℝ → ℝ} {a b : ℝ}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0) (hf : f 0 = 0) (hg : g 0 = 0)
    (lt : a < b) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < g s := by
  have t := dg.sub df
  filter_upwards [t.tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr lt)),
    self_mem_nhdsWithin] with s h hs
  change 0 < s at hs
  simp only [Pi.sub_apply,zero_add,hg,hf,sub_zero,smul_eq_mul] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (inv_nonneg.mpr hs.le))

theorem imbalanceOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, imbalance j d s < imbalance j (flipDir d) s := by
  have lt : imbalanceRate j d < imbalanceRate j (flipDir d) := by
    unfold imbalanceRate
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (pairOrder j _ rfl (by omega) ho) _)
      (mul_pos (by norm_num) coefficientSigns.2.1)
  have z (v) : imbalance j v 0 = 0 := by rw [imbalance,workBase,viaBase,sub_self]
  exact strictRight (imbalanceDerivative hj hd)
    (imbalanceDerivative hj ((flipFacts d).1.trans hd)) (z d) (z _) lt

/-- Current on the straight incoming link at a screen endpoint. -/
def straightWork (q : History) (j : CubicSite) (d : C19Neighbor) :=
  current q 1 0 (endSite j d) 14

theorem routeGap {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (history s)) {d : C19Neighbor} (hd : rise d = 1) :
    straightWork q j d - exitWork q j d = factor (c19Weight d) (gain*u)*imbalance j d s := by
  rw [straightWork,otherExact t hb hd,exitExact t hb hd,imbalance,mul_sub]

private theorem diffNeg {x y z : ℝ} (p : 0 < z) (h : x < y) :
    1*(z*x) + -1*(z*y) < 0 := by linarith only [mul_lt_mul_of_pos_left h p]

theorem gapSign {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (history s)) (lit : gain * u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s) :
    (∑ d ∈ six, (skew d:ℝ)*(straightWork q j d - exitWork q j d)) < 0 := by
  rw [pairSix]
  apply Finset.sum_neg
  · intro d hd
    obtain ⟨r,k⟩ := outerFacts hd
    rw [routeGap t hb r,routeGap t hb ((flipFacts d).1.trans r),(flipFacts d).2.1,k,keepWeight]
    push_cast
    have w : 0 < c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
    have f : 0 < factor (c19Weight d) (gain*u) := by
      unfold factor
      have pos := Complex.normSq_pos.mpr lit
      positivity
    exact diffNeg f (order d hd)
  · exact ⟨2,by decide⟩

end LightDeflection.Dynamic

end

/-! ## Stored -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem screenMoment (q : History) (j : CubicSite) (n : ℕ) :
    moment q (lateral j) (screen j) n =
    ∑ d ∈ six, (skew d:ℝ) * motion q n 0 (endSite j d) := by
  rw [moment,screen,Finset.sum_image (endInjective j).injOn]
  apply Finset.sum_congr rfl
  intro d _
  have a : arm (lateral j) (endSite j d) = (skew d:ℝ) := by
    rw [arm,endSite,lateralStep,leadSide]; push_cast; ring
  rw [a]

theorem silentEnd (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {i : CubicSite} (hi : i ∈ screen j) : axial (q 1) i ∧ axial (q 2) i := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have h := (Finset.mem_filter.mp hd).2
  exact ⟨toAxial (t.now _ (by rw [endDepth j h]; omega)) (hb.axis 1 _),
    toAxial (endpointQuiet t hb h) (hb.axis 2 _)⟩

theorem storedSite (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {d : C19Neighbor} (hd : rise d = 1) :
    motion q 2 0 (endSite j d) = 2 * (exitWork q j d + straightWork q j d) ∧
    (∑ n ∈ Finset.range 2, reading q n 0 (endSite j d) sideways) =
      (skew d:ℝ)*exitWork q j d := by
  have h := silentEnd t hb (i:=endSite j d)
    (Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩)
  have z : reading q 0 0 (endSite j d) sideways = 0 := by
    unfold reading
    apply Finset.sum_eq_zero
    intro v _
    have a := toAxial (t.now (nb (endSite j d) v)
      (by rw [stepDepth,endDepth j hd]; have := (bounds v).1; omega)) (hb.axis 1 _)
    rw [current,quiet (q:=q) (n:=0) a,quiet (q:=q) (n:=0) h.1]
    ring
  constructor
  · have pos := silentSite (n:=1) t.free h.1 h.2
    rw [pos]
    have r := readTwo t hb hd (fun _ => 1)
    simp only [reading,one_mul] at r
    rw [r]; rfl
  · have l : sideways (c19Reverse d) = (skew d:ℝ) := by
      unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
    rw [Finset.sum_range_succ,Finset.sum_range_one,z,zero_add,readTwo t hb hd,
      l,show sideways 14 = 0 by norm_num [sideways,c19Coord, LeanDirac.c19Coord],zero_mul,add_zero]

theorem storedGap (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain * u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s) :
    moment q (lateral j) (screen j) 2 < 4 * window q (screen j) 2 0 sideways := by
  have eq : moment q (lateral j) (screen j) 2 - 4 * window q (screen j) 2 0 sideways =
      2 * ∑ d ∈ six, (skew d:ℝ)*(straightWork q j d - exitWork q j d) := by
    rw [screenMoment,window,Finset.sum_comm]
    simp only [screen,Finset.sum_image (endInjective j).injOn]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have p := storedSite t hb (Finset.mem_filter.mp hd).2
    rw [p.1,p.2]
    ring
  apply sub_neg.mp
  rw [eq]
  have g := gapSign t hb lit order
  exact mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) g

end LightDeflection.Dynamic

end

/-! ## Transient -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem polarQuiet {x y : Q} {i : CubicSite} (a : axial x i) (b : axial y i) :
    polarization x y i = 0 := by
  simp [polarization,linkPair,dotR,pullC,pullP,adj_formula,axialArea a,a.1,b.1,b.2.2.1]

theorem initialBalance (t : Starting q j s u) (hb : Bath (Stage2.history s)) :
    2 * balanceMoment q (lateral j) (screen j) 2 = moment q (lateral j) (screen j) 2 := by
  have site (i) (hi : i ∈ screen j) :
      motion q 2 0 i = 2 * polarization (q 2) (q 3) i := by
    obtain ⟨a,b⟩ := silentEnd t hb hi
    have eq := ledger t.free 1 0 i
    have z : motion q 1 0 i = 0 := by simp [motion,kinetic,a.1,a.2.2.1,b.1,b.2.2.1]
    rw [z,sub_zero,polarWork,polarQuiet b a,sub_zero] at eq
    linarith only [eq,silentSite (n:=1) t.free a b]
  rw [balanceMoment,moment,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [site i hi]
  ring

/-- Transverse component-zero reading summed over the first two updates. -/
def earlyTurn (q : History) (j : CubicSite) := window q (screen j) 2 0 sideways
/-- Early transverse signal minus the kinetic moment at the second update. -/
def threshold (q : History) (j : CubicSite) :=
  earlyTurn q j - moment q (lateral j) (screen j) 2

private theorem threeTimes {m t : ℝ} (h : m < 4 * t) (n : t < 0) :
    0 < -t ∧ 3 * (-t) < t-m := ⟨neg_pos.mpr n,by linarith only [h]⟩

theorem releaseGap (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain * u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s)
    (neg : earlyTurn q j < 0) :
    0 < -earlyTurn q j ∧ 3 * (-earlyTurn q j) < threshold q j := by
  exact threeTimes (m:=moment q (lateral j) (screen j) 2) (t:=earlyTurn q j)
    (storedGap (q:=q) (j:=j) (s:=s) (u:=u) t hb lit order) neg

/-- Accumulated crossing contribution after the first two updates. -/
def after (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, crossingCost q (lateral j) (screen j) (n+2)

theorem clearingLaw (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways =
      threshold q j + 2 * balanceMoment q (lateral j) (screen j) (N+2) - after q j N := by
  have p := polarWindow t.free (lateral j) (screen j) (N+2)
  rw [show Finset.range (N+2) = Finset.range (2+N) by rw [Nat.add_comm],
      Finset.sum_range_add] at p
  simp_rw [show ∀ n : ℕ, 2+n=n+2 from fun n => Nat.add_comm 2 n] at p
  unfold threshold earlyTurn after
  linarith only [p,polarWindow t.free (lateral j) (screen j) 2,initialBalance t hb]

end LightDeflection.Dynamic

end

/-! ## Two Release -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem identicalStorage (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) :
    moment q (lateral j) (screen j) 2 = moment r (lateral j) (screen j) 2 := by
  rw [screenMoment,screenMoment]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  rw [(storedSite a hb h).1,(storedSite b hb h).1,exitExact a hb h,exitExact b hb h,
    straightWork,straightWork,otherExact a hb h,otherExact b hb h]

/-- Conditions comparing early signals and reversal thresholds for two histories. -/
def Paired (q r : History) (j : CubicSite) : Prop :=
  earlyTurn q j = earlyTurn r j ∧ threshold q j = threshold r j ∧
  0 < -earlyTurn q j ∧ 3 * (-earlyTurn q j) < threshold q j ∧
  ∀ N, window q (screen j) (N+2) 0 sideways - window r (screen j) (N+2) 0 sideways =
    2 * (balanceMoment q (lateral j) (screen j) (N+2) -
      balanceMoment r (lateral j) (screen j) (N+2)) + after r j N - after q j N

theorem pairBudget (a : Starting q j s u) (b : Starting r j s u)
    (hb : Bath (Stage2.history s)) (lit : gain * u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s)
    (neg : earlyTurn q j < 0) : Paired q r j := by
  have first : earlyTurn q j = earlyTurn r j := (equalPrefix a b hb).1 sideways
  have same : threshold q j = threshold r j := by
    rw [threshold,threshold,first,identicalStorage a b hb]
  have p := releaseGap (q:=q) (j:=j) (s:=s) (u:=u) a hb lit order neg
  refine ⟨first,same,p.1,p.2,fun N => ?_⟩
  rw [clearingLaw a hb N,clearingLaw b hb N,same]
  ring

/-- Two-site release with the original carrier orientation. -/
def along (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) := runHead a e (tandem j) j s
/-- Two-site release with the inverted carrier orientation. -/
def against (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) := oppositeRun a e (tandem j) j s

theorem reversedStart (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :
    Starting (against a e j s) j s ((beam a e 1).chi j 0) := by
  have t := tipInput (backwards (depth j) (beam a e)) (tandemTip j) s
  rw [sameHead] at t
  exact t

theorem twoRelease (a : Launch) (e : ℝ) (hj : 2 ≤ lateral j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Paired (along a e j t) (against a e j t) j := by
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      imbalance j d t < imbalance j (flipDir d) t := by
    rw [Filter.eventually_all_finset]
    exact fun d hd => imbalanceOrder hj (outerFacts hd).1 (outerFacts hd).2
  filter_upwards [p,environment.filter_mono nhdsWithin_le_nhds,
    (inward a e (tandemTip j) hj).2.2] with t ho hb hn
  have neg := hn.2.1
  rw [monitor,transverseOnly] at neg
  exact pairBudget (q:=along a e j t) (r:=against a e j t) (s:=t) (j:=j)
    (u:=(beam a e 1).chi j 0) (initial a e (tandemTip j) t)
    (reversedStart a e j t) hb.1 (litHead a e j) ho neg

end LightDeflection.Dynamic

end

/-! ## Clearance -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local pointwise decay only. No rate or absolute time sum required. -/
def fadesAt (q : History) (i : CubicSite) :=
  Tendsto (fun n => (q n).chi i 0) atTop (𝓝 0) ∧
  Tendsto (fun n => (q n).psi i 0) atTop (𝓝 0)
/-- Eventual boundedness of the sequence in norm. -/
def limited (f : ℕ → ℂ) := ∃ M : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ M

/-- Local decay and boundedness conditions needed to remove endpoint terms. -/
structure Clears (q : History) (D : Patch) : Prop where
  fade : ∀ i ∈ expand D, fadesAt q i
  onsite : ∀ i ∈ D, limited (fun n => onC (q n) i 0) ∧ limited (fun n => onP (q n) i 0)
  pulls : ∀ i ∈ expand D, ∀ j ∈ expand D, limited (fun n => pullC (q n) i j 0) ∧
    limited (fun n => pullP (q n) i j 0)

private theorem dotZero {x y : ℕ → ℂ} (h : limited x) (k : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => dotR (x n) (y (n+1))) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := h
  have z := ((tendsto_add_atTop_iff_nat 1).mpr k).norm.const_mul M
  rw [norm_zero,mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [m] with n hn
  rw [Real.norm_eq_abs,dotR]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

variable {q : History} {D : Patch}

theorem kineticZero {i : CubicSite} (h : fadesAt q i) :
    Tendsto (fun n => motion q n 0 i) atTop (𝓝 0) := by
  have zero (x : ℕ → ℂ) (f : Tendsto x atTop (𝓝 0)) :
      Tendsto (fun n => kinetic (x n) (x (n+1))) atTop (𝓝 0) := by
    have a := ((((tendsto_add_atTop_iff_nat 1).mpr f).sub f).norm.pow 2).div_const
      (2*(1/19:ℝ)^2)
    simpa [kinetic,Complex.normSq_eq_norm_sq] using a
  simpa only [zero_add,motion] using
    (zero (fun n => (q n).chi i 0) h.1).add (zero (fun n => (q n).psi i 0) h.2)

theorem polarZero (h : Clears q D) (i : CubicSite) (hi : i ∈ D) :
    Tendsto (fun n => polarization (q n) (q (n+1)) i) atTop (𝓝 0) := by
  have a : i ∈ expand D := Finset.mem_union_left _ hi
  have b (d) : nb i d ∈ expand D :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨d,Finset.mem_univ _,rfl⟩⟩)
  have l (j) (hj : j ∈ expand D) (k) (hk : k ∈ expand D) :
      Tendsto (fun n => linkPair (q n) (q (n+1)) j k) atTop (𝓝 0) := by
    simpa only [zero_add,linkPair] using
      (dotZero (h.pulls j hj k hk).1 (h.fade j hj).1).add
      (dotZero (h.pulls j hj k hk).2 (h.fade j hj).2)
  have v (d : C19Neighbor) := (((((l i a _ (b d)).add
    (l _ (b d) i a)).div_const 2).sub (l i a i a)).const_mul (c19Weight d))
  have c := ((dotZero (h.onsite i hi).1 (h.fade i a).1).div_const 2).add
    ((dotZero (h.onsite i hi).2 (h.fade i a).2).div_const 2)
  simpa [polarization] using c.add (tendsto_finsetSum Finset.univ (fun d _ => v d))

theorem clearedBalance (h : Clears q D) (b : ℤ) :
    Tendsto (balanceMoment q b D) atTop (𝓝 0) := by
  have a (i) (hi : i ∈ D) :=
    (kineticZero (h.fade i (Finset.mem_union_left _ hi))).const_mul (arm b i)
  have c (i) (hi : i ∈ D) := (polarZero h i hi).const_mul (arm b i)
  unfold balanceMoment moment
  simpa using!
    (tendsto_finsetSum D a).sub (tendsto_finsetSum D c)

end LightDeflection.Dynamic

end

/-! ## Departure -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- No absolute time sum, decay rate, or weak-limit interchange.
Only the local endpoint needs to clear. -/
theorem departureIff (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔
    Tendsto (after q j) atTop (𝓝 (threshold q j - T)) := by
  have z := (tendsto_add_atTop_iff_nat 2).mpr (clearedBalance gone (lateral j))
  have p := (z.const_mul 2).const_add (threshold q j)
  rw [mul_zero,add_zero] at p
  rw [passed,← tendsto_add_atTop_iff_nat 2]
  constructor
  · intro h
    apply (p.sub h).congr
    intro n
    simp only [clearingLaw t hb n,sub_sub_cancel]
  · intro h
    have k := p.sub h
    rw [sub_sub_cancel] at k
    exact k.congr (fun n => (clearingLaw t hb n).symm)

theorem reversalLimit (pair : Paired q r j) (a : Clears q (screen j)) (b : Clears r (screen j))
    {T U : ℝ} (x : passed q (screen j) sideways T) (y : passed r (screen j) sideways U) :
    Tendsto (fun N => after r j N - after q j N) atTop (𝓝 (T-U)) := by
  have z := ((clearedBalance a (lateral j)).sub (clearedBalance b (lateral j))).const_mul 2
  rw [sub_zero,mul_zero] at z
  unfold passed at x y
  have p := (tendsto_add_atTop_iff_nat 2).mpr ((x.sub y).sub z)
  rw [sub_zero] at p
  apply p.congr
  intro N
  rw [pair.2.2.2.2 N]
  ring

private theorem turnTest {a b l s : ℝ} (p : 0 < s) (lt : b < a) :
    ((a-l)/s < 0 ↔ a < l) ∧ (l ≤ b → 0 < (a-l)/s) := by
  constructor
  · rw [div_lt_iff₀ p,zero_mul,sub_neg]
  · exact fun le => div_pos (sub_pos.mpr (le.trans_lt lt)) p

theorem persistence (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (pair : Paired q r j) (gone : Clears q (screen j)) {L S : ℝ}
    (late : Tendsto (after q j) atTop (𝓝 L))
    (forwardTotal : passed q (screen j) forward S) (lit : 0 < S) :
    let T := threshold q j - L
    passed q (screen j) sideways T ∧
    Tendsto (fun N => window q (screen j) N 0 sideways / window q (screen j) N 0 forward)
      atTop (𝓝 (T/S)) ∧
    (T/S < 0 ↔ threshold q j < L) ∧
    (L ≤ 3 * (-earlyTurn q j) → 0 < T/S) := by
  intro T
  have p : passed q (screen j) sideways T := by
    unfold T
    rw [departureIff t hb gone,sub_sub_cancel]
    exact late
  refine ⟨p,?_,turnTest (a:=threshold q j) (b:=3 * (-earlyTurn q j)) (l:=L) lit pair.2.2.2.1⟩
  · unfold passed at p forwardTotal
    exact p.div forwardTotal lit.ne'

end LightDeflection.Dynamic

end
