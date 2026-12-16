/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Pulse.Observation

/-! # Fixed examples and a distinct selected fit -/

@[expose] public section

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

theorem onRecord {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ} {n : ℕ}
    (hp : p ∈ domain) (b : amp ≤ v) (m : Measured (run P n) i T p v) :
    valid (record axial i (history P) n) ∧
      frequency (record axial i (history P) n) = phase v / clk p := by
  rw [valueEq]
  exact observed hp b m

/-- The incident frequencies at both emitters agree with the reference frequency. -/
def standard (P : Block) :=
  frequency (record axial 0 (history P) 0) = frequency (nowAt P 64) ∧
  frequency (record axial 32 (history P) 2) = frequency (nowAt P 64)

theorem sameLine {p : ℝ} (hp : p ∈ domain) : standard (world p) := by
  have r := (onRecord hp le_rfl (reference hp)).2
  have a := (onRecord hp le_rfl (farTrip hp).start).2
  have b := (onRecord hp le_rfl (nearTrip hp).start).2
  exact ⟨a.trans r.symm,b.trans r.symm⟩

theorem ratio {s t : Sample} {p : ℝ} {n : ℕ} (hp : p ∈ domain)
    (r : frequency s = phase amp / clk p) (x : frequency t = phase (boost p n) / clk p) :
    deficit s t = loss p n := by
  rw [deficit,r,x,div_div_div_cancel_right₀ (constants hp).2.2.ne']
  rfl

theorem readings {p : ℝ} (hp : p ∈ domain) :
    let P := world p
    valid (nowAt P 64) ∧ valid (nowAt P 34) ∧ valid (nowAt P 4) ∧
    deficit (nowAt P 64) (nowAt P 34) = loss p 2 ∧
    deficit (nowAt P 64) (nowAt P 4) = loss p 4 := by
  obtain ⟨_,_,_,_,x,y,_⟩ := bounds hp
  obtain ⟨r,s⟩ := onRecord hp le_rfl (reference hp)
  obtain ⟨n,t⟩ := onRecord hp x.le (nearTrip hp).finish
  obtain ⟨f,u⟩ := onRecord hp (x.trans y).le (farTrip hp).finish
  exact ⟨r,n,f,ratio hp s t,ratio hp s u⟩

/-- The observer uses only recorded ratios and the received phase marks. -/
def comparison (r n f : Sample) (d e : ℝ) :=
  let x := deficit r n
  let y := deficit r f
  valid r ∧ valid n ∧ valid f ∧
  0 < redshift r n ∧ redshift r n < redshift r f ∧
  0 < x ∧ x < y ∧ y ≤ 0.1 ∧ 0 < d ∧ 0 < e ∧
  (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
  ∃ H, fitsBoth x y d e (6 / 19) H ∧
    ∀ m G, m ∈ Icc (0 : ℝ) 1 → fitsBoth x y d e m G →
      m = 6/19 ∧ 1-m = 13/19

theorem compareData {r n f : Sample} {d e : ℝ}
    (vr : valid r) (vn : valid n) (vf : valid f)
    (x : 0 < deficit r n) (y : deficit r n < deficit r f)
    (band : deficit r f ≤ 0.1) (a : 0 < d) (b : 0 < e)
    (c : gap (deficit r n) (deficit r f) d e (6 / 19) = 0) :
    comparison r n f d e := by
  have pr : 0 < frequency r := div_pos vr.2.1 vr.1
  have pn : 0 < frequency n := div_pos vn.2.1 vn.1
  have pf : 0 < frequency f := div_pos vf.2.1 vf.1
  have rn := (div_lt_one pr).mp (sub_pos.mp x)
  have fn : frequency f < frequency n := by
    apply (div_lt_div_iff_of_pos_right pr).mp
    exact (sub_lt_sub_iff_left (1 : ℝ)).mp y
  obtain ⟨ac,H,h,u⟩ := (oneCondition (m:=6/19) (by constructor <;> norm_num)
    x y band a b).mp c
  refine ⟨vr,vn,vf,sub_pos.mpr ((one_lt_div pn).mpr rn),
    sub_lt_sub_right (div_lt_div_of_pos_left pr pf fn) _,x,y,band,a,b,ac,H,h,?_⟩
  intro m G i fit
  have s := u m G i fit
  exact ⟨s,by rw [s]; norm_num⟩

/-- The comparison predicate applied to the three recorded samples and their phase intervals. -/
def inference (P : Block) :=
  comparison (nowAt P 64) (nowAt P 34) (nowAt P 4) (age P 34 64) (age P 4 34)

theorem compatible {p : ℝ} (hp : p ∈ domain)
    (g : ∀ d : ℝ, 0 < d → gap (loss p 2) (loss p 4) d d (6 / 19) = 0) :
    inference (world p) := by
  obtain ⟨r,n,f,x,y⟩ := readings hp
  obtain ⟨_,_,e,d⟩ := timing hp
  obtain ⟨u,v,b⟩ := colors hp
  apply compareData r n f
  · rwa [x]
  · rwa [x,y]
  · rwa [y]
  · rw [d]; positivity
  · rw [e]; positivity
  · rw [x,y,d,e]
    exact g _ (by positivity)

/-- Positive accumulated well response after retaining the competing
material contribution. In its absence the same algebraic shift reverses. -/
theorem excess {p : ℝ} (hp : p ∈ domain) (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    0 < drag p ∧ drag p < n*deltaW ∧
    boost p n - amp ≤ (4/25)*amp ∧ amp - drag p < amp := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast l
  have b : (n : ℝ) ≤ 4 := by exact_mod_cast u
  have h := (bounds hp).2.1
  have g := (bounds hp).2.2.1
  unfold boost amp
  unfold deltaW at *
  and_intros <;> linarith

/-- At the pulse front, the chi density is below its reference value and the radial term gives
the positive increment `deltaW`. -/
def recovery (P : Block) (i : ℤ) :=
  P.1.z i = 0 ∧ Complex.normSq (P.2.z i) = 722/5 ∧
  density ((fields P.2).chi i) < chi0^2 ∧
  -dt^2 * radialCoefficient (fields P.2) i = deltaW ∧ 0 < deltaW

theorem recoverAlong {P : Block} {s : ℤ} {a N : ℕ} {p : ℝ}
    (w : Trip P s a N p) (k : ℕ) (lo : 0 < k) (hi : k ≤ N) :
    recovery (run P (a+k)) (s+k) := by
  obtain ⟨e,_,t,_,d⟩ := w.motion k lo hi
  rw [(marks _ _).1] at t
  rw [E,t] at e
  refine ⟨by exact sub_eq_self.mp e,by rw [t,Zsize (marked a)],?_,?_,?_⟩
  · rw [d]; norm_num [chi0]
  · rw [radialCoefficient,d,dt,Real.sq_sqrt (by norm_num)]
    norm_num [deltaW,chi0]
  · norm_num [deltaW]

/-- The fixed incident standard, with the accumulated well summand
subtracted algebraically. This comparison is not a different evolution. -/
theorem signTest {p : ℝ} (hp : p ∈ domain) (n : ℕ) (l : 2 ≤ n) (u : n ≤ 4) :
    phase (boost p n) < phase amp ∧ phase amp < phase (amp-drag p) := by
  have x := (bounds hp).2.2.2.1
  have y := (bounds hp).2.2.1
  have pos : 0 < amp := by linarith
  have low : 0 < amp-drag p := by unfold deltaW at y; linarith
  obtain ⟨_,a,_,b⟩ := excess hp n l u
  have m : amp < boost p n := by unfold boost; linarith
  exact ⟨Real.arctan_strictMono (div_lt_div_of_pos_left pos pos m),
    Real.arctan_strictMono (div_lt_div_of_pos_left pos low b)⟩

/-- The lattice evolution, pulse measurements, and synchronization conditions for a preparation
of amplitude `p`. -/
def Realization (P : Block) (p : ℝ) :=
  Clump.Free axial dt (history P) ∧
  (∀ t i, Maxwell (run P t) i) ∧
  Trip P 0 0 4 p ∧ Trip P 32 2 2 p ∧ Measured (run P 4) 64 (mark 4) p amp ∧
  standard P ∧
  (∀ k, 0 < k → k ≤ 4 → recovery (run P (0 + k)) (0 + k)) ∧
  (∀ k, 0 < k → k ≤ 2 → recovery (run P (2 + k)) (32 + k)) ∧
  (∀ n : ℕ, 2 ≤ n → n ≤ 4 → phase (boost p n) < phase amp ∧ phase amp < phase (amp-drag p)) ∧
  (∀ n ≤ 4, beatTag (run P n) 96 = ((rad^2 : ℝ) : ℂ)*mark n) ∧
  age P 4 34 = watch P 0 2 ∧ age P 34 64 = watch P 2 4 ∧
  (∀ n : ℕ, 2 ≤ n → n ≤ 4 → 0 < drag p ∧ drag p < n*deltaW ∧
    boost p n - amp ≤ (4/25)*amp ∧ amp - drag p < amp)

/-- Existence in a prepared, synchronized, finite phase experiment.
The fraction is the comparison target. The only fitted input is the choice
of a common initial material amplitude within the proved interval. -/
theorem remoteConclusion :
    ∃ p ∈ domain, Realization (world p) p ∧ inference (world p) := by
  obtain ⟨p,hp,g⟩ := selectLoad
  obtain ⟨d,e,_⟩ := timing hp
  exact ⟨p,hp,⟨free _,fun _ _ ↦ curl _ _,farTrip hp,nearTrip hp,reference hp,
    sameLine hp,recoverAlong (farTrip hp),recoverAlong (nearTrip hp),signTest hp,
    synced p,d,e,excess hp⟩,compatible hp g⟩

end
end C19Pulse.Station.CircularSector.Pulse

/-! v1.0.0. Separate pulse observations, a fixed preparation and a selected fit.
There is no dependency on the later material-receiver experiments. -/
namespace C19Pulse.Station.CircularSector.Pulse.VersionOne
open C19Pulse.Line C19Pulse.Line.Enclose.Rules
noncomputable section

/-- The near receiver's fractional frequency deficit relative to the reference. -/
def nearLoss (P : Block) := deficit (nowAt P 64) (nowAt P 34)
/-- The far receiver's fractional frequency deficit relative to the reference. -/
def farLoss (P : Block) := deficit (nowAt P 64) (nowAt P 4)
/-- The frequency deficit per unit phase interval from the near receiver to the reference. -/
def recent (P : Block) := nearLoss P / age P 34 64
/-- The additional deficit between the far and near receivers divided by their phase interval. -/
def earlier (P : Block) := (farLoss P - nearLoss P) / age P 4 34

/-- No target fraction or expansion model enters this predicate. -/
def Observations (p : ℝ) : Prop :=
  let P := world p
  Realization P p ∧
  age P 4 34 = Real.pi / 2 ∧ age P 34 64 = Real.pi / 2 ∧
  0 < redshift (nowAt P 64) (nowAt P 34) ∧
  redshift (nowAt P 64) (nowAt P 34) < redshift (nowAt P 64) (nowAt P 4) ∧
  0 < nearLoss P ∧ nearLoss P < farLoss P ∧ farLoss P ≤ 1/10

theorem observedFamily {p : ℝ} (hp : p ∈ domain) : Observations p := by
  obtain ⟨d,e,u,v⟩ := timing hp
  have core : Realization (world p) p :=
    ⟨free _,fun _ _ ↦ curl _ _,farTrip hp,nearTrip hp,reference hp,
      sameLine hp,recoverAlong (farTrip hp),recoverAlong (nearTrip hp),signTest hp,
      synced p,d,e,excess hp⟩
  obtain ⟨vr,vn,vf,x,y⟩ := readings hp
  obtain ⟨a,b,c⟩ := colors hp
  rw [← x] at a b
  rw [← y] at b c
  have pr := div_pos vr.2.1 vr.1
  have pn := div_pos vn.2.1 vn.1
  have pf := div_pos vf.2.1 vf.1
  have rn := (div_lt_one pr).mp (sub_pos.mp a)
  have fn : frequency (nowAt (world p) 4) < frequency (nowAt (world p) 34) := by
    apply (div_lt_div_iff_of_pos_right pr).mp
    exact (sub_lt_sub_iff_left (1 : ℝ)).mp b
  exact ⟨core,u,v,sub_pos.mpr ((one_lt_div pn).mpr rn),
    sub_lt_sub_right (div_lt_div_of_pos_left pr pf fn) _,a,b,c.trans (by norm_num)⟩

/-- The endpoint rate inequality gives a target-independent quantitative example. -/
theorem fixedExample :
    let P := world (1 / 16)
    Observations (1 / 16) ∧ 0 < earlier P ∧
    20 * earlier P ≤ 19 * recent P ∧ earlier P < recent P := by
  have h : (1/16 : ℝ) ∈ domain := by constructor <;> norm_num
  obtain ⟨_,_,_,a,b⟩ := readings h
  obtain ⟨_,_,u,v⟩ := timing h
  refine ⟨observedFamily h,?_⟩
  unfold earlier recent nearLoss farLoss
  rw [a,b,u,v,← mul_div_assoc,← mul_div_assoc]
  have d : 0 < Real.pi/2 := by positivity
  have j := (colors h).2.1
  exact ⟨div_pos (sub_pos.mpr j) d,div_le_div_of_nonneg_right rateEnds.2 d.le,
    div_lt_div_of_pos_right (by linarith [rateEnds.2,(colors h).1]) d⟩

theorem control :
    Observations (1 / 3) ∧ recent (world (1 / 3)) ≤ earlier (world (1 / 3)) := by
  have h : (1/3 : ℝ) ∈ domain := by constructor <;> norm_num
  obtain ⟨_,_,_,a,b⟩ := readings h
  obtain ⟨_,_,u,v⟩ := timing h
  refine ⟨observedFamily h,?_⟩
  unfold earlier recent nearLoss farLoss
  rw [a,b,u,v]
  exact div_le_div_of_nonneg_right rateEnds.1 (by positivity)

/-- This is a different existential preparation selected for the requested fit. -/
theorem selectedFit :
    ∃ p ∈ domain, Observations p ∧ inference (world p) := by
  obtain ⟨p,h,_,f⟩ := remoteConclusion
  exact ⟨p,h,observedFamily h,f⟩

end
end C19Pulse.Station.CircularSector.Pulse.VersionOne
