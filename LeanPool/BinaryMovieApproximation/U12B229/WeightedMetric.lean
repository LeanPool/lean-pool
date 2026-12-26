/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.LocalWords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! An actual bounded metric on the native two-sided regular film. Its
time and state coordinates use the same nonlinear time compression. -/

@[expose] public section
namespace U12B229
open Set Filter A62U12.Path U12B206
open scoped Topology
noncomputable section



open scoped Classical in
/-- Arctangent coordinate compactifying the real time axis. -/
abbrev χ := Real.arctan
open scoped Classical in
/-- Distance of the compactified time coordinate from the nearest endpoint of its range. -/
def weight (t : ℝ) : ℝ := Real.pi/2 - |χ t|
open scoped Classical in
/-- Encode a true film value by the time-dependent weight and a false value by zero. -/
def shade (f : Film) (t : ℝ) : ℝ := if f.val t then weight t else 0

open scoped Classical in
theorem weight_pos (t : ℝ) : 0<weight t := by
  unfold weight
  exact sub_pos.mpr (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan t,Real.arctan_lt_pi_div_two t⟩)

open scoped Classical in
theorem shade_bounds (f : Film) (t : ℝ) : 0≤shade f t ∧ shade f t≤Real.pi/2 := by
  unfold shade
  split
  · exact ⟨(weight_pos t).le,sub_le_self _ (abs_nonneg _)⟩
  · exact ⟨le_refl _,by positivity⟩

open scoped Classical in
/-- Larger of the compactified-time displacement and the weighted signal mismatch at a time. -/
def clockError (f g : Film) (c : ℝ ≃o ℝ) (t : ℝ) : ℝ :=
  max |χ (c t)-χ t| |shade g (c t)-shade f t|

open scoped Classical in
theorem clockError_bounds (f g : Film) (c : ℝ ≃o ℝ) (t : ℝ) :
    0≤clockError f g c t ∧ clockError f g c t≤Real.pi := by
  have p := Real.pi_pos
  have H (x : ℝ) : -(Real.pi/2)<χ x ∧ χ x<Real.pi/2 := ⟨Real.neg_pi_div_two_lt_arctan
    x,Real.arctan_lt_pi_div_two x⟩
  obtain ⟨a,b⟩ := H t
  obtain ⟨d,e⟩ := H (c t)
  obtain ⟨u,v⟩ := shade_bounds f t
  obtain ⟨w,z⟩ := shade_bounds g (c t)
  exact ⟨(abs_nonneg _).trans (le_max_left ..),
    max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

open scoped Classical in
/-- Worst pointwise mismatch over time for the proposed increasing clock change. -/
def clockSize (f g : Film) (c : ℝ ≃o ℝ) : ℝ := ⨆ t : ℝ,clockError f g c t
open scoped Classical in
/-- Infimum of the worst mismatch over all increasing order isomorphisms of time. -/
def nativeDist (f g : Film) : ℝ := ⨅ c : ℝ ≃o ℝ,clockSize f g c

open scoped Classical in
theorem clockSize_le {f g : Film} {c : ℝ ≃o ℝ} {d : ℝ}
    (a : ∀ t, clockError f g c t ≤ d) : clockSize f g c≤d := ciSup_le a

open scoped Classical in
theorem le_clockSize (f g : Film) (c : ℝ ≃o ℝ) (t : ℝ) :
    clockError f g c t≤clockSize f g c :=
  le_ciSup ⟨Real.pi,by rintro y ⟨s,rfl⟩; exact (clockError_bounds f g c s).2⟩ t

open scoped Classical in
theorem clockSize_nonneg (f g : Film) (c : ℝ ≃o ℝ) : 0≤clockSize f g c :=
  (clockError_bounds f g c 0).1.trans (le_clockSize f g c 0)

open scoped Classical in
theorem nativeDist_nonneg (f g : Film) : 0≤nativeDist f g := by
  let _ : Nonempty (ℝ ≃o ℝ) := ⟨OrderIso.refl ℝ⟩
  exact le_ciInf (clockSize_nonneg f g)

open scoped Classical in
theorem nativeDist_le_clock (f g : Film) (c : ℝ ≃o ℝ) : nativeDist f g≤clockSize f g c :=
  ciInf_le ⟨0,by rintro y ⟨d,rfl⟩; exact clockSize_nonneg f g d⟩ c

open scoped Classical in
theorem exists_good_clock {f g : Film} {ε : ℝ} (h : nativeDist f g < ε) :
    ∃ c : ℝ ≃o ℝ,clockSize f g c<ε := by
  let _ : Nonempty (ℝ ≃o ℝ) := ⟨OrderIso.refl ℝ⟩
  exact exists_lt_of_ciInf_lt h

open scoped Classical in
theorem nativeDist_self (f : Film) : nativeDist f f=0 := by
  refine le_antisymm ((nativeDist_le_clock f f (OrderIso.refl ℝ)).trans ?_) (nativeDist_nonneg _ _)
  apply clockSize_le
  intro t
  simp [clockError]

open scoped Classical in
theorem clockSize_symm (f g : Film) (c : ℝ ≃o ℝ) : clockSize f g c=clockSize g f c.symm := by
  have e (t : ℝ) : clockError f g c t=clockError g f c.symm (c t) := by
    unfold clockError
    rw [c.symm_apply_apply,abs_sub_comm (χ t),abs_sub_comm (shade f t)]
  refine le_antisymm (clockSize_le fun t=>(e t).le.trans (le_clockSize g f c.symm _)) ?_
  refine clockSize_le fun u=>?_
  obtain ⟨t,rfl⟩:=c.surjective u
  exact (e t).ge.trans (le_clockSize f g c t)

open scoped Classical in
theorem nativeDist_comm (f g : Film) : nativeDist f g=nativeDist g f := by
  have h (F G : Film) : nativeDist F G≤nativeDist G F := by
    let _ : Nonempty (ℝ ≃o ℝ) := ⟨OrderIso.refl ℝ⟩
    refine le_ciInf fun c=>?_
    simpa only [clockSize_symm G F c] using nativeDist_le_clock F G c.symm
  exact le_antisymm (h f g) (h g f)

open scoped Classical in
theorem clockSize_comp (f g h : Film) (c d : ℝ ≃o ℝ) :
    clockSize f h (c.trans d)≤clockSize f g c+clockSize g h d := by
  apply clockSize_le
  intro t
  simp only [clockError,OrderIso.trans_apply]
  have A := le_clockSize f g c t
  have B := le_clockSize g h d (c t)
  unfold clockError at A B
  exact max_le
    ((abs_sub_le (χ (d (c t))) (χ (c t)) (χ t)).trans (by
      linarith [(le_max_left |χ (c t)-χ t| |shade g (c t)-shade f t|).trans A,
        (le_max_left |χ (d (c t))-χ (c t)| |shade h (d (c t))-shade g (c t)|).trans B]))
    ((abs_sub_le (shade h (d (c t))) (shade g (c t)) (shade f t)).trans (by
      linarith [(le_max_right |χ (c t)-χ t| |shade g (c t)-shade f t|).trans A,
        (le_max_right |χ (d (c t))-χ (c t)| |shade h (d (c t))-shade g (c t)|).trans B]))

open scoped Classical in
theorem nativeDist_triangle (f g h : Film) : nativeDist f h≤nativeDist f g+nativeDist g h := by
  refine le_of_forall_pos_le_add fun ε εp=>?_
  obtain ⟨c,cc⟩:=exists_good_clock (show nativeDist f g<nativeDist f g+ε/2 by linarith)
  obtain ⟨d,dd⟩:=exists_good_clock (show nativeDist g h<nativeDist g h+ε/2 by linarith)
  exact ((nativeDist_le_clock f h (c.trans d)).trans (clockSize_comp f g h c d)).trans (by linarith)

open scoped Classical in
theorem weight_diff (s t : ℝ) : |weight s-weight t|≤|χ s-χ t| := by
  unfold weight
  rw [show Real.pi/2 - |χ s|-(Real.pi/2 - |χ t|)=|χ t|-|χ s| by ring]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)

open scoped Classical in
theorem distance_clock_color {f g : Film} {c : ℝ ≃o ℝ} {t δ : ℝ}
    (hc : clockSize f g c < δ) (hw : 2 * δ ≤ weight t) : g.val (c t)=f.val t := by
  have A := (le_clockSize f g c t).trans_lt hc
  have B := (le_max_left |χ (c t)-χ t| |shade g (c t)-shade f t|).trans_lt A
  have C := (le_max_right |χ (c t)-χ t| |shade g (c t)-shade f t|).trans_lt A
  have T : δ<weight (c t) := by
    have e := (abs_lt.mp ((weight_diff (c t) t).trans_lt B)).1
    linarith
  have p : 0<δ := (clockSize_nonneg f g c).trans_lt hc
  cases h₁ : f.val t <;> cases h₂ : g.val (c t) <;> simp_all only [Bool.false_eq_true,reduceIte,
    Bool.true_eq_false,shade,sub_zero,zero_sub,abs_neg,abs_of_pos (weight_pos _)] <;> linarith

open scoped Classical in
theorem nativeDist_separates {f g : Film} (z : nativeDist f g = 0) : f=g := by
  apply Subtype.ext
  funext t
  obtain ⟨⟨b,tb,fb⟩,_⟩:=f.property t
  obtain ⟨⟨d,td,gd⟩,_⟩:=g.property t
  let u:=(t+min b d)/2
  have tu : t<u := by dsimp [u]; linarith [lt_min tb td]
  have ub : u<b := by dsimp [u]; linarith [min_le_left b d]
  have ud : u<d := by dsimp [u]; linarith [min_le_right b d]
  let δ:=min (weight u/2) (min (χ u-χ t) (χ d-χ u))
  have dp : 0<δ := lt_min (div_pos (weight_pos u) (by norm_num))
    (lt_min (sub_pos.mpr (Real.arctan_strictMono tu)) (sub_pos.mpr (Real.arctan_strictMono ud)))
  obtain ⟨c,cg⟩:=exists_good_clock (show nativeDist f g<δ by rwa [z])
  have B := (le_max_left |χ (c u)-χ u| |shade g (c u)-shade f u|).trans_lt
    ((le_clockSize f g c u).trans_lt cg)
  have h₁ : δ≤χ u-χ t := (min_le_right ..).trans (min_le_left ..)
  have h₂ : δ≤χ d-χ u := (min_le_right ..).trans (min_le_right ..)
  have h₃ : 2*δ≤weight u := by
    have := min_le_left (weight u/2) (min (χ u-χ t) (χ d-χ u)); dsimp [δ]; linarith
  have cp : t<c u := (Real.arctan_strictMono.lt_iff_lt).mp (by linarith [(abs_lt.mp B).1])
  have cq : c u<d := (Real.arctan_strictMono.lt_iff_lt).mp (by linarith [(abs_lt.mp B).2])
  exact (fb u tu.le ub).symm.trans ((distance_clock_color cg h₃).symm.trans (gd _ cp.le cq))

open scoped Classical in
/-- Metric on Boolean films obtained by minimizing the uniform time-and-signal mismatch over
clock changes. -/
@[instance_reducible]
def nativeMetric : MetricSpace Film where
  dist := nativeDist
  dist_self := nativeDist_self
  dist_comm := nativeDist_comm
  dist_triangle := nativeDist_triangle
  eq_of_dist_eq_zero := nativeDist_separates

end
end U12B229
