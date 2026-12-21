/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.RawFirstExit
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzmOriginalPeak
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import LeanPool.BinaryMovieApproximation.A62U12.ZZXPoissonFlow

/-! Supports the binary-movie formalization, beginning with `base`. -/

@[expose] public section
noncomputable section
namespace C195.PeakTransfer
open Set Matrix NormedSpace Filter MeasureTheory
open A62U12.Flow A62U12.Path A62U12.Ideal A62U12.Family A62U12.Bridge A62U12.Accuracy U12B145
open scoped Topology ENNReal NNReal Matrix.Norms.Operator symmDiff





variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- Restrict to the actual support and retain a fair invisible coordinate,
fixed forever by the original dynamics. This regularizes singleton support
later without falsely charging escape activity to the unperturbed process. -/
def base (C : StationaryRates X) : StationaryRates (Lifted C) where
  π i := C.π i.1/2
  rate i j := if i.2=j.2 then C.rate i.1 j.1 else 0
  weight_nonneg i := (div_pos i.1.property (by norm_num : (0:ℝ)<2)).le
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool,←add_div]
    simp_rw [show ∀ r : ℝ,(r+r)/2=r by intro r; ring]
    rw [sum_support C _ (fun _ h=>weight_outside C h),C.total]
  nonneg i j := by split <;> first | exact C.nonneg .. | exact le_rfl
  diagonal i := by simp [C.diagonal]
  stationary i := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    have left (j : Support C) : (∑ b : Bool,C.π i.1/2*(if i.2=b then C.rate i.1 j else 0)) =
        C.π i.1/2*C.rate i.1 j := by cases i.2 <;> simp
    have right (j : Support C) : (∑ b : Bool,C.π j/2*(if b=i.2 then C.rate j i.1 else 0)) =
        (C.π j*C.rate j i.1)/2 := by cases i.2 <;> simp [div_mul_eq_mul_div]
    change (∑ j : Support C,∑ b : Bool,C.π i.1/2*(if i.2=b then C.rate i.1 j else 0)) =
      (∑ j : Support C,∑ b : Bool,C.π j/2*(if b=i.2 then C.rate j i.1 else 0))
    simp_rw [left,right,div_mul_eq_mul_div,←Finset.sum_div]
    rw [sum_support C (fun j=>C.π i.1*C.rate i.1 j) (fun _ h=>by rw [rate_closed C i.1 h,mul_zero]),
      sum_support C (fun j=>C.π j*C.rate j i.1) (fun _
        h=>by rw [weight_outside C h,zero_mul]),C.stationary]

open Classical in
theorem raw_prop_nn {Y : Type*} [Fintype Y] [DecidableEq Y] (A : StationaryRates Y) {t : ℝ}
    (ht : 0 ≤ t) (i j : Y) : 0≤propM (rawGenerator A) t i j := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _=>trivial⟩
  exact C195.RawFirst.raw_prop_nn A ht i j

open Classical in
omit [DecidableEq X] in
theorem base_pos (C : StationaryRates X) (i : Lifted C) : 0<(base C).π i :=
  div_pos i.1.property (by norm_num)

open Classical in
omit [DecidableEq X] in
theorem base_exit (C : StationaryRates X) (i : Lifted C) :
    (∑ j,(base C).rate i j) = ∑ j,C.rate i.1 j := by
  rw [Fintype.sum_prod_type]
  have eq (j : Support C) : (∑ b : Bool,(base C).rate i (j,b)) = C.rate i.1 j := by
    rcases i with ⟨i,b⟩
    cases b <;> simp [base]
  simp_rw [eq]
  exact sum_support C _ (fun _ h=>rate_closed C i.1 h)

open Classical in
theorem base_preserves_initial (C : StationaryRates X) (j : X) :
    (∑ v,if U12B145.forget C v=j then (base C).π v else 0)=C.π j := by
  by_cases hj : 0<C.π j
  · rw [show j=(⟨j,hj⟩:Support C).val from rfl,lift_fiber]
    simp only [base,Fintype.sum_bool]
    ring
  · rw [lift_fiber_empty C _ hj,weight_outside C hj]

open Classical in
theorem base_generator (C : StationaryRates X) :
    rawGenerator (base C)*selector (U12B145.forget C)=selector (U12B145.forget
      C)*rawGenerator C := by
  ext i j
  rw [select_right,select_left]
  by_cases hj : 0<C.π j
  · let u : Support C := ⟨j,hj⟩
    rw [show j=u.val from rfl,lift_fiber]
    rcases i with ⟨i,b⟩
    unfold rawGenerator
    simp_rw [base_exit C]
    have e : (∑ c : Bool, ((base C).rate (i,b) (u,c) -
        (if (i,b)=(u,c) then ∑ y,C.rate i y else 0))) =
        C.rate i u - (if i=u then ∑ y,C.rate i y else 0) := by
      cases b <;> simp [base]
    rw [e]
    simp [U12B145.forget, Subtype.ext_iff]
    by_cases h : i.val = u.val <;> simp [h]
  · rw [lift_fiber_empty C _ hj]
    have ne : i.1.val≠j := fun h=>hj (h ▸ i.1.property)
    simp [rawGenerator,U12B145.forget,ne,rate_closed C i.1 hj]

open Classical in
theorem base_semigroup (C : StationaryRates X) (t : ℝ) (i : Lifted C) (j : X) :
    (∑ v,if U12B145.forget C v=j then propM (rawGenerator (base C)) t i v else 0)=
      propM (rawGenerator C) t (U12B145.forget C i) j := by
  have e : (t • rawGenerator (base C))*selector (U12B145.forget C)=
      selector (U12B145.forget C)*(t • rawGenerator C) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,base_generator]
  have q := congrArg (fun M : Matrix (Lifted C) X ℝ=>M i j)
    (intertwine_exp _ _ _ e)
  change ((propM (rawGenerator (base C)) t)*selector (U12B145.forget C)) i j=
    (selector (U12B145.forget C)*(propM (rawGenerator C) t)) i j at q
  simpa only [select_right,select_left] using q

open Classical in
omit [DecidableEq X] in
theorem support_not_empty (C : StationaryRates X) : Nonempty (Support C) := by
  by_contra h
  have z (i : X) : C.π i=0 := weight_outside C (fun hj=>h ⟨⟨i,hj⟩⟩)
  simpa [z] using C.total

open Classical in
omit [DecidableEq X] in
theorem base_partner_ne (C : StationaryRates X) (i : Lifted C) : (i.1,!i.2)≠i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp

section Refresh
variable {Y : Type*} [Fintype Y] [DecidableEq Y] (A : StationaryRates Y)

open Classical in
/-- Add a redraw from the stationary law to every off-diagonal jump rate. -/
def refreshRate (δ : ℝ) (i j : Y) : ℝ := A.rate i j + if i=j then 0 else δ*A.π j

open Classical in
theorem refresh_rows (δ : ℝ) (i : Y) :
    (∑ j,refreshRate A δ i j)=(∑ j,A.rate i j)+δ*(1-A.π i) := by
  unfold refreshRate
  rw [Finset.sum_add_distrib]
  congr 1
  have e (j : Y) : (if i=j then 0 else δ*A.π j)=δ*A.π j-(if i=j then δ*A.π j else 0) := by
    split <;> simp
  simp_rw [e]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,A.total]
  have h : (∑ j : Y,if i=j then δ*A.π j else 0)=δ*A.π i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
    · simp
  rw [h]
  ring

open Classical in
theorem refresh_stationary (δ : ℝ) (i : Y) :
    (∑ j,A.π i*refreshRate A δ i j)=∑ j,A.π j*refreshRate A δ j i := by
  have q (j : Y) : A.π j*refreshRate A δ j i =
      A.π j*A.rate j i + (A.π j*(δ*A.π i) - (if j=i then A.π j*(δ*A.π i) else 0)) := by
    by_cases jI : j=i <;> simp [refreshRate,jI,mul_add]
  simp_rw [q]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,A.total,one_mul]
  have h : (∑ j : Y,if j=i then A.π j*(δ*A.π i) else 0)=A.π i*(δ*A.π i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  rw [h]
  rw [←Finset.mul_sum,refresh_rows,mul_add,←A.stationary,←Finset.mul_sum]
  ring

open Classical in
/-- Stationary rates after adding refresh transitions, with the original stationary weights. -/
def refreshed (δ : ℝ) (d0 : 0 ≤ δ) : StationaryRates Y where
  π := A.π
  rate := refreshRate A δ
  weight_nonneg := A.weight_nonneg
  total := A.total
  nonneg i j := add_nonneg (A.nonneg i
    j) (by split <;> first | exact le_rfl | exact mul_nonneg d0 (A.weight_nonneg j))
  diagonal i := by simp [refreshRate,A.diagonal]
  stationary := refresh_stationary A δ

open Classical in
theorem refreshed_peak (δ : ℝ) (d0 : 0 ≤ δ) (i : Y) :
    (∑ j,(refreshed A δ d0).rate i j) ≤ (∑ j,A.rate i j)+δ := by
  change (∑ j,refreshRate A δ i j) ≤ _
  rw [refresh_rows]
  have b : δ*(1-A.π i)≤δ := by nlinarith [mul_nonneg d0 (A.weight_nonneg i)]
  exact add_le_add_right b _

open Classical in
/-- Realize the positive refresh chain as a rival with an exit from every state. -/
def asRival (δ : ℝ) (d : 0 < δ) (p : ∀ i, 0 < A.π i) (partner : ∀ i : Y,∃ j,j≠i) : Rival Y where
  π := A.π
  rate := refreshRate A δ
  positive := p
  norm := A.total
  nonneg := (refreshed A δ d.le).nonneg
  loop := (refreshed A δ d.le).diagonal
  live i := by
    obtain ⟨j,ne⟩:=partner i
    have q : 0<refreshRate A δ i j := by
      simp only [refreshRate,ite_eq_right ne.symm]
      exact add_pos_of_nonneg_of_pos (A.nonneg ..) (mul_pos d (p j))
    have v : refreshRate A δ i j≤∑ k,refreshRate A δ i k :=
      Finset.single_le_sum (fun k _=>(refreshed A δ d.le).nonneg i k) (Finset.mem_univ j)
    exact q.trans_le v
  reciprocal i j q := by
    by_cases ne : i=j
    · subst j
      simp [refreshRate,A.diagonal] at q
    · simp only [refreshRate,ite_eq_right (Ne.symm ne)]
      exact add_pos_of_nonneg_of_pos (A.nonneg ..) (mul_pos d (p i))
  stationary := (refreshed A δ d.le).stationary

open Classical in
/-- Kernel that draws the next state from the stationary probabilities irrespective of the
current state. -/
def redraw : Mat Y := fun _ j=>A.π j

open Classical in
theorem refresh_generator (δ : ℝ) (d0 : 0 ≤ δ) :
    rawGenerator (refreshed A δ d0) = (rawGenerator A + (-δ) • (1 : Mat Y)) + δ • redraw A := by
  ext i j
  change (refreshRate A δ i j - (if i = j then ∑ k, refreshRate A δ i k else 0)) = _
  rw [refresh_rows A]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, redraw,
    rawGenerator, refreshRate]
  by_cases e : i = j
  · subst j
    simp
    ring
  · simp [e]

open Classical in
theorem shifted_semigroup (δ t : ℝ) :
    propM (rawGenerator A+(-δ) • (1:Mat Y)) t =
      Real.exp (-δ*t) • propM (rawGenerator A) t := by
  let Q := rawGenerator A
  change exp (t • (Q+(-δ) • (1:Mat Y))) = _
  have h : (t • (Q+(-δ) • (1:Mat Y))) =
      ((-δ*t) • (1:Mat Y))+t • Q := by
    rw [smul_add,smul_smul,mul_comm t (-δ),add_comm]
  rw [h, Matrix.exp_add_of_commute _ _ ((Commute.one_left (t • Q)).smul_left (-δ * t)),
    scalar_exp, Matrix.smul_mul, one_mul]
  rfl

open Classical in
theorem window_step_lower (δ : ℝ) (d0 : 0 ≤ δ) {t : ℝ} (ht : 0 ≤ t) (i j : Y) :
    Real.exp (-δ*t)*propM (rawGenerator A) t i j≤propM (rawGenerator (refreshed A δ d0)) t i j := by
  let Q := rawGenerator A
  let S := Q+(-δ) • (1:Mat Y)
  let R := δ • redraw A
  have eq : rawGenerator (refreshed A δ d0) = S+R := refresh_generator A δ d0
  let f (s : ℝ) := propM S s*R*propM (S+R) (t-s)
  have fc : Continuous f := ((continuous_prop S).mul continuous_const).mul
    ((continuous_prop (S+R)).comp (continuous_const.sub continuous_id))
  let ev : Mat Y →ₗ[ℝ] ℝ := ⟨⟨fun M=>M i j,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  let E : Mat Y →L[ℝ] ℝ := ev.toContinuousLinearMap
  have E_apply (M : Mat Y) : E M=M i j := rfl
  have du := congrArg E (duhamel S R t)
  change E (propM (S+R) t)=E (propM S t+(∫ s in 0..t,f s)) at du
  have readIntegral : E (∫ s in 0..t, f s) = ∫ s in 0..t, E (f s) :=
    (E.intervalIntegral_comp_comm (fc.intervalIntegrable (μ := volume) 0 t)).symm
  rw [map_add, readIntegral, intervalIntegral.integral_of_le ht] at du
  simp only [E_apply] at du
  rw [←eq,show S=Q+(-δ) • (1:Mat Y) from rfl,shifted_semigroup A,
    Matrix.smul_apply,smul_eq_mul] at du
  rw [du]
  apply le_add_of_nonneg_right
  apply setIntegral_nonneg measurableSet_Ioc
  intro s hs
  change 0≤(propM S s*R*propM (S+R) (t-s)) i j
  rw [←eq,show S=Q+(-δ) • (1:Mat Y) from rfl,shifted_semigroup A]
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,R,redraw]
  exact Finset.sum_nonneg (fun k _=>mul_nonneg
    (Finset.sum_nonneg (fun m _=>mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (raw_prop_nn A hs.1.le i m))
      (mul_nonneg d0 (A.weight_nonneg k))))
    (raw_prop_nn (refreshed A δ d0) (sub_nonneg.mpr hs.2) k j))


end Refresh
open Classical in
theorem base_step (C : StationaryRates X) (p : Option (ℝ × Lifted C)) (t : ℝ)
    (prior : ∀ a i, p = some (a, i) → a ≤ t) (j : X) :
    (∑ v, if U12B145.forget C v = j then rawStep (base C) p t v else 0) =
      rawStep C (p.map (fun u => (u.1, U12B145.forget C u.2))) t j := by
  cases p with
  |
    none =>
    change
      (∑ v, if U12B145.forget C v = j then ENNReal.ofReal ((base C).π v) else 0) =
        ENNReal.ofReal (C.π j)
    rw [ofReal_select _ _ (fun i => (base C).weight_nonneg i), base_preserves_initial]
  | some p =>
    obtain ⟨a, i⟩ := p
    let G := rawGenerator (base C)
    have ge : 0 ≤ t - a := sub_nonneg.mpr (prior a i rfl)
    change
      (∑ v, if U12B145.forget C v = j then ENNReal.ofReal (propM G (t - a) i v) else 0) =
        ENNReal.ofReal (propM (rawGenerator C) (t - a) (U12B145.forget C i) j)
    rw [ofReal_select _ _ (raw_prop_nn (base C) ge i), base_semigroup]

open Classical in
theorem base_frames (C : StationaryRates X) (F : ℝ → Set X) (p : Option (ℝ × Lifted C))
    (l : List ℝ) (ordered : l.Pairwise (· < ·))
    (prior : ∀ t ∈ l, ∀ a i, p = some (a, i) → a ≤ t) :
    rawFrames (base C) (fun t => U12B145.forget C ⁻¹' F t) p l =
      rawFrames C F (p.map (fun u => (u.1, U12B145.forget C u.2))) l := by
  induction l generalizing p with
  | nil => rfl
  | cons t ls
    ih =>
    have eq (v : Lifted C) :=
      ih (some (t, v)) ordered.of_cons
        (fun a ha r j e => by
          obtain ⟨rfl, rfl⟩ := Option.some.inj e |> Prod.mk.inj
          exact ((List.pairwise_cons.mp ordered).1 a ha).le)
    simp only [rawFrames, Set.mem_preimage, eq, Option.map_some]
    rw [fiber_fold (U12B145.forget C) (fun x => rawStep (base C) p t x)
        (fun x => if x ∈ F t then rawFrames C F (some (t, x)) ls else 0)]
    apply Finset.sum_congr rfl
    intro j _
    rw [base_step C p t (prior t List.mem_cons_self) j]

section AttachedLaw
variable [MeasurableSpace X] [MeasurableSingletonClass X] (C : StationaryRates X)
variable [MeasurableSpace (Lifted C)] [MeasurableSingletonClass (Lifted C)]

open Classical in
theorem base_projects (P₀ : Measure (ℝ → Lifted C)) (law : rawHiddenLaw (base C) P₀) :
    rawHiddenLaw C (P₀.map (eraseAux C)) := by
  intro l ordered F
  rw [Measure.map_apply (eraseAux_meas C) (coordEvent_meas F l)]
  have eq : eraseAux C ⁻¹' coordEvent F l = coordEvent (fun t=>U12B145.forget C ⁻¹' F t) l := by
    ext f
    rfl
  rw [eq,law l ordered,base_frames C F none l ordered (by simp)]
  rfl

open Classical in
theorem base_law (P : Measure (ℝ → X)) (law : rawHiddenLaw C P) :
    ∃ P₀ : Measure (ℝ→Lifted C), IsProbabilityMeasure P₀ ∧ rawHiddenLaw (base
      C) P₀ ∧ P₀.map (eraseAux C)=P := by
  obtain ⟨i⟩ := support_not_empty C
  obtain ⟨P₀,hp,hl,_⟩ := global_hidden_measure (C195.RawFirst.rateSkeleton (base C)) (i,false)
  have lhs : rawHiddenLaw (base C) P₀ := by
    intro l h F
    rw [←C195.RawFirst.raw_frames_eq,←hl l h F]
  let _ : IsProbabilityMeasure P₀ := hp
  exact ⟨P₀,hp,lhs,raw_law_unique C _ _ (base_projects C P₀ lhs) law⟩

open Classical in
omit [DecidableEq X] in
theorem base_observed_eq (P₀ : Measure (ℝ → Lifted C)) (P : Measure (ℝ → X))
    (eq : P₀.map (eraseAux C) = P) (b : X → Bool) (d W : ℝ) :
    P₀.map (readWindow (b ∘ U12B145.forget C) d W)=P.map (readWindow b d W) := by
  rw [←eq,Measure.map_map (readWindow_meas ..) (eraseAux_meas C)]
  rfl

end AttachedLaw

section FrameBounds
variable {Y : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (A
    : StationaryRates Y)
variable (δ : ℝ) (d0 : 0 ≤ δ)

open Classical in
/-- Weight of no refresh over the time difference `T-a`. -/
def retain (δ a T : ℝ) := ENNReal.ofReal (Real.exp (-δ*(T-a)))

open Classical in
theorem retain_le_one (d0 : 0 ≤ δ) {a T : ℝ} (ht : a ≤ T) : retain δ a T≤1 := by
  rw [retain,←ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff (zero_le_one (α:=ℝ))]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d0)
    (sub_nonneg.mpr ht))

open Classical in
theorem retain_mono_start (d0 : 0 ≤ δ) {a b T : ℝ} (ab : a ≤ b) : retain δ a T≤retain δ b T := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left ab T) (neg_nonpos.mpr d0)

open Classical in
theorem retain_times (a b T : ℝ) : retain δ a T=retain δ a b*retain δ b T := by
  unfold retain
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  congr 2
  ring

open Classical in
omit [MeasurableSingletonClass Y] in
omit [MeasurableSpace Y] in
theorem refresh_trace_step {a t : ℝ} (ht : a ≤ t) (i j : Y) :
    retain δ a t*(C195.RawFirst.rateSkeleton A).step (some (a,i)) t j
      ≤ (C195.RawFirst.rateSkeleton (refreshed A δ d0)).step (some (a,i)) t j := by
  change ENNReal.ofReal (Real.exp (-δ*(t-a)))*ENNReal.ofReal (propM (rawGenerator A) (t-a) i j) ≤ _
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (window_step_lower A δ d0 (sub_nonneg.mpr ht) i j)

open Classical in
omit [MeasurableSingletonClass Y] in
omit [MeasurableSpace Y] in
theorem refresh_frames_given (i : Y) (a T : ℝ) (at' : a ≤ T) (l : List (Obs Y))
    (ord : weakFrames l) (lo : ∀ q ∈ l, a ≤ q.1) (hi : ∀ q ∈ l, q.1 ≤ T) :
    retain δ a T*traceMass (C195.RawFirst.rateSkeleton A) (some (a,i)) l ≤
      traceMass (C195.RawFirst.rateSkeleton (refreshed A δ d0)) (some (a,i)) l := by
  induction l generalizing a i with
  | nil => simpa only [traceMass,mul_one] using retain_le_one δ d0 at'
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    have at0 : a≤t := lo (t,E) List.mem_cons_self
    have tt : t≤T := hi (t,E) List.mem_cons_self
    simp only [traceMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases mem : j∈E
    · simp only [mem,ite_true]
      rw [retain_times δ a t T]
      calc
        _ = (retain δ a t*(C195.RawFirst.rateSkeleton A).step (some (a,i)) t j) *
            (retain δ t T*traceMass (C195.RawFirst.rateSkeleton A) (some (t,j)) l) := by ac_rfl
        _ ≤ _ := mul_le_mul' (refresh_trace_step A δ d0 at0 i j)
          (ih j t tt ord.of_cons (List.pairwise_cons.mp ord).1 (fun q h=>hi q
            (List.mem_cons_of_mem _ h)))
    · simp [mem]

open Classical in
omit [MeasurableSingletonClass Y] in
omit [MeasurableSpace Y] in
theorem refresh_frames (a T : ℝ) (at' : a ≤ T) (l : List (Obs Y))
    (ord : weakFrames l) (lo : ∀ q ∈ l, a ≤ q.1) (hi : ∀ q ∈ l, q.1 ≤ T) :
    retain δ a T*traceMass (C195.RawFirst.rateSkeleton A) none l ≤
      traceMass (C195.RawFirst.rateSkeleton (refreshed A δ d0)) none l := by
  cases l with
  | nil => simpa only [traceMass,mul_one] using retain_le_one δ d0 at'
  | cons q l =>
    obtain ⟨t,E⟩:=q
    have at0 : a≤t := lo (t,E) List.mem_cons_self
    have tt : t≤T := hi (t,E) List.mem_cons_self
    simp only [traceMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases mem : j∈E
    · simp only [mem,ite_true]
      change retain δ a T*(ENNReal.ofReal (A.π j)*_) ≤ ENNReal.ofReal (A.π j)*_
      rw [mul_left_comm]
      gcongr
      calc
        _ ≤ retain δ t T*traceMass (C195.RawFirst.rateSkeleton A) (some (t,j)) l := by
          gcongr
          exact retain_mono_start δ d0 at0
        _ ≤ _ := refresh_frames_given A δ d0 j t T tt l ord.of_cons (List.pairwise_cons.mp ord).1
          (fun q h=>hi q (List.mem_cons_of_mem _ h))
    · simp [mem]

end FrameBounds

section Window
variable {Y : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (A
    : StationaryRates Y)
variable (δ : ℝ) (d0 : 0 ≤ δ)
variable (P Q : Measure (ℝ → Y)) (pl : rawHiddenLaw A P) (ql : rawHiddenLaw (refreshed A δ d0) Q)

open Classical in
omit [MeasurableSingletonClass Y] in
theorem rate_law (R : StationaryRates Y) (M : Measure (ℝ → Y)) (h : rawHiddenLaw R M) :
    hiddenLaw (C195.RawFirst.rateSkeleton R) M := by
  intro l ord F
  rw [h _ ord,C195.RawFirst.raw_frames_eq]

open Classical in
omit [MeasurableSingletonClass Y] in
omit [MeasurableSpace Y] in
theorem instant (R : StationaryRates Y) (t : ℝ) (i j : Y) :
    (C195.RawFirst.rateSkeleton R).step (some
      (t,i)) t j = @ite ℝ≥0∞ (i=j) (Classical.propDecidable _) 1 0 := by
  by_cases h : i=j <;> simpa [h] using (C195.RawFirst.raw_instant R t i j)

open Classical in
include pl ql in
theorem window_atom_dominated (b : Y → Bool) (a W : ℝ) (W0 : 0 ≤ W)
    (J : Finset (Icc (0 : ℝ) W)) (v : J → Bool) :
    retain δ a (a + W) * (P.map (readWindow b a W)) (atom J v) ≤
      (Q.map (readWindow b a W)) (atom J v) := by
  let l := observations J v
  obtain ⟨ord, range, eq⟩ := obs_info J v
  let g (q : Obs Bool) : Obs Y := (q.1 + a, b ⁻¹' q.2)
  let L := l.map g
  have eq' : readWindow b a W ⁻¹' atom J v = traceEvent L := by
    ext f
    let u : ℝ → Bool := fun t => b (f (t + a))
    change u ∈ ray (Icc (0 : ℝ) W) ⁻¹' atom J v ↔ f ∈ traceEvent L
    rw [eq]
    simp only [traceEvent, mem_ofPred_eq, L, List.forall_mem_map]
    rfl
  have ord' : weakFrames L := ord.map _ (fun p q h => by change p.1 + a ≤ q.1 + a; linarith)
  have frameRange (q) (hq : q ∈ L) : a ≤ q.1 ∧ q.1 ≤ a + W := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have ti := range t ht
    exact ⟨by dsimp [g]; linarith [ti.1], by dsimp [g]; linarith [ti.2]⟩
  rw [Measure.map_apply (readWindow_meas ..) (atom_meas ..),
    Measure.map_apply (readWindow_meas ..) (atom_meas ..), eq',
    hidden_weak_rectangles _ (rate_law A P pl) (instant A) L ord',
    hidden_weak_rectangles _ (rate_law _ Q ql) (instant _) L ord']
  exact
    refresh_frames A δ d0 a (a + W) (by linarith) L ord' (fun q h => (frameRange q h).1)
      (fun q h => (frameRange q h).2)

open Classical in
include pl ql in
theorem window_cylinder_dominated (b : Y → Bool) (a W : ℝ) (W0 : 0 ≤ W)
    {E : Set (Icc (0 : ℝ) W → Bool)} (mE : E ∈ measurableCylinders (fun _ : Icc (0:ℝ) W=>Bool)) :
    retain δ a (a+W)*(P.map (readWindow b a W)) E ≤ (Q.map (readWindow b a W)) E := by
  obtain ⟨J,S,_,rfl⟩ := (mem_measurableCylinders E).mp mE
  let D (v : S) : Set (Icc (0:ℝ) W→Bool) := atom J v
  have eq : cylinder J S=⋃ v : S,D v := by
    ext f
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨J.restrict f,h⟩,rfl⟩
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      have e : J.restrict f=(v:J→Bool) := hv
      change J.restrict f∈S
      rw [e]
      exact v.property
  have dis : Pairwise (fun v u=>Disjoint (D v) (D u)) := fun v u h=>
    disjoint_left.mpr (fun f (hv : J.restrict f=(v:J→Bool)) (hu : J.restrict f=(u:J→Bool))=>
      h (Subtype.ext (hv.symm.trans hu)))
  have mD (v : S) : MeasurableSet (D v) := atom_meas ..
  rw [eq,measure_iUnion dis mD,measure_iUnion dis mD,←ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun v=>window_atom_dominated A δ d0 P Q pl ql b a W W0 J v)

open Classical in
include pl ql in
theorem window_all_events (b : Y → Bool) (a W : ℝ) (W0 : 0 ≤ W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {S : Set (Icc (0 : ℝ) W → Bool)} (mS :
      MeasurableSet S) :
    retain δ a (a+W)*(P.map (readWindow b a W)) S ≤ (Q.map (readWindow b a W)) S := by
  let M := retain δ a (a+W) • P.map (readWindow b a W)
  let N := Q.map (readWindow b a W)
  let _ : IsProbabilityMeasure (P.map (readWindow b a W)) := inferInstance
  let _ : IsFiniteMeasure M := ⟨by
    unfold M
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact (retain_le_one δ d0 (by linarith : a≤a+W)).trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure N := inferInstance
  change M S≤N S
  let C := measurableCylinders (fun _ : Icc (0:ℝ) W=>Bool)
  have cover : ∃ D : Set (Set (Icc (0:ℝ) W→Bool)), D.Countable ∧ D⊆C ∧ (M+N) (⋃₀ D)ᶜ=0 := by
    refine ⟨{univ},Set.countable_singleton _,?_ ,by simp⟩
    exact singleton_subset_iff.mpr (by exact isSetAlgebra_measurableCylinders.univ_mem)
  apply ENNReal.le_of_forall_pos_le_add
  intro η η0 _
  let e := (η:ℝ≥0∞)/2
  have e0 : 0<e := ENNReal.half_pos (by exact_mod_cast η0 : (0:ℝ≥0∞)<η).ne'
  obtain ⟨U,UC,u⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ:=M+N) isSetRing_measurableCylinders cover generateFrom_measurableCylinders.symm mS e0
  have mU : MeasurableSet U := by
    obtain ⟨J,K,mK,rfl⟩ := (mem_measurableCylinders U).mp UC
    exact mK.preimage (Finset.measurable_restrict J)
  rw [add_apply] at u
  have m : M (U ∆ S)≤e := (le_self_add.trans u.le)
  have n : N (U ∆ S)≤e := (le_add_self.trans u.le)
  have mBound : M S≤M U+e := by
    have h : M S-M U≤e := (le_measure_symmDiff (μ:=M)).trans (by rwa [symmDiff_comm])
    simpa only [add_comm] using tsub_le_iff_right.mp h
  have nBound : N U≤N S+e := by
    have h : N U-N S≤e := (le_measure_symmDiff (μ:=N)).trans n
    simpa only [add_comm] using tsub_le_iff_right.mp h
  have dom : M U≤N U := window_cylinder_dominated A δ d0 P Q pl ql b a W W0 UC
  calc
    M S ≤ M U+e := mBound
    _ ≤ (N S+e)+e := by gcongr; exact dom.trans nBound
    _ = N S+η := by rw [add_assoc,ENNReal.add_halves]

open Classical in
include pl ql in
theorem window_tv (b : Y → Bool) (a W : ℝ) (W0 : 0 ≤ W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    eventTV (P.map (readWindow b a W)) (Q.map (readWindow b a W)) ≤ ENNReal.ofReal (δ*W) := by
  let M := P.map (readWindow b a W)
  let N := Q.map (readWindow b a W)
  let _ : IsProbabilityMeasure M := inferInstance
  let _ : IsProbabilityMeasure N := inferInstance
  let c := Real.exp (-δ*W)
  have c0 : 0≤c := (Real.exp_pos _).le
  have c1 : c≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg d0 W0])
  have r : 1-c≤δ*W := by
    have ex := Real.add_one_le_exp (-δ*W)
    dsimp [c]
    linarith
  have dom (U : Set (Icc (0:ℝ) W→Bool)) (mU : MeasurableSet U) : c * M.real U ≤ N.real U := by
    have v := window_all_events A δ d0 P Q pl ql b a W W0 mU
    have h : retain δ a (a+W)=ENNReal.ofReal c := by unfold retain c; congr 2; ring
    rw [h] at v
    change ENNReal.ofReal c * M U ≤ N U at v
    change c * (M U).toReal ≤ (N U).toReal
    have q := ENNReal.toReal_mono (measure_ne_top N U) v
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal c0] using q
  rw [eventTV_le]
  intro S mS
  have lS := dom S mS
  have rS := dom Sᶜ mS.compl
  have cvM := measureReal_add_measureReal_compl (μ:=M) mS
  have cvN := measureReal_add_measureReal_compl (μ:=N) mS
  rw [probReal_univ] at cvM cvN
  have leM : M.real S≤1 := measureReal_le_one
  have leMc : M.real Sᶜ≤1 := measureReal_le_one
  have d₁ : M.real S≤N.real S+δ*W := by
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr leM)]
  have d₂ : N.real S≤M.real S+δ*W := by
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr leMc)]
  change M S≤N S+_ ∧ N S≤M S+_
  constructor
  · rw [←ENNReal.ofReal_toReal (measure_ne_top M S),←ENNReal.ofReal_toReal (measure_ne_top N S),
      ←ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg d0 W0)]
    exact ENNReal.ofReal_le_ofReal d₁
  · rw [←ENNReal.ofReal_toReal (measure_ne_top M S),←ENNReal.ofReal_toReal (measure_ne_top N S),
      ←ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg d0 W0)]
    exact ENNReal.ofReal_le_ofReal d₂

end Window

section Main
variable [MeasurableSpace X] [MeasurableSingletonClass X]

open Classical in
theorem eventTV_extend {Z : Type*} [MeasurableSpace Z] (P Q R : Measure Z) {u v : ℝ≥0∞}
    (pq : eventTV P Q ≤ u) (qr : eventTV Q R ≤ v) : eventTV P R≤u+v := by
  rw [eventTV_le] at pq qr ⊢
  intro E mE
  obtain ⟨p,q⟩ := pq E mE
  obtain ⟨s,t⟩ := qr E mE
  constructor
  · calc
      _ ≤ (R E+v)+u := p.trans (by gcongr)
      _ = _ := by ac_rfl
  · calc
      _ ≤ (P E+u)+v := t.trans (by gcongr)
      _ = _ := by ac_rfl

open Classical in
/-- The accepted native peak bound transferred to the paper's unrestricted
finite stationary raw CTMC on the very same binary observation window.
An upper bound on true exit rates on the positive stationary support inherits the same
inverse-square
constant. No detailed balance or global positivity is assumed. -/
theorem raw_peak_inverse_square (C : StationaryRates X) (b : X → Bool) (P : Measure (ℝ → X))
    (law : rawHiddenLaw C P) (k c hc u v z ε Λ) (hu : 0 < u)
    (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (he : 0 < ε) (small : ε < peakRadius k u v z c)
    (cap : ∀ x, 0 < C.π x → (∑ j, C.rate x j) ≤ Λ) :
    let L := reach k v z
    let W := L + outerR k u v z c
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) W)) (P.map (readWindow b (-L) W)) ≤
        ENNReal.ofReal ε →
      (hi c) * (u * m) ^ 2 * Real.log (45 / 13) / (256 * ε ^ 2) ≤ Λ := by
  intro L W m tv
  let I := ((idealFilm k c hc).map (readWindow id (-L) W))
  let B := P.map (readWindow b (-L) W)
  let n := (hi c) * (u * m) ^ 2 * Real.log (45 / 13)
  have v0 := hu.trans hv
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans hc
  have hi0 : 0 < hi c := by unfold hi; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have L0 : 0 ≤ L := by dsimp [L, reach]; positivity
  have W0 : 0 ≤ W := by dsimp only [W, outerR]; positivity
  let _ : MeasurableSpace (Lifted C) := ⊤
  let _ : MeasurableSingletonClass (Lifted C) := ⟨fun _ => trivial⟩
  obtain ⟨P₀, p₀, l₀, eq⟩ := base_law C P law
  let _ : IsProbabilityMeasure P₀ := p₀
  obtain ⟨i⟩ := support_not_empty C
  have by_delta (δ : ℝ) (d : 0 < δ) (dsmall : ε + δ * W ≤ peakRadius k u v z c) :
    n / (256 * (ε + δ * W) ^ 2) ≤ Λ + δ := by
    let R := asRival (base C) δ d (base_pos C) (fun x => ⟨(x.1, !x.2), base_partner_ne C x⟩)
    let b₀ := b ∘ U12B145.forget C
    obtain ⟨H, pH, lH, _, _⟩ := rival_cadlag_law R (i, false)
    let _ : IsProbabilityMeasure H := pH
    let H₀ := H.map Subtype.val
    let _ : IsProbabilityMeasure H₀ := inferInstance
    have rawH : rawHiddenLaw (refreshed (base C) δ d.le) H₀ := by
      intro l h F
      have raw := nativeRates_frames R F none l
      change rawFrames (refreshed (base C) δ d.le) F none l = _ at raw
      rw [raw]
      exact lH l h F
    have close := window_tv (base C) δ d.le P₀ H₀ l₀ rawH b₀ (-L) W W0
    rw [base_observed_eq C P₀ P eq b (-L) W,
      Measure.map_map (readWindow_meas ..) measurable_subtype_coe] at close
    have tv' := eventTV_extend I B (H.map (readWindow b₀ (-L) W ∘ Subtype.val)) tv close
    rw [← ENNReal.ofReal_add he.le (mul_nonneg d.le W0)] at tv'
    have e0 : 0 < ε + δ * W := by linarith [mul_nonneg d.le W0]
    obtain ⟨x, xBound⟩ :=
      original_peak_inverse_square R b₀ H lH k c hc u v z (ε + δ * W) hu hv hcut hz hshort e0
        dsmall tv'
    have eB : exits R x ≤ Λ + δ := by
      change (∑ j, (refreshed (base C) δ d.le).rate (x : Lifted C) j) ≤ Λ + δ
      have hBase : (∑ j, (base C).rate (x : Lifted C) j) ≤ Λ := by
        rw [base_exit]
        exact cap _ x.val.1.property
      exact (refreshed_peak (base C) δ d.le x).trans (by gcongr)
    exact xBound.trans eB
  let D (δ : ℝ) := 256 * (ε + δ * W) ^ 2
  have d0 : D 0 ≠ 0 := by dsimp [D]; simp [he.ne']
  have dC : Continuous D := by unfold D; fun_prop
  have limL : Tendsto (fun δ : ℝ => n / D δ) (𝓝[>] 0) (𝓝 (n / (256 * ε ^ 2))) := by
    have co : ContinuousAt (fun δ => n / D δ) (0 : ℝ) :=
      continuousAt_const.div dC.continuousAt d0
    have h : Tendsto (fun δ : ℝ => n / D δ) (𝓝[>] 0) (𝓝 (n / D 0)) :=
      co.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [D, zero_mul, add_zero] using h
  have limR : Tendsto (fun δ : ℝ => Λ + δ) (𝓝[>] 0) (𝓝 Λ) := by
    have co : Continuous (fun δ : ℝ => Λ + δ) := by fun_prop
    have h : Tendsto (fun δ : ℝ => Λ + δ) (𝓝[>] 0) (𝓝 (Λ + 0)) :=
      (co.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h
  have εlim : Tendsto (fun δ : ℝ => ε + δ * W) (𝓝[>] 0) (𝓝 ε) := by
    have co : Continuous (fun δ : ℝ => ε + δ * W) := by fun_prop
    have h : Tendsto (fun δ : ℝ => ε + δ * W) (𝓝[>] 0) (𝓝 (ε + 0 * W)) :=
      (co.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using h
  have eventual : ∀ᶠ δ : ℝ in 𝓝[>] 0, n / D δ ≤ Λ + δ := by
    filter_upwards [self_mem_nhdsWithin, εlim.eventually (Iio_mem_nhds small)] with δ p h
    exact by_delta δ p h.le
  exact le_of_tendsto_of_tendsto limL limR eventual

open Classical in
/-- A genuine raw maximizer witnesses the same small-error bound. -/
theorem raw_peak_witness (C : StationaryRates X) (b : X → Bool)
    (P : Measure (ℝ → X)) (law : rawHiddenLaw C P)
    (k c hc u v z ε) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (he : 0 < ε) (small : ε < peakRadius k u v z c) :
    let L := reach k v z
    let W := L+outerR k u v z c
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) W))
      (P.map (readWindow b (-L) W))≤ENNReal.ofReal ε →
    ∃ x : Support C, (∀ y : Support C, (∑ j,C.rate y j)≤(∑ j,C.rate x j)) ∧
      (hi c)*(u*m)^2*Real.log (45/13)/(256*ε^2)≤∑ j,C.rate x j := by
  intro L W m tv
  obtain ⟨s⟩ := support_not_empty C
  let f (i : Support C) : ℝ := ∑ j,C.rate i j
  have nonempty : (Finset.univ : Finset (Support C)).Nonempty := ⟨s,Finset.mem_univ _⟩
  let Λ := (Finset.univ : Finset (Support C)).sup' nonempty f
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_mem_eq_sup' nonempty f
  have cap (y : Support C) : f y≤Λ := Finset.le_sup' f (Finset.mem_univ y)
  have bound := raw_peak_inverse_square C b P law k c hc u v z ε Λ hu hv hcut hz hshort he small
    (fun y py=>cap ⟨y,py⟩) tv
  exact ⟨x,fun y=>(cap y).trans_eq hx,bound.trans_eq hx⟩

end Main

end C195.PeakTransfer
