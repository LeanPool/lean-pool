/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.RawPalmFuture
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Supports the binary-movie formalization, beginning with `exitRate`. -/

@[expose] public section
noncomputable section
namespace C195.RawFirst
open Set Filter MeasureTheory Matrix NormedSpace
open A62U12.Flow A62U12.Path A62U12.Ideal U12B145 U12B176 U12B179
open C195.RawDirectedCount C195.PalmAllocation C195.RawPalm
open scoped Topology ENNReal NNReal Matrix.Norms.Operator





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : StationaryRates X)

open Classical in
/-- Total jump rate out of the given state. -/
def exitRate (x : X) : ℝ := ∑ j,C.rate x j
open Classical in
/-- View stationary rates as a passage with no external exit states. -/
def rawClosedPass : Passage X Empty where
  q := C.rate
  a := C.π
  out := fun _ e => nomatch e
  q0 := C.nonneg
  a0 := C.weight_nonneg
  out0 _ e := nomatch e

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rawGen_eq : rawGenerator C = killedQ (rawClosedPass C) := by
  ext i j
  simp [rawGenerator,rawClosedPass,killedQ,loss]

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rawGen_rows (i : X) : (∑ j,rawGenerator C i j)=0 := by
  simp [rawGenerator,Finset.sum_sub_distrib]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_prop_nn {t : ℝ} (ht : 0 ≤ t) (x j : X) : 0≤propM (rawGenerator C) t x j := by
  rw [rawGen_eq]
  exact killed_kernel_nonneg _ ht ..

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_prop_row (t : ℝ) (x : X) : (∑ j,propM (rawGenerator C) t x j)=1 := by
  let f (s : ℝ) := ∑ j,propM (rawGenerator C) s x j
  have der (s : ℝ) : HasDerivAt f 0 s := by
    have D := hasDerivAt_exp_smul_const (rawGenerator C) s
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=> hasDerivAt_pi.mp
      (hasDerivAt_pi.mp D x) j)
    change HasDerivAt f _ s at h
    convert h using 1
    change 0=∑ j,(propM (rawGenerator C) s * rawGenerator C) x j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,rawGen_rows,mul_zero,Finset.sum_const_zero]
  have mo := monotone_of_hasDerivAt_nonneg der (fun _=>le_rfl)
  have an := antitone_of_hasDerivAt_nonpos der (fun _=>le_rfl)
  have z : f t = f 0 := by
    rcases le_total t 0 with h|h
    · exact (mo h).antisymm (an h)
    · exact (an h).antisymm (mo h)
  simpa [f,propM,Matrix.one_apply] using z

open Classical in
/-- Action of the raw transition semigroup at time `t` on a state observable. -/
def walk (w : X → ℝ) (t : ℝ) (x : X) := ∑ j,propM (rawGenerator C) t x j * w j

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_cont (w : X → ℝ) (x : X) : Continuous (fun t=>walk C w t x) :=
  continuous_finsetSum _ (fun j _=>((continuous_apply j).comp ((continuous_apply x).comp
    (continuous_prop (rawGenerator C)))).mul continuous_const)

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_nn (w : X → ℝ) (wn : ∀ j, 0 ≤ w j) {t : ℝ} (t0 : 0 ≤ t) (x : X) : 0≤walk C w t x :=
  Finset.sum_nonneg (fun j _=>mul_nonneg (raw_prop_nn C t0 x j) (wn j))

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_zero (w : X → ℝ) (x : X) :
    walk C w 0 x=w x := by simp [walk,propM,Matrix.one_apply,ite_mul]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_one (t : ℝ) (x : X) : walk C (fun _=>1) t x=1 := by simp [walk,raw_prop_row]

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem raw_row_deriv (w : X → ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun u=>walk C w u x)
      (∑ j,C.rate x j * walk C w t j - exitRate C x * walk C w t x) t := by
  have D := hasDerivAt_exp_smul_const' (rawGenerator C) t
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _=> (hasDerivAt_pi.mp (hasDerivAt_pi.mp D x) j).mul_const (w j))
  change HasDerivAt (fun u=>walk C w u x)
      (∑ j, (rawGenerator C * propM (rawGenerator C) t) x j * w j) t at h
  convert h using 1
  symm
  simp only [Matrix.mul_apply, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,walk]
  simp only [rawGenerator,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,exitRate]

open Classical in
/-- Joint first-exit density at delay `s` for a jump from `x` to `j`. -/
def race (x j : X) (s : ℝ) := Real.exp (-exitRate C x*s)*C.rate x j

open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem race_nn (x j : X) (s : ℝ) : 0≤race C x j s :=
  mul_nonneg (Real.exp_pos _).le (C.nonneg _ _)

open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem race_cont (x j : X) : Continuous (race C x j) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const

open Classical in
/-- Integrate the first-exit density against a continuation value over times and destinations. -/
def flux (a p t : ℝ) (x : X) (v : ℝ → X → ℝ≥0∞) :=
  ∫⁻ s in Ioc p t, ∑ j, ENNReal.ofReal (race C x j (s - a)) * v s j

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem flux_cut (a p t T : ℝ) (x : X) (pt : p ≤ t) (tT : t ≤ T) (v : ℝ → X → ℝ≥0∞) :
    flux C a p T x v = flux C a p t x v + flux C a t T x v := by
  unfold flux
  rw [← Ioc_union_Ioc_eq_Ioc pt tT, lintegral_union measurableSet_Ioc]
  exact disjoint_left.mpr (fun _ h g => g.1.not_ge h.2)

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem flux_congr (a p t : ℝ) (x : X) {v w : ℝ → X → ℝ≥0∞}
    (h : ∀ s ∈ Ioc p t, ∀ e, v s e = w s e) : flux C a p t x v = flux C a p t x w := by
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp
  simp_rw [h s hs]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem survival_splice {a p t : ℝ} (pt : p ≤ t) (x : X) (w : X → ℝ) (wn : ∀ j, 0 ≤ w j) :
    ENNReal.ofReal (Real.exp (-exitRate C x*(p-a))*walk C w (t-p) x) =
    ENNReal.ofReal (Real.exp (-exitRate C x*(t-a))*w x) +
      flux C a p t x (fun s j=>ENNReal.ofReal (walk C w (t-s) j)) := by
  let f (s : ℝ) := Real.exp (-exitRate C x*(s-a))*walk C w (t-s) x
  let g (s : ℝ) := ∑ j, race C x j (s-a)*walk C w (t-s) j
  have gc : Continuous g := continuous_finsetSum _ (fun j _=>
    ((race_cont C x j).comp (continuous_id.sub continuous_const)).mul
      ((walk_cont C w j).comp (continuous_const.sub continuous_id)))
  have d (s : ℝ) : HasDerivAt f (-g s) s := by
    have u := (((hasDerivAt_id s).sub_const a).const_mul (-exitRate C x)).exp
    have v := (raw_row_deriv C w x (t-s)).scomp s ((hasDerivAt_id s).const_sub t)
    convert u.mul v using 1
    · rfl
    · simp only [g,race,id_eq,Function.comp_apply,smul_eq_mul,mul_assoc]
      rw [←Finset.mul_sum]
      ring
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=p) (b:=t) (fun s _=>d s)
    (gc.neg.intervalIntegrable ..)
  simp only [intervalIntegral.integral_neg, f, sub_self, walk_zero] at q
  have H : f p=Real.exp (-exitRate C x*(t-a))*w x+(∫ s in p..t,g s) := by dsimp [f]; linarith
  have nn (s : ℝ) (hs : s∈Icc p t) (e : X) :=
    mul_nonneg (race_nn C x e (s-a)) (walk_nn C w wn (sub_nonneg.mpr hs.2) e)
  have gn (s : ℝ) (hs : s∈Icc p t) : 0≤g s := Finset.sum_nonneg (fun e _=>nn s hs e)
  change ENNReal.ofReal (f p)=_
  rw [H,ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (wn x))
    (intervalIntegral.integral_nonneg pt gn),intervalIntegral.integral_of_le pt,
    ofReal_integral_eq_lintegral_ofReal (gc.intervalIntegrable p t).1]
  · congr 1
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change ENNReal.ofReal (g s) = _
    simp [g,ENNReal.ofReal_sum_of_nonneg (fun j _=>nn s ⟨hs.1.le,hs.2⟩ j),
      ENNReal.ofReal_mul (race_nn C x _ _)]
  · exact (ae_restrict_mem measurableSet_Ioc).mono (fun s hs=>gn s ⟨hs.1.le,hs.2⟩)

open Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rawGen_weighted_cols (i : X) : (∑ j,C.π j*rawGenerator C j i)=0 := by
  simp only [rawGenerator,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.mul_sum,C.stationary,sub_self]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_prop_stationary (t : ℝ) (i : X) :
    (∑ j,C.π j * propM (rawGenerator C) t j i)=C.π i := by
  let f (s : ℝ):=∑ j,C.π j*propM (rawGenerator C) s j i
  have der (s : ℝ) : HasDerivAt f 0 s := by
    have D:=hasDerivAt_exp_smul_const' (rawGenerator C) s
    have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hasDerivAt_pi.mp
      (hasDerivAt_pi.mp D j) i).const_mul (C.π j))
    change HasDerivAt f _ s at h
    convert h using 1
    change 0=∑ j,C.π j*(rawGenerator C*propM (rawGenerator C) s) j i
    simp only [Matrix.mul_apply,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,rawGen_weighted_cols,zero_mul,Finset.sum_const_zero]
  have mo := monotone_of_hasDerivAt_nonneg der (fun _=>le_rfl)
  have an := antitone_of_hasDerivAt_nonpos der (fun _=>le_rfl)
  have z : f t = f 0 := by
    rcases le_total t 0 with h|h
    · exact (mo h).antisymm (an h)
    · exact (an h).antisymm (mo h)
  simpa [f,propM,Matrix.one_apply,mul_ite] using z

open Classical in
/-- Finite-dimensional path skeleton induced by the stationary weights and raw propagator. -/
def rateSkeleton : Skeleton X where
  step := rawStep C
  norm p t h := by
    cases p with
    | none =>
      change (∑ i,ENNReal.ofReal (C.π i))=1
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=> C.weight_nonneg i),C.total,ENNReal.ofReal_one]
    | some s =>
      obtain ⟨a,j⟩:=s
      have pos (i : X) := raw_prop_nn C (sub_nonneg.mpr (h a j rfl)) j i
      change (∑ y,ENNReal.ofReal (propM _ _ j y))=1
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i),raw_prop_row,ENNReal.ofReal_one]
  merge p t u z h tu := by
    let G : Mat X:=rawGenerator C
    have pos (i j : X):= raw_prop_nn C (sub_nonneg.mpr tu) i j
    cases p with
    | none =>
      change (∑ i,ENNReal.ofReal (C.π i)*ENNReal.ofReal (propM G (u-t) i z))=ENNReal.ofReal (C.π z)
      simp_rw [←ENNReal.ofReal_mul (C.weight_nonneg _)]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (C.weight_nonneg i)
        (pos i z)),raw_prop_stationary]
    | some s =>
      obtain ⟨a,x⟩:=s
      have nn (j : X) := raw_prop_nn C (sub_nonneg.mpr (h a x rfl)) x j
      change (∑ i,ENNReal.ofReal (propM G (t-a) x i)*ENNReal.ofReal (propM G
        (u-t) i z))=ENNReal.ofReal (propM G (u-a) x z)
      calc
        _=∑ i,ENNReal.ofReal (propM G (t-a) x i*propM G (u-t) i z) :=
          Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (nn i)).symm
        _=ENNReal.ofReal ((propM G (t-a)*propM G (u-t)) x z) :=
          (ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (nn i) (pos i z))).symm
        _=_ := by
          have add:=exp_time_add G (t-a) (u-t)
          rw [show t-a+(u-t)=u-a by ring] at add
          exact congrArg ENNReal.ofReal (congrFun (congrFun add.symm x) z)

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_instant (t : ℝ) (x j : X) : (rateSkeleton C).step (some
    (t,x)) t j=if x=j then 1 else 0 := by
  change ENNReal.ofReal (propM (rawGenerator C) (t-t) x j)=_
  by_cases h : x=j <;> simp [propM,h]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_frames_eq (p : Option (ℝ × X)) (l : List ℝ) (F : ℝ → Set X) :
    frameWeight (rateSkeleton C) F p l = rawFrames C F p l := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simp only [frameWeight,rawFrames,ih]
    rfl

open Classical in
omit [MeasurableSingletonClass X] in
theorem rateSkeleton_law (P : Measure (RegularPath X)) (law : rawHiddenLaw C (P.map Subtype.val)) :
    hiddenLaw (rateSkeleton C) (P.map Subtype.val) := by
  intro l h F
  rw [law _ h,raw_frames_eq]

open Classical in
/-- Conditional probability of a sequence of observation frames from a known state and time. -/
def frames (p : ℝ) (x : X) : List (Obs X)→ℝ
  | [] => 1
  | (t,E)::l => walk C (fun j=>if j∈E then frames t j l else 0) (t-p) x

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem frames_nn (l : List (Obs X)) (p : ℝ) (x : X) (ord : weakFrames l) (lb : ∀ q ∈ l, p ≤ q.1) :
    0≤frames C p x l := by
  induction l generalizing p x with
  | nil => exact zero_le_one
  | cons q l ih =>
    apply walk_nn C _ _ (sub_nonneg.mpr (lb q List.mem_cons_self))
    intro j
    split <;> first | exact ih _ _ ord.of_cons (List.pairwise_cons.mp ord).1 | exact le_rfl

open Classical in
/-- Frame-event weight when the process stays at `x` until time `s` and restarts from `j`. -/
def afterExit (x : X) (s : ℝ) (j : X) : List (Obs X)→ℝ≥0∞
  | [] => 1
  | (t,E)::l => if t<s then (if x∈E then afterExit x s j l else 0) else ENNReal.ofReal (frames C s j
    ((t,E)::l))

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem frames_first_split (x : X) (a T p : ℝ) (l : List (Obs X))
    (pT : p ≤ T) (ord : weakFrames l) (lo : ∀ q ∈ l, p ≤ q.1) (hi : ∀ q ∈ l, q.1 ≤ T) :
    ENNReal.ofReal (Real.exp (-exitRate C x*(p-a))*frames C p x l)=
    (if stays x l then ENNReal.ofReal (Real.exp (-exitRate C x*(T-a))) else 0)+
    flux C a p T x (fun s j => afterExit C x s j l) := by
  induction l generalizing p with
  | nil =>
    have h:=survival_splice C (a:=a) pT x (fun _ => 1) (fun _ => zero_le_one)
    simpa [frames,stays,afterExit,walk_one] using h
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    have pt:=lo (t,E) List.mem_cons_self
    have tt:=hi (t,E) List.mem_cons_self
    have lb:= (List.pairwise_cons.mp ord).1
    let w (j : X):=if j∈E then frames C t j l else 0
    have wn (j : X) : 0≤w j := by
      dsimp [w];split <;> first | exact frames_nn C l _ _ ord.of_cons lb | exact le_rfl
    have h:=survival_splice C (a:=a) pt x w wn
    have early:=flux_congr C a p t x (v:=fun s e => afterExit C x s e ((t,E)::l))
      (w:=fun s e => ENNReal.ofReal (walk C w
        (t-s) e)) (fun s hs _=>by simp [afterExit,not_lt.mpr hs.2,frames,w])
    have tail:=ih t tt ord.of_cons lb (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    change ENNReal.ofReal (Real.exp (-exitRate C x*(p-a))*walk C w (t-p) x)=_
    rw [h,flux_cut C a p t T x pt tt,early]
    by_cases yes : x∈E
    · have hh : w x=frames C t x l := ite_eq_left yes
      have hf:=flux_congr C a t T x (v:=fun s e => afterExit C x s e ((t,E)::l))
        (w:=fun s e => afterExit C x s e l) (fun s hs _ => by simp [afterExit,hs.1,yes])
      rw [hh,tail,hf]
      simp [stays,yes]
      ac_rfl
    · have hh : w x=0 := ite_eq_right yes
      have hf:=flux_congr C a t T x (v:=fun s e => afterExit C x s e ((t,E)::l))
        (w:=fun _ _ => 0) (fun s hs _ => by simp [afterExit,hs.1,yes])
      rw [hh,hf]
      simp [stays,yes,flux]

variable (P : Measure (RegularPath X)) (law : rawHiddenLaw C (P.map Subtype.val))

open Classical in
/-- Normalize the path measure restricted to paths at the given state and time. -/
def pinAt (s : ℝ) (x : X) := (ENNReal.ofReal (C.π x))⁻¹ • P.restrict (regPin s x)

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem pinAt_zero (x : X) : pinAt C P 0 x=rawPin C P x := rfl

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem pinAt_agree (s : ℝ) (x : X) {A B : Set (RegularPath X)} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (eq : ∀ f, f.val s = x → (f ∈ A ↔ f ∈ B)) :
    pinAt C P s x A = pinAt C P s x B := by
  rw [pinAt, smul_apply, smul_apply, Measure.restrict_apply mA, Measure.restrict_apply mB]
  have e : A ∩ regPin s x = B ∩ regPin s x := by
    ext f
    exact ⟨fun ⟨ha, hp⟩ => ⟨(eq f hp).mp ha, hp⟩, fun ⟨hb, hp⟩ => ⟨(eq f hp).mpr hb, hp⟩⟩
  rw [e]

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem traceFrames_eq (s : ℝ) (e : X) (l : List (Obs X)) (ord : weakFrames l) (lo : ∀ q ∈ l,
    s ≤ q.1) :
    traceMass (rateSkeleton C) (some (s,e)) l=ENNReal.ofReal (frames C s e l) := by
  induction l generalizing s e with
  | nil => simp [traceMass,frames]
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    have st : s≤t:=lo (t,E) List.mem_cons_self
    have nn (j : X) := raw_prop_nn C (sub_nonneg.mpr st) e j
    have n2 (j : X) := frames_nn C l t j ord.of_cons (List.pairwise_cons.mp ord).1
    simp only [traceMass,frames,walk,rateSkeleton,rawStep]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (nn j)
      (by split <;> first | exact n2 j | exact le_rfl))]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_mul (nn j)]
    by_cases h : j∈E <;> simp only [h,ite_true,ite_false,ENNReal.ofReal_zero,mul_zero]
    congr 1
    exact ih _ _ ord.of_cons (List.pairwise_cons.mp ord).1

open Classical in
include law in
theorem pinAt_frames (s : ℝ) (e : X) (pe : 0 < C.π e) (l : List (Obs X)) (ord : weakFrames l)
    (lo : ∀ q ∈ l, s ≤ q.1) :
    pinAt C P s e (Subtype.val ⁻¹' traceEvent l) = ENNReal.ofReal (frames C s e l) := by
  let L := (s, ({ e } : Set X)) :: l
  have ordL : weakFrames L := List.pairwise_cons.mpr ⟨lo, ord⟩
  have eq :
    (Subtype.val ⁻¹' traceEvent l : Set (RegularPath X)) ∩ regPin s e =
      Subtype.val ⁻¹' traceEvent L := by
    ext f
    change ((∀ q ∈ l, f.val q.1 ∈ q.2) ∧ f.val s = e) ↔ ∀ q ∈ L, f.val q.1 ∈ q.2
    simp only [L, List.forall_mem_cons, mem_singleton_iff]
    tauto
  rw [pinAt, smul_apply, smul_eq_mul,
    Measure.restrict_apply ((traceMeas l).preimage measurable_subtypeVal), eq, ←
    Measure.map_apply measurable_subtypeVal (traceMeas L),
    hidden_weak_rectangles _ (rateSkeleton_law C P law)
      (fun t x j => by by_cases h : x = j <;> simpa [h] using (raw_instant C t x j)) L ordL]
  simp only [L, traceMass, rateSkeleton, rawStep, mem_singleton_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pe).ne' ENNReal.ofReal_ne_top, one_mul]
  exact traceFrames_eq C s e l ord lo

open Classical in
include law in
theorem pinAt_prob (s : ℝ) (e : X) (pe : 0 < C.π e) : IsProbabilityMeasure (pinAt C P s e) := by
  constructor
  simpa [traceEvent,frames] using pinAt_frames C P law s e pe [] (.nil) (by simp)

open Classical in
include law in
theorem pinAt_cut_frames (x : X) (s : ℝ) (e : X) (pe : 0 < C.π e)
    (l : List (Obs X)) (ord : weakFrames l) :
    pinAt C P s e (spliceRead id x s ⁻¹' traceEvent l)=afterExit C x s e l := by
  induction l with
  | nil =>
    have h := (pinAt_prob C P law s e pe).measure_univ
    simpa [traceEvent,afterExit] using h
  | cons q l ih =>
    obtain ⟨t,E⟩:=q
    by_cases h : t<s
    · by_cases yes : x∈E
      · have eq : spliceRead id x s ⁻¹' traceEvent ((t,
          E)::l)=spliceRead id x s ⁻¹' traceEvent l := by
          ext f
          simp [traceEvent,spliceRead,h,yes]
        rw [eq,ih ord.of_cons]
        simp [afterExit,h,yes]
      · have eq : spliceRead id x s ⁻¹' traceEvent ((t,E)::l)=∅ := by ext f;simp [traceEvent,
          spliceRead,h,yes]
        simp [eq,afterExit,h,yes]
    · have low (q) (hq : q∈(t,E)::l) : s≤q.1 := by
        rcases List.mem_cons.mp hq with rfl|hh
        · exact le_of_not_gt h
        · exact (le_of_not_gt h).trans ((List.pairwise_cons.mp ord).1 q hh)
      have eq : spliceRead id x s ⁻¹' traceEvent ((t,E)::l)=Subtype.val ⁻¹' traceEvent ((t,
          E)::l) := by
        ext f
        change (∀ q∈(t,E)::l,spliceRead id x s f q.1∈q.2) ↔ ∀ q∈(t,E)::l,f.val q.1∈q.2
        constructor <;> intro hh q hq <;> simpa [spliceRead,not_lt.mpr (low q hq)] using hh q hq
      rw [eq,pinAt_frames C P law s e pe _ ord low]
      simp [afterExit,h]

open Classical in
include law in
theorem pinAt_shift [IsProbabilityMeasure P] (s : ℝ) (e : X) :
    (pinAt C P s e).map (timeShift s)=rawPin C P e := by
  ext A mA
  have v := raw_stationary C P law s
  rw [Measure.map_apply (timeShift_meas s) mA,pinAt,rawPin,
    smul_apply,smul_apply,Measure.restrict_apply (mA.preimage (timeShift_meas s)),
    Measure.restrict_apply mA]
  congr 1
  rw [show regPin s e=timeShift s ⁻¹' regPin 0 e by ext f;simp [regPin,timeShift,translatePath],
    ←preimage_inter]
  exact v.measure_preimage (mA.inter (regPin_meas _ _)).nullMeasurableSet

open Classical in
/-- Time measure on the observation interval with race density normalized by the arrival state’s
mass. -/
def clockMeasure (a T : ℝ) (x e : X) := (volume.restrict (Ioc a T)).withDensity
    (fun s => ENNReal.ofReal (race C x e (s-a))*(ENNReal.ofReal (C.π e))⁻¹)

open Classical in
/-- Pair the jump-time measure with the path law and restrict to paths at the destination at
that time. -/
def joined (a T : ℝ) (x e : X) :=
  ((clockMeasure C a T x e).prod P).restrict {q : ℝ×RegularPath X | q.2.val q.1=e}

open Classical in
/-- Movie law formed by splicing the initial state to the arrival path at the sampled jump time. -/
def branch (a T : ℝ) (x e : X) :=
  (joined C P a T x e).map (fun p => ray (Icc a T) (spliceRead id x p.1 p.2))

variable [IsProbabilityMeasure P]

open Classical in
omit [DecidableEq X] in
theorem pinAt_section {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) (e : X) :
    Measurable (fun s => pinAt C P s e (Prod.mk s ⁻¹' H)) := by
  let D:={p : ℝ×RegularPath X | p.2.val p.1=e}
  have eq (s : ℝ) : pinAt C P s e (Prod.mk s ⁻¹' H)=(ENNReal.ofReal (C.π e))⁻¹*P (Prod.mk s ⁻¹'
    (H ∩ D)) := by
    rw [pinAt,smul_apply,smul_eq_mul,Measure.restrict_apply (mH.preimage measurable_prodMk_left)]
    rfl
  simp_rw [eq]
  exact measurable_const.mul (measurable_measure_prodMk_left (mH.inter (joint_regPin e)))

open Classical in
omit [DecidableEq X] in
theorem joined_value (a T : ℝ) (x e : X) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    joined C P a T x e H=∫⁻ s in Ioc a T,ENNReal.ofReal (race C x e
      (s-a))*pinAt C P s e (Prod.mk s ⁻¹' H) := by
  let D:={p : ℝ×RegularPath X | p.2.val p.1=e}
  have md : MeasurableSet D:=joint_regPin e
  rw [joined,Measure.restrict_apply mH,Measure.prod_apply (mH.inter md)]
  have mdens : Measurable (fun s : ℝ=>ENNReal.ofReal (race C x e (s-a))*(ENNReal.ofReal
    (C.π e))⁻¹) :=
    (((race_cont C x e).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal.mul
      measurable_const)
  unfold clockMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ mdens (measurable_measure_prodMk_left (ν:=P)
    (mH.inter md))]
  apply lintegral_congr
  intro s
  rw [pinAt,smul_apply,smul_eq_mul,Measure.restrict_apply
    (mH.preimage measurable_prodMk_left),Pi.mul_apply,mul_assoc]
  rfl

open Classical in
omit [DecidableEq X] in
theorem branches_value (a T : ℝ) (x : X) {E : Set (Icc a T → X)} (mE : MeasurableSet E) :
    (∑ e,branch C P a T x e) E =
    flux C a a T x (fun s e => pinAt C P s e ((fun f => ray (Icc a T)
      (spliceRead id x s f)) ⁻¹' E)) := by
  let H := (fun p : ℝ×RegularPath X => ray (Icc a T) (spliceRead id x p.1 p.2)) ⁻¹' E
  have ms : Measurable (fun p : ℝ×RegularPath X=>ray (Icc a T) (spliceRead id x p.1 p.2)) :=
    (ray_meas _).comp (spliceRead_meas _ _)
  have mh : MeasurableSet H:=mE.preimage ms
  rw [←Measure.sum_fintype,Measure.sum_apply _ mE,tsum_fintype]
  simp only [branch,Measure.map_apply ms mE]
  change (∑ e,joined C P a T x e H)=_
  simp_rw [joined_value C P a T x _ mh]
  symm
  apply lintegral_finsetSum
  intro e _
  exact (((race_cont C x e).comp (continuous_id.sub
    continuous_const)).measurable.ennreal_ofReal).mul
    (pinAt_section C P mh e)

open Classical in
include law in
/-- Actual finite-horizon pinned raw law: a no-jump atom or a genuine
first exit with directed microscopic rate and the actual post-exit path.
Zero-weight states have identically zero incoming branch from a positive pin. -/
theorem actual_raw_ray (a T : ℝ) (at' : a ≤ T) (x : X) (px : 0 < C.π x) :
    (pinAt C P a x).map (ray (Icc a T) ∘ observeReg id)=
    ENNReal.ofReal (Real.exp (-exitRate C x*(T-a))) • Measure.dirac (fun _ : Icc a T=>x)+
      ∑ e,branch C P a T x e := by
  let _ : IsProbabilityMeasure (pinAt C P a x) := pinAt_prob C P law a x px
  apply atom_ext
  intro J v
  let l:=observations J v
  obtain ⟨ord,range,eq⟩:=obs_info J v
  have lo q (hq : q∈l) : a≤q.1:=(range q hq).1
  have hi q (hq : q∈l) : q.1≤T:=(range q hq).2
  have eq1 : (ray (Icc a T) ∘ observeReg id) ⁻¹' atom J v=Subtype.val ⁻¹' traceEvent l := by
    rw [Set.preimage_comp,eq]
    rfl
  have eq2 (s : ℝ) : (fun f => ray (Icc a T)
    (spliceRead id x s f)) ⁻¹' atom J v=spliceRead id x s ⁻¹' traceEvent l := by
    change (ray (Icc a T) ∘ spliceRead id x s) ⁻¹' _=_
    rw [Set.preimage_comp,eq]
  have constantPathCondition : (fun _ : Icc a T => x)∈atom J v ↔ stays x l := by
    change (fun _ : ℝ=>x) ∈ ray (Icc a T) ⁻¹' atom J v ↔ _
    rw [eq]
    rfl
  rw [Measure.map_apply ((ray_meas _).comp
    (observeReg_meas id)) (atom_meas ..),eq1,pinAt_frames C P law _ _ px l ord lo,
    add_apply,branches_value C P a T x (atom_meas
      ..),smul_apply,smul_eq_mul,Measure.dirac_apply' _ (atom_meas ..)]
  have eqFl : flux C a a T x (fun s j=>pinAt C P s j ((fun f=>ray (Icc a T)
    (spliceRead id x s f)) ⁻¹' atom J v)) =
      flux C a a T x (fun s j=>afterExit C x s j l) := by
    unfold flux
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    by_cases pj : 0<C.π j
    · rw [eq2,pinAt_cut_frames C P law x s j pj l ord]
    · have zr := rate_closed C ⟨x,px⟩ pj
      change C.rate x j=0 at zr
      simp [race,zr]
  rw [eqFl]
  have h:=frames_first_split C x a T a l at' ord lo hi
  simp only [sub_self,mul_zero,Real.exp_zero,one_mul] at h
  rw [h]
  by_cases ok : stays x l
  · simp [ok,Set.indicator_of_mem (constantPathCondition.mpr ok)]
  · simp [ok,Set.indicator_of_notMem (mt constantPathCondition.mp ok)]

open Classical in
/-- Future-ray distribution of the path pinned at the specified initial state. -/
def postPin (x : X) : Measure (PositiveRay X) :=
  (rawPin C P x).map wholeMovie

open Classical in
/-- Mass of a clipped-window event under the path law pinned at `e`. -/
def clippedMass (L : ℝ) (e : X) (B : Set (Icc 0 L → X)) :=
  rawPin C P e (movie L ⁻¹' B)

open Classical in
include law in
theorem pinAt_future_test {T h L s : ℝ} (ss : s ∈ Ioo 0 T) (room : h + L < T) {x j e : X}
    (_pj : 0 < C.π j) (ne : j ≠ x) {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)}
    (mB : MeasurableSet B) :
    pinAt C P s j ((fun f => spliceMovie T x s f) ⁻¹' futureTest T h L x e E B) =
      if s ∈ E ∩ Ioo 0 h ∧ j = e then clippedMass C P L e B else 0 := by
  have mS : MeasurableSet ((fun f => spliceMovie T x s f) ⁻¹' futureTest T h L x e E B) :=
    (futureTest_meas T h L x e mE mB).preimage
      ((ray_meas _).comp
        ((spliceRead_meas id x).comp (measurable_const.prodMk measurable_id)))
  by_cases hit : s ∈ E ∩ Ioo 0 h ∧ j = e
  · rw [ite_eq_left hit]
    obtain rfl := hit.2
    let A := movie L ⁻¹' B
    have mA : MeasurableSet A := mB.preimage ((ray_meas _).comp (observeReg_meas _))
    rw [pinAt_agree C P s j mS (mA.preimage (timeShift_meas s))
        (fun f pin => by
          have h := futureTest_splice (e := j) ss room ne f pin E B
          exact h.trans (and_iff_right hit)),
      ← Measure.map_apply (timeShift_meas s) mA, pinAt_shift C P law]
    rfl
  · rw [ite_eq_right hit,
      pinAt_agree C P s j mS MeasurableSet.empty
        (fun f pin => by
          simp only [mem_preimage, mem_empty_iff_false]
          exact
            (futureTest_splice ss room ne f pin E B).trans
              (iff_false_intro (fun z => hit z.1)))]
    exact measure_empty

open Classical in
include law in
theorem raw_future_flux {T h L : ℝ} (hT : 0 < T) (room : h + L < T) (hL : 0 ≤ L) (x e : X)
    (px : 0 < C.π x) {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)}
    (mB : MeasurableSet B) :
    (rawPin C P x).map (movie T) (futureTest T h L x e E B) =
      (∫⁻ s in E ∩ Ioo 0 h, ENNReal.ofReal (race C x e s)) * clippedMass C P L e B := by
  let H := futureTest T h L x e E B
  have mH : MeasurableSet H := futureTest_meas T h L x e mE mB
  let A := E ∩ Ioo 0 h
  have mA : MeasurableSet A := mE.inter measurableSet_Ioo
  have sub : A ⊆ Ioo 0 T := fun s hs => ⟨hs.2.1, by linarith [hs.2.2]⟩
  have v :=
    congrArg (fun M : Measure (Icc 0 T → X) => M H) (actual_raw_ray C P law 0 T hT.le x px)
  change
    (rawPin C P x).map (movie T) H =
      (ENNReal.ofReal (Real.exp (-exitRate C x * (T - 0))) •
            Measure.dirac (fun _ : Icc 0 T => x) +
          ∑ j, branch C P 0 T x j)
        H at v
  rw [add_apply, smul_apply, Measure.dirac_apply' _ mH,
    Set.indicator_of_notMem (constant_not_futureTest T h L x e E B), smul_zero, zero_add,
    branches_value C P 0 T x mH] at v
  change (rawPin C P x).map (movie T) H = _
  rw [v, flux, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [sub_zero]
  have val (s : ℝ) (ss : s ∈ Ioo 0 T) :
    (∑ j,
        ENNReal.ofReal (race C x j s) *
          pinAt C P s j ((fun f => spliceMovie T x s f) ⁻¹' H)) =
      A.indicator (fun t => ENNReal.ofReal (race C x e t) * clippedMass C P L e B) s := by
    rw [Finset.sum_eq_single e]
    · by_cases pe : 0 < C.π e
      · by_cases neq : e = x
        · subst e
          by_cases se : s ∈ A
          · rw [Set.indicator_of_mem se]; simp [race, C.diagonal]
          · rw [Set.indicator_of_notMem se]; simp [race, C.diagonal]
        · rw [pinAt_future_test C P law ss room pe neq mE mB]
          by_cases se : s ∈ A
          · rw [Set.indicator_of_mem se,
              ite_eq_left (show s ∈ E ∩ Ioo 0 h ∧ e = e from ⟨se, rfl⟩)]
          · rw [Set.indicator_of_notMem se,
              ite_eq_right (show ¬(s ∈ E ∩ Ioo 0 h ∧ e = e) from fun z => se z.1), mul_zero]
      · have zr := rate_closed C ⟨x, px⟩ pe
        change C.rate x e = 0 at zr
        simp [race, zr]
    · intro j _ ne
      by_cases pj : 0 < C.π j
      · by_cases jx : j = x
        · subst j
          simp [race, C.diagonal]
        · rw [pinAt_future_test C P law ss room pj jx mE mB]
          simp [ne]
      · have zr := rate_closed C ⟨x, px⟩ pj
        change C.rate x j = 0 at zr
        simp [race, zr]
    · simp
  change
    (∫⁻ s in Ioo 0 T,
        ∑ j,
          ENNReal.ofReal (race C x j s) *
            pinAt C P s j ((fun f => spliceMovie T x s f) ⁻¹' H)) =
      _
  calc
    _ =
        (∫⁻ s in Ioo 0 T,
          A.indicator (fun t => ENNReal.ofReal (race C x e t) * clippedMass C P L e B) s) := by
      apply lintegral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun s ss => val s ss)
    _ = _ := by
      rw [lintegral_indicator mA, Measure.restrict_restrict mA, inter_eq_left.mpr sub,
        lintegral_mul_const _ (race_cont C x e).measurable.ennreal_ofReal]

open Classical in
include law in
theorem raw_first_window (x e : X) (px : 0 < C.π x) (h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L)
    {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    rawPin C P x (firstFuture h L x e E B)=
      (∫⁻ s in E∩Ioo 0 h,ENNReal.ofReal (race C x e s))*clippedMass C P L e B := by
  let T := h+L+1
  have hT : 0<T := by dsimp [T];linarith
  have room : h+L<T := by dsimp [T];linarith
  have v := raw_future_flux C P law hT room hL x e px mE mB
  have mtest := futureTest_meas T h L x e mE mB
  rw [Measure.map_apply (movie_meas T) mtest] at v
  change pinAt C P 0 x _=_
  rw [pinAt_agree C P 0 x (firstFuture_meas h L hh hL x e mE mB)
    (mtest.preimage (movie_meas T)) (fun f pin=>by
      rw [movie_future_literal f hT hL room x e E B]
      exact and_iff_left pin)]
  exact v

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem zero_exit_no_crossing (x : X) (px : 0 < C.π x) (zero : exitRate C x = 0) :
    ∀ᵐ f ∂rawPin C P x, ∀ t≥0, f.val t=x := by
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x px
  have all (n : ℕ) : ∀ᵐ f ∂rawPin C P x, f∈holdThrough ((n:ℝ)+1) x := by
    have n0 : 0<(n:ℝ)+1 := by positivity
    apply (mem_ae_iff_prob_eq_one (holdThrough_meas n0 x)).mpr
    have h := actual_initial_hold_survival C P law x px n0
    change rawPin C P x (holdThrough ((n:ℝ)+1) x)=ENNReal.ofReal (Real.exp
      (-exitRate C x*((n:ℝ)+1))) at h
    simpa [zero] using h
  filter_upwards [ae_all_iff.mpr all,rawPin_start C P x] with f fH f0
  intro t h
  rcases h.eq_or_lt with eq|ht
  · simpa [←eq] using f0
  · obtain ⟨n,hn⟩:=exists_nat_gt t
    exact fH n t ⟨ht,by linarith⟩

open Classical in
/-- Residual future after restricting the first-jump record to the specified destination and
waiting window. -/
def postWindow (x e : X) (h : ℝ) (E : Set ℝ) : Measure (PositiveRay X) :=
  ((postPin C P x).restrict (U12B184.waitWindow x e h E)).map (fun m=>(U12B184.firstRec x m).2.2)

open Classical in
omit [IsProbabilityMeasure P] in
theorem postWindow_apply (x e : X) (h : ℝ) (E : Set ℝ)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    postWindow C P x e h E B =
      postPin C P x (U12B184.firstRec x ⁻¹' ((E∩Ioo 0 h) ×ˢ ({e} ×ˢ B))) := by
  have f := (U12B184.firstRec_meas x).snd.snd
  rw [postWindow,Measure.map_apply f mB,Measure.restrict_apply (mB.preimage f)]
  congr 1
  ext m
  change ((U12B184.firstRec x m).2.2∈B ∧ ((U12B184.firstRec x m).1∈E∩Ioo 0 h ∧
    (U12B184.firstRec x m).2.1=e)) ↔
    (U12B184.firstRec x m).1∈E∩Ioo 0 h ∧ (U12B184.firstRec x m).2.1=e ∧ (U12B184.firstRec x m).2.2∈B
  tauto

open Classical in
include law in
/-- Literal first exit and arbitrary measurable remaining nonnegative ray,
with the duration tested in a finite open horizon. -/
theorem exact_first_exit_window (x e : X) (px : 0 < C.π x) (h : ℝ) (hh : 0 < h)
    {E : Set ℝ} (mE : MeasurableSet E) :
    postWindow C P x e h E =
      (∫⁻ s in E∩Ioo 0 h,ENNReal.ofReal (race C x e s)) • postPin C P e := by
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x px
  let _ : IsProbabilityMeasure (postPin C P x) := by unfold postPin; infer_instance
  let _ : IsFiniteMeasure (postWindow C P x e h E) := by unfold postWindow; infer_instance
  apply atom_ext
  intro J v
  obtain ⟨L,hL,B,mB,eq⟩:=bound_atom J v
  have mb : MeasurableSet (crop L ⁻¹' B) := mB.preimage (U12B184.crop_meas L)
  rw [←eq,postWindow_apply C P x e h E mb,smul_apply,smul_eq_mul,postPin,
    Measure.map_apply wholeMovie_meas ((U12B184.firstRec_meas x) ((mE.inter measurableSet_Ioo).prod
      ((measurableSet_singleton e).prod mb)))]
  have eqP : (postPin C P e) (crop L ⁻¹' B)=clippedMass C P L e B := by
    rw [postPin,Measure.map_apply wholeMovie_meas mb,clippedMass]
    rfl
  rw [eqP,←pinAt_zero C P x,pinAt_agree C P 0 x ((U12B184.firstRec_meas x) ((mE.inter
    measurableSet_Ioo).prod
      ((measurableSet_singleton e).prod mb)) |>.preimage wholeMovie_meas)
    (firstFuture_meas h L hh hL x e mE mB) (fun f pin=>by
      change U12B184.firstRec x (wholeMovie f)∈(E∩Ioo 0 h) ×ˢ ({e} ×ˢ (crop L ⁻¹' B)) ↔ _
      rw [U12B184.firstRec_literal_window x e f pin h E]
      rfl),pinAt_zero C P x]
  exact raw_first_window C P law x e px h L hh hL mE mB

open Classical in
/-- Subprobability measure of the first holding time together with destination `e` from `x`. -/
def gap (x e : X) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t=>ENNReal.ofReal (race C x e t))

open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem gap_apply (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    gap C x e E=∫⁻ t in E∩Ioi 0,ENNReal.ofReal (race C x e t) := by
  rw [gap,withDensity_apply _ mE,Measure.restrict_restrict mE]

open Classical in
/-- Law of the first holding time, destination and remaining future of a path pinned at `x`. -/
def firstRecord (x : X) : Measure (ℝ×(X×PositiveRay X)) :=
  (postPin C P x).map (U12B184.firstRec x)

open Classical in
include law in
theorem firstRecord_window (x e : X) (px : 0 < C.π x) (h : ℝ) (hh : 0 < h) {E : Set ℝ} (mE :
    MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    firstRecord C P x ((E∩Ioo 0 h) ×ˢ ({e} ×ˢ B)) =
      gap C x e (E∩Ioo 0 h)*postPin C P e B := by
  rw [firstRecord,Measure.map_apply (U12B184.firstRec_meas x) ((mE.inter measurableSet_Ioo).prod
    ((measurableSet_singleton e).prod mB)),←postWindow_apply C P x e h E mB,
    exact_first_exit_window C P law x e px h hh mE,smul_apply,smul_eq_mul,
    gap_apply C x e (mE.inter measurableSet_Ioo),
    inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Ioi_self)]

open Classical in
include law in
/-- The joint duration, actual directed successor and actual remaining
nonnegative ray, over the whole positive time axis. Zero-rate edges
contribute zero, including arrival outside the stationary support. -/
theorem firstRecord_positive_rectangle (x e : X) (px : 0 < C.π x) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    firstRecord C P x ((E∩Ioi 0) ×ˢ ({e} ×ˢ B))=gap C x e E*postPin C P e B := by
  let D (n : ℕ) := E∩Ioo 0 (U12B184.horizon n)
  have mono : Monotone D := by
    intro i j h
    have q : (i:ℝ)≤(j:ℝ) := by exact_mod_cast h
    exact inter_subset_inter_right _ (Ioo_subset_Ioo_right (by unfold U12B184.horizon;linarith))
  have covers : (⋃ n,D n)=E∩Ioi 0 := by
    ext t
    constructor
    · intro m
      obtain ⟨n,te,th⟩:=mem_iUnion.mp m
      exact ⟨te,th.1⟩
    · rintro ⟨te,t0⟩
      obtain ⟨n,nt⟩:=exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,te,t0,by unfold U12B184.horizon;linarith⟩
  have mc : Monotone (fun n=>D n ×ˢ ({e} ×ˢ B)) := fun _ _ h=>prod_mono (mono h) Subset.rfl
  have mass : gap C x e (E∩Ioi 0)=gap C x e E := by
    rw [gap_apply C x e (mE.inter measurableSet_Ioi),gap_apply C x e mE,inter_assoc,inter_self]
  rw [←covers,iUnion_prod_const,mc.measure_iUnion]
  have eq (n : ℕ) : firstRecord C P x (D n ×ˢ ({e} ×ˢ B))=gap C x e (D n)*postPin C P e B :=
    firstRecord_window C P law x e px (U12B184.horizon n) (U12B184.horizon_pos n) mE mB
  simp_rw [eq]
  rw [←ENNReal.iSup_mul,←mono.measure_iUnion,covers,mass]

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem rawPin_of_zero (e : X) (p0 : C.π e = 0) : rawPin C P e=0 := by
  have H := raw_pin_future_mass C P law e [] (fun _=>univ) (by simp) (by simp)
  have eq : futureCoords 0 [] (fun _=> (univ:Set X)) = (univ : Set (RegularPath X)) := by
    ext f
    simp [futureCoords,futureMatch]
  rw [eq,univ_inter,p0,ENNReal.ofReal_zero,zero_mul] at H
  rw [rawPin,Measure.restrict_eq_zero.mpr H,smul_zero]

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem postPin_finite (e : X) : IsFiniteMeasure (postPin C P e) := by
  by_cases pe : 0<C.π e
  · let _ : IsProbabilityMeasure (rawPin C P e) := pin_probability C P law e pe
    unfold postPin
    infer_instance
  · rw [postPin,rawPin_of_zero C P law e (le_antisymm (not_lt.mp pe)
    (C.weight_nonneg e)),Measure.map_zero]
    infer_instance

open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem rate_zero_of_noexit (x j : X) (h : exitRate C x = 0) : C.rate x j=0 := by
  have le : C.rate x j≤exitRate C x := Finset.single_le_sum (fun j _=>C.nonneg x j) (Finset.mem_univ
    j)
  rw [h] at le
  exact le.antisymm (C.nonneg x j)

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem total_gap (x e : X) (positive : 0 < exitRate C x) :
    gap C x e univ=ENNReal.ofReal (C.rate x e/exitRate C x) := by
  have p : -exitRate C x<0 := neg_neg_of_pos positive
  have gi : IntegrableOn (race C x e) (Ioi 0) := (integrableOn_exp_mul_Ioi p 0).mul_const _
  rw [gap_apply C x e MeasurableSet.univ,univ_inter,←ofReal_integral_eq_lintegral_ofReal gi
    (ae_of_all _ (fun t=>race_nn C x e t))]
  unfold race
  rw [integral_mul_const,integral_exp_mul_Ioi (a:=-exitRate C x) p 0]
  simp [div_eq_mul_inv,mul_comm]

open Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gap_finite (x e : X) : IsFiniteMeasure (gap C x e) := by
  constructor
  by_cases positive : 0<exitRate C x
  · rw [total_gap C x e positive]
    exact ENNReal.ofReal_lt_top
  · have nn : 0≤exitRate C x := Finset.sum_nonneg (fun j _=>C.nonneg x j)
    rw [gap_apply C x e MeasurableSet.univ]
    simp [race,rate_zero_of_noexit C x e (le_antisymm (not_lt.mp positive) nn)]

open Classical in
/-- Mixture over first destinations of their gap law times their pinned post-jump future law. -/
def firstKernel (x : X) : Measure (ℝ×(X×PositiveRay X)) :=
  ∑ e,(gap C x e).prod ((postPin C P e).map (Prod.mk e))

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem firstKernel_rect (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    firstKernel C P x (E ×ˢ ({e} ×ˢ B))=gap C x e E*postPin C P e B := by
  have one (j : X) : ((gap C x j).prod ((postPin C P j).map (Prod.mk j)))
      (E ×ˢ ({e} ×ˢ B))=if j=e then gap C x j E*postPin C P j B else 0 := by
    let _ : IsFiniteMeasure (postPin C P j) := postPin_finite C P law j
    rw [Measure.prod_prod,Measure.map_apply measurable_prodMk_left
      ((measurableSet_singleton e).prod mB)]
    by_cases ne : j=e
    · rw [ite_eq_left ne,show Prod.mk j ⁻¹' ({e}×ˢ B)=B by ext f;simp [ne]]
    · rw [ite_eq_right ne,show Prod.mk j ⁻¹' ({e}×ˢ B)=∅ by ext f;simp [ne],measure_empty,mul_zero]
  rw [firstKernel,←Measure.sum_fintype,Measure.sum_apply _ (mE.prod
    ((measurableSet_singleton e).prod mB)),
    tsum_fintype]
  simp [one]

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem firstKernel_total (x : X) (px : 0 < C.π x) (positive : 0 < exitRate C x) :
    firstKernel C P x univ=1 := by
  rw [firstKernel,←Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  have h (e : X) : ((gap C x e).prod ((postPin C P e).map (Prod.mk e))) univ=gap C x e univ := by
    let _ : IsFiniteMeasure (postPin C P e) := postPin_finite C P law e
    rw [←univ_prod_univ,Measure.prod_prod,Measure.map_apply measurable_prodMk_left
      MeasurableSet.univ,preimage_univ]
    by_cases pe : 0<C.π e
    · let _ : IsProbabilityMeasure (rawPin C P e) := pin_probability C P law e pe
      have one : postPin C P e univ=1 := by
        rw [postPin,Measure.map_apply wholeMovie_meas MeasurableSet.univ,preimage_univ,measure_univ]
      rw [one,mul_one]
    · have zr := rate_closed C ⟨x,px⟩ pe
      change C.rate x e=0 at zr
      rw [total_gap C x e positive,zr,zero_div,ENNReal.ofReal_zero,zero_mul]
  simp_rw [h,total_gap C _ _ positive]
  rw [←ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (f:=fun e=>C.rate x e/exitRate C x)
    (fun e _=>div_nonneg (C.nonneg x e) positive.le),
    ←Finset.sum_div,show (∑ e,C.rate x
      e)=exitRate C x from rfl,div_self positive.ne',ENNReal.ofReal_one]

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem firstRecord_probability (x : X) (px : 0 < C.π x) : IsProbabilityMeasure
    (firstRecord C P x) := by
  let _ : IsProbabilityMeasure (rawPin C P x) := pin_probability C P law x px
  unfold firstRecord postPin
  infer_instance

open Classical in
include law in
/-- Complete joint strong first-exit law on the actual pinned movie.
There is no missing no-crossing atom when the physical exit rate is positive. -/
theorem actual_first_exit_kernel (x : X) (px : 0 < C.π x) (positive : 0 < exitRate C x) :
    firstRecord C P x=firstKernel C P x := by
  let _ : IsProbabilityMeasure (firstRecord C P x) := firstRecord_probability C P law x px
  let S : Set (ℝ×(X×PositiveRay X)) := Prod.fst ⁻¹' Ioi 0
  let _ (e : X) : IsFiniteMeasure (gap C x e) := gap_finite C x e
  let _ (e : X) : IsFiniteMeasure (postPin C P e) := postPin_finite C P law e
  let _ : IsProbabilityMeasure (firstKernel C P x) := ⟨firstKernel_total C P law x px positive⟩
  have rest : (firstRecord C P x).restrict S=firstKernel C P x := by
    apply Measure.ext_prod₃
    intro E L B mE mL mB
    let A (e : L) := E ×ˢ ({(e:X)} ×ˢ B)
    have ex : E ×ˢ (L ×ˢ B)=⋃ e : L,A e := by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.mpr ⟨⟨p.2.1,hp.2.1⟩,hp.1,mem_singleton _,hp.2.2⟩
      · intro hp
        obtain ⟨e,he⟩:=mem_iUnion.mp hp
        exact ⟨he.1,(mem_singleton_iff.mp he.2.1).symm ▸ e.property,he.2.2⟩
    have dis : Pairwise (fun e j=>Disjoint (A e)
      (A j)) := fun e j ne=>disjoint_left.mpr (fun p he hj=>
      ne (Subtype.ext ((mem_singleton_iff.mp he.2.1).symm.trans (mem_singleton_iff.mp hj.2.1))))
    have mA (e : L) : MeasurableSet (A e) := mE.prod ((measurableSet_singleton _).prod mB)
    rw [ex,measure_iUnion dis mA,measure_iUnion dis mA]
    apply tsum_congr
    intro e
    rw [Measure.restrict_apply (mA e),show A e∩S=(E∩Ioi 0) ×ˢ ({(e:X)} ×ˢ B) by
      ext z; simp only [A,S,mem_inter_iff,mem_prod,mem_preimage];tauto,
      firstRecord_positive_rectangle C P law x (e:X) px mE mB,
          firstKernel_rect C P law x (e:X) mE mB]
  have eq := Measure.eq_of_le_of_measure_univ_eq
    (Measure.restrict_le_self (μ:=firstRecord C P x)
      (s:=S)) (by rw [rest,measure_univ,measure_univ])
  exact eq.symm.trans rest

open Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem arrival_live (a x : X) (into : 0 < C.π a * C.rate a x) : 0<exitRate C x := by
  have i : C.π a*C.rate a x≤∑ j,C.π j*C.rate j x :=
    Finset.single_le_sum (fun j _=>mul_nonneg (C.weight_nonneg j)
      (C.nonneg j x)) (Finset.mem_univ a)
  have h : 0<C.π x*exitRate C x := by
    change 0<C.π x*(∑ j,C.rate x j)
    rw [Finset.mul_sum,C.stationary]
    exact into.trans_le i
  exact pos_of_mul_pos_right h (C.weight_nonneg x)

open Classical in
include law in
/-- Direct next-exit disintegration of an actual count-Palm entrance.
All observations are on true paths and the positive entrance forces
a live stationary destination. -/
theorem count_palm_first_kernel (a x : X) (into : 0 < C.π a * C.rate a x) :
    (rayIntensity C P law a x).map (U12B184.firstRec x ∘ extendZero x) =
      ENNReal.ofReal (C.π a*C.rate a x) • firstKernel C P x := by
  rw [genuine_stopped_readout C P law a x (U12B184.firstRec x) (U12B184.firstRec_meas x) into]
  congr 1
  rw [←actual_first_exit_kernel C P law x (dest_positive C a x into) (arrival_live C a x into),
      firstRecord,postPin,Measure.map_map (U12B184.firstRec_meas x) wholeMovie_meas]

open Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem count_palm_first_zero (a x : X) (h : C.π a * C.rate a x = 0) :
    (rayIntensity C P law a x).map (U12B184.firstRec x ∘ extendZero x)=0 :=
  zero_flux_stopped_readout C P law a x (U12B184.firstRec x) h

end C195.RawFirst
