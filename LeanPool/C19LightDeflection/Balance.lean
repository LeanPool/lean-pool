/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.FirstTurn

/-! # C19 light deflection · Balance -/

@[expose] public section

/-! ## Margin -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Positive amount of sideways first variation that later samples need
to cancel before they can reverse the sign. -/
def margin (a : Launch) (j : CubicSite) := -(unitScale a * lateralRate j)
/-- Sum of the sample derivatives after the two initial updates. -/
def later (T : ℝ → ℕ → ℝ) :=
  ∑' n : ℕ, deriv (fun s => sample T s (n+2)) 0

theorem marginPos (a : Launch) {j : CubicSite} (hj : 2 ≤ lateral j) : 0 < margin a j :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (unitPos a) (inwardRate hj))

/-- Symmetric experiment with the screen and cut determined by the chosen tip. -/
def trial (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (symm : reflected (lateral j) A = A) :
    Experiment := ⟨a,e,A,depth j,screen j,lateral j,mirrorScreen j,symm⟩

private theorem splitLate {T : ℝ → ℕ → ℝ} (zero : ∀ s, T s 0 = 0)
    (smooth : ∀ n, DifferentiableAt ℝ (fun s => T s n) 0)
    (hs : Summable (fun n => deriv (fun s => sample T s n) 0)) :
    sensitivitySum T = deriv (fun s => T s 2) 0 + later T := by
  have h (n : ℕ) : deriv (fun s => sample T s n) 0 =
      deriv (fun s => T s (n+1)) 0 - deriv (fun s => T s n) 0 :=
    ((smooth (n+1)).hasDerivAt.sub (smooth n).hasDerivAt).deriv
  unfold sensitivitySum
  rw [← hs.sum_add_tsum_nat_add 2]
  have eq : (∑ n ∈ Finset.range 2, deriv (fun s => sample T s n) 0) =
      deriv (fun s => T s 2) 0 := by
    simp_rw [h]
    rw [Finset.sum_range_sub (fun n => deriv (fun s => T s n) 0)]
    simp only [zero,deriv_const,sub_zero]
  rw [eq]
  rfl

theorem lateCriterion (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j)
    (symm : reflected (lateral j) A = A) {B C : ℕ → ℝ}
    (hb : Tail (recordAt (trial a e A j symm) 0 sideways) B)
    (hc : Tail (recordAt (trial a e A j symm) 0 forward) C)
    (pos : 0 < collected (recordAt (trial a e A j symm) 0 forward) 0) :
    let x := trial a e A j symm
    let T := recordAt x 0 sideways
    0 < margin a j ∧
    (deriv (ratio x 0) 0 < 0 ↔ later T < margin a j) ∧
    |later T| ≤ ∑' n, B (n+2) := by
  intro x T
  have z (s : ℝ) : T s 0 = 0 := by simp [T,recordAt,contrast,window]
  have f (n) : DifferentiableAt ℝ (fun s => T s n) 0 :=
    contrastSmooth x.a x.e x.A x.c x.D n 0 sideways
  have eq := splitLate z f (longWindow x 0 sideways hb).2.2
  have d : deriv (fun s => T s 2) 0 = unitScale a * lateralRate j := (sideDerivative a e h hj).deriv
  refine ⟨marginPos a hj,?_,?_⟩
  · apply (completeResponse x 0 hb hc pos).2.trans
    change sensitivitySum T < 0 ↔ _
    rw [eq,d,margin]
    constructor <;> intro hh <;> linarith
  · have b : |sensitivitySum T - deriv (fun s => T s 2) 0| ≤ ∑' n, B (n+2) :=
      remainingBound x 0 2 hb
    rwa [eq,add_sub_cancel_left] at b

end LightDeflection.Dynamic

end

/-! ## Carry -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Direct chi work belonging to the time pair (n,n+1).
The centered displacement uses this half twice, on successive ticks. -/
def halfLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (dotR ((q n).chi (nb i d) 0) ((q (n+1)).chi i 0) -
                 dotR ((q n).chi i 0) ((q (n+1)).chi (nb i d) 0)) / 2

/-- Scalar transfer coefficient built from both time-two matter overlaps. -/
def carryCore (i m h : CubicSite) (s : ℝ) :=
  2 + (overlap i m s + overlap i h s)/361
/-- Linear coefficient of that transfer at zero source strength. -/
def carrySlope (i m h : CubicSite) :=
  ((P1 i+P1 m)/2 + (P1 i+P1 h)/2)/361
/-- Transfer coefficient along one path from the leading site. -/
def through (j : CubicSite) (d : C19Neighbor) :=
  carryCore (endSite j d) (lead j) (nb j d)
/-- Source derivative coefficient for the given path. -/
def throughSlope (j : CubicSite) (d : C19Neighbor) :=
  carrySlope (endSite j d) (lead j) (nb j d)

theorem throughDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (through j d) (throughSlope j d) 0 := by
  have k : -1 ≤ skew d := (show ∀ t, rise t = 1 → -1 ≤ skew t by decide) d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  have a := n (endSite j d) (by rw [endSite,lateralStep,leadSide]; omega)
  have b := n (lead j) (by rw [leadSide]; omega)
  have c := n (nb j d) (by rw [lateralStep]; omega)
  exact (((overlapRate _ _ a b).add (overlapRate _ _ a c)).div_const 361).const_add 2

theorem throughOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < through j d s ∧ through j d s < through j (flipDir d) s := by
  have z (v) : through j v 0 = 2+(bath+bath)/361 := by
    simp only [through,carryCore,overlapZero]
  have p : 0 < 2+(bath+bath)/361 := by have := background_interior.1; positivity
  refine compareRight (throughDerivative hj hd) (throughDerivative hj ((flipFacts d).1.trans hd))
    (z d) (z _) p ?_
  have pos : 0 < 2*χref*Stage2.slope := by norm_num [Stage2.slope,w]
  have one := mul_lt_mul_of_pos_left (pairOrder j _ rfl (by omega) ho) pos
  have two := mul_lt_mul_of_pos_left (pairOrder (lead j) _ (leadSide j) (by omega) ho) pos
  unfold throughSlope carrySlope P1 endSite
  linarith only [one,two]

private theorem linkValue (w : ℝ) (A p u v : ℂ) :
    w * dotR A (gain*((w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v))/2 =
      factor w A * (2 + (dotR p u + dotR p v)/361) := by
  rw [show (w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v = (A*1)*((w:ℂ)*(yc p u+yc p v)) by ring]
  simp only [mul_one]
  have r (z : ℂ) : dotR A (gain*(A*z)) = (2/361)*Complex.normSq A*dotR 1 z := by
    simpa only [mul_one] using scaleDot A 1 z
  rw [r]
  simp [dotR,Complex.mul_re,Complex.mul_im,yc,factor,div_eq_mul_inv]
  ring

theorem firstCarry {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}
    (t : Starting q j s u) (hb : Bath (history s)) (hd : rise d = 1) :
    halfLink q 2 (endSite j d) (c19Reverse d) = factor (c19Weight d) (gain*u)*through j d s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have old := toAxial (t.now i (by unfold i; rw [endDepth j hd]; omega)) (hb.axis 1 i)
  have m : nb i (c19Reverse d) = lead j := reverseSite _ _
  have am : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight, LeanDirac.c19Weight]
  change halfLink q 2 i (c19Reverse d) = _
  rw [halfLink,weightBack,m,am,now.1,show ∀ z, dotR 0 z = 0 by simp [dotR],sub_zero]
  have eq : (q (2+1)).chi i 0 = dc q 1 i 0 := by rw [dc,old.1,sub_zero]
  rw [eq,(twoKicks t hb hd).1]
  exact linkValue _ _ _ _ _

end LightDeflection.Dynamic

end

/-! ## Echo -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Projected half-link correction at one site. -/
def halfRead (q : History) (n : ℕ) (i : CubicSite) (v : C19Neighbor → ℝ) :=
  ∑ d, v d * halfLink q n i d
/-- Half-link correction summed over the detector. -/
def halfScreen (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  ∑ i ∈ D, halfRead q n i v

theorem echoSite {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) (hd : rise d = 1) :
    halfRead q 2 (endSite j d) sideways =
      (skew d:ℝ) * (factor (c19Weight d) (gain*u)*through j d s) := by
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 _)
  rw [halfRead,Finset.sum_eq_single (c19Reverse d)]
  · have l : sideways (c19Reverse d) = (skew d:ℝ) := by
      unfold sideways skew; rw [c19_reverse_coord,c19_reverse_coord]; push_cast; ring
    rw [l,firstCarry t hb hd]
  · intro v _ hv
    by_cases ht : v = 14
    · rw [ht,show sideways 14 = 0 by norm_num [sideways,c19Coord, LeanDirac.c19Coord],zero_mul]
    rw [halfLink,others t hd v hv ht,now.1]
    simp [dotR]
  · simp

private theorem combineEcho {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) (lit : gain * u ≠ 0)
    (hs : ∀ d ∈ outerThree, 0 < through j d s ∧ through j d s < through j (flipDir d) s) :
    halfScreen q (screen j) sideways 2 < 0 := by
  rw [halfScreen,screen,Finset.sum_image (endInjective j).injOn,pairSix]
  apply Finset.sum_neg
  · intro d hd
    obtain ⟨r,k⟩ := outerFacts hd
    rw [echoSite t hb r,echoSite t hb ((flipFacts d).1.trans r),(flipFacts d).2.1,k,keepWeight]
    push_cast
    have w : 0 < c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
    have f : 0 < factor (c19Weight d) (gain*u) := by
      unfold factor
      have pos := Complex.normSq_pos.mpr lit
      positivity
    linarith only [mul_lt_mul_of_pos_left (hs d hd).2 f]
  · exact ⟨2,by decide⟩

theorem echoSign (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, halfScreen (runHead a e A j s) (screen j) sideways 2 < 0 := by
  have p : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      0 < through j d s ∧ through j d s < through j (flipDir d) s := by
    rw [Filter.eventually_all_finset]
    exact fun d hd => throughOrder hj (outerFacts hd).1 (outerFacts hd).2
  filter_upwards [p,environment.filter_mono nhdsWithin_le_nhds] with s hs hb
  exact combineEcho (q:=packet a e A (depth j) s) (j:=j) (s:=s) (u:=(beam a e 1).chi j 0)
      (initial a e h s) hb.1 (litHead a e j) hs

end LightDeflection.Dynamic

end

/-! ## Flow -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Work from the area W alone. All fields still solve the same coupled update. -/
def mixedFeed (q : History) (n : ℕ) (i j : CubicSite) :=
  dotR (-adj ((q (n+1)).psi i) (W (q (n+1)) j) 0 / 361) (dc q n i 0) +
  dotR (pullP (q (n+1)) i j 0) (dp q n i 0)

/-- Antisymmetric part of the mixed work on a weighted link. -/
def mixedLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (mixedFeed q n i (nb i d) - mixedFeed q n (nb i d) i) / 2

/-- Sum a directed link quantity over a detector after applying the axis weights. -/
def project (J : CubicSite → C19Neighbor → ℝ) (D : Patch) (v : C19Neighbor → ℝ) :=
  ∑ i ∈ D, ∑ d, v d * J i d

/-- Projected mixed work on the detector at a single update. -/
def coupledAt (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (mixedLink q n) D v

/-- Mixed contribution and shifted half-link term remaining after the early signal. -/
def outstanding (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  coupledAt q D v (n+2) + 2 * halfScreen q D v (n+3)

theorem splitLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current q n 0 i d = halfLink q n i d + halfLink q (n+1) i d + mixedLink q n i d := by
  have split (i j) : feed q n 0 i j = mixedFeed q n i j +
      dotR ((q (n+1)).chi j 0) ((q (n+2)).chi i 0) -
      dotR ((q (n+1)).chi j 0) ((q n).chi i 0) := by
    simp only [feed,mixedFeed,pullC,neg_div,dc,dotR,star_sub,sub_mul,mul_sub,
      neg_mul,Complex.sub_re,Complex.neg_re]
    ring
  have sym (a b) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  rw [current,split,split,halfLink,halfLink,mixedLink,sym ((q n).chi (nb i d) 0),
    sym ((q n).chi i 0)]
  ring

theorem splitStep (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    window q D (n+1) 0 v = window q D n 0 v +
      (halfScreen q D v n + halfScreen q D v (n+1) + coupledAt q D v n) := by
  simp only [window,Finset.sum_range_succ,reading,splitLink,mul_add,Finset.sum_add_distrib,
    halfScreen,halfRead,coupledAt,project]
  ac_rfl

theorem throughWindow (q : History) (D : Patch) (v : C19Neighbor → ℝ) (N : ℕ) :
    window q D (N+2) 0 v = window q D 2 0 v + halfScreen q D v 2 +
      (∑ n ∈ Finset.range N, outstanding q D v n) - halfScreen q D v (N+2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show n.succ+2 = n+2+1 by omega,splitStep q D v (n+2),Finset.sum_range_succ,
      outstanding,show n+3 = n+2+1 by rfl,ih]
    ring

end LightDeflection.Dynamic

end

/-! ## Field Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local square costs. Neither signs nor source derivatives enter. -/
def pairCost (a b : ℂ) := (Complex.normSq a + Complex.normSq b)/2
theorem pairCostBound (a b : ℂ) : |dotR a b| ≤ pairCost a b := by
  simp only [abs_le,pairCost,dotR,Complex.mul_re,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.normSq_apply]
  constructor
  · nlinarith [sq_nonneg (a.re+b.re),sq_nonneg (a.im+b.im)]
  · nlinarith [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]

/-- Quadratic cost of a regulator pair on consecutive layers. -/
def fieldCost (q : History) (n : ℕ) (i j : CubicSite) :=
  pairCost ((q n).chi j 0) ((q (n+1)).chi i 0)
/-- Quadratic cost of the coupling forces and displacements on one directed link. -/
def forceCost (q : History) (n : ℕ) (i j : CubicSite) :=
  pairCost (-adj ((q (n+1)).psi i) (W (q (n+1)) j) 0 / 361) (dc q n i 0) +
  pairCost (pullP (q (n+1)) i j 0) (dp q n i 0)

/-- Weighted mean of the costs in the two orientations of a bond. -/
def bondCost (f : CubicSite → CubicSite → ℝ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (f i (nb i d) + f (nb i d) i) / 2

private theorem twoCosts {x y p r : ℝ} (d : C19Neighbor) (a : |x| ≤ p) (b : |y| ≤ r) :
    |c19Weight d * (x-y)/2| ≤ c19Weight d*(p+r)/2 := by
  have w : 0 ≤ c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
  rw [abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_sub x y).trans (add_le_add a b)) w) (by norm_num)

theorem directBound (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |halfLink q n i d| ≤ bondCost (fieldCost q n) i d :=
  twoCosts d (pairCostBound _ _) (pairCostBound _ _)

theorem mixedBound (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |mixedLink q n i d| ≤ bondCost (forceCost q n) i d := by
  have h (x y) : |mixedFeed q n x y| ≤ forceCost q n x y :=
    (abs_add_le _ _).trans (add_le_add (pairCostBound _ _) (pairCostBound _ _))
  exact twoCosts d (h _ _) (h _ _)

theorem projectionBound (D : Patch) (v : C19Neighbor → ℝ)
    {J K : CubicSite → C19Neighbor → ℝ} (h : ∀ i d, |J i d| ≤ K i d) :
    |project J D v| ≤ project K D (fun d => |v d|) := by
  unfold project
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i d) (abs_nonneg _)

/-- Nonnegative bound combining projected force and field costs. -/
def squareCost (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (forceCost q (n+2))) D (fun d => |v d|) +
    2 * project (bondCost (fieldCost q (n+3))) D (fun d => |v d|)

theorem costBound (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    |outstanding q D v n| ≤ squareCost q D v n ∧
    |halfScreen q D v (n+3)| ≤ squareCost q D v n := by
  have a := projectionBound D v (mixedBound q (n+2))
  have b := projectionBound D v (directBound q (n+3))
  unfold outstanding coupledAt squareCost
  change |_ + 2 * project (halfLink q (n+3)) D v| ≤ _ ∧ |project (halfLink q (n+3)) D v| ≤ _
  constructor
  · refine (abs_add_le _ _).trans (add_le_add a ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  · linarith only [b,(abs_nonneg _).trans a,abs_nonneg (project (halfLink q (n+3)) D v)]

end LightDeflection.Dynamic

end

/-! ## Pass -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The initial record plus the already determined part of tick 2. -/
def carried (q : History) (D : Patch) (v : C19Neighbor → ℝ) :=
  window q D 2 0 v + halfScreen q D v 2

/-- The cumulative component-zero detector reading converges to the specified value. -/
def passed (q : History) (D : Patch) (v : C19Neighbor → ℝ) (z : ℝ) :=
  Tendsto (fun N => window q D N 0 v) atTop (𝓝 z)

theorem passageIff (q : History) (D : Patch) (v : C19Neighbor → ℝ) (z : ℝ)
    (gone : Tendsto (halfScreen q D v) atTop (𝓝 0)) :
    passed q D v z ↔ Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D v n)
      atTop (𝓝 (z - carried q D v)) := by
  have zero := (tendsto_add_atTop_iff_nat 2).mpr gone
  rw [passed,← tendsto_add_atTop_iff_nat 2]
  constructor
  · intro h
    have p := (h.add zero).sub_const (carried q D v)
    rw [add_zero] at p
    apply p.congr
    intro n
    rw [throughWindow q D v n,carried]
    ring
  · intro h
    have p := (h.const_add (carried q D v)).sub zero
    rw [sub_zero,add_sub_cancel] at p
    exact p.congr fun n => (throughWindow _ _ _ _).symm

theorem signedPassage (q : History) (D : Patch) (v : C19Neighbor → ℝ)
    (gone : Tendsto (halfScreen q D v) atTop (𝓝 0))
    (h : Summable (outstanding q D v)) :
    passed q D v (carried q D v + ∑' n, outstanding q D v n) := by
  rw [passageIff q D v _ gone,add_sub_cancel_left]
  exact h.hasSum.tendsto_sum_nat

theorem cleared (q : History) (D : Patch) (T S : ℝ)
    (ht : passed q D sideways T) (hs : passed q D forward S) (hp : 0 < S) (hn : T < 0) :
    Tendsto (fun N => window q D N 0 sideways / window q D N 0 forward) atTop (𝓝 (T/S)) ∧
    T/S < 0 ∧ ∀ᶠ N in atTop, 0 < window q D N 0 forward ∧ window q D N 0 sideways < 0 := by
  unfold passed at ht hs
  exact ⟨ht.div hs hp.ne',div_neg_of_neg_of_pos hn hp,
    (hs.eventually (lt_mem_nhds hp)).and (ht.eventually (gt_mem_nhds hn))⟩

private theorem earlyBoost (q : History) (D : Patch)
    (a : window q D 2 0 sideways < 0) (b : halfScreen q D sideways 2 < 0) :
    carried q D sideways < window q D 2 0 sideways ∧
    0 < -window q D 2 0 sideways ∧ -window q D 2 0 sideways < -carried q D sideways := by
  unfold carried
  exact ⟨by linarith,by linarith,by linarith⟩

theorem largerMargin (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
    0 < -monitor a e A j sideways s ∧
    -monitor a e A j sideways s < -carried (runHead a e A j s) (screen j) sideways := by
  filter_upwards [(inward a e h hj).2.2,echoSign a e h hj] with s ht he
  have r := ht.2.1
  rw [monitor,transverseOnly] at r ⊢
  exact (earlyBoost _ _ r he).2

end LightDeflection.Dynamic

end

/-! ## Certificate -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- At fixed source strength. No interchange of derivative and infinite time. -/
def integrated (q : History) (D : Patch) (v : C19Neighbor → ℝ) :=
  carried q D v + ∑' n, outstanding q D v n

/-- Cumulative reading with the terminal half-link term restored. -/
def partialRecord (q : History) (D : Patch) (v : C19Neighbor → ℝ) (N : ℕ) :=
  window q D (N+2) 0 v + halfScreen q D v (N+2)

theorem energyEstimate {q : History} {D : Patch} {v : C19Neighbor → ℝ}
    (h : Summable (squareCost q D v)) (N : ℕ) :
    passed q D v (integrated q D v) ∧
    |integrated q D v - partialRecord q D v N| ≤ ∑' n, squareCost q D v (n+N) := by
  have b (n) : ‖outstanding q D v n‖ ≤ squareCost q D v n := (costBound q D v n).1
  have total := h.of_norm_bounded b
  have endSmall : Tendsto (halfScreen q D v) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 3]
    exact squeeze_zero_norm (fun n => (costBound q D v n).2) h.tendsto_atTop_zero
  refine ⟨signedPassage q D v endSmall total,?_⟩
  rw [partialRecord,throughWindow q D v N,sub_add_cancel,integrated,
    ← total.sum_add_tsum_nat_add N,carried,← add_assoc,add_sub_cancel_left,← Real.norm_eq_abs]
  have ht := (summable_nat_add_iff N).mpr h
  have sn := (ht.of_norm_bounded (fun n => b (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => b (n+N)) ht)

theorem fullDirection {q : History} {D : Patch} (N : ℕ)
    (t : Summable (squareCost q D sideways)) (s : Summable (squareCost q D forward))
    (light : (∑' n, squareCost q D forward (n + N)) < partialRecord q D forward N)
    (inwardEnough : (∑' n, squareCost q D sideways (n + N)) < -partialRecord q D sideways N) :
    let T := integrated q D sideways
    let S := integrated q D forward
    0 < S ∧ T < 0 ∧ T/S < 0 ∧
    Tendsto (fun m => window q D m 0 sideways / window q D m 0 forward) atTop (𝓝 (T/S)) ∧
    ∀ᶠ m in atTop, 0 < window q D m 0 forward ∧ window q D m 0 sideways < 0 := by
  intro T S
  have a := energyEstimate t N
  have b := energyEstimate s N
  have lit : 0 < S := by unfold S; linarith only [light,(abs_le.mp b.2).1]
  have neg : T < 0 := by unfold T; linarith only [inwardEnough,(abs_le.mp a.2).2]
  have p := cleared q D T S a.1 b.1 lit neg
  exact ⟨lit,neg,p.2.1,p.1,p.2.2⟩

end LightDeflection.Dynamic

end

/-! ## Survival -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem tailVanishes {f : ℕ → ℝ} (h : Summable f) :
    Tendsto (fun N => ∑' n, f (n+N)) atTop (𝓝 0) := by
  have p := h.hasSum.tendsto_sum_nat.const_sub (∑' n, f n)
  rw [sub_self] at p
  apply p.congr
  intro N
  rw [← h.sum_add_tsum_nat_add N,add_sub_cancel_left]

/-- Under finite square costs the field test is also necessary at some cutoff.
The cutoff need not be the same for different pulses. -/
theorem survivalIff {q : History} {D : Patch}
    (t : Summable (squareCost q D sideways)) (s : Summable (squareCost q D forward)) :
    (0 < integrated q D forward ∧ integrated q D sideways < 0) ↔
      ∃ N, (∑' n, squareCost q D forward (n+N)) < partialRecord q D forward N ∧
        (∑' n, squareCost q D sideways (n+N)) < -partialRecord q D sideways N := by
  constructor
  · rintro ⟨light,turns⟩
    have p := (tailVanishes s).eventually
      (gt_mem_nhds (show 0 < integrated q D forward / 2 by linarith))
    have b := (tailVanishes t).eventually
      (gt_mem_nhds (show 0 < -integrated q D sideways / 2 by linarith))
    obtain ⟨N,hs,ht⟩ := (p.and b).exists
    refine ⟨N,?_,?_⟩
    · linarith only [hs,(abs_le.mp (energyEstimate s N).2).2]
    · linarith only [ht,(abs_le.mp (energyEstimate t N).2).1]
  · rintro ⟨N,hs,ht⟩
    have h := fullDirection N t s hs ht
    exact ⟨h.1,h.2.1⟩

/-- A sign test permitting cancellation, without an absolute bound.
The limits are of chronological sums, not arbitrary rearrangements. -/
theorem balanceIff (q : History) (D : Patch) {a b : ℝ}
    (t : Tendsto (halfScreen q D sideways) atTop (𝓝 0))
    (s : Tendsto (halfScreen q D forward) atTop (𝓝 0))
    (ht : Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D sideways n) atTop (𝓝 a))
    (hs : Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D forward n) atTop (𝓝 b)) :
    (∃ T S, passed q D sideways T ∧ passed q D forward S ∧ T < 0 ∧ 0 < S) ↔
    a < -carried q D sideways ∧ -carried q D forward < b := by
  have pt : passed q D sideways (carried q D sideways + a) := by
    rw [passageIff q D sideways _ t,add_sub_cancel_left]
    exact ht
  have ps : passed q D forward (carried q D forward + b) := by
    rw [passageIff q D forward _ s,add_sub_cancel_left]
    exact hs
  constructor
  · rintro ⟨T,S,u,v,neg,pos⟩
    unfold passed at u v pt ps
    have e := tendsto_nhds_unique u pt
    have f := tendsto_nhds_unique v ps
    rw [e] at neg
    rw [f] at pos
    exact ⟨by linarith only [neg],by linarith only [pos]⟩
  · rintro ⟨x,y⟩
    exact ⟨_,_,pt,ps,by linarith only [x],by linarith only [y]⟩

end LightDeflection.Dynamic

end

/-! ## Surface -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Every edge in this set is counted from both endpoints. -/
def interior (D : Patch) :=
  (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun p => nb p.1 p.2 ∈ D

/-- Move the base to the other endpoint and reverse the link direction. -/
def reverseLink (p : CubicSite × C19Neighbor) :=
  (nb p.1 p.2,c19Reverse p.2)

theorem undoLink (p : CubicSite × C19Neighbor) : reverseLink (reverseLink p) = p := by
  have h (d : C19Neighbor) : c19Reverse (c19Reverse d) = d := by revert d; decide
  simp [reverseLink,reverseSite,h]

theorem internalCancel (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :
    ∑ p ∈ interior D, current q n k p.1 p.2 = 0 := by
  let J := fun p : CubicSite × C19Neighbor => current q n k p.1 p.2
  have closed (p) (h : p ∈ interior D) : reverseLink p ∈ interior D := by
    simp only [interior, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      reverseLink, reverseSite] at h ⊢
    exact h.symm
  have swap : ∑ p ∈ interior D, J p = -∑ p ∈ interior D, J p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun p _ => reverseLink p)
    · exact closed
    · exact fun p _ r _ e => Function.Involutive.injective undoLink e
    · exact fun p hp => ⟨_,closed p hp,undoLink p⟩
    · intro p _
      simp [J,reverseLink,reverseCurrent]
  exact eq_zero_of_neg_eq swap.symm

/-- Signed work entering a finite volume from its exterior. -/
def influx (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :=
  ∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∉ D),
    current q n k p.1 p.2

theorem surface (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :
    ∑ i ∈ D, ∑ d, current q n k i d = influx q n k D := by
  have t := Finset.sum_filter_add_sum_filter_not (D ×ˢ (Finset.univ : Finset C19Neighbor))
    (fun p => nb p.1 p.2 ∈ D) (fun p => current q n k p.1 p.2)
  rw [show (∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∈ D),
    current q n k p.1 p.2) = 0 from internalCancel q n k D,zero_add,Finset.sum_product] at t
  exact t.symm

theorem volumeBudget {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (N : ℕ) (D : Patch) :
    ∑ i ∈ D, (Stage2.nativeEnergy (q N) (q (N+1)) i - Stage2.nativeEnergy (q 0) (q 1) i) =
    ∑ n ∈ Finset.range N, ((∑ i ∈ D, remainder q n i) + ∑ k, influx q n k D) := by
  simp_rw [budget h N]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=D) (t:=Finset.univ)]
  simp_rw [surface]

end LightDeflection.Dynamic

end

/-! ## Moment -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Signed lateral displacement from the chosen reference plane. -/
def arm (b : ℤ) (i : CubicSite) := (lateral i:ℝ) - b
/-- Transverse first moment of the component-zero kinetic term. -/
def moment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * motion q n 0 i
/-- Transverse first moment of the component-zero local work. -/
def localMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * localWork q n 0 i

/-- The midpoint of each crossing link, with factor two included. -/
def boundaryMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∉ D),
    (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2

theorem armStep (b : ℤ) (i : CubicSite) (d : C19Neighbor) :
    sideways d = arm b i - arm b (nb i d) := by
  rw [arm,arm,lateralStep,skew,sideways]; push_cast; ring

theorem weightedInternal (q : History) (b : ℤ) (D : Patch) (n : ℕ) :
    ∑ p ∈ interior D, (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2 = 0 := by
  let J := fun p : CubicSite × C19Neighbor =>
    (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2
  have closed (p) (h : p ∈ interior D) : reverseLink p ∈ interior D := by
    simp only [interior, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      reverseLink, reverseSite] at h ⊢
    exact h.symm
  have swap : ∑ p ∈ interior D, J p = -∑ p ∈ interior D, J p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun p _ => reverseLink p)
    · exact closed
    · exact fun p _ r _ e => Function.Involutive.injective undoLink e
    · exact fun p hp => ⟨_,closed p hp,undoLink p⟩
    · intro p _
      simp [J,reverseLink,reverseSite,reverseCurrent,add_comm]
  exact eq_zero_of_neg_eq swap.symm

theorem weightedSurface (q : History) (b : ℤ) (D : Patch) (n : ℕ) :
    ∑ i ∈ D, ∑ d, (arm b i + arm b (nb i d)) * current q n 0 i d =
      boundaryMoment q b D n := by
  have t := Finset.sum_filter_add_sum_filter_not (D ×ˢ (Finset.univ : Finset C19Neighbor))
    (fun p => nb p.1 p.2 ∈ D) (fun p => (arm b p.1+arm b (nb p.1 p.2))*current q n 0 p.1 p.2)
  rw [show (∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∈ D),
      (arm b p.1+arm b (nb p.1 p.2))*current q n 0 p.1 p.2) = 0 from weightedInternal q b D n,
      zero_add,Finset.sum_product] at t
  exact t.symm

/-- Twice the local work moment plus the boundary contribution. -/
def exchange (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  2 * localMoment q b D n + boundaryMoment q b D n

theorem momentStep {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (n : ℕ) :
    (∑ i ∈ D, reading q n 0 i sideways) + exchange q b D n =
      2 * (moment q b D (n+1) - moment q b D n) := by
  rw [exchange,← weightedSurface,localMoment,moment,moment,← Finset.sum_sub_distrib,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,ledger hq n 0 i,reading,← add_assoc,add_right_comm,
    ← Finset.sum_add_distrib]
  have h : ∑ d, (sideways d * current q n 0 i d +
      (arm b i + arm b (nb i d)) * current q n 0 i d) =
      2*arm b i * ∑ d, current q n 0 i d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [armStep b i d]
    ring
  rw [h]
  ring

theorem momentWindow {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (N : ℕ) :
    window q D N 0 sideways + ∑ n ∈ Finset.range N, exchange q b D n =
      2*(moment q b D N - moment q b D 0) := by
  rw [window,← Finset.sum_add_distrib]
  simp_rw [momentStep hq b D]
  rw [← Finset.mul_sum,Finset.sum_range_sub]

end LightDeflection.Dynamic

end
