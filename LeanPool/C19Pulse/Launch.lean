/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Pulse.Fields
public import LeanPool.C19Pulse.Inference

/-! # Finite pulses and free preparation -/

@[expose] public section

/-! Ratios for the two leading phases. The parameter is the common
material preparation, not an age, frequency or cosmological fraction. -/
namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- The fixed time step of the pulse construction. -/
def dt : ℝ := Real.sqrt (1/12)
/-- The positive increment contributed by the radial term at each pulse step. -/
def deltaW : ℝ := 361 / 12500
/-- The incident line coefficient used to normalize the pulse phase. -/
def amp : ℝ := 25 * deltaW
/-- The material contribution that reduces the pulse coefficient at amplitude `p`. -/
def drag (p : ℝ) := (3+24/361)*p^2/12
/-- The line coefficient after accumulating `n` radial increments and subtracting the material
contribution. -/
def boost (p : ℝ) (n : ℕ) := amp + n*deltaW - drag p
/-- The optical phase increment for a given real line coefficient. -/
def phase (x : ℝ) := Real.arctan (amp / x)
/-- The fractional decrease in optical phase after `n` pulse steps at amplitude `p`. -/
def loss (p : ℝ) (n : ℕ) := 1 - phase (boost p n) / phase amp
/-- The closed interval of material amplitudes used in the estimates. -/
def domain := Icc (1/16 : ℝ) (1 / 3)

theorem stepSq : (dt : ℂ)^2 = 1/12 := by
  rw [← Complex.ofReal_pow,dt,Real.sq_sqrt (by norm_num)]
  norm_num

theorem bounds {p : ℝ} (hp : p ∈ domain) :
    0 < p ∧ 0 < drag p ∧ drag p < deltaW ∧
    7/10 < amp ∧ amp < boost p 2 ∧ boost p 2 < boost p 4 ∧ boost p 4 < 21/25 := by
  have a := hp.1
  have b := hp.2
  have r := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/16) a 2
  have s := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1/16).trans a) b 2
  norm_num [boost,amp,deltaW,drag]
  and_intros <;> nlinarith

theorem phaseDiff {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) :
    phase x - phase y = Real.arctan (amp*(y-x)/(x*y+amp^2)) := by
  have hy := hx.trans_le xy
  have ap : 0 < amp := by norm_num [amp,deltaW]
  have h : amp/x * -(amp/y) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by simp only [Left.neg_nonpos_iff]; positivity)) zero_lt_one
  rw [phase,phase,sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add h]
  congr 1
  rw [div_eq_div_iff (by linarith : 1-amp/x * -(amp/y) ≠ 0) (by positivity)]
  field_simp
  ring

theorem base : phase amp = Real.pi/4 := by
  rw [phase,div_self (by norm_num [amp,deltaW]),Real.arctan_one]

theorem colors {p : ℝ} (hp : p ∈ domain) :
    0 < loss p 2 ∧ loss p 2 < loss p 4 ∧ loss p 4 ≤ 0.1 := by
  obtain ⟨_,d,_,c,a,b,_⟩ := bounds hp
  have l : 0 < amp := by linarith
  have h : 0 < phase amp := by rw [base]; positivity
  have dec {u v : ℝ} (pu : 0 < u) (lt : u < v) : phase v < phase u :=
    Real.arctan_strictMono (div_lt_div_of_pos_left l pu lt)
  unfold loss
  refine ⟨sub_pos.mpr ((div_lt_one h).mpr (dec l a)),
    sub_lt_sub_left ((div_lt_div_iff_of_pos_right h).mpr (dec (l.trans a) b)) _,?_⟩
  have s := phaseDiff l (a.trans b).le
  have u : amp*(boost p 4-amp)/(amp*boost p 4+amp^2) < 3/40 := by
    rw [div_lt_iff₀ (by have := l.trans (a.trans b); positivity)]
    unfold boost amp deltaW
    push_cast
    linarith
  have ar := Real.arctan_strictMono u
  have pi := Real.pi_gt_three
  rw [sub_le_comm,le_div_iff₀ h]
  linarith only [base,s,ar,Real.arctan_le_self (by norm_num : (0 : ℝ) ≤ 3/40),pi]

theorem rateEnds :
    loss (1 / 3) 2 ≤ loss (1 / 3) 4 - loss (1 / 3) 2 ∧
    20*(loss (1 / 16) 4 - loss (1 / 16) 2) ≤ 19*loss (1 / 16) 2 := by
  have ap : 0 < amp := by norm_num [amp,deltaW]
  have bp : 0 < phase amp := by rw [base]; positivity
  have one (p : ℝ) (x : amp < boost p 2) : loss p 2 =
      Real.arctan (amp*(boost p 2-amp)/(amp*boost p 2+amp^2)) / phase amp := by
    rw [← phaseDiff ap x.le,sub_div,div_self bp.ne',loss]
  have two (p : ℝ) (x : 0 < boost p 2) (y : boost p 2 < boost p 4) :
      loss p 4 - loss p 2 =
      Real.arctan (amp*(boost p 4-boost p 2)/(boost p 2*boost p 4+amp^2)) / phase amp := by
    rw [← phaseDiff x y.le,sub_div,loss,loss]; ring
  constructor
  · obtain ⟨_,_,_,_,x,y,_⟩ := bounds (p:=1/3) (by constructor <;> norm_num)
    rw [two _ (ap.trans x) y,one _ x,div_le_div_iff_of_pos_right bp,Real.arctan_le_arctan_iff]
    norm_num [boost,drag,amp,deltaW]
  · obtain ⟨_,_,_,_,x,y,_⟩ := bounds (p:=1/16) (by constructor <;> norm_num)
    rw [two _ (ap.trans x) y,one _ x,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right bp]
    have aux {u v : ℝ} (l : 0 < u) (r : u < 1/20) (s : 0 < v)
        (k : 20*v*(1002/1000) ≤ 19*u) :
        20*Real.arctan v ≤ 19*Real.arctan u := by
      have h := Real.sin_le (Real.arctan_pos.mpr l).le
      rw [Real.sin_arctan] at h
      have a : Real.sqrt (1+u^2) < 1002/1000 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      have b := (div_lt_div_of_pos_left l (by positivity) a).trans_le h
      linarith only [k,b,Real.arctan_le_self s.le]
    apply aux <;> norm_num [boost,drag,amp,deltaW]

/-- A single material preparation works for any common positive
clock unit on the two equal age intervals. -/
theorem selectLoad :
    ∃ p ∈ domain, ∀ d : ℝ, 0 < d → gap (loss p 2) (loss p 4) d d (6 / 19) = 0 := by
  have cont (n : ℕ) (hn : n = 2 ∨ n = 4) : ContinuousOn (fun p ↦ loss p n) domain := by
    have bn : Continuous (fun p ↦ boost p n) := by unfold boost drag; fun_prop
    have pos (p) (hp : p ∈ domain) : boost p n ≠ 0 := by
      obtain ⟨_,_,_,h,u,v,_⟩ := bounds hp
      rcases hn with rfl|rfl <;> linarith
    exact continuousOn_const.sub ((Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div bn.continuousOn pos)).div_const (phase amp))
  let G := fun p ↦ gap (loss p 2) (loss p 4) 1 1 (6 / 19)
  have a := cont 2 (Or.inl rfl)
  have b := cont 4 (Or.inr rfl)
  have cg : ContinuousOn (fun p ↦ -G p) domain := by
    have r : ContinuousOn (fun p ↦ span (6 / 19) 0 (loss p 2)) domain :=
      (spanEndpoints _).comp_continuousOn (continuousOn_const.prodMk a)
    have t : ContinuousOn (fun p ↦ span (6 / 19) (loss p 2) (loss p 4)) domain :=
      (spanEndpoints _).comp_continuousOn (a.prodMk b)
    exact ((continuousOn_const.mul r).sub (continuousOn_const.mul t)).neg
  obtain ⟨x,y,z⟩ := colors (p:=1/16) (by constructor <;> norm_num)
  obtain ⟨u,v,w⟩ := colors (p:=1/3) (by constructor <;> norm_num)
  have l : 0 < G (1 / 16) :=
    (rateSigns x y z one_pos one_pos).1 (by linarith only [rateEnds.2])
  have r : G (1 / 3) < 0 :=
    (rateSigns u v w one_pos one_pos).2 (by linarith only [rateEnds.1])
  obtain ⟨p,h,e⟩ := intermediate_value_Icc (by norm_num : (1/16 : ℝ) ≤ 1/3) cg
    (show (0 : ℝ) ∈ Icc (-G (1 / 16)) (-G (1 / 3)) from ⟨neg_nonpos.mpr l.le,neg_nonneg.mpr r.le⟩)
  refine ⟨p,h,fun d _ ↦ ?_⟩
  have eq := neg_eq_zero.mp e
  unfold G gap at eq
  unfold gap
  linear_combination d*eq

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/- All events are prepared on just two global layers. Algebraic inversion
and finite dependence let us specify disjoint patches at different epochs. -/
/-- Consecutive circular-sector amplitude layers, with the earlier layer first. -/
abbrev Block := Amplitudes × Amplitudes
/-- The four circular-sector amplitudes at a single site. -/
structure Point where
  /-- The axial component of psi at the site. -/
  a : ℂ
  /-- The circular transverse amplitude of psi at the site. -/
  b : ℂ
  /-- The axial component of chi at the site. -/
  r : ℂ
  /-- The circular transverse amplitude of chi at the site. -/
  z : ℂ

/-- The four circular-sector amplitudes of a layer at a chosen site. -/
def get (q : Amplitudes) (i : ℤ) : Point := ⟨q.a i,q.b i,q.r i,q.z i⟩
/-- A spatial amplitude layer assembled from the local state at each site. -/
def layer (v : ℤ → Point) : Amplitudes := ⟨fun i ↦ (v i).a,fun i ↦ (v i).b,
  fun i ↦ (v i).r,fun i ↦ (v i).z⟩
/-- The local states of both layers at one site, ordered from earlier to later. -/
def pair (P : Block) (i : ℤ) := (get P.1 i, get P.2 i)
/-- A two-layer state assembled by taking each site's values from its assigned block. -/
def stitch (f : ℤ → Block) : Block :=
  (layer (fun i ↦ get (f i).1 i),layer (fun i ↦ get (f i).2 i))
/-- The forward update on a block of consecutive layers. -/
def step (P : Block) : Block := (P.2,next dt P.1 P.2)
/-- The block reached after `n` forward updates. -/
def run (P : Block) (n : ℕ) := step^[n] P
/-- The backward update on a block, using the same time-symmetric difference equation. -/
def back (P : Block) : Block := (next dt P.2 P.1,P.1)
/-- The block reached after `a` backward updates. -/
def seed (P : Block) (a : ℕ) := back^[a] P

theorem succ (P : Block) (n : ℕ) : run P (n + 1) = step (run P n) :=
  Function.iterate_succ_apply' _ _ _
theorem later (P : Block) (a b : ℕ) : run P (a+b) = run (run P a) b := by
  rw [Nat.add_comm,run,Function.iterate_add_apply]; rfl

theorem undo (P : Block) : step (back P) = P := by
  rcases P with ⟨q,u⟩
  have h : next dt (next dt u q) q = u := by
    have extA {v w : Amplitudes} (a : v.a=w.a) (b : v.b=w.b)
        (r : v.r=w.r) (z : v.z=w.z) : v=w := by cases v; cases w; simp_all only
    apply extA <;> funext i <;> simp only [next,advance] <;> ring
  exact Prod.ext rfl h

theorem restore (P : Block) (n : ℕ) : run (seed P n) n = P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold seed run at *
    rw [Function.iterate_succ_apply' back,Function.iterate_succ_apply step,undo]
    exact ih

/-- The full vector-field history obtained by advancing the amplitude block. -/
def history (P : Block) : WaveHistory := fun t ↦ (fields (run P t).1,fields (run P t).2)
theorem free (P : Block) : Clump.Free axial dt (history P) := by
  intro t
  rw [history,succ,history,closed]
  rfl

/-- Two blocks have the same four amplitudes in both layers at the specified site. -/
def matchAt (P Q : Block) (i : ℤ) := pair P i = pair Q i
theorem matchStep {P Q : Block} (i : ℤ)
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → matchAt P Q j) :
    matchAt (step P) (step Q) i := by
  have e (j) (l : i - 1 ≤ j) (u : j ≤ i + 1) := h j l u
  have a := e i (by omega) (by omega)
  have b := e (i - 1) le_rfl (by omega)
  have c := e (i + 1) (by omega) le_rfl
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at a b c
  obtain ⟨⟨pa,pb,pr,pz⟩,⟨qa,qb,qr,qz⟩⟩ := a
  obtain ⟨_,⟨la,lb,lr,lz⟩⟩ := b
  obtain ⟨_,⟨ra,rb,rr,rz⟩⟩ := c
  simp only [matchAt,pair,step,get,next,bond,det,localS,loadTerm,radialCoefficient,fields,
    pa,pb,pr,pz,qa,qb,qr,qz,la,lb,lr,lz,ra,rb,rr,rz]

theorem cone (P Q : Block) (n : ℕ) (i : ℤ)
    (h : ∀ j : ℤ, i-n ≤ j → j ≤ i+n → matchAt P Q j) :
    matchAt (run P n) (run Q n) i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    rw [succ,succ]
    apply matchStep
    intro j l u
    exact ih j (fun k a b ↦ h k (by omega) (by omega))

theorem atPatch {f : ℤ → Block} {P : Block} {a n : ℕ} {i : ℤ}
    (h : ∀ j : ℤ, i-(↑(a+n) : ℤ) ≤ j → j ≤ i+↑(a+n) → f j = seed P a) :
    matchAt (run (stitch f) (a+n)) (run P n) i := by
  have s := cone (stitch f) (seed P a) (a+n) i (by
    intro j l u
    change pair (f j) j = pair (seed P a) j
    rw [h j l u])
  rwa [later (seed P a),restore] at s

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- The chi amplitude at the pulse front with phase tag `T`. -/
def Z (T : ℂ) := (Real.sqrt (722/5) : ℂ) * T
/-- The chi amplitude directly behind the pulse front with real line coefficient `v`. -/
def tailZ (T : ℂ) (v : ℝ) := ((v : ℂ) - Complex.I * amp) * Z T
/-- The real coefficient in the transverse psi update at a prepared pulse head. -/
def B (p : ℝ) := (3*p^2+1444/5)/12-3
/-- The coefficient in the axial psi update at the pulse head, including its cross-area
correction. -/
def A (p : ℝ) := B p + 4/361*(722/5)
/-- The clock phase increment at a pulse head prepared with amplitude `p`. -/
def clk (p : ℝ) := Real.arctan (1/B p)
/-- The next axial psi amplitude at the prepared pulse head. -/
def ac (p : ℝ) : ℂ := -(A p : ℂ)*p
/-- The next transverse psi amplitude for the head coefficient and phase factor `T`. -/
def bc (p : ℝ) (T : ℂ) : ℂ := -((B p : ℂ)+Complex.I)*((p : ℂ)*T)
/-- The prior axial chi amplitude chosen to make the outgoing cross-area determinant vanish. -/
def beforeR (p : ℝ) (T : ℂ) :=
  4/361*Z T*p*star ((p : ℂ)*1) - tailZ T amp*ac p/bc p 1
/-- The prior transverse chi amplitude chosen to give the outgoing incident line coefficient. -/
def beforeZ (p : ℝ) (T : ℂ) := ((deltaW-drag p : ℝ) : ℂ)*Z T - tailZ T amp

theorem Zsize {T : ℂ} (u : Complex.normSq T = 1) :
    Complex.normSq (Z T) = 722/5 := by
  rw [Z,map_mul,u,mul_one,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]

theorem siteLoad (p : ℝ) {T : ℂ} (u : Complex.normSq T = 1) :
    density (vec p ((p : ℂ)*T)) = 3*p^2 ∧
    density (vec 0 (Z T)) = 1444/5 := by
  rw [Rising.densityVec,Rising.densityVec,map_mul,u,Zsize u,Complex.normSq_ofReal]
  constructor <;> simp <;> ring

/-- The two moving transverse samples share the same native load law
at launch, in transit (p=0), and at the receiver. -/
structure Head (P : Block) (i : ℤ) (T : ℂ) (p : ℝ) : Prop where
  oldA : P.1.a i = -(p : ℂ)
  oldB : P.1.b i = (-1+Complex.I)*((p : ℂ)*1)
  a : P.2.a i = p
  b : P.2.b i = (p : ℂ)*1
  r : P.2.r i = 0
  z : P.2.z i = Z T
  left : det P.2 (i - 1) = 0
  right : det P.2 (i + 1) = 0
  before : P.2.z (i + 1) = 0

namespace Head
variable {P : Block} {i : ℤ} {T : ℂ} {p : ℝ} (h : Head P i T p)
include h

theorem area : bond (det P.2) i = -12*Z T*p := by
  rw [bond,h.left,h.right,det,h.a,h.r,h.z]
  ring

theorem coefficients (u : Complex.normSq T = 1) :
    localS (fields P.2) i = 3*p^2+1444/5 ∧
    loadTerm (fields P.2) i = 3*p^2 - 12*deltaW := by
  simp only [localS,loadTerm,radialCoefficient,fields,h.a,h.b,h.r,h.z,
    (siteLoad p (T:=1) (by simp)).1,(siteLoad p u).2,deltaW,chi0]
  exact ⟨trivial, by ring⟩

theorem clock (u : Complex.normSq T = 1) :
    (step P).2.a i = ac p ∧ (step P).2.b i = bc p 1 := by
  have z : Z T * star (Z T) = (722/5 : ℂ) := by
    rw [mul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Zsize u]
    norm_num
  simp only [step,next,advance,h.area,(h.coefficients u).1,h.a,h.b,h.r,h.z,h.oldA,h.oldB,
    stepSq,star_zero,ac,bc,A,B,strength,chi0]
  push_cast
  constructor
  · linear_combination (-4/361*(p : ℂ))*z
  · ring

theorem following (u : Complex.normSq T = 1) :
    (step P).2.z i = P.2.z (i - 1) - P.1.z i + ((deltaW-drag p : ℝ) : ℂ)*Z T := by
  simp only [step,next,advance,h.area,(h.coefficients u).2,h.a,stepSq,strength,chi0]
  rw [bond,h.z,h.before,Complex.star_def,Complex.conj_ofReal,drag]
  push_cast
  ring

theorem rear (hp : 0 < p) (u : Complex.normSq T = 1)
    (r : P.1.r i = beforeR p T) (l : P.2.r (i - 1) = 0) (v : P.2.r (i + 1) = 0)
    (z : (step P).2.z i = tailZ T amp) :
    det (step P).2 i = 0 := by
  have nz : (1 : ℂ) ≠ 0 := one_ne_zero
  have ne : bc p 1 ≠ 0 := by
    have k : (B p : ℂ)+Complex.I ≠ 0 := by
      intro e
      have := congrArg Complex.im e
      simp at this
    exact mul_ne_zero (neg_ne_zero.mpr k) (mul_ne_zero (by exact_mod_cast hp.ne') nz)
  have f : (step P).2.r i = tailZ T amp*ac p/bc p 1 := by
    simp only [step,next,advance,h.area,h.b,h.r,stepSq,r,beforeR,strength,chi0]
    rw [bond,h.r,l,v]
    push_cast
    ring
  rw [det,f,(h.clock u).1,(h.clock u).2,z,div_mul_cancel₀ _ ne,sub_self]

end Head

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- The axial and circular transverse amplitudes of psi at one site. -/
abbrev Dial := ℂ × ℂ
/-- The local psi amplitudes at two consecutive times. -/
abbrev Device := Dial × Dial
/-- The two-layer local psi state read from the block at site `j`. -/
def psi (P : Block) (j : ℤ) : Device :=
  ((P.1.a j,P.1.b j),(P.2.a j,P.2.b j))
/-- The centered local psi update when chi vanishes. -/
def motion (u v : Dial) : Dial :=
  let m := (density (vec v.1 v.2) : ℂ)
  (advance dt u.1 v.1 (-m*v.1),advance dt u.2 v.2 (-m*v.2))
/-- The forward update of the two-layer local psi state. -/
def tick (d : Device) : Device := (d.2,motion d.1 d.2)
/-- The backward update of the two-layer local psi state. -/
def prior (d : Device) : Device := (motion d.2 d.1,d.1)
/-- The two-layer psi state prepared for a phase tag and material amplitude. -/
def face (T : ℂ) (p : ℝ) : Device :=
  ((-p,(-1+Complex.I)*((p : ℂ)*T)),(p,(p : ℂ)*T))

theorem rewind (d : Device) (n : ℕ) :
    tick^[n] (prior^[n] d) = d := by
  have inv (v : Device) : tick (prior v) = v := by
    rcases v with ⟨⟨a,b⟩,c,e⟩
    simp only [tick,prior,motion,advance,Prod.mk.injEq]
    and_intros <;> first | trivial | ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' prior,Function.iterate_succ_apply tick,inv,ih]

theorem emptyDial (n : ℕ) : tick^[n] 0 = 0 := by
  have t : tick 0 = 0 := by
    change tick ((0,0),(0,0)) = ((0,0),(0,0))
    simp [tick,motion,advance]
  exact Function.iterate_fixed t _

/-- Both chi amplitudes vanish at the given site in both time layers. -/
def quiet (P : Block) (j : ℤ) :=
  P.1.r j = 0 ∧ P.1.z j = 0 ∧ P.2.r j = 0 ∧ P.2.z j = 0

theorem blankTick {P : Block} {j : ℤ} (b : quiet P j) :
    psi (step P) j = tick (psi P j) := by
  have m : localS (fields P.2) j = density (vec (P.2.a j) (P.2.b j)) := by
    simp [localS,fields,b.2.2.1,b.2.2.2,Rising.densityVec]
  simp [psi,step,tick,motion,next,m,b.2.2.1,b.2.2.2]

theorem blankStep {P : Block} {j : ℤ} (b : quiet P j)
    (r : P.2.r (j - 1) = 0) (e : quiet P (j + 1))
    (cut : det P.2 (j - 1) = 0 ∨ psi P j = 0) :
    (step P).2.r j = 0 ∧ (step P).2.z j = P.2.z (j - 1) := by
  have here : det P.2 j = 0 := by simp [det,b.2.2.1,b.2.2.2]
  have there : det P.2 (j + 1) = 0 := by simp [det,e.2.2.1,e.2.2.2]
  obtain ⟨orj,ozj,rj,zj⟩ := b
  have h : bond (det P.2) j = 0 ∨ P.2.a j = 0 ∧ P.2.b j = 0 := by
    rcases cut with l|l
    · left; simp [bond,l,here,there]
    · right; exact ⟨congrArg (fun t : Device ↦ t.2.1) l,congrArg (fun t : Device ↦ t.2.2) l⟩
  simp only [step,next,advance,stepSq,orj,ozj,rj,zj]
  rcases h with h|⟨a,c⟩
  · rw [h]
    simp [bond,r,rj,zj,e.2.2.1,e.2.2.2]
    ring
  · simp [a,c,bond,r,rj,zj,e.2.2.1,e.2.2.2]
    ring

/-- The pulse has tag `T` at site `i`, with vanishing chi in both layers ahead of it. -/
def tagAt (P : Block) (i : ℤ) (T : ℂ) : Prop :=
  P.2.r i = 0 ∧ P.2.z i = Z T ∧ ∀ j, i < j → quiet P j
/-- The tagged pulse front and its rear data, including the line coefficient and zero rear
determinant. -/
def strikes (P : Block) (i : ℤ) (T : ℂ) (L : ℝ) : Prop :=
  tagAt P i T ∧ P.1.z i = 0 ∧ det P.2 (i - 1) = 0 ∧ P.2.z (i - 1) = tailZ T L

theorem moves {P : Block} {i : ℤ} {T : ℂ} {L : ℝ}
    (h : tagAt P i T) (cut : det P.2 i = 0 ∨ psi P (i + 1) = 0)
    (w : det (step P).2 i = 0) (k : (step P).2.z i = tailZ T L) :
    strikes (step P) (i + 1) T L ∧
    ∀ j, i + 1 ≤ j → psi (step P) j = tick (psi P j) := by
  have v := h.2.2 (i + 1) (by omega)
  have f := blankStep v (by rw [add_sub_cancel_right]; exact h.1)
    (h.2.2 _ (by omega)) (by rw [add_sub_cancel_right]; exact cut)
  rw [add_sub_cancel_right,h.2.1] at f
  refine ⟨⟨⟨f.1,f.2,?_⟩,v.2.2.2,by rwa [add_sub_cancel_right],by rwa [add_sub_cancel_right]⟩,
    fun j hj ↦ blankTick (h.2.2 j (by omega))⟩
  intro j l
  have a := h.2.2 j (by omega)
  have b := h.2.2 (j - 1) (by omega)
  have e := blankStep a b.2.2.1 (h.2.2 _ (by omega))
    (Or.inl (by simp [det,b.2.2.1,b.2.2.2]))
  exact ⟨a.2.2.1,a.2.2.2,e.1,e.2.trans b.2.2.2⟩

theorem contact {P : Block} {i : ℤ} {T : ℂ} {L p : ℝ} (u : Complex.normSq T = 1)
    (h : strikes P i T L) (e : psi P i = face 1 p) :
    Head P i T p ∧ (step P).2.z i = tailZ T (L+deltaW-drag p) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := (show
    (P.1.a i = -(p : ℂ) ∧ P.1.b i = (-1+Complex.I)*((p : ℂ)*1)) ∧
    P.2.a i = p ∧ P.2.b i = (p : ℂ)*1 from by simpa only [psi,face,Prod.mk.injEq] using e)
  have r := h.1.2.2 (i + 1) (by omega)
  have hh : Head P i T p := ⟨a,b,c,d,h.1.1,h.1.2.1,h.2.2.1,
    by simp [det,r.2.2.1,r.2.2.2],r.2.2.2⟩
  refine ⟨hh,?_⟩
  rw [hh.following u,h.2.1,h.2.2.2,tailZ,tailZ]
  push_cast
  ring

theorem relay {P : Block} {i : ℤ} {T : ℂ} {L : ℝ} (u : Complex.normSq T = 1)
    (h : strikes P i T L) (e : psi P i = 0) :
    strikes (step P) (i + 1) T (L+deltaW) ∧
    ∀ j, i + 1 ≤ j → psi (step P) j = tick (psi P j) := by
  have z : psi P i = face 1 0 := by rw [e]; simp [face]; rfl
  obtain ⟨q,f⟩ := contact u h z
  have a : det P.2 i = 0 := by simp [det,q.r,q.a]
  have b : det (step P).2 i = 0 := by
    rw [det,(q.clock u).1,(q.clock u).2]
    simp [ac,bc]
  apply moves h.1 (Or.inl a) b
  simpa [drag] using f

end
end C19Pulse.Station.CircularSector.Pulse

namespace C19Pulse.Station.CircularSector.Pulse
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
open Set
noncomputable section

/-- Two-layer event data. Only the detector has a nonzero material
preparation ahead of the source. Its preparation is obtained by inversion
of the free dark clock law. -/
def deviceAt (s : ℤ) (N : ℕ) (p : ℝ) (j : ℤ) : Device :=
  if j=s+N then prior^[N] (face 1 p) else 0

/-- The initial two-layer state for emission at `s` and detection at `s + N`. -/
def launch (s : ℤ) (N : ℕ) (T : ℂ) (p : ℝ) : Block :=
  (layer (fun j ↦ if j=s then
    ⟨-p,(-1+Complex.I)*((p : ℂ)*1),beforeR p T,beforeZ p T⟩ else
    let v := (deviceAt s N p j).1
    ⟨v.1,v.2,0,0⟩),
   layer (fun j ↦ if j=s then
    ⟨p,(p : ℂ)*1,0,Z T⟩ else
    let v := (deviceAt s N p j).2
    ⟨v.1,v.2,0,0⟩))

variable {s : ℤ} {N : ℕ} {T : ℂ} {p : ℝ}

theorem outside {j : ℤ} (h : j ≠ s) :
    quiet (launch s N T p) j ∧ psi (launch s N T p) j = deviceAt s N p j := by
  simp [launch,layer,h,quiet,psi]

theorem emit (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) :
    let P := launch s N T p
    Head P s T p ∧ P.1.z s = beforeZ p T ∧ (step P).2.z s = tailZ T amp ∧
    (∀ j, s < j → quiet P j) ∧ strikes (step P) (s + 1) T amp ∧
    ∀ j, s + 1 ≤ j → psi (step P) j = tick (deviceAt s N p j) := by
  let P := launch s N T p
  have a : quiet P (s - 1) := (outside (by omega : s - 1 ≠ s)).1
  have b : quiet P (s + 1) := (outside (by omega : s + 1 ≠ s)).1
  have c : P.1.z s = beforeZ p T ∧ P.1.r s = beforeR p T := by simp [P,launch,layer]
  have h : Head P s T p := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,b.2.2.2⟩
    all_goals first | simp only [det,a.2.2.1,a.2.2.2,b.2.2.1,b.2.2.2,zero_mul,sub_zero]
                    | simp [P,launch,layer]
  have k : (step P).2.z s = tailZ T amp := by
    rw [h.following u,a.2.2.2,c.1,beforeZ]
    ring
  have m := h.rear hp u c.2 a.2.2.1 b.2.2.1 k
  have l : tagAt P s T := ⟨h.r,h.z,fun j jg ↦ (outside jg.ne').1⟩
  have v : psi P (s + 1) = 0 := by
    rw [show psi P (s + 1) = _ from (outside (N:=N) (p:=p) (T:=T) (by omega : s + 1 ≠ s)).2]
    simp [deviceAt,show s + 1 ≠ s+(N : ℤ) by omega]
  obtain ⟨r,d⟩ := moves l (Or.inr v) m k
  exact ⟨h,c.1,k,l.2.2,r,fun j jg ↦ (d j jg).trans (congrArg tick (outside (by omega : j ≠ s)).2)⟩

theorem travel (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ)
    (m : ℕ) (hm : m + 1 ≤ N) :
    let P := run (launch s N T p) (m + 1)
    strikes P (s+↑m + 1) T (amp+m*deltaW) ∧
    ∀ j, s+↑m + 1 ≤ j → psi P j = tick^[m + 1] (deviceAt s N p j) := by
  induction m with
  | zero =>
    have h := (emit u hp n s).2.2.2.2
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact h
  | succ m ih =>
    obtain ⟨h,l⟩ := ih (by omega)
    have d : psi (run (launch s N T p) (m + 1)) (s+m + 1) = 0 := by
      rw [l _ le_rfl]
      rw [deviceAt,ite_eq_right (by omega : s+(m : ℤ)+1 ≠ s+N),emptyDial]
    obtain ⟨r,k⟩ := relay u h d
    rw [succ (launch s N T p) (m + 1)]
    push_cast
    rw [← add_assoc s, show amp+((m : ℝ)+1)*deltaW = amp+m*deltaW+deltaW by ring]
    refine ⟨r,fun j jg ↦ ?_⟩
    rw [k j jg,l j (by omega),Function.iterate_succ_apply' tick (m + 1)]

theorem receive (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) :
    let P := run (launch s N T p) N
    Head P (s+N) T p ∧ P.1.z (s+N) = 0 ∧
    (step P).2.z (s+N) = tailZ T (boost p N) ∧
    (∀ j, s+N < j → quiet P j) := by
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨h,c⟩ := travel u hp n s m le_rfl
    rw [show s+(m : ℤ)+1 = s+↑(m + 1) by omega] at h c
    have e := c _ le_rfl
    rw [deviceAt,ite_eq_left (by rfl),rewind] at e
    obtain ⟨q,w⟩ := contact u h e
    rw [show amp+(m : ℝ)*deltaW+deltaW-drag p = boost p (m + 1) by
      unfold boost; push_cast; ring] at w
    exact ⟨q,h.2.1,w,h.1.2.2⟩

end
end C19Pulse.Station.CircularSector.Pulse
