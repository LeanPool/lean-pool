/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZODependentMovies

/-! A single constructed shift/keep XOR word machine at one accuracy-selected
depth and width. Genuine work and flow entropy are paid on the very same
finite rate array that supplies every entrance in the stopped movie. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Bridge A62U12.Window A62U12.Mark A62U12.Accuracy A62U12.Physical
  A62U12.Palm MeasureTheory Set
open scoped ENNReal NNReal
variable (k : ℕ) {a : ℝ}
/-- Register state consisting of the phase bit and its word buffer. -/
abbrev Reg (k : ℕ) := Bool×Buffer k
/-- Discrete measurable structure on the phase-dependent emission alphabet. -/
local instance (b : Bool) : MeasurableSpace (alphabet k b) := ⊤
local instance (b : Bool) : MeasurableSingletonClass (alphabet k b) := ⟨fun _ => trivial⟩
/-- Discrete measurable structure on the finite word register. -/
local instance : MeasurableSpace (Reg k) := ⊤
local instance : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
variable (u : (b : Bool) → Design (alphabet k b) a)
/-- Class-averaged error coefficient determined by the numbers of thresholds in the two designs. -/
def coeff := ∑ i : Bool,(1/2:ℝ)*(3+36*(6*((u i).D.card:ℝ)+1))
/-- Uniform word-register stationary mass as an extended nonnegative real. -/
def pRow (x : Reg k) := ENNReal.ofReal (palmRow (Buffer k) x)
/-- Original conditional duration density selected by the register’s observed mark. -/
def idealVisit (z : Marked (Reg k)) := rawVisit (u z.1.1) (readMark k z.1.1 z.1.2,z.2)
/-- Combine the calibrated word and parity designs into a common finite register machine. -/
def wordMachine (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c)) :=
  combine B J (fun i => (u i).D) (fun i => (u i).g) ha G (fun i => (u i).low) (fun _ => 1/2)
    (by intro i;norm_num) (wordRegister k J _ cal)
/-- Mark-conditional duration row obtained by propagating each branch to its exit. -/
def timedRow (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c)) (z : Marked (Reg k)) :=
  let A := wordMachine k u J B ha G cal
  ENNReal.ofReal (∑ l,∑ x,∑ y,A.entry z.1 l x * NormedSpace.exp ((z.2:ℝ) • doobQ (A.D
    (A.mark z.1) l)) x y *
    (A.D (A.mark z.1) l).exit y)
theorem word_certificate {H F W ε : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hRaw : ∀ i, 2 * markAccuracyConstant (u i).D / a ≤ F) (hLoss : ∀ i,
      markAccuracyConstant (u i).D * (1 + 2 / a) / a ≤ H)
    (hScale : H + (H + 2) * (2 + 4 * W / a) ≤ F) (he : 0 < ε) (he1 : ε ≤ 1) (hF : ε ≤ F)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
    (K : ℕ) (ks : 3 ≤ 2 ^ K) (km : d K ≤ (1 / 2 : ℝ) * a) (kw : d K ≤ unif (Buffer k)) :
    ∃ J : ℕ,(2:ℝ)^J≤2*F/ε ∧
    let B := 2^(4*J)
    ∃ G : ∀ i,Guarantees B J (u i).D (u i).g a,
    let A := wordMachine k u J B ha G cal
    let T := appendPerm (2*k+1) (Word k)
    let f := idealVisit k u
    let q := timedRow k u J B ha G cal
    (∑ x,rho A x)=1 ∧ traffic A≤coeff k u*(2:ℝ)^J ∧
    entropy A≤(Real.log 2*coeff k u+3*((25+3*(K:ℝ))*Real.log 2))*(2:ℝ)^J ∧
    ∃ P Q : Measure (Icc 0 W→Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    ∀ E,MeasurableSet E →
      P E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) f) (regDraw (fun x y => ENNReal.ofReal (old T x y)) f) W E ∧
      Q E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) q) (regDraw (fun x y => ENNReal.ofReal (A.reg x y)) q) W E ∧
      P E≤Q E+ENNReal.ofReal ε ∧ Q E≤P E+ENNReal.ofReal ε := by
  obtain ⟨J,small,cost⟩ := choose_window_depth he hF
  let B := 2^(4*J)
  have fine i : markAccuracyConstant (u i).D*d J≤a/2 := by
    have t := (mul_le_mul_of_nonneg_right (hRaw i) (d_pos J).le).trans (small.trans he1)
    have t' : (2*markAccuracyConstant (u i).D*d J)/a≤1 := by convert t using 1;ring
    linarith only [(div_le_iff₀ ha).mp t']
  let G i := marked_emission B J le_rfl (u i).D (u i).g (u i).prob (u i).meas
      (u i).cells ha (u i).low (fine i)
  let R := wordRegister k J (fun i => (u i).g) cal
  let w := fun _ : Bool => (1/2:ℝ)
  have hw : ∀ i,0<w i := by intro i;norm_num [w]
  have one : ∑ i,w i=1 := by simp [w]
  let T := appendPerm (2*k+1) (Word k)
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨J,cost,G,combined_mass B J _ _ ha G _ w hw R hB (fun i => (u i).prob) (fun i =>
    (u i).meas) one,
    mixed_traffic_bound B J _ _ ha G _ w hw R hB (fun i => (u i).prob) (fun i => (u i).meas) one,
    mixed_entropy_bound B J _ _ ha G _ w hw R hB (fun i => (u i).prob) (fun i => (u i).meas) one
      (S:=0) le_rfl ks (fun i => km) (move_floor T J K kw),?_⟩
  let v i := cp7Rows (G i) (u i).prob (u i).meas ha (u i).low
  have eb i : ENNReal.ofReal (markAccuracyConstant
    (u i).D*d J*(1+2/a)/a)≤ENNReal.ofReal (H*d J) := by
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_right (hLoss i) (d_pos J).le using 1;ring
  let v' (i : Bool) : Rows (alphabet k i) a (ENNReal.ofReal (H*d J)) := { v i with
    ordinary := fun m => ((v i).ordinary m).trans (eb i), weighted := fun m => ((v i).weighted
      m).trans (eb i) }
  have oneE : ∑ i,ENNReal.ofReal (w i)=1 := by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),one,ENNReal.ofReal_one]
  have fib (t : Sigma (alphabet k)) : (∑ x,if tagged k x=t then pRow k x else 0)=
      ENNReal.ofReal (w t.1)*(v' t.1).r t.2 := by
    have h (x : Reg k) : (if tagged k x=t then pRow k x else 0)=
        ENNReal.ofReal (if tagged k x=t then palmRow
          (Buffer k) x else 0) := by split <;> simp [pRow]
    simp_rw [h]
    rw [←ENNReal.ofReal_sum_of_nonneg
      (fun x _ => by split <;> first | exact R.ν0 x | exact le_rfl),tagged_fiber]
    change _=ENNReal.ofReal (1/2)*ENNReal.ofReal (target (u t.1).g t.2)
    rw [cal,ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
  let rows := dependentRows (tagged k) (pRow k) (fun i => ENNReal.ofReal (w i)) oneE v' fib
  let oldE := fun x y => ENNReal.ofReal (old T x y)
  let cutE := fun x y : Reg k => ENNReal.ofReal (cutRow (Buffer k) x y)
  have kr x : ∑ y,oldE x y=1 := by
    simp only [oldE,←ENNReal.ofReal_sum_of_nonneg
      (fun i _ => old_nonneg T x i),(old_doubly T).1,ENNReal.ofReal_one]
  have ncut (x y : Reg k) : 0≤cutRow (Buffer
    k) x y := by unfold cutRow;split <;> first | exact le_rfl | exact (unif_pos _).le
  have rr x : ∑ y,cutE x y=1 := by
    simp only [cutE,←ENNReal.ofReal_sum_of_nonneg (fun i _ => ncut x i),(cut_doubly
      (Z:=Buffer k)).1,ENNReal.ofReal_one]
  have part : ENNReal.ofReal (1-d J)+ENNReal.ofReal (d J)=1 := by
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr (d_one _))
      (d_pos _).le,sub_add_cancel,ENNReal.ofReal_one]
  obtain ⟨P,Q,hP,hQ,
      h⟩ := normalized_movies rows ha hW uniformFraction Prod.fst oldE kr cutE rr _ _ part
  refine ⟨P,Q,hP,hQ,?_⟩;intro E hE
  obtain ⟨p,q,b,c⟩ := h E hE
  have eq (z : Marked (Reg k)) : timedRow k u J B ha G cal z=rows.q z := by
    let h := combined_density B J (fun i => (u i).D) (fun i => (u i).g) ha G (fun i =>
        (u i).low) w hw R z.1 (z.2:ℝ)
    exact congrArg ENNReal.ofReal (h.trans (physical_conditional ..))
  have moveEq (x y : Reg k) : ENNReal.ofReal (move T J x y)=
      blend (ENNReal.ofReal (1-d J)) (ENNReal.ofReal (d J)) oldE cutE x y := by
    simp [move,blend,oldE,cutE,ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (d_one _))
      (old_nonneg T x y))
      (mul_nonneg (d_pos _).le (ncut x y)),ENNReal.ofReal_mul (sub_nonneg.mpr
        (d_one _)),ENNReal.ofReal_mul (d_pos _).le]
  have b' := (movie_error_scale ha hW hH J).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hScale (d_pos J).le).trans small))
  refine ⟨p,?_,b.trans (add_le_add_right b' _),c.trans (add_le_add_right b' _)⟩
  change Q E=movieEvent _ _ _ _ (draw _ (timedRow k u J B ha G cal))
    (regDraw (fun x y => ENNReal.ofReal (move T J x y)) (timedRow k u J B ha G cal)) W E
  simp_rw [funext eq,moveEq];exact q
end A62U12.Family
