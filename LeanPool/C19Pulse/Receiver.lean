/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.Equivalence
public import LeanPool.C19Pulse.FaceTest

/-! A later material sample on the populated quarter-turn family. -/

@[expose] public section

namespace C19Pulse.Station
open C19Pulse.V37Substrate

theorem beat_invariant (a : C3) (u : ℂ) (h : star u * u = 1) :
    beat (fun j => u * a j) = beat a := by
  unfold beat
  rw [star_mul]
  calc
    _ = (star u * u) * (a 1 * star (a 0)) := by ring
    _ = _ := by rw [h, one_mul]

end C19Pulse.Station

namespace C19Pulse.Station.FacePickup.Receiver
open C19Pulse.V37Substrate C19Pulse.QuarterCell
open C19Pulse.BlochCarrierReduction C19Pulse.PsiPhaseCurrent
open C19Pulse.PopulationBound C19Pulse.SpatialRelease
open C19Pulse.TransportSplit C19Pulse.FaceFamily
open CircularSector CircularSector.Pulse
noncomputable section

/-- Four-amplitude field carrying both components of each profile. -/
def full (a b r z : ℂ) : Layer where
  psi i := vec (a * YZ i) (b * YZ i)
  chi i := vec (r * X i) (z * X i)

theorem symbol (a b r z : ℂ) (i : Site) (j : Fin 3) :
    areaResponse grid (full a b r z) i j =
      24 * crossAreaField (full a b r z) i j := by
  have area (l : Site) : crossAreaField (full a b r z) l =
      vec 0 (Complex.I * (r*b-z*a) * QuarterCell.phase l) := by
    rw [← xy]
    funext k
    fin_cases k <;> simp [crossAreaField,standardCross,full,vec] <;> ring_nf
    simp [Complex.I_sq]
    ring
  rw [areaResponse,c19Response,← quarter_symbol,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [area,area,hopping]
  fin_cases j <;> simp [vec] <;> ring

/-- Combined squared amplitude of the populated profiles. -/
def total (a b r z : ℂ) : ℝ :=
  Complex.normSq a + 2*Complex.normSq b + (Complex.normSq r + 2*Complex.normSq z)

theorem transverse (a b r z : ℂ) :
    psiAcceleration grid (full a b r z) 0 1 =
      -(total a b r z : ℂ) * b - 48 / 361 * (r * b - z * a) * star r := by
  simp only [psiAcceleration,localS,standardCross,symbol,crossAreaField,c3Conj]
  simp only [full,x0,yz0,mul_one,Rising.densityVec,total]
  simp [chi0,vec]
  ring

/-- Local density coefficient used in the matter recurrence. -/
def coeff (a b : ℂ) (d : ℝ) : ℝ :=
  Complex.normSq a + 2 * Complex.normSq b + 2*d

/-- Real coefficient of the transverse chi response. -/
def beta (a b : ℂ) (d : ℝ) : ℝ :=
  2 - (Complex.normSq a + 2*Complex.normSq b + 3*(2*d-361)^5/19^8 +
    48/361 * Complex.normSq a + 24)/12

/-- Complex mixing coefficient of the axial and transverse amplitudes. -/
def gamma (a b : ℂ) := 8 / 361 * a * star b

/-- Next axial matter amplitude. -/
def aNext (p : ℝ) (a b : ℂ) (d : ℝ) :=
  2*a - p - ((coeff a b d:ℂ) + 96/361 * d)*a/12

/-- Next transverse matter amplitude. -/
def bNext (p : ℝ) (a b : ℂ) (d : ℝ) :=
  2*b - p - (coeff a b d:ℂ)*b/12

theorem push_wave (p R : ℝ) (a b z : ℂ) (d : ℝ) (size : Complex.normSq z = d) :
    push grid dt (startLayer p R) (wave a b z) =
      full (aNext p a b d) (bNext p a b d) (gamma a b * z) ((beta a b d : ℂ) * z - R) := by
  have hdt : (dt:ℂ)^2 = 1/12 := by
    rw [← Complex.ofReal_pow,dt,Real.sq_sqrt (by norm_num)]
    norm_num
  have force (i : Site) : chiAcceleration grid (wave a b z) i 0 =
      (96/361:ℂ)*a*star b*z*X i := by
    have h : YZ i * starRingEnd ℂ (YZ i) = 1 := by
      rw [mul_comm,← Complex.normSq_eq_conj_mul_self,yzNorm]; simp
    simp only [chiAcceleration,standardCross,responseWave,areaWave,← xy,c3Conj,springWave]
    simp [wave,vec,chi0]
    ring_nf
    simp [Complex.I_sq]
    linear_combination (96/361*a*starRingEnd ℂ b*z*X i) * h
  unfold push full
  congr 1
  · funext i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by fin_cases j <;> simp) with rfl|rfl|rfl
    · simp only [stepVector,hdt,materialForce,size]
      simp [wave,startLayer,vec,aNext,coeff,chi0]
      ring
    all_goals
      simp only [stepVector,hdt,psiAcceleration,localS,chiDensity,psiDensity,standardCross,
        responseWave,areaWave,c3Conj,size]
      simp [wave,startLayer,vec,bNext,coeff,chi0]
      ring
  · funext i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 from by fin_cases j <;> simp) with rfl|rfl|rfl
    · simp only [stepVector,hdt,force]
      simp [wave,startLayer,vec,gamma]
      ring
    all_goals
      simp only [stepVector,hdt,transverseForce a b z i 1 (by decide),
        transverseForce a b z i 2 (by decide)]
      simp [wave,startLayer,vec,load,beta,chi0,size]
      ring

/-- Calibration for a material frame with real initial longitudinal amplitude. -/
def offset (b₁ a b g : ℂ) (t D : ℝ) : ℂ :=
  let m : ℂ := D * (10/9:ℂ)
  2*b - b₁ - ((Complex.normSq a:ℂ) + 2*Complex.normSq b + star g*g*m +
    2*((t:ℂ)^2*m+D))*b/12 - 4/361 * (g*b-t*a)*star g*m

/-- Direct coefficient in the real-linear inversion. -/
def left (b : ℂ) (t D : ℝ) := (t : ℂ) * D * b / 6

/-- Conjugate coefficient in the real-linear inversion. -/
def right (a b g : ℂ) (t D : ℝ) := left b t D - 4 / 361 * D * a * star g

theorem later (a₁ b₁ a b g u : ℂ) (R t : ℝ) (size : Complex.normSq u = 10 / 9) :
    (push grid dt (wave a₁ b₁ (u * R)) (full a b (g * (u * R)) (t * (u * R) - R))).psi 0 1 =
      offset b₁ a b g t (R ^ 2) + left b t (R ^ 2) * u + right a b g t (R ^ 2) * star u := by
  have hdt : (dt:ℂ)^2 = 1/12 := by
    rw [← Complex.ofReal_pow,dt,Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : starRingEnd ℂ u * u = 10/9 := by
    rw [← Complex.normSq_eq_conj_mul_self,size]; norm_num
  simp only [push,stepVector,hdt,transverse]
  simp only [full,wave,yz0,mul_one,vec,Matrix.cons_val_one,Matrix.cons_val_zero]
  simp [offset,left,right,total,Complex.normSq_eq_conj_mul_self]
  linear_combination
    (-(starRingEnd ℂ g * g + 2*t^2)*b/12 - 4/361*(g*b-t*a)*starRingEnd ℂ g)
      * (R:ℂ)^2 * hu

/-- Recover a complex input from a real-linear combination with its conjugate. -/
def invert (l r x : ℂ) := (star l * x - r * star x) / (star l * l - star r * r)

theorem inverse (l r u : ℂ) (hne : star l * l - star r * r ≠ 0) :
    invert l r (l * u + r * star u) = u := by
  rw [invert,div_eq_iff hne]
  simp
  ring

/-- The single declared material loading, with the established optical radius.
Neither calibration constant uses the incoming phase. -/
def p₀ : ℝ := 1 / 16

/-- Squared transverse amplitude of the admitted receiver preparation. -/
def d₀ : ℝ := 722 / 5 * (10 / 9)

/-- Axial matter amplitude on the second prepared layer. -/
def sourceA := ac p₀

/-- Transverse matter amplitude on the second prepared layer. -/
def sourceB := bc p₀ 1

/-- Mixing coefficient evaluated on the prepared matter pair. -/
def ga := gamma sourceA sourceB

/-- Real response coefficient of the fixed preparation. -/
def bt := beta sourceA sourceB d₀

/-- Advanced axial matter amplitude for the fixed preparation. -/
def ma := aNext p₀ sourceA sourceB d₀

/-- Advanced transverse matter amplitude for the fixed preparation. -/
def mb := bNext p₀ sourceA sourceB d₀

/-- Direct coefficient of the calibrated receiver. -/
def L := left mb bt (722 / 5)

/-- Conjugate coefficient of the calibrated receiver. -/
def J := right ma mb ga bt (722 / 5)

theorem nonsingular : star L * L - star J * J ≠ 0 := by
  intro h
  have bad := congrArg Complex.re h
  norm_num [L,J,left,right,mb,ma,ga,bt,gamma,beta,aNext,bNext,coeff,
    sourceA,sourceB,ac,bc,A,B,p₀,d₀,Complex.normSq_apply,Complex.star_def,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] at bad

/-- First layer of the receiver experiment. -/
def initial := startLayer p₀ radius

/-- Second layer carrying the unknown complex multiplier. -/
def signal (u : ℂ) := finishLayer p₀ radius u

/-- Components of Psi only. The first two measurements identify the beat interval.
The transverse sample on layer 3 reports the phase two layers later. -/
def decode (x : C3) (y : ℂ) :=
  invert L J (y * star (x 0) / p₀ - offset sourceB ma mb ga bt (722/5))

/-- Recovered angular increment divided by the material beat interval. -/
def rate (x y : C3) (w : ℂ) :=
  let u := decode x w
  Real.arctan (-u.im/u.re) / delta (beat x) (beat y)

/-- Apply the same complex scalar to all three components. -/
def rotate (c : ℂ) (x : C3) : C3 := fun j => c * x j

theorem recovered {u c : ℂ} (size : Complex.normSq u = 10 / 9) (unit : star c * c = 1)
    {s t : Layer}
    (one : ActionBridge.stationary grid dt initial (signal u) s)
    (two : ActionBridge.stationary grid dt (signal u) s t) :
    decode (rotate c (initial.psi 0)) (c * t.psi 0 1) = u := by
  have hd : dt ≠ 0 := by unfold dt; positivity
  rw [ActionBridge.stationary_iff grid dt hd] at one two
  have hr : radius^2 = 722/5 := Real.sq_sqrt (by norm_num)
  have hz : Complex.normSq (u*radius) = d₀ := by
    rw [map_mul,size,Complex.normSq_ofReal,← sq,hr,d₀,mul_comm]
  have mid : s = full ma mb (ga*(u*radius)) (bt*(u*radius)-radius) :=
    one.trans (push_wave p₀ radius sourceA sourceB (u*radius) d₀ hz)
  have read : t.psi 0 1 = offset sourceB ma mb ga bt (722/5) + L*u + J*star u := by
    rw [two,mid]
    have h := later sourceA sourceB ma mb ga u radius bt size
    rw [hr] at h
    exact h
  have anchor : initial.psi 0 0 = (p₀:ℂ) := by simp [initial,startLayer,wave,vec,yz0]
  have cancel : c*t.psi 0 1 * star (rotate c (initial.psi 0) 0) / p₀ = t.psi 0 1 := by
    rw [rotate,anchor,star_mul,show star (p₀:ℂ) = p₀ by simp]
    apply (div_eq_iff (by norm_num [p₀] : (p₀:ℂ) ≠ 0)).mpr
    linear_combination (t.psi 0 1 * p₀) * unit
  rw [decode,cancel,read,add_assoc,add_sub_cancel_left]
  exact inverse L J u nonsingular

/-- Fourth-quadrant multipliers of the prescribed squared norm. -/
def admitted (u : ℂ) := Complex.normSq u = 10 / 9 ∧ 0 < u.re ∧ u.im < 0

theorem illuminated {u : ℂ} (ok : admitted u) : wellLit initial (signal u) := by
  apply active (by norm_num [p₀,domain]) (by unfold radius; positivity) _ ok.2.1 ok.2.2 ok.1
  rw [radius,Real.sq_sqrt (by norm_num)]
  norm_num [chi0]

theorem calibrated {u c : ℂ} (ok : admitted u) (unit : star c * c = 1)
    {s t : Layer}
    (one : ActionBridge.stationary grid dt initial (signal u) s)
    (two : ActionBridge.stationary grid dt (signal u) s t) :
    0 < delta (beat (rotate c (initial.psi 0))) (beat (rotate c ((signal u).psi 0))) ∧
    rate (rotate c (initial.psi 0)) (rotate c ((signal u).psi 0)) (c * t.psi 0 1) =
      frequency (view initial (signal u)) := by
  have clock : delta (beat (rotate c (initial.psi 0))) (beat (rotate c ((signal u).psi 0))) =
      (view initial (signal u)).clock := by
    unfold rotate
    rw [beat_invariant _ c unit,beat_invariant _ c unit,asSample]
    rfl
  have hv := (illuminated ok).2.2.2.2.2.1
  refine ⟨clock.symm ▸ hv.1, ?_⟩
  simp only [rate,recovered ok.1 unit one two,clock,frequency]
  rw [show (view initial (signal u)).line = _ from
    lineAngle p₀ (show 0 < radius by unfold radius; positivity) ok.2.1]

/-- The two forward stationary layers exist on the very same free history.
No stationarity, clock, propagation or frequency premise is supplied. -/
theorem material_measurement {u : ℂ} (ok : admitted u) :
    let f := freePath initial (signal u)
    wellLit initial (signal u) ∧
    (∀ c : ℂ, star c * c = 1 →
      let x := rotate c ((f 0).2.psi 0)
      let y := rotate c ((f 1).2.psi 0)
      let w := c * (f 3).2.psi 0 1
      decode x w = u ∧ 0 < delta (beat x) (beat y) ∧
      rate x y w = frequency (view initial (signal u))) := by
  intro f
  refine ⟨illuminated ok, ?_⟩
  have h₁ : f 1 = (initial,signal u) := nextLayer _ _
  have h₂ : f 2 = (signal u, push grid dt initial (signal u)) := by
    rw [show f 2 = ((f 1).2, push grid dt (f 1).1 (f 1).2) from live _ _ 1,h₁]
  have hd : dt ≠ 0 := by unfold dt; positivity
  have one : ActionBridge.stationary grid dt initial (signal u) (f 2).2 :=
    (ActionBridge.stationary_iff _ _ hd _ _ _).mpr (by rw [h₂])
  have two : ActionBridge.stationary grid dt (signal u) (f 2).2 (f 3).2 := by
    rw [ActionBridge.stationary_iff _ _ hd,
      show f 3 = ((f 2).2,push grid dt (f 2).1 (f 2).2) from live _ _ 2,h₂]
  intro c unit
  rw [h₁]
  exact ⟨recovered ok.1 unit one two,calibrated ok unit one two⟩

theorem witnesses : admitted low ∧ admitted high := by
  norm_num [admitted,low,high,Complex.normSq_apply]

end
end C19Pulse.Station.FacePickup.Receiver
