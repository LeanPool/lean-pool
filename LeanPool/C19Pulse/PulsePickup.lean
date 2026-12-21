/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.Comparison
public import LeanPool.C19Pulse.Observation

/-! # A material pickup one site beyond the prepared pulse receiver -/

@[expose] public section

namespace C19Pulse.Station.CircularSector.Pulse.Pickup
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.Line.Enclose.Rules
noncomputable section

/-- Longitudinal correction associated with the incident transverse amplitude. -/
def longitudinal (p : ℝ) (T : ℂ) := tailZ T amp * ac p / bc p 1

theorem frontR {N : ℕ} {T : ℂ} {p : ℝ} (u : Complex.normSq T = 1)
    (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) (k : ℕ) (hk : k + 1 ≤ N) :
    let P := run (launch s N T p) (k + 1)
    P.1.r (s+k+1) = 0 ∧ P.2.r (s+k) = longitudinal p T := by
  induction k with
  | zero =>
    have h := (emit u hp n s).1
    have l : (launch s N T p).2.r (s-1) = 0 :=
      (outside (T:=T) (N:=N) (p:=p) (s:=s) (j:=s-1) (by omega)).1.2.2.1
    have r : (launch s N T p).2.r (s+1) = 0 :=
      (outside (T:=T) (N:=N) (p:=p) (s:=s) (j:=s+1) (by omega)).1.2.2.1
    have o : (launch s N T p).1.r s = beforeR p T := by simp [launch,layer]
    change (launch s N T p).2.r (s+↑(0:ℕ)+1) = 0 ∧
      (step (launch s N T p)).2.r (s+↑(0:ℕ)) = _
    simp only [Nat.cast_zero,add_zero]
    refine ⟨r,?_⟩
    simp only [step,next,advance,h.area,h.b,h.r,stepSq,o,beforeR,strength,chi0]
    rw [bond,h.r,l,r,longitudinal]
    push_cast
    ring
  | succ k ih =>
    obtain ⟨old,back⟩ := ih (by omega)
    let P := run (launch s N T p) (k+1)
    let i := s+(k:ℤ)+1
    have tag := (travel u hp n s k (by omega)).1.1
    have a : P.2.r i = 0 := tag.1
    have b : P.2.r (i+1) = 0 := (tag.2.2 (i+1) (by unfold i; omega)).2.2.1
    have c : P.2.r (i-1) = longitudinal p T := by
      unfold i
      rw [add_sub_cancel_right]
      exact back
    have d : psi P i = 0 := by
      rw [show psi P i = _ from (travel u hp n s k (by omega)).2 i le_rfl]
      rw [deviceAt,ite_eq_right (by unfold i; omega : i ≠ s+N),emptyDial]
    have e : P.2.b i = 0 := congrArg (fun t : Device => t.2.2) d
    have f : P.1.r i = 0 := old
    rw [succ (launch s N T p) (k+1),Nat.cast_succ,← add_assoc s]
    change P.2.r (i+1) = 0 ∧ (step P).2.r i = _
    refine ⟨b,?_⟩
    simp only [step,next,advance,a,e,f,bond,b,c,stepSq,star_zero]
    ring

theorem incidentR {N : ℕ} {T : ℂ} {p : ℝ} (u : Complex.normSq T = 1)
    (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) :
    let P := run (launch s N T p) N
    (step P).2.r (s+N) = longitudinal p T + 4/361 * Z T * (p:ℂ)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨old,back⟩ := frontR u hp n s k le_rfl
  obtain ⟨h,_,_,e⟩ := receive u hp n s
  let P := run (launch s (k+1) T p) (k+1)
  let i := s+((k+1:ℕ):ℤ)
  have right : P.2.r (i+1) = 0 := (e (i+1) (by unfold i; omega)).2.2.1
  have left : P.2.r (i-1) = longitudinal p T := by
    unfold i
    rw [Nat.cast_succ,← add_assoc,add_sub_cancel_right]
    exact back
  have before : P.1.r i = 0 := by
    unfold i
    rw [Nat.cast_succ,← add_assoc]
    exact old
  change (step P).2.r i = _
  change Head P i T p at h
  simp only [step,next,advance,h.area,h.b,h.r,stepSq,before,strength,chi0]
  rw [bond,h.r,left,right,Complex.star_def]
  simp only [mul_one,Complex.conj_ofReal]
  push_cast
  ring

/-- With blank material downstream, its second response reads the receiver area. -/
theorem downstream {P : Block} {i : ℤ} {T : ℂ} {p : ℝ} (h : Head P i T p)
    (e : ∀ j, i < j → quiet P j) (c : psi P (i + 1) = 0) :
    (step (step P)).2.a (i + 1) = -2 / 361 * det (step P).2 i * star (Z T) := by
  have l := blankStep (j:=i+1) (P:=P) (e _ (by omega))
    (by rw [add_sub_cancel_right]; exact h.r) (e _ (by omega)) (Or.inr c)
  rw [add_sub_cancel_right,h.z] at l
  have a := blankStep (j:=i+1+1) (P:=P) (e _ (by omega))
    (by rw [add_sub_cancel_right]; exact (e _ (by omega)).2.2.1) (e _ (by omega))
    (Or.inl (by rw [add_sub_cancel_right]; simp [det,(e (i+1) (by omega)).2.2.1,
      (e (i+1) (by omega)).2.2.2]))
  rw [add_sub_cancel_right,(e (i+1) (by omega)).2.2.2] at a
  have d := blankTick (j:=i+1) (e _ (by omega))
  rw [c,show tick 0 = 0 from emptyDial 1] at d
  have f : (step P).2.a (i+1) = 0 := congrArg (fun t : Device => t.2.1) d
  have g : (step P).1.a (i+1) = 0 := congrArg (fun t : Device => t.1.1) d
  have b : det (step P).2 (i+1+1) = 0 := by simp [det,a.1,a.2]
  have j : det (step P).2 (i+1) = 0 := by simp [det,l.1,f]
  change advance dt ((step P).1.a (i+1)) ((step P).2.a (i+1))
    (-(localS (fields (step P).2) (i+1) : ℂ)*(step P).2.a (i+1) +
      2*strength*bond (det (step P).2) (i+1)*star ((step P).2.z (i+1))) = _
  rw [advance,g,f,l.2,bond,b,j,add_sub_cancel_right,stepSq,strength,chi0]
  push_cast
  ring

/-- Actual material inputs, with the same overall phase convention as the launch. -/
def meter (a b c d : ℂ) : ℝ :=
  ((5/4*d + 4/361*a^2*c)/b).re

/-- Offset recovered from four local and adjacent matter samples. -/
def offset (P : Block) (i : ℤ) : ℝ :=
  meter (P.2.a i) ((step P).2.a i) ((step P).2.b i) ((step (step P)).2.a (i+1))

theorem invert {p v : ℝ} {T : ℂ} (u : Complex.normSq T = 1) (hp : p ∈ domain) :
    meter p (ac p) (bc p 1)
      (-2 / 361 * ((longitudinal p T + 4 / 361 * Z T * (p : ℂ) ^ 2) * bc p 1 -
        tailZ T v * ac p) * star (Z T)) = v - amp := by
  have z : Z T * star (Z T) = (722/5:ℂ) := by
    rw [mul_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Zsize u]
    norm_num
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast (bounds hp).1.ne'
  have bn : bc p 1 ≠ 0 := by
    have k : (B p:ℂ)+Complex.I ≠ 0 := by
      intro q
      have := congrArg Complex.im q
      simp at this
    exact mul_ne_zero (neg_ne_zero.mpr k) (mul_ne_zero pn one_ne_zero)
  have an : ac p ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (by exact_mod_cast (constants hp).1.ne')) pn
  unfold meter longitudinal
  rw [add_mul,div_mul_cancel₀ _ bn]
  conv_rhs => rw [← Complex.ofReal_re (v-amp)]
  congr 1
  rw [div_eq_iff an,tailZ,tailZ,Complex.ofReal_sub]
  linear_combination ((5/4:ℂ)*(-2/361)*(((amp:ℂ)-v)*ac p +
    4/361*(p:ℂ)^2*bc p 1))*z

theorem recover {N : ℕ} {T : ℂ} {p : ℝ} (u : Complex.normSq T = 1)
    (hp : p ∈ domain) (n : 2 ≤ N) (s : ℤ) :
    offset (run (launch s N T p) N) (s + N) = boost p N - amp := by
  obtain ⟨h,_,k,e⟩ := receive u (bounds hp).1 n s
  have c : psi (run (launch s N T p) N) (s+N+1) = 0 := by
    cases N with
    | zero => omega
    | succ m =>
      have d := (travel u (bounds hp).1 n s m le_rfl).2 (s+↑(m+1)+1) (by omega)
      rw [deviceAt,ite_eq_right (by omega : s+↑(m+1)+1 ≠ s+↑(m+1)),emptyDial] at d
      exact d
  rw [offset,h.a,downstream h e c,det,incidentR u (bounds hp).1 n s,k,
    (h.clock u).1,(h.clock u).2]
  exact invert u hp

theorem offsetPatch {f : ℤ → Block} {P : Block} {a n : ℕ} {i : ℤ}
    (h : ∀ j : ℤ, i - ↑(a + n) - 2 ≤ j → j ≤ i + ↑(a + n) + 3 → f j = seed P a) :
    offset (run (stitch f) (a + n)) i = offset (run P n) i := by
  have c : matchAt (run (stitch f) (a+n)) (run P n) i :=
    atPatch fun j l r => h j (by omega) (by omega)
  have d : matchAt (step (run (stitch f) (a+n))) (step (run P n)) i := by
    rw [←succ,←succ,Nat.add_assoc]
    exact atPatch fun j l r => h j (by omega) (by omega)
  have e : matchAt (step (step (run (stitch f) (a+n)))) (step (step (run P n))) (i+1) := by
    rw [←succ,←succ,←succ,←succ,Nat.add_assoc a n, Nat.add_assoc a (n+1)]
    exact atPatch fun j l r => h j (by omega) (by omega)
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at c d e
  rw [offset,offset,c.2.1,d.2.1,d.2.2.1,e.2.1]

theorem sameWorld {p : ℝ} (hp : p ∈ domain) :
    let Q := run (world p) 4
    offset Q 34 = boost p 2 - amp ∧ offset Q 4 = boost p 4 - amp := by
  constructor
  · refine (offsetPatch (f:=patches p) (a:=2) (n:=2) (i:=34)
      (P:=launch 32 2 (mark 2) p) ?_).trans (recover (marked 2) hp (by decide : 2 ≤ 2) 32)
    intro j l r
    rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_left (by omega : j < 48)]
  · refine (offsetPatch (f:=patches p) (a:=0) (n:=4) (i:=4)
      (P:=launch 0 4 (mark 0) p) ?_).trans (recover (marked 0) hp (by decide : 2 ≤ 4) 0)
    intro j l r
    rw [patches,ite_eq_left (by omega : j < 16)]

/-- The clock uses only the receiver Psi beat. The known incident standard
and pulse normalization are calibration data, independent of the path. -/
def beatInterval (Q : Block) (i : ℤ) :=
  delta (beatTag Q i) (beatTag (step Q) i)

/-- Signal phase corrected by the pickup and normalized by the material beat. -/
def lineReading (Q : Block) (i : ℤ) :=
  phase (amp + offset Q i) / beatInterval Q i

/-- Relative frequency shift against the emission reference at station 64. -/
def inferredShift (Q : Block) (i : ℤ) :=
  (phase amp / beatInterval Q 64) / lineReading Q i - 1

theorem readMeter {p : ℝ} (hp : p ∈ domain) :
    let Q := run (world p) 4
    lineReading Q 34 = frequency (nowAt (world p) 34) ∧
    lineReading Q 4 = frequency (nowAt (world p) 4) ∧
    phase amp / beatInterval Q 64 = frequency (nowAt (world p) 64) := by
  obtain ⟨x,y⟩ := sameWorld hp
  have eqn (i : ℤ) : (nowAt (world p) i).clock = beatInterval (run (world p) 4) i := by
    rw [nowAt,valueEq]; rfl
  have line (i : ℤ) {T : ℂ} {v : ℝ} (h : Measured (run (world p) 4) i T p v) :
      frequency (nowAt (world p) i) = phase v / beatInterval (run (world p) 4) i := by
    unfold frequency
    rw [eqn,nowAt,valueEq,h.light]
  dsimp only [lineReading]
  rw [x,y,add_sub_cancel,add_sub_cancel,line 34 (nearTrip hp).finish,
    line 4 (farTrip hp).finish,line 64 (reference hp)]
  exact ⟨rfl,rfl,rfl⟩

theorem ordered {p : ℝ} (hp : p ∈ domain) :
    let Q := run (world p) 4
    0 < inferredShift Q 34 ∧ inferredShift Q 34 < inferredShift Q 4 := by
  obtain ⟨a,b,c⟩ := readMeter hp
  obtain ⟨_,_,_,pos,lt,_⟩ := VersionOne.observedFamily hp
  dsimp only [inferredShift]
  rw [a,b,c]
  exact ⟨pos,lt⟩

end
end C19Pulse.Station.CircularSector.Pulse.Pickup
