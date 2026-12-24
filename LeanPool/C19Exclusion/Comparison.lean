/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Record

/-! # Alternating tests and indistinguishable sums -/

@[expose] public section

noncomputable section

namespace C19Bell.DirectExclusion
open LeanDirac C19Born
open SpinDimension (mode)
open SpinTest (partner)
open NativePair (Data launch response)
open SharedCorner (record)

/-- The signed loop using directions i and j. -/
def loopWord (i j : Fin 3) (x : CubicalCell8) : CubicalCell8 :=
  cubicalGamma i (cubicalGamma j (cubicalGamma i (cubicalGamma j x)))

/-- Use the actual signed flips. No rotation angle is assumed. -/
theorem loop_sign (i j : Fin 3) (ne : i ≠ j) (x : CubicalCell8) :
    loopWord i j x = -x := by
  unfold loopWord
  rw [cubical_gamma_anticommute i j ne, cubical_gamma_square, cubical_gamma_square]
  rfl

/-- Whatever bilinear operation is tried, the two minus signs cancel.
This applies componentwise, including to a table of pair amplitudes. -/
theorem joint_loop {E : Type} [AddCommGroup E] [Module ℂ E]
    (B : CubicalCell8 →ₗ[ℂ] CubicalCell8 →ₗ[ℂ] E)
    (i j : Fin 3) (ne : i ≠ j) (x y : CubicalCell8) :
    B (loopWord i j x) (loopWord i j y) = B x y := by
  simp only [loop_sign i j ne,map_neg,LinearMap.neg_apply,neg_neg]

/-- Applying the same loop to a putative single output word cannot
represent the joint action on a nonzero bilinear pair. This does not
require a scalar pair or a two-index pair to transform as one word. -/
theorem one_word (B : CubicalCell8 →ₗ[ℂ] CubicalCell8 →ₗ[ℂ] CubicalCell8)
    (i j : Fin 3) (ne : i ≠ j) (x y : CubicalCell8) :
    B (loopWord i j x) (loopWord i j y) = loopWord i j (B x y) ↔ B x y = 0 := by
  rw [joint_loop B i j ne,loop_sign i j ne]
  constructor
  · intro e
    funext a
    exact Exchange.self_neg_zero (congrFun e a)
  · intro e
    rw [e,neg_zero]

/-- Complex bilinear tests of complete cubical words. -/
abbrev Test := CubicalCell8 →ₗ[ℂ] CubicalCell8 →ₗ[ℂ] ℂ

/-- Restrict only the inputs. Both lower spinor components are retained. -/
def amp (B : Test) (b : Bool) (k : LatticeMomentum) (u v : UniformCell2) :=
  B (mode b k u) (mode b k v)

/-- Vanishing on repeated inputs. -/
def diagonal (B : Test) (b : Bool) (k : LatticeMomentum) : Prop :=
  ∀ w, amp B b k w w = 0

/-- The diagonal alone forces the relative minus sign. -/
theorem exchange_sign (B : Test) (b : Bool) (k : LatticeMomentum) :
    diagonal B b k ↔ ∀ u v, amp B b k u v = -amp B b k v u := by
  constructor
  · intro d u v
    have e := d (u + v)
    simp only [amp,map_add,LinearMap.add_apply] at e
    change amp B b k u u + amp B b k v u + (amp B b k u v + amp B b k v v) = 0 at e
    rw [d u,d v,zero_add,add_zero,add_comm] at e
    exact eq_neg_iff_add_eq_zero.mpr e
  · intro e w
    exact Exchange.self_neg_zero (e w w)

/-- Classify *all* bilinear tests on either common positive-frequency
sector. The coefficient may be zero. The ordered two-path reading is
used as a basis for comparison only. -/
theorem classification {h : ℝ} (hh : 0 < h) (B : Test) (b : Bool) (k : LatticeMomentum) :
    diagonal B b k ↔
      ∃! c : ℂ, ∀ u v, amp B b k u v = c * record h u v := by
  let x : UniformCell2 := ![1,0]
  let y : UniformCell2 := ![0,1]
  have expand (u : UniformCell2) : mode b k u = u 0 • mode b k x + u 1 • mode b k y := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [x,y]
  have nz : (128:ℂ)*(h:ℂ)^6 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))
  constructor
  · intro d
    have a := (exchange_sign B b k).mp d y x
    have dx := d x
    have dy := d y
    refine ⟨amp B b k x y / (128*(h:ℂ)^6),?_,?_⟩
    · intro u v
      rw [SharedCorner.recorded,← mul_assoc,div_mul_cancel₀ _ nz]
      unfold amp at a dx dy ⊢
      rw [expand u,expand v]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,dx,dy,a,Exchange.det]
      ring
    · intro c hc
      apply (eq_div_iff nz).mpr
      have r := hc x y
      rw [SharedCorner.recorded,show Exchange.det x y = 1 by simp [Exchange.det,x,y],mul_one] at r
      exact r.symm
  · rintro ⟨c,hc,_⟩ w
    rw [hc,SharedCorner.recorded,Exchange.repeated,mul_zero,mul_zero]

/-- Once one component passes the diagonal test, either it vanishes
on this entire sector or it accepts every nonzero opposite-spin pair. -/
theorem opposite_iff {h : ℝ} (hh : 0 < h) (B : Test) (b : Bool) (k : LatticeMomentum)
    (d : diagonal B b k) {u : UniformCell2} (hu : u ≠ 0) :
    amp B b k u (partner u) ≠ 0 ↔ ∃ v w, amp B b k v w ≠ 0 := by
  obtain ⟨c,hc,_⟩ := (classification hh B b k).mp d
  constructor
  · exact fun e => ⟨u,partner u,e⟩
  · rintro ⟨v,w,ok⟩
    rw [hc] at ok ⊢
    exact mul_ne_zero (left_ne_zero_of_mul ok) (SharedCorner.controls hh hu b k).2.1

/-- Any symmetric reading agreeing with a bilinear pair amplitude
on all spin inputs must be zero there if the diagonal is dark. -/
private theorem erase (B : Test) (b : Bool) (k : LatticeMomentum) (d : diagonal B b k)
    (R : UniformCell2 → UniformCell2 → ℂ)
    (sym : ∀ u v, R u v = R v u) (agree : ∀ u v, R u v = amp B b k u v) :
    ∀ u v, R u v = 0 := by
  intro u v
  apply Exchange.self_neg_zero
  calc
    R u v = amp B b k u v := agree u v
    _ = -amp B b k v u := (exchange_sign B b k).mp d u v
    _ = -R u v := by rw [← agree v u, sym v u]

/-- The common loading rule can process all eight addresses and can
choose both layers of both fields. The entire lattice history is
available. The same conclusion holds with single-input and background
controls subtracted. Neither the loading nor the reader need be linear. -/
theorem native_zero (h : ℝ) (bg : Data) (load : CubicalCell8 → Data)
    (read : History → ℂ) (b : Bool) (k : LatticeMomentum) (B : Test) (d : diagonal B b k) :
    let L := fun v => load (mode b k v)
    let raw := fun u v => read (launch h bg (L u) (L v))
    let mixed := fun u v => response h bg (L u) (L v) read
    ((∀ u v, raw u v = amp B b k u v) → ∀ u v, raw u v = 0) ∧
    ((∀ u v, mixed u v = amp B b k u v) → ∀ u v, mixed u v = 0) := by
  intro L raw mixed
  constructor
  · apply erase B b k d raw
    intro u v
    exact congrArg read (NativePair.labels h bg L u v read).2.2.1
  · exact erase B b k d mixed (fun u v => (NativePair.mixed h bg (L u) (L v) read).1)

/-- A single opposite-spin pair already witnesses the obstruction.
For a nonzero alternating target, at least one ordering is missed by
at least its full amplitude. This bound needs no linearity of the meter. -/
theorem order_error (h : ℝ) (bg : Data) (load : CubicalCell8 → Data)
    (read : History → ℂ) (b : Bool) (k : LatticeMomentum) (u v : UniformCell2)
    (z : ℂ) :
    let L := fun w => load (mode b k w)
    let R := fun a c => read (launch h bg (L a) (L c))
    ‖z‖ ≤ ‖R u v - z‖ ∨ ‖z‖ ≤ ‖R v u - (-z)‖ := by
  intro L R
  have same : R u v = R v u := congrArg read (NativePair.labels h bg L u v read).2.2.1
  have t := norm_sub_le (R v u - (-z)) (R u v - z)
  rw [show R v u - (-z) - (R u v - z) = 2*z by rw [same]; ring, norm_mul] at t
  norm_num at t
  by_contra! small
  rw [sub_neg_eq_add] at small
  linarith only [small.1,small.2,t]

/-- The actual ordered memory record passes both spin tests. The
identical-spin matter response is still nonzero. No meter on a common
additive launch can reproduce this record in both input orders. -/
theorem comparison {h : ℝ} (hh : 0 < h) (bg : Data) (load : CubicalCell8 → Data)
    (read : History → ℂ) (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    let v := partner u
    let L := fun w => load (mode b k w)
    let R := fun a c => read (launch h bg (L a) (L c))
    LinearIndependent ℂ ![mode b k u,mode b k v] ∧
    record h u u = 0 ∧ record h u v ≠ 0 ∧
    Creation.electron b k (C19Pauli.Receiver.transverse (SharedCorner.changeP h u u)) ≠ 0 ∧
    (‖record h u v‖ ≤ ‖R u v - record h u v‖ ∨
      ‖record h u v‖ ≤ ‖R v u - record h v u‖) ∧
    ¬ (R u v = record h u v ∧ R v u = record h v u) := by
  intro v L R
  obtain ⟨same,diff,sign,_,_,matter,_⟩ := SharedCorner.controls hh hu b k
  have rev : record h v u = -record h u v := sign
  have err := order_error h bg load read b k u v (record h u v)
  refine ⟨SpinDimension.opposite b k hu,same,diff,matter,by rw [rev]; exact err,?_⟩
  rintro ⟨a,c⟩
  have e : R u v = R v u := congrArg read (NativePair.labels h bg L u v read).2.2.1
  exact diff (Exchange.self_neg_zero (a.symm.trans (e.trans (c.trans rev))))

open Complex (I)

/-- For every relative phase on the opposite-spin input, even zero,
two equal-strength inputs on one spin ray have the same sum.
The latter pair has relative phase π/2. This identity concerns the
input decomposition, without a dynamical phase adjustment. -/
theorem same_total (b : Bool) (k : LatticeMomentum) (u : UniformCell2)
    (z : ℂ) (hz : Complex.normSq z = 1) :
    ∃ w : UniformCell2, Angles.size w = Angles.size u ∧
      Angles.size (I • w) = Angles.size u ∧ Angles.size (z • partner u) = Angles.size u ∧
      mode b k w + mode b k (I • w) = mode b k u + mode b k (z • partner u) := by
  let a := (1 - I) / 2
  let t := u + z • partner u
  have norm (c : ℂ) (v : UniformCell2) :
      Angles.size (c • v) = Complex.normSq c * Angles.size v := by
    simp [Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,mul_add]
  have ha : Complex.normSq a = 1/2 := by
    norm_num [a,Complex.normSq_apply,div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
  have ht : Angles.size t = 2 * Angles.size u := by
    have e : Angles.size t = (1 + Complex.normSq z) * Angles.size u := by
      simp [t,partner,Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,
        Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring!
    rw [e,hz,one_add_one_eq_two]
  have hw : Angles.size (a • t) = Angles.size u := by rw [norm,ha,ht]; ring
  refine ⟨a • t,hw,by rw [norm,hw]; simp,by rw [norm,hz,(SpinTest.other_axis u).1,one_mul],?_⟩
  rw [← map_add,← map_add]
  apply congrArg
  change a • t + I • a • t = t
  rw [smul_smul,← add_smul,show a + I*a = 1 by
    unfold a
    linear_combination -1/2 * Complex.I_sq,one_smul]

/-- Even a sign-blind rule on the entire freely evolving history
cannot distinguish these decompositions if only the sum is loaded. -/
theorem same_decision (h : ℝ) (prep : CubicalCell8 → Data) (accept : History → Prop)
    (b : Bool) (k : LatticeMomentum) (u : UniformCell2) (z : ℂ) (hz : Complex.normSq z = 1) :
    let start := fun x y => prep (mode b k x + mode b k y)
    let f := fun x y => run h (start x y).1 (start x y).2
    ∃ w : UniformCell2, Angles.size w = Angles.size u ∧
      LeanEinstein.Stage1.FreelyEvolves h (f w (I • w)) ∧
      f w (I • w) = f u (z • partner u) ∧
      (accept (f w (I • w)) ↔ accept (f u (z • partner u))) := by
  intro start f
  obtain ⟨w,hw,_,_,total⟩ := same_total b k u z hz
  have e : f w (I • w) = f u (z • partner u) := by simp only [f,start,total]
  exact ⟨w,hw,free _ _ _,e,by rw [e]⟩

end C19Bell.DirectExclusion
