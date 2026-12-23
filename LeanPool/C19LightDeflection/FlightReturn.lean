/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.FlightAngle

/-! # FlightReturn -/

@[expose] public section

/-! Forward and reverse crossings separated before summing in time
or subtracting the blank. The sign belongs to the total link current. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The sum of the current over all field components on a directed bond. -/
def stream (q : History) (n : ℕ) : Bond := fun i d => ∑ k, current q n k i d

variable (r : Run)

/-- The difference of a selected directional current accumulated over time. -/
def selected (f : ℝ → ℝ) (s : ℝ) (N : ℕ) : Bond := fun i d =>
  ∑ n ∈ Finset.range N, (f (stream (lit r s) n i d) - f (stream (blank r s) n i d))

/-- The selected signed crossing readout through the reachable aperture. -/
def direction (f : ℝ → ℝ) (t : ℤ) (w : Bond) (s : ℝ) (N : ℕ) :=
  plane (reach r.A (N + 1)) t w (selected r f s N)


theorem directionCover (f : ℝ → ℝ) (t : ℤ) (w : Bond) (s : ℝ) (N : ℕ)
    {D : Patch} (cover : reach r.A (N + 1) ⊆ D) :
    direction r f t w s N = plane D t w (selected r f s N) := by
  unfold direction plane
  apply Finset.sum_subset cover
  intro i _ hi
  have zero (d : C19Neighbor) : selected r f s N i d = 0 := by
    unfold selected
    apply Finset.sum_eq_zero
    intro n hn
    have lt := Finset.mem_range.mp hn
    have big := outside r s (n + 1) i (fun h => hi (reachMono r.A (by omega) h)) d
    have small := outside r s n i (fun h => hi (reachMono r.A (by omega) h)) d
    unfold transfer at big small
    rw [Finset.sum_range_succ,small,zero_add,Finset.sum_sub_distrib,sub_eq_zero] at big
    exact sub_eq_zero.mpr (congrArg f big)
  simp [zero]

theorem directionZero {b : ℤ} (f : ℝ → ℝ) (sym : reflected b r.A = r.A) (t : ℤ) (N : ℕ) :
    direction r f t (offset b) 0 N = 0 := by
  have x (n) : lit r 0 n = viewed b (lit r 0 n) := by
    simpa only [lit,sym] using packetMirror r.a r.e r.A r.c (b:=b) (s:=0) (Or.inr rfl) n
  have y (n) : blank r 0 n = viewed b (blank r 0 n) := by
    simpa [blank,reflected] using packetMirror r.a r.e ∅ r.c (b:=b) (s:=0) (Or.inr rfl) n
  have refl (i d) : selected r f 0 N i d = selected r f 0 N (mirror b i) (flipDir d) := by
    unfold selected
    apply Finset.sum_congr rfl
    intro n _
    have a : stream (lit r 0) n i d = stream (lit r 0) n (mirror b i) (flipDir d) :=
      Finset.sum_congr rfl fun k _ => currentMirror x n k i d
    have c : stream (blank r 0) n i d = stream (blank r 0) n (mirror b i) (flipDir d) :=
      Finset.sum_congr rfl fun k _ => currentMirror y n k i d
    rw [a,c]
  let R := reach r.A (N + 1)
  let D := R ∪ reflected b R
  have symD : reflected b D = D := by
    simp [D,reflected,Finset.image_union,Finset.image_image,Function.comp_def,twice,
      Finset.union_comm]
  have cover : R ⊆ D := Finset.subset_union_left
  rw [directionCover r f t _ _ _ cover]
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← symD]
  rw [plane,plane,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,offset,offset,
    ← mirroredNeighbor,armFlip,armFlip,← refl i d]
  split <;> ring

/-- The positive part of a scalar current. -/
def plus (x : ℝ) := max x 0
/-- The magnitude of the negative part of a scalar current. -/
def minus (x : ℝ) := max (-x) 0

theorem grossSplit (t : ℤ) (w : Bond) (s : ℝ) (N : ℕ) :
    direction r plus t w s N = scan r t w s N + direction r minus t w s N := by
  have v (x : ℝ) : plus x = x + minus x := by simp only [plus,minus,max_def]; split_ifs <;> linarith
  have k (i d) : selected r plus s N i d = transfer r s N i d + selected r minus s N i d := by
    rw [selected,transfer,selected,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [v,v,Finset.sum_sub_distrib]
    unfold stream
    ring
  unfold direction scan plane
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [k,mul_add]
  split <;> simp

/-- Only a convergent differentiable return record can be used to
convert the net slope this way. The sign selection can have a kink. -/
structure ReturnData (r : Run) (b t : ℤ) where
  /-- Reverse-crossing work as a function of source strength. -/
  power : ℝ → ℝ
  /-- The transverse first moment of reverse-crossing work. -/
  first : ℝ → ℝ
  powerLimit : ∀ᶠ s : ℝ in 𝓝 0, Tendsto (direction r minus t mass s) atTop (𝓝 (power s))
  firstLimit : ∀ᶠ s : ℝ in 𝓝 0, Tendsto (direction r minus t (offset b) s) atTop (𝓝 (first s))
  dp : DifferentiableAt ℝ power 0
  dm : DifferentiableAt ℝ first 0
  positive : 0 < light r t + power 0

variable {r} {b t : ℤ}
namespace ReturnData
variable (x : ReturnData r b t)

/-- The transverse center of the forward crossing signal. -/
def forwardCenter (s : ℝ) :=
  (collected (scan r t (offset b)) s + x.first s) / (collected (scan r t mass) s + x.power s)

/-- The correction to the signed center derivative from reverse crossing data. -/
def bias := (deriv x.first 0 - shift r b t * x.power 0) / (light r t + x.power 0)

theorem forwardLaw (sym : reflected b r.A = r.A) (h : Passage r b t) :
    (∀ᶠ s : ℝ in 𝓝 0,
      Tendsto (fun N => direction r plus t (offset b) s N / direction r plus t mass s N)
        atTop (𝓝 (x.forwardCenter s))) ∧
    x.forwardCenter 0 = 0 ∧ HasDerivAt x.forwardCenter (shift r b t + x.bias) 0 := by
  obtain ⟨B,hB⟩ := h.energy
  obtain ⟨C,hC⟩ := h.first
  have u := collect hB (scanStart r t mass) (smoothScan r t mass)
  have v := collect hC (scanStart r t (offset b)) (smoothScan r t (offset b))
  have z : collected (scan r t (offset b)) 0 = 0 := by
    simp [collected,sample,momentZero r sym]
  have zero : x.first 0 = 0 := by
    have f := x.firstLimit.self_of_nhds
    have eq : direction r minus t (offset b) 0 = fun _ => 0 :=
      funext fun N => directionZero r minus sym t N
    rw [eq] at f
    exact tendsto_nhds_unique f tendsto_const_nhds
  have p : 0 < collected (scan r t mass) 0 + x.power 0 := x.positive
  have d := u.2.1.add x.dp.hasDerivAt
  refine ⟨?_,by rw [forwardCenter,z,zero,add_zero,zero_div],?_⟩
  · filter_upwards [u.1,v.1,x.powerLimit,x.firstLimit,d.continuousAt.tendsto.eventually_const_lt p]
      with s hu hv hp hm pos
    simp_rw [grossSplit]
    exact (hv.add hm).div (hu.add hp) (ne_of_gt pos)
  · have a := h.positive.ne'
    have w := p.ne'
    convert (v.2.1.add x.dm.hasDerivAt).div d w using 1 <;> try rfl
    simp only [Pi.add_apply,z,zero,bias,shift,light]
    field_simp
    ring

theorem differenceLaw {u v : ℤ} (x : ReturnData r b u) (y : ReturnData r b v)
    (sym : reflected b r.A = r.A) (hu : Passage r b u) (hv : Passage r b v) :
    deriv (fun s => Real.arctan ((y.forwardCenter s - x.forwardCenter s) / separation u v)) 0 =
      deriv (headingAt r b u v) 0 + (y.bias - x.bias)/separation u v := by
  obtain ⟨_,zx,dx⟩ := x.forwardLaw sym hu
  obtain ⟨_,zy,dy⟩ := y.forwardLaw sym hv
  have z := (dy.sub dx).div_const (separation u v)
  have k := ((Real.hasDerivAt_arctan _).comp 0 z).deriv
  simp only [Pi.sub_apply,zy,zx,sub_zero,zero_div,Function.comp_def] at k
  rw [k,(twoPlanes r sym hu hv).2.deriv]
  ring

end ReturnData

end LightDeflection.Dynamic.Flyby
