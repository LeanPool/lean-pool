/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Comparison

/-! # Exact kernel, opposite spin and the limit of combined input -/

@[expose] public section

noncomputable section

namespace C19Bell.CornerPair
open LeanDirac (UniformCell2 CubicalCell8 cubicalCoboundaryAxis cubicalAxisBit
  cubicalIncidenceSign cubicalFlip cubicalBit0 cubicalBit1 cubicalBit2 cubicalFlip0 cubicalFlip1
  cubicalFlip2 LatticeMomentum)
open C19Born LeanEinstein.V37Substrate LeanEinstein.Stage1
open Creation (raiseBits)
open C19Pauli.Action (lift2)
open SpinTest (partner)
open SpinDimension (mode)

/-- Weighted exterior creation anticommutes on the oriented cube. -/
theorem exchange (u v : C3) (w : CubicalCell8) :
    raiseBits u (raiseBits v w) = -raiseBits v (raiseBits u w) :=
  Creation.exchange u v w

/-- The entire cube word after both raises. The two-bit entries give
the V3.7 area with its native component order. -/
theorem components (u v : C3) (w : CubicalCell8) :
    raiseBits u (raiseBits v w) =
      ![0,0,0,wedge u v 2 * w 0,0,wedge u v 1 * w 0,wedge u v 0 * w 0,
        wedge u v 0 * w 1 - wedge u v 1 * w 2 + wedge u v 2 * w 4] := by
  funext j
  fin_cases j <;>
    simp [raiseBits,Fin.sum_univ_succ,cubicalCoboundaryAxis,cubicalAxisBit,
      cubicalBit0,cubicalBit1,cubicalBit2,cubicalFlip,cubicalFlip0,cubicalFlip1,
      cubicalFlip2,cubicalIncidenceSign,wedge] <;> ring

/-- The three entries of degree two in oriented order. -/
def twoBits (w : CubicalCell8) : C3 := ![w 6,w 5,w 3]

theorem area (u v : C3) (w : CubicalCell8) :
    twoBits (raiseBits u (raiseBits v w)) = fun i => wedge u v i * w 0 := by
  rw [components]
  funext i
  fin_cases i <;> rfl

/-- The native χ,Ψ area before the bond sum. -/
theorem native_area (q : C19Born.Field) (x : Site) (w : CubicalCell8) :
    twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w)) =
      (fun i => InfiniteDynamics.W q x i * w 0) :=
  area _ _ _

/-- The native memory meter uses Ψ on two time layers. -/
theorem native_memory (p q : C19Born.Field) (x : Site) (w : CubicalCell8) :
    raiseBits (p.psi x) (raiseBits (q.psi x) w) 6 = Arrival.memory p q x * w 0 :=
  congrFun (area (p.psi x) (q.psi x) w) 0

/-- The native area and two-layer memory identities. -/
theorem native (p q : C19Born.Field) (x : Site) (w : CubicalCell8) :
    twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w)) =
      (fun i => InfiniteDynamics.W q x i * w 0) ∧
    raiseBits (p.psi x) (raiseBits (q.psi x) w) 6 = Arrival.memory p q x * w 0 := by
  exact ⟨native_area q x w, native_memory p q x w⟩

theorem bonds (q : C19Born.Field) (w : CubicalCell8) (root : w 0 = 1) :
    lap (fun x => twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w))) = areaLap q := by
  have a (x) : twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w)) = InfiniteDynamics.W q x := by
    rw [native_area q x w,root]
    simp
  simp only [areaLap, a]

/-- Use precisely the transverse embedding of the single-mode inputs.
There is no subtraction or spin selector in this definition. -/
def pair (u v : UniformCell2) (w : CubicalCell8) :=
  raiseBits (lift2 u) (raiseBits (lift2 v) w)

theorem amplitude (u v : UniformCell2) (w : CubicalCell8) :
    pair u v w = ![0,0,0,0,0,0,Exchange.det u v * w 0,Exchange.det u v * w 1] := by
  unfold pair
  rw [components]
  simp [wedge,lift2,Exchange.det]

theorem spin_test {u : UniformCell2} (hu : u ≠ 0) (w : CubicalCell8) :
    pair u u w = 0 ∧ pair (partner u) u w = -pair u (partner u) w ∧
    pair u (partner u) w 6 = (Angles.size u : ℂ) * w 0 ∧
    (pair u (partner u) w = 0 ↔ w 0 = 0 ∧ w 1 = 0) := by
  have nz := Complex.ofReal_ne_zero.mpr (Angles.size_pos hu).ne'
  refine ⟨Creation.twice _ _,exchange _ _ _,?_,?_⟩
  · rw [amplitude,SpinTest.partner_determinant u]
    rfl
  rw [amplitude,SpinTest.partner_determinant u]
  constructor
  · intro e
    exact ⟨(mul_eq_zero.mp (congrFun e 6)).resolve_left nz,
      (mul_eq_zero.mp (congrFun e 7)).resolve_left nz⟩
  · rintro ⟨a,b⟩
    funext i
    fin_cases i <;> simp [a,b]

/-- Vanishing as an operator does not depend on choosing a blank word. -/
theorem zero_iff (u v : UniformCell2) : pair u v = 0 ↔ Exchange.det u v = 0 := by
  constructor
  · intro e
    have a := congrFun e (fun _ => 1)
    rw [amplitude] at a
    have c : Exchange.det u v * 1 = 0 := congrFun a 6
    simpa using c
  · intro e
    funext w j
    rw [amplitude,e]
    fin_cases j <;> simp

private theorem dep {u v : UniformCell2} (hu : u ≠ 0) :
    Exchange.det u v = 0 ↔ ∃ z : ℂ, v = z • u := by
  unfold Exchange.det
  constructor
  · intro e
    by_cases h : u 0 = 0
    · have t : u 1 ≠ 0 := by
        intro a
        apply hu
        funext i
        fin_cases i <;> assumption
      have c : v 0 = 0 := (mul_eq_zero.mp (by
        rw [h,zero_mul] at e
        exact (sub_eq_zero.mp e).symm : u 1 * v 0 = 0)).resolve_left t
      refine ⟨v 1 / u 1,?_⟩
      funext i
      fin_cases i
      · simp [Pi.smul_apply,h,c]
      · exact (div_mul_cancel₀ (v 1) t).symm
    refine ⟨v 0 / u 0,?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ (v 0) h).symm
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination e
  · rintro ⟨z,rfl⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

/-- Same k and same copy. Proportionality compares all eight entries
of the embedded Dirac modes, including their lower components. -/
theorem dirac_iff (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0)
    (v : UniformCell2) :
    pair u v = 0 ↔ ∃ z : ℂ, mode b k v = z • mode b k u := by
  rw [zero_iff,dep hu]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,map_smul _ _ _⟩
  · rintro ⟨z,e⟩
    refine ⟨z, SpinDimension.mode_injective b k ?_⟩
    rw [map_smul, e]

/-- Compare a composition with the ordered two-sample V3.7 readout.
The native experiment has distinct paths. No pair operator enters it. -/
theorem live_record (h : ℝ) (u v : UniformCell2) (w : CubicalCell8) :
    let f := SharedCorner.flow h u v
    FreelyEvolves h f ∧
    raiseBits ((f 2).psi (Optics.tip 0)) (raiseBits ((f 3).psi (Optics.tip 0)) w) 6 =
      128 * (h:ℂ)^6 * pair u v w 6 := by
  intro f
  refine ⟨SharedCorner.live h u v,?_⟩
  rw [native_memory (f 2) (f 3) (Optics.tip 0) w]
  change SharedCorner.record h u v * w 0 = _
  rw [SharedCorner.recorded,amplitude]
  change 128 * (h:ℂ)^6 * Exchange.det u v * w 0 =
    128 * (h:ℂ)^6 * (Exchange.det u v * w 0)
  ring

/-- Two successive raises have the algebraic exclusion property.
Using the actual one-electron word as the input of a single raise is
a different claim. The last conjunct rules out that identification. -/
theorem verdict (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    pair u u = 0 ∧ pair u (partner u) ≠ 0 ∧
    pair (partner u) u = -pair u (partner u) ∧
    LinearIndependent ℂ ![mode b k u,mode b k (partner u)] ∧
    ¬ ∃ choose : UniformCell2 → Creation.Weights, ∀ v : UniformCell2, v ≠ 0 →
      raiseBits (choose v) (mode b k v) = 0 ∧
      raiseBits (choose v) (mode b k (partner v)) ≠ 0 := by
  refine ⟨funext (fun w => (spin_test hu w).1),?_,funext (fun w => (spin_test hu w).2.1),
    SpinDimension.opposite b k hu,Creation.no_exclusion b k⟩
  rw [Ne,zero_iff,SpinTest.partner_determinant u]
  exact Complex.ofReal_ne_zero.mpr (Angles.size_pos hu).ne'

end C19Bell.CornerPair

namespace C19Bell.CornerPair
open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Born SpinDimension NativePair
open SpinTest (partner)
open Complex (I)

/-- The pair test is unambiguous on every positive-shell word of a fixed copy. -/
theorem full_sector (b : Bool) (k : LatticeMomentum) (x y : CubicalCell8)
    (hx : x ∈ copySpace b) (ex : shell8 k x) (hy : y ∈ copySpace b) (ey : shell8 k y)
    (nx : x ≠ 0) :
    ∃ u v : UniformCell2, mode b k u = x ∧ mode b k v = y ∧
      (∀ a, mode b k a = x → a = u) ∧ (∀ a, mode b k a = y → a = v) ∧
      (pair u v = 0 ↔ ∃ z : ℂ, y = z • x) ∧
      pair u (partner u) ≠ 0 ∧ LinearIndependent ℂ ![x,mode b k (partner u)] := by
  obtain ⟨u,rfl⟩ := (characterize b k x).mpr ⟨hx,ex⟩
  obtain ⟨v,rfl⟩ := (characterize b k y).mpr ⟨hy,ey⟩
  have injective := mode_injective b k
  have hu : u ≠ 0 := fun e => nx (by rw [e,map_zero])
  have t := verdict b k hu
  exact ⟨u, v, rfl, rfl, fun _ e => injective e, fun _ e => injective e,
    dirac_iff b k hu v, t.2.1, t.2.2.2.1⟩

/-- Even a decision on the entire history cannot recover pair vanishing
from a single total word. The counterexample uses equal nonzero input sizes.
Separate paths or separately stored inputs lie outside this statement. -/
theorem no_sum_decision (h : ℝ) (prep : CubicalCell8 → Data) (b : Bool)
    (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    let start := fun x y => prep (mode b k x + mode b k y)
    let f := fun x y => run h (start x y).1 (start x y).2
    ¬ ∃ accept : History → Prop, ∀ x y : UniformCell2,
      Angles.size x = Angles.size u → Angles.size y = Angles.size u →
      (accept (f x y) ↔ pair x y ≠ 0) := by
  intro start f
  rintro ⟨accept,rule⟩
  obtain ⟨w,hw,hi,hp,eq⟩ := DirectExclusion.same_total b k u 1 (by simp)
  rw [one_smul] at hp eq
  have same : f w (I • w) = f u (partner u) := by simp only [f,start,eq]
  have yes := (rule u (partner u) rfl hp).mpr (verdict b k hu).2.1
  rw [← same] at yes
  apply (rule w (I • w) hw hi).mp yes
  rw [zero_iff]
  simp only [Exchange.det,Pi.smul_apply,smul_eq_mul]
  ring

end C19Bell.CornerPair
