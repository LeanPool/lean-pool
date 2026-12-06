/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Scaling

/-!
# Cylinder in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace C185Grade
variable {I : Type*} [Fintype I]
/-- The configurations satisfying `x i < s * x j` along every directed edge. -/
def cone (R : I → I → Prop) (s : ℝ) : Set (I → ℝ) := {x | ∀ i j, R i j → x i < s*x j}
/-- The ordering constraints for edges whose depth difference is exactly one. -/
def orderCone (R : I → I → Prop) (d : I → ℕ) : Set (I → ℝ) :=
  {x | ∀ i j, R i j → d i=d j+1 → x i < x j}

omit [Fintype I] in
theorem meas_cone_public [Countable I] (R : I → I → Prop) (s : ℝ) : MeasurableSet (cone R s) := by
  simp only [cone,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_const.mul (measurable_pi_apply j))

/-- The real iid probability of the directed threshold constraints. -/
def raw (R : I → I → Prop) (μ : Measure ℝ) (s : ℝ) := (C185Collar.iid μ I).real (cone R s)
/-- The leading coefficient from the amplitude and the rescaled order-cone probability. -/
def coeff (R : I → I → Prop) (d : I → ℕ) (μ : Measure ℝ) (c : ℝ) :=
  amplitude d c * (Measure.pi fun i => base μ (d i)).real (orderCone R d)

theorem coefficient_identity {R : I → I → Prop} {d : I → ℕ} (D : Profile R d)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}
    (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) :
    raw R μ s = (amplitude d c*s^(∑ i, d i)) *
      (Measure.pi fun i => base μ (d i)).real (stretch d s ⁻¹' cone R s) := by
  let P := C185Collar.iid μ I
  let T := univ.pi (fun i => trunc s (d i))
  have hb : ∀ᵐ x ∂P, ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : I => μ) i).quasiMeasurePreserving.ae H.supported
  have eq : P.real (cone R s) = P.real (cone R s ∩ T) := by
    apply measureReal_congr; filter_upwards [hb] with x hx
    constructor
    · intro h; refine ⟨h,?_⟩
      have cap := profile_caps D hs.le (fun i => (hx i).2) h
      intro i _; by_cases hi : d i=0 <;> simp [trunc,hi,cap]
    · exact And.left
  have hc : 0≤amplitude d c := Finset.prod_nonneg fun i _ => by
    unfold weight
    split <;> linarith [H.slope]
  rw [raw,show (C185Collar.iid μ I).real (cone R s) = _ from eq,
    ←measureReal_restrict_apply (meas_cone_public R s)]
  change ((C185Collar.iid μ I).restrict _).real _ = _
  rw [scaled_box H hs h1 hr,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hc (pow_nonneg hs.le _)),
      Measure.map_apply _ (meas_cone_public R s)]
  · rfl
  · unfold stretch; fun_prop

omit [Fintype I] in
theorem scaled_order {R : I → I → Prop} {d : I → ℕ} (D : Profile R d) {s : ℝ} (hs : 0 < s)
  (h1 : s ≤ 1)
    {x : I → ℝ} (hx : ∀ i, x i ≤ 1) :
    (stretch d s x ∈ cone R s → x ∈ orderCone R d) ∧
    ((∀ i j, R i j → d j+1 < d i → s < x j) → x ∈ orderCone R d → stretch d s x ∈ cone R s) := by
  have eq (i j : I) (h : d i = d j+1) : stretch d s x i < s*stretch d s x j ↔ x i < x j := by
    unfold stretch; rw [h,pow_succ',←mul_assoc]; exact mul_lt_mul_iff_right₀ (by positivity)
  constructor
  · intro h i j r e; exact (eq i j e).mp (h i j r)
  · intro g h i j r; by_cases e : d i = d j+1
    · exact (eq i j e).mpr (h i j r e)
    · have hj := D.step _ _ r
      have hg := g _ _ r (by omega)
      have pw : s^(d i) ≤ s^(d j+2) := pow_le_pow_of_le_one hs.le h1 (by omega)
      calc
        _ ≤ s^(d i) := mul_le_of_le_one_right (pow_nonneg hs.le _) (hx i)
        _ ≤ s^(d j+2) := pw
        _ = (s*s^(d j))*s := by ring
        _ < (s*s^(d j))*x j := mul_lt_mul_of_pos_left hg (by positivity)
        _ = _ := by unfold stretch; ring
end C185Grade
