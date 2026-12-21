/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzztNativeSkeleton

/-! Supports the binary-movie formalization, beginning with `rival_shift_weight`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped NNReal ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
theorem rival_shift_weight (d : ℝ) (p : Option (ℝ × X)) (F : ℝ → Set X) (l : List ℝ) :
    frameWeight (rivalSkeleton C) (fun t => F (t-d)) (translatePrior d p) (l.map (·+d)) =
      frameWeight (rivalSkeleton C) F p l := by
  have eq (p) (t : ℝ) (y : X) : (rivalSkeleton C).step (translatePrior d p) (t+d) y=(rivalSkeleton
    C).step p t y := by
    cases p with
    | none => rfl
    | some q => obtain ⟨a,x⟩:=q;simp [rivalSkeleton,translatePrior,rivalStep]
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,frameWeight,add_sub_cancel_right];apply Finset.sum_congr rfl;intro y _
    rw [eq,←ih (some (t,y)),show t+d-d=t by ring];rfl
theorem no_jump_floor {t : ℝ} (ht : 0 ≤ t) (x : X) : 1-t*exits C x≤propM (generatorQ C) t x x := by
  let P := {closedPass C with a:=fun j => if j=x then 1 else 0,a0:=fun j => by split <;> norm_num}
  have low:=entrance_survives P x t ht
  have age : ageRow P t x=propM (generatorQ C) t x x := by
    unfold ageRow;simp [P,generatorQ,ite_mul];rfl
  have lossEq : loss P x=exits C x := by simp [P,closedPass,loss,exits]
  rw [age,lossEq] at low
  change (if x=x then (1:ℝ) else 0)≤_ at low
  simp only [ite_true] at low
  have le := mul_le_mul_of_nonneg_right low (Real.exp_pos (-(t*exits C x))).le
  rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,one_mul] at le
  linarith [Real.add_one_le_exp (-(t*exits C x))]
variable [MeasurableSpace X] [MeasurableSingletonClass X]
theorem native_stationary_path (seed : X) :
    ∃ μ : Measure (ℝ→X),IsProbabilityMeasure μ ∧ hiddenLaw (rivalSkeleton C) μ ∧
      (∀ d,μ.map (translatePath d)=μ) ∧ ∀ ν,hiddenLaw (rivalSkeleton C) ν→ν=μ := by
  classical
  obtain ⟨μ,pm,law,uniq⟩:=global_hidden_measure (rivalSkeleton C) seed
  refine ⟨μ,pm,law,?_,uniq⟩
  intro d;apply uniq;intro l hl F
  rw [Measure.map_apply (translate_meas d) (coordEvent_meas ..)]
  have eq : translatePath d ⁻¹' coordEvent F l=coordEvent (fun t => F (t-d)) (l.map
    (·+d)) := by ext f;simp [coordEvent,translatePath]
  rw [eq,law _ (hl.map (·+d) (fun a b h => by linarith)) _];exact rival_shift_weight C d none F l
omit [MeasurableSingletonClass X] in
theorem native_pin {μ : Measure (ℝ → X)} (law : hiddenLaw (rivalSkeleton C) μ) (x : X) :
    μ (pinPath 0 x)=ENNReal.ofReal (C.π x) := by
  classical
  have h:=hidden_weak_rectangles _ law (fun t i j
    => by rw [rival_instant];split <;> simp_all) [(0,{x})] (by simp [weakFrames])
  have eq : traceEvent [(0,({x}:Set X))]=pinPath 0 x := by ext f;simp [traceEvent,pinPath]
  rw [eq] at h;simpa [traceMass,rivalSkeleton,rivalStep,mul_ite] using h
omit [MeasurableSingletonClass X] in
theorem native_mismatch {μ : Measure (ℝ → X)} (law : hiddenLaw (rivalSkeleton C) μ) (a t : ℝ) (hat :
    a ≤ t) :
    μ {f | f a≠f t}≤ENNReal.ofReal ((t-a)*(∑ x,exits C x)) := by
  classical
  let D:=∑ x,exits C x
  let E (x : X) := traceEvent [(a,({x}:Set X)),(t,({x}:Set X)ᶜ)]
  have sub : {f : ℝ→X | f a≠f t}⊆⋃ x,E x := by
    intro f h;apply mem_iUnion.mpr;refine ⟨f a,?_⟩;simp [E,traceEvent,Ne.symm h]
  refine (measure_mono sub).trans ((measure_iUnion_le E).trans ?_);rw [tsum_fintype]
  have row (x : X) : (∑ y,if y=x then 0 else propM (generatorQ C) (t-a) x y)≤(t-a)*D := by
    have ident (y : X) (m : X→ℝ) : (if y=x then 0 else m y)+(if y=x then m y else
      0)=m y := by split <;> simp_all
    have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => ident y (propM (generatorQ C)
      (t-a) x))
    rw [Finset.sum_add_distrib] at eq
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,(native_flow C (t-a)
      (sub_nonneg.mpr hat) x).2.1] at eq
    have cap : exits C x≤D:=Finset.single_le_sum (fun i _ => (C.live i).le) (Finset.mem_univ x)
    linarith [no_jump_floor C (sub_nonneg.mpr hat) x,mul_le_mul_of_nonneg_left cap
      (sub_nonneg.mpr hat)]
  have term (x : X) : μ (E x)≤ENNReal.ofReal (C.π x*((t-a)*D)) := by
    have h := hidden_weak_rectangles _ law
      (fun u i j => by rw [rival_instant]; split <;> simp_all)
      [(a, ({x} : Set X)), (t, ({x} : Set X)ᶜ)] (by simp [weakFrames, hat])
    change μ (E x)=_ at h;rw [h]
    simp only [traceMass,rivalSkeleton,rivalStep,mem_singleton_iff,mem_compl_iff,
        mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [ENNReal.ofReal_mul (C.positive x).le];apply mul_le_mul_right
    have pos (y : X) : 0≤(if y=x then 0 else propM (generatorQ C) (t-a) x
      y) := by split <;> first | exact le_rfl | exact (native_flow C _ (sub_nonneg.mpr hat) x).1 y
    have w:=ENNReal.ofReal_le_ofReal (row x)
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => pos y)] at w
    convert w using 1;apply Finset.sum_congr rfl;intro y _;by_cases e : y=x <;> simp [e]
  apply (Finset.sum_le_sum (fun x _ => term x)).trans
  have dp : 0≤D:=Finset.sum_nonneg (fun i _ => (C.live i).le)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (C.positive x).le (mul_nonneg
    (sub_nonneg.mpr hat) dp)),←Finset.sum_mul,C.norm,one_mul]
theorem rival_cadlag_law (seed : X) : ∃ P : Measure (RegularPath X),IsProbabilityMeasure P ∧
    hiddenLaw (rivalSkeleton C) (P.map Subtype.val) ∧ (∀ t,P.map (timeShift t)=P) ∧
    ∀ Q : Measure (RegularPath X),hiddenLaw (rivalSkeleton C) (Q.map Subtype.val)→Q=P := by
  obtain ⟨μ,pm,law,stat,uniq⟩:=native_stationary_path C seed
  let P:=μ.map (takeRegular seed)
  have eq : P.map Subtype.val=μ:=modification_law seed (∑ x,exits C x) (Finset.sum_nonneg fun x _ =>
    (C.live x).le) (native_mismatch C law)
  refine ⟨P,(inferInstance : IsProbabilityMeasure (μ.map _)),eq ▸ law,?_,?_⟩
  · intro t;apply regular_law_ext;rw [Measure.map_map measurable_subtype_coe (timeShift_meas t),eq]
    change P.map (translatePath t ∘ Subtype.val)=μ
    rw [←Measure.map_map (translate_meas t) measurable_subtype_coe,eq,stat]
  · intro Q h;apply regular_law_ext;rw [eq];exact uniq _ h
end A62U12.Ideal
