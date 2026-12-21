/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzqSplitMarkov
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzpObservedPrice

/-! Supports the binary-movie formalization, beginning with `tint`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
/-- Apply the Boolean state label at every time of a hidden path. -/
def tint (b : X → Bool) (f : ℝ → X) : Film := fun t => b (f t)
/-- Read the past ray in reverse time, holding the center value before the outward origin. -/
def backView (b : X → Bool) (m : Iic (0 : ℝ) → X) : Film := fun t => b (m ⟨min 0 (-t),show min 0
    (-t)≤0 from min_le_left _ _⟩)
/-- Read the future ray forward, using the center value at negative times. -/
def nextView (b : X → Bool) (m : Ici (0 : ℝ) → X) : Film := fun t => b
    (m ⟨max 0 t,show 0≤max 0 t from le_max_left _ _⟩)
omit [DecidableEq X] in
omit [Fintype X] in
theorem tint_meas [Finite X] (b : X → Bool) : Measurable (tint b) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval (fun t =>
        (measurable_of_countable b).comp (measurable_pi_apply t))
omit [DecidableEq X] in
omit [Fintype X] in
theorem backView_meas [Finite X] (b : X → Bool) : Measurable (backView b) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval (fun _ =>
        (measurable_of_countable b).comp (measurable_pi_apply _))
omit [DecidableEq X] in
omit [Fintype X] in
theorem nextView_meas [Finite X] (b : X → Bool) : Measurable (nextView b) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval (fun _ =>
        (measurable_of_countable b).comp (measurable_pi_apply _))
theorem leftRead_local {f g : Film} (eq : ∀ t, 0 ≤ t → f t = g t) (k u v z L J) :
    f ∈ leftRead k u v z L J ↔ g ∈ leftRead k u v z L J := by
  have e : pastEdge L f = pastEdge L g :=
    funext fun _ => congrArg Neg.neg (layer_local L (fun t ht _ => eq t ht) _)
  simp only [leftRead, mem_ofPred_eq, e]
theorem rightRead_local {f g : Film} (eq : ∀ t, 0 ≤ t → f t = g t) (k u v z R J) :
    f∈rightRead k u v z R J ↔ g∈rightRead k u v z R J := by
  have e : nextEdge R f=nextEdge R g := funext fun _ => layer_local R (fun t ht _ => eq t ht) _
  simp only [rightRead,mem_ofPred_eq,e,eq 0 le_rfl]
/-- Past rays passing the left flank with their first decoded time in the requested bounded set. -/
def leftOutcome (b : X → Bool) (k : ℕ) (u v z L : ℝ) (J : Set ℝ≥0) (E : Set ℝ) : Set (Iic
    (0:ℝ)→X) :=
  backView b ⁻¹' (leftRead k u v z L J ∩ (fun f => layer L f 1) ⁻¹' (E ∩ Icc 0 v))
/-- Future rays passing the right flank with their first decoded time in the requested bounded
set. -/
def rightOutcome (b : X → Bool) (k : ℕ) (u v z R : ℝ) (J : Set ℝ≥0) (E : Set ℝ) : Set (Ici
    (0:ℝ)→X) :=
  nextView b ⁻¹' (rightRead k u v z R J ∩ (fun f => layer R f 1) ⁻¹' (E ∩ Icc 0 u))
omit [DecidableEq X] in
omit [Fintype X] in
theorem lo_meas [Finite X] (b : X → Bool) (k u v z L) {J E} (mj : MeasurableSet J)
    (me : MeasurableSet E) :
    MeasurableSet (leftOutcome b k u v z L J E) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((leftRead_meas _ _ _ _ _ mj).inter ((me.inter measurableSet_Icc).preimage
        (layer_meas ..))).preimage (backView_meas b)
omit [DecidableEq X] in
omit [Fintype X] in
theorem ro_meas [Finite X] (b : X → Bool) (k u v z R) {J E} (mj : MeasurableSet J)
    (me : MeasurableSet E) :
    MeasurableSet (rightOutcome b k u v z R J E) := by
  classical
  let := Fintype.ofFinite X
  exact
    ((rightRead_meas _ _ _ _ _ mj).inter ((me.inter measurableSet_Icc).preimage
          (layer_meas ..))).preimage (nextView_meas b)
omit [DecidableEq X] in
omit [Fintype X] in
theorem filtered_rect [Finite X] (μ : Measure (ℝ → X)) (b : X → Bool) (k u v z L R) {J E F} (mj :
    MeasurableSet J)
    (me : MeasurableSet E) (mf : MeasurableSet F) :
    filteredTimes (μ.map (tint b)) k u v z L R J (E ×ˢ F)=μ
      ((ray (Iic 0) ⁻¹' leftOutcome b k u v z L J F) ∩ (ray
        (Ici 0) ⁻¹' rightOutcome b k u v z R J E)) := by
  classical
  let := Fintype.ofFinite X
  let A:=leftRead k u v z L J;let B:=rightRead k u v z R J
  have m : MeasurableSet (splitTime L R ⁻¹' ((E ×ˢ F) ∩ (Icc 0 u ×ˢ Icc 0 v))) :=((me.prod mf).inter
    (measurableSet_Icc.prod measurableSet_Icc)).preimage (splitTime_meas L R)
  rw [filteredTimes,Measure.restrict_apply (me.prod mf),Measure.map_apply (splitTime_meas
    ..) ((me.prod mf).inter (measurableSet_Icc.prod measurableSet_Icc)),
    Measure.restrict_apply m,Measure.map_apply (tint_meas b) (m.inter
      (((leftRead_meas _ _ _ _ _ mj).preimage backFilm_meas).inter (rightRead_meas _ _ _ _ _ mj)))]
  congr 1;ext f
  have l (t : ℝ) (h : 0≤t) : backView b (ray (Iic 0) f) t=backFilm (tint b
    f) t := by simp [backView,backFilm,tint,ray,min_eq_right (neg_nonpos.mpr h)]
  have r (t : ℝ) (h : 0≤t) : nextView b (ray
    (Ici 0) f) t=tint b f t := by simp [nextView,tint,ray,max_eq_right h]
  change (((layer R (tint b f) 1∈E ∧ layer L (backFilm (tint b f)) 1∈F) ∧
    layer R (tint b f) 1∈Icc 0 u ∧ layer L (backFilm
      (tint b f)) 1∈Icc 0 v) ∧ backFilm (tint b f)∈A ∧ tint b f∈B) ↔
    ((backView b (ray (Iic 0) f)∈A ∧ _ ∧ _) ∧ (nextView b (ray (Ici 0) f)∈B ∧ _ ∧ _))
  rw [show backView b (ray (Iic 0) f)∈A ↔ _ from leftRead_local l ..,
    show nextView b (ray (Ici 0) f)∈B ↔ _ from rightRead_local r ..]
  simp only [layer_local L (fun t ht _ => l t ht) 1,layer_local R (fun t ht _ => r t ht) 1]
  tauto
variable (C : Rival X) (b : X → Bool)
omit [DecidableEq X] in
theorem sum_pins (μ : Measure (ℝ → X)) {E : Set (ℝ → X)} (m : MeasurableSet E) (color : ∀ f ∈ E,
    b (f 0) = false) :
    μ E=∑ x : Inside (opp b),(μ.restrict (pinPath 0 (x:X))) E := by
  let ev (x : Inside (opp b)):=E ∩ pinPath 0 (x:X)
  have cover : (⋃ x,ev x)=E := by
    ext f
    simp only [mem_iUnion]
    constructor
    · exact fun ⟨_, h⟩ => h.1
    intro h;refine ⟨⟨f 0,?_⟩,h,rfl⟩;simp [opp,color f h]
  have dis : Pairwise (fun i j => Disjoint (ev i) (ev j)) := by
    intro i j ne;
    apply disjoint_left.mpr;
    intro f a b;
    apply ne;
    apply Subtype.ext;
    exact a.2.symm.trans b.2
  rw [←cover,measure_iUnion dis (fun i => m.inter (pinPath_meas ..)),tsum_fintype,cover]
  simp only [Measure.restrict_apply m,ev]
end A62U12.Ideal
