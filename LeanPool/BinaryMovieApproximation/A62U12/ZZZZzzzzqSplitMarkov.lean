/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzhMarkovPast

/-! Supports the binary-movie formalization, beginning with `ray`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open scoped ENNReal
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
/-- Restrict a whole path to the indicated set of real times. -/
def ray (I : Set ℝ) (f : ℝ → S) : I→S := fun t => f t
omit [Fintype S] [MeasurableSingletonClass S] in
theorem ray_meas (I : Set ℝ) : Measurable (ray (S:=S) I) := Measurable.of_eval
    (fun t => measurable_pi_apply (t:ℝ))
/-- Coordinate cylinder fixing every value on the given finite index set. -/
def atom {I : Type*} (J : Finset I) (v : J → S) : Set (I→S) := J.restrict (π:=fun _ => S) ⁻¹' {v}
omit [Fintype S] in
theorem atom_meas {I : Type*} (J : Finset I) (v : J → S) : MeasurableSet (atom J v) :=
  (Finset.measurable_restrict _) (measurableSet_singleton _)
omit [Fintype S] in
theorem atom_ext [Finite S] {I : Type*} (P Q : Measure (I → S)) [IsFiniteMeasure P]
    (eq : ∀ (J : Finset I) (v : J → S), P (atom J v) = Q (atom J v)) : P=Q := by
  let : Fintype S := Fintype.ofFinite S
  let fam (J : Finset I) := P.map (J.restrict (π:=fun _ => S))
  have lim : IsProjectiveLimit P fam := fun _ => rfl
  apply lim.unique;intro J;apply Measure.ext_of_singleton;intro v
  rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
  exact (eq J v).symm.trans (Measure.map_apply (Finset.measurable_restrict _)
    (measurableSet_singleton _)).symm
omit [Fintype S] in
theorem joint_atom_ext [Finite S]
    {I J : Type*} (P Q : Measure ((I → S) × (J → S))) [IsFiniteMeasure P]
    (eq : ∀ (A : Finset I) (a : A → S) (B : Finset J) (b : B → S),
        P (atom A a ×ˢ atom B b) = Q (atom A a ×ˢ atom B b)) : P=Q := by
  let : Fintype S := Fintype.ofFinite S
  let row (V : Measure ((I→S)×(J→S))) (U : Set (I→S)) := (V.restrict (Prod.fst ⁻¹' U)).map Prod.snd
  let col (V : Measure ((I→S)×(J→S))) (U : Set (J→S)) := (V.restrict (Prod.snd ⁻¹' U)).map Prod.fst
  have rv (V : Measure ((I→S)×(J→S))) (A : Set (I→S)) {B : Set (J→S)} (mB :
    MeasurableSet B) : row V A B=V (A ×ˢ B) := by
    dsimp only [row];rw [Measure.map_apply measurable_snd mB,
        Measure.restrict_apply (mB.preimage measurable_snd)];congr 1;ext p;exact and_comm
  have cv (V : Measure ((I→S)×(J→S))) {A : Set (I→S)} (mA : MeasurableSet A) (B : Set
    (J→S)) : col V B A=V (A ×ˢ B) := by
    dsimp only [col];rw [Measure.map_apply measurable_fst mA,
        Measure.restrict_apply (mA.preimage measurable_fst)];rfl
  have re (A : Finset I) (a : A→S) : row P (atom A a)=row Q (atom A a) := by
    let _ : IsFiniteMeasure (row P (atom A a)) := by dsimp [row];infer_instance
    apply atom_ext;intro B b;rw [rv _ _ (atom_meas ..),rv _ _ (atom_meas ..),eq]
  have ce {B : Set (J→S)} (mB : MeasurableSet B) : col P B=col Q B := by
    let _ : IsFiniteMeasure (col P B) := by dsimp [col];infer_instance
    apply atom_ext;intro A a;rw [cv _ (atom_meas ..),cv _ (atom_meas ..),←rv _ _ mB,re,rv _ _ mB]
  apply Measure.ext_prod;intro A B mA mB;rw [←cv P mA B,ce mB,cv Q mA B]
open scoped Classical in
/-- Convert a finite coordinate assignment on a time domain into ordered state observations. -/
def observations {I : Set ℝ} (J : Finset I) (v : J → S) : List (Obs S) :=
  (J.sort (·≤·)).map (fun t : I => ((t:ℝ),if h : t∈J then {v ⟨t,h⟩} else univ))
omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem obs_info {I : Set ℝ} (J : Finset I) (v : J → S) :
    weakFrames (observations J v) ∧ (∀ o∈observations J
      v,o.1∈I) ∧ ray I ⁻¹' atom J v=traceEvent (observations J v) := by
  classical
  refine ⟨(J.pairwise_sort (·≤·)).map _ (fun _ _ h => h),?_,?_⟩
  · intro q h;obtain ⟨t,_,rfl⟩ := List.mem_map.mp h;exact t.property
  · ext f;change J.restrict (ray I f)=v ↔ ∀ q∈observations J v,f q.1∈q.2
    simp only [observations,List.forall_mem_map];constructor
    · intro h t ht;have mem : t∈J := by simpa using ht
      simpa [mem,ray] using congrFun h ⟨t,mem⟩
    · intro h;funext t;simpa [t.property,ray] using h t.val (by simp)
variable (K : Skeleton S)
omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pinned_trace (t : ℝ) (x : S) (p : Option (ℝ × S)) (l r : List (Obs S)) :
    traceMass K p (l++(t,{x})::r)=traceMass K p (l++[(t,{x})])*traceMass K (some (t,x)) r := by
  classical
  induction l generalizing p with
  | nil => simp [traceMass,mul_ite]
  | cons q l ih =>
    simp only [List.cons_append,traceMass,ih,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _;split <;> simp [mul_assoc]
/-- Event fixing the path state at the specified time. -/
def pinPath (t : ℝ) (x : S) := {f : ℝ→S | f t=x}
omit [Fintype S] in
theorem pinPath_meas [Finite S] (t : ℝ) (x : S) : MeasurableSet (pinPath t x) := by
  classical
  let := Fintype.ofFinite S
  exact
    measurableSet_eq_fun
        (measurable_pi_apply t) measurable_const
/-- Split a path into two closed rays, both containing time zero. -/
def twoRays (f : ℝ → S) := (ray (Iic 0) f,ray (Ici 0) f)
omit [Fintype S] [MeasurableSingletonClass S] in
theorem twoRays_meas : Measurable (twoRays (S:=S)) := (ray_meas _).prodMk (ray_meas _)
theorem time_zero_separates {μ : Measure (ℝ → S)} [IsFiniteMeasure μ] (law : hiddenLaw K μ)
    (diag : ∀ t x y, K.step (some (t,
      x)) t y = @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 1 0) (x : S) :
    let Q := μ.restrict (pinPath 0 x)
    μ (pinPath 0 x) • Q.map twoRays = (Q.map (ray (Iic 0))).prod (Q.map (ray (Ici 0))) := by
  classical
  intro Q
  let c:=μ (pinPath 0 x)
  let _ : IsFiniteMeasure (c • Q.map twoRays) := by
    have _ : IsFiniteMeasure Q := by dsimp [Q];infer_instance
    exact ⟨ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  apply joint_atom_ext;intro A a B b
  let l:=observations A a;let r:=observations B b
  obtain ⟨sl,pl,el⟩ := obs_info A a
  obtain ⟨sr,pr,er⟩ := obs_info B b
  have sorted (L R : List (Obs S)) (sL : weakFrames L) (sR : weakFrames R) (pL : ∀ q∈L,q.1≤0) (pR :
    ∀ q∈R,0≤q.1) :
      weakFrames (L++(0,{x})::R) := List.pairwise_append.mpr ⟨sL,List.pairwise_cons.mpr ⟨pR,
          sR⟩,fun q h k hk => by
        rcases List.mem_cons.mp hk with rfl|hh
        · exact pL q h
        · exact (pL q h).trans (pR k hh)⟩
  have ev (L R : List (Obs S)) : traceEvent (L++(0,{x})::R)=(traceEvent L ∩ traceEvent
    R) ∩ pinPath 0 x := by
    ext f
    change (∀ q∈L++(0,{x})::R,f q.1∈q.2) ↔ ((∀ q∈L,f q.1∈q.2) ∧ (∀ q∈R,f q.1∈q.2)) ∧ f 0=x
    simp only [List.forall_mem_append,List.forall_mem_cons,mem_singleton_iff];tauto
  have value (L R : List (Obs S)) (sL : weakFrames L) (sR : weakFrames R) (pL : ∀ q∈L,q.1≤0) (pR :
    ∀ q∈R,0≤q.1) :
      μ ((traceEvent L ∩ traceEvent R) ∩ pinPath 0
        x) = traceMass K none (L++[(0,{x})])*traceMass K (some (0,x)) R := by
    rw [←ev,hidden_weak_rectangles K law diag _ (sorted ..),pinned_trace]
    all_goals assumption
  have e0:=value [] [] (by exact List.Pairwise.nil) (by exact List.Pairwise.nil) (by simp) (by simp)
  have e1:=value l [] sl (by exact List.Pairwise.nil) pl (by simp)
  have e2:=value [] r (by exact List.Pairwise.nil) sr (by simp) pr
  have e3:=value l r sl sr pl pr
  have empty : traceEvent ([]:List (Obs S))=univ := by ext f;simp [traceEvent]
  simp only [empty,univ_inter,inter_univ,traceMass,List.nil_append,mul_one] at e0 e1 e2
  rw [_root_.smul_apply,Measure.map_apply twoRays_meas ((atom_meas ..).prod
    (atom_meas ..)),Measure.prod_prod,
    Measure.map_apply (ray_meas _) (atom_meas ..),Measure.map_apply (ray_meas _) (atom_meas ..)]
  simp only [Q,Measure.restrict_apply ((atom_meas ..).preimage (ray_meas _)),
    Measure.restrict_apply (((atom_meas ..).prod (atom_meas ..)).preimage twoRays_meas)]
  have pre : twoRays ⁻¹' (atom A a ×ˢ atom B b)=(ray (Iic 0) ⁻¹' atom A a) ∩ (ray
    (Ici 0) ⁻¹' atom B b) := rfl
  rw [pre,el,er,e3,e1,e2,e0,smul_eq_mul];ac_rfl
end A62U12.Ideal
