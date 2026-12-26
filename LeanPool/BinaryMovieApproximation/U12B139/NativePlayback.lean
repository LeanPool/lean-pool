/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B139.NativeGaps

/-! Stationary sampled native skeleton, mixed over the exact joint
increments of the retained epoch experiment. The hidden equality will then
project along the literal binary observation, rather than along a proxy test. -/

@[expose] public section
namespace U12B139
open Finset Set MeasureTheory ProbabilityTheory A62U12 A62U12.Path A62U12.Flow
  A62U12.Ideal U12B105 U12B136
open scoped NNReal ENNReal
noncomputable section

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Read the path at the tuple of specified times. -/
def tupleRead {n : ℕ} (s : Fin n → ℝ) (f : ℝ → X) : Fin n→X :=
  fun i=>f (s i)

omit [Fintype X] [MeasurableSingletonClass X] in
theorem tupleRead_meas {n : ℕ} (s : Fin n → ℝ) : Measurable (tupleRead (X:=X) s) :=
  Measurable.of_eval (fun i=>measurable_pi_apply (s i))

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem trace_tuple_mass (K : Skeleton X) (p : Option (ℝ × X)) {n : ℕ}
    (s : Fin (n + 1) → ℝ) (x : Fin (n + 1) → X) :
    traceMass K p (List.ofFn (fun i => (s i,({x i}:Set X)))) =
      K.step p (s 0) (x 0)*∏ i : Fin n,K.step (some
        (s i.castSucc,x i.castSucc)) (s i.succ) (x i.succ) := by
  classical
  induction n generalizing p with
  | zero =>
    simp [List.ofFn_succ,traceMass,mul_ite]
  | succ n ih =>
    rw [List.ofFn_succ,traceMass]
    simp only [Set.mem_singleton_iff,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [ih (some (s 0,x 0)) (fun i=>s i.succ) (fun i=>x i.succ),Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero]; rfl

variable [DecidableEq X]

omit [MeasurableSingletonClass X] in
theorem native_tuple_mass (C : Rival X) (P : Measure (ℝ → X)) (law : hiddenLaw (rivalSkeleton C) P)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (mono : Monotone s) (x : Fin (n + 1) → X) :
    P (tupleRead s ⁻¹' {x}) =
      ENNReal.ofReal (C.π (x 0)) *
        ∏ i : Fin n,ENNReal.ofReal (propM (generatorQ C) (s i.succ-s i.castSucc) (x i.castSucc)
          (x i.succ)) := by
  let l := List.ofFn (fun i => (s i,({x i}:Set X)))
  have W : weakFrames l := by
    apply List.pairwise_ofFn.mpr
    exact fun i j ij => mono ij.le
  have e : tupleRead s ⁻¹' {x}=traceEvent l := by
    ext f
    change tupleRead s f=x ↔ ∀ q∈l,f q.1∈q.2
    rw [show (∀ q∈l,f q.1∈q.2) ↔ ∀ i,f (s i)=x i by
      dsimp only [l]
      rw [List.forall_mem_ofFn_iff]
      rfl]
    exact funext_iff
  have inst : ∀ t (i j : X), (rivalSkeleton C).step (some (t,i)) t j =
      @ite ℝ≥0∞ (i=j) (Classical.propDecidable (i=j)) 1 0 := by
    intro t i j
    have e := rival_instant C t i j
    by_cases h : i=j <;> simpa [h] using e
  rw [e,hidden_weak_rectangles _ law inst l W,trace_tuple_mass]
  rfl

/-- Sample the hidden path at the mesh time determined by the current Poisson tick count. -/
def retimeHidden (T h : ℝ) (z : (ℝ → X) × Epochs) (t : Icc 0 T) : X :=
  z.1 ((ticks T t z.2:ℝ)*h)

omit [Fintype X] [MeasurableSingletonClass X] [DecidableEq X] in
theorem retimeHidden_meas (T h : ℝ) : Measurable (retimeHidden (X:=X) T h) := by
  apply Measurable.of_eval
  intro t
  apply index_meas (idx:=fun z : (ℝ→X)×Epochs=>ticks T t z.2) (g:=fun n (z : (ℝ→X)×Epochs)=>z.1
    ((n:ℝ)*h))
  · exact (ticks_meas T t).comp measurable_snd
  · exact fun n=>(measurable_pi_apply ((n:ℝ)*h)).comp measurable_fst

/-- Restrict a hidden path to its closed observation window. -/
def windowHidden (T : ℝ) (f : ℝ → X) (t : Icc 0 T) : X := f t

omit [Fintype X] [MeasurableSingletonClass X] [DecidableEq X] in
theorem windowHidden_meas (T : ℝ) : Measurable (windowHidden (X:=X) T) :=
  Measurable.of_eval (fun t=>measurable_pi_apply (t:ℝ))

/-- Native Poissonized rival and independently Poisson-retimed actual grid
skeleton agree on every ordered tuple covering the observation horizon,
including repeated physical samples and repeated grid indices. -/
theorem native_partition_cylinder (C : Rival X) (P Q : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (hh : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h hh)) Q) [IsFiniteMeasure P]
    {m : ℕ} {T : ℝ} (a : Partition m T) (T0 : 0 < T) (x : Fin (m + 2) → X) :
    (P.prod (epochLaw (T/h).toNNReal))
      {z | ∀ i, z.1 ((ticks T (a.time i) z.2:ℝ)*h)=x i} =
        Q (tupleRead a.time ⁻¹' {x}) := by
  let U : Set ((ℝ→X)×Epochs) := {z | ∀ i, z.1 ((ticks T (a.time i) z.2:ℝ)*h)=x i}
  have mU : MeasurableSet U := by
    let ta (i : Fin (m+2)) : Icc 0 T :=
      ⟨a.time i, a.zero.symm.le.trans (a.monotone (Fin.zero_le _)),
        (a.monotone (Fin.le_last _)).trans_eq a.last⟩
    have read : Measurable (fun (f : Icc 0 T→X) i=>f (ta i)) :=
      Measurable.of_eval (fun i=>measurable_pi_apply (ta i))
    have m : Measurable (fun z i=>retimeHidden T h z (ta i)) :=
      read.comp (retimeHidden_meas T h)
    convert (measurableSet_singleton x).preimage m using 1
    ext z
    exact funext_iff.symm
  have eval (ω : Epochs) :
      P ((fun f=>(f,ω)) ⁻¹' U) =
        ENNReal.ofReal (C.π (x 0)) *
          ∏ i, ENNReal.ofReal ((sampledKernel C h^(gaps a ω i)) (x i.castSucc) (x i.succ)) := by
    let s (i : Fin (m+2)) := (ticks T (a.time i) ω:ℝ)*h
    have e : (fun f=>(f,ω)) ⁻¹' U=tupleRead s ⁻¹' {x} := by
      ext f
      exact funext_iff.symm
    have mono : Monotone s := by
      intro i j ij
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ticks_mono T ω (a.monotone ij)) hh.le
    rw [e,native_tuple_mass C P lp s mono x]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [sampled_kernel_power]
    congr 3
    have t := ticks_mono T ω (a.monotone (show i.castSucc ≤ i.succ by exact Nat.le_succ _))
    change (ticks T (a.time i.succ) ω:ℝ)*h-(ticks T (a.time i.castSucc) ω:ℝ)*h =
      ((ticks T (a.time i.succ) ω-ticks T (a.time i.castSucc) ω:ℕ):ℝ)*h
    rw [Nat.cast_sub t]
    ring
  change (P.prod (epochLaw (T/h).toNNReal)) U=_
  rw [Measure.prod_apply_symm mU,native_tuple_mass _ Q lq a.time a.monotone x]
  simp_rw [eval]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,native_gap_factor C a T0 hh x]
  rfl

/-- Adjoin both endpoints to the supplied monotone interior observation times. -/
def closedPartition {m : ℕ} {T : ℝ} (T0 : 0 ≤ T) (b : Fin m → Icc 0 T)
    (mono : Monotone b) : Partition m T := by
  let f (i : Fin m) : ℝ := b i
  let v : Fin (m+1)→ℝ := Fin.snoc f T
  have vb (i : Fin (m+1)) : 0≤v i ∧ v i≤T := by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [v,Fin.snoc_last] using And.intro T0 (le_rfl (a:=T))
    · simpa only [v,Fin.snoc_castSucc] using (show 0≤f j ∧ f j≤T from (b j).property)
  have vm : Monotone v := by
    intro i j
    refine Fin.lastCases ?_ (fun k=>?_) j
    · intro _;rw [show v (Fin.last m)=T by simp [v]]
      exact (vb i).2
    · refine Fin.lastCases ?_ (fun l=>?_) i
      · exact fun hij=>((not_le_of_gt (Fin.castSucc_lt_last k)) hij).elim
      · intro hij
        change v l.castSucc≤v k.castSucc
        rw [show v l.castSucc=f l by simp [v],show v k.castSucc=f k by simp [v]]
        exact mono (Fin.castSucc_le_castSucc_iff.mp hij)
  refine ⟨Fin.cons 0 v,?_,Fin.cons_zero _ _,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun l=>?_) i
    · refine Fin.cases ?_ (fun k=>?_) j
      · exact fun _=>le_rfl
      · simpa only [Fin.cons_zero,Fin.cons_succ] using (fun _ : (0:Fin (m+2))≤k.succ=>(vb k).1)
    · refine Fin.cases ?_ (fun k=>?_) j
      · exact fun e=>((not_le_of_gt (Fin.succ_pos l)) e).elim
      · intro e
        simpa only [Fin.cons_succ] using vm (Fin.succ_le_succ_iff.mp e)
  · change Fin.cons (α:=fun _=>ℝ) (0:ℝ) v (Fin.last m).succ=T
    simp [v,Fin.succ_last]

theorem closedPartition_mid {m : ℕ} {T : ℝ} (T0 : 0 ≤ T) (b : Fin m → Icc 0 T)
    (mono : Monotone b) (i : Fin m) :
    (closedPartition T0 b mono).time i.castSucc.succ=(b i:ℝ) := by
  simp [closedPartition]

/-- The full measured hidden playback on the entire observation window is
exactly the native stationary path law of the CP24 Poissonized generator.
All finite cylinders are tested, including windows with no elapsed ticks. -/
theorem native_hidden_window (C : Rival X) (P Q : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (hh : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h hh)) Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : ℝ} (T0 : 0 < T) :
    ((P.prod (epochLaw (T/h).toNNReal)).map (retimeHidden T h))=Q.map (windowHidden T) := by
  let μ := (P.prod (epochLaw (T/h).toNNReal)).map (retimeHidden T h)
  let ν := Q.map (windowHidden T)
  let M (I : Finset (Icc 0 T)) := ν.map (I.restrict (π:=fun _=>X))
  have a0 : IsProjectiveLimit ν M := fun _=>rfl
  have b0 : IsProjectiveLimit μ M := by
    intro I
    let E := I.orderIsoOfFin rfl
    let mid (i : Fin I.card) : Icc 0 T := E i
    have mm : Monotone mid := fun _ _ e=>E.monotone e
    let a := closedPartition T0.le mid mm
    let ta (i : Fin (I.card+2)) : Icc 0 T :=
      ⟨a.time i, a.zero.symm.le.trans (a.monotone (Fin.zero_le _)),
        (a.monotone (Fin.le_last _)).trans_eq a.last⟩
    let tup (f : Icc 0 T→X) (i : Fin (I.card+2)) : X := f (ta i)
    have mt : Measurable tup := Measurable.of_eval (fun i=>measurable_pi_apply (ta i))
    have et : μ.map tup=ν.map tup := by
      apply Measure.ext_of_singleton
      intro x
      dsimp only [μ,ν]
      rw [Measure.map_map mt (retimeHidden_meas T h),Measure.map_map mt (windowHidden_meas T),
        Measure.map_apply (mt.comp (retimeHidden_meas T h)) (measurableSet_singleton x),
        Measure.map_apply (mt.comp (windowHidden_meas T)) (measurableSet_singleton x)]
      have e : (tup ∘ retimeHidden T h) ⁻¹' {x}=
          {z | ∀ i, z.1 ((ticks T (a.time i) z.2:ℝ)*h)=x i} := by
        ext z;exact funext_iff
      have f : tup ∘ windowHidden T=tupleRead a.time := rfl
      rw [e,f]
      exact native_partition_cylinder C P Q lp hh lq a T0 x
    let sel (f : Fin (I.card+2)→X) (j : I) : X := f (E.symm j).castSucc.succ
    have ms : Measurable sel := Measurable.of_eval (fun j=>measurable_pi_apply
      (E.symm j).castSucc.succ)
    have er : sel ∘ tup=I.restrict (π:=fun _=>X) := by
      funext f j
      change f (ta (E.symm j).castSucc.succ)=f j.val
      apply congrArg f
      apply Subtype.ext
      exact (closedPartition_mid T0.le mid mm (E.symm j)).trans
        (congrArg (fun t : I=>((t.val:Icc 0 T):ℝ)) (E.apply_symm_apply j))
    change μ.map I.restrict=ν.map I.restrict
    rw [←er,←Measure.map_map ms mt,←Measure.map_map ms mt,et]
  exact IsProjectiveLimit.unique b0 a0

end
end U12B139
