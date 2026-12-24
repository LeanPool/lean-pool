/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B316.PrefixLaw
public import LeanPool.BinaryMovieApproximation.U12B139.NativePlayback

/-! The stochastic tape underlying the exact stationary refreshed words.
Its integer-coordinate laws are the actual finite CP63 path measures,
not the time skeleton of a surrogate embeddable Markov chain. -/

@[expose] public section
namespace U12B320
open Set Function MeasureTheory A62U12.Path A62U12.Flow A62U12.Ideal U12B105 U12B139 U12B206 U12B316
open scoped ENNReal NNReal
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem power_row (K : Mat X) (row : ∀ x, ∑ y, K x y = 1) (n : ℕ) (x : X) :
    ∑ y,(K^n) x y=1 := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,row,mul_one]
    exact ih

private theorem power_stationary (π : X → ℝ) (K : Mat X)
    (st : ∀ y, ∑ x, π x * K x y = π y) (n : ℕ) (y : X) :
    ∑ x,π x*(K^n) x y=π y := by
  induction n generalizing y with
  | zero => simp [Matrix.one_apply,mul_ite]
  | succ n ih =>
    simp only [pow_succ,Matrix.mul_apply,Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    calc
      (∑ z,∑ x,π x*(K^n) x z*K z y) = ∑ z,π z*K z y := by
        apply Finset.sum_congr rfl
        intro z _
        rw [←Finset.sum_mul,ih z]
      _ = π y := st y

/-- Integer tape embedded in the real-index cylinder construction;
negative auxiliary coordinates stay at index zero. -/
def tapeSkeleton (π : X → ℝ) (K : Mat X) (π0 : ∀ x, 0 ≤ π x) (total : ∑ x, π x = 1)
    (K0 : ∀ x y, 0 ≤ K x y) (row : ∀ x, ∑ y, K x y = 1)
    (st : ∀ y, ∑ x, π x * K x y = π y) : Skeleton X where
  step p t y := match p with
    | none => ENNReal.ofReal (π y)
    | some (s,x) => ENNReal.ofReal ((K^(⌊t⌋₊-⌊s⌋₊)) x y)
  norm p t _ := by
    cases p with
    | none =>
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>π0 i),total,ENNReal.ofReal_one]
    | some sx =>
      rcases sx with ⟨s,x⟩
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>ppow_nonneg K K0 _ x i),
        power_row K row,ENNReal.ofReal_one]
  merge p t u z lo hi := by
    cases p with
    | none =>
      simp_rw [←ENNReal.ofReal_mul (π0 _)]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (π0 i) (ppow_nonneg K K0 _ i z)),
        power_stationary π K st]
    | some sx =>
      rcases sx with ⟨s,x⟩
      have ts : ⌊s⌋₊≤⌊t⌋₊ := Nat.floor_mono (lo s x rfl)
      have ut : ⌊t⌋₊≤⌊u⌋₊ := Nat.floor_mono hi
      have e : ⌊t⌋₊-⌊s⌋₊+(⌊u⌋₊-⌊t⌋₊)=⌊u⌋₊-⌊s⌋₊ := by omega
      simp_rw [←ENNReal.ofReal_mul (ppow_nonneg K K0 (⌊t⌋₊-⌊s⌋₊) x _)]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg
        (ppow_nonneg K K0 _ x i) (ppow_nonneg K K0 _ i z)),
        ←Matrix.mul_apply,←pow_add,e]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
/-- Ordered integer indices, including repeated ticks, give the exact
chronological powers of the refreshed kernel. -/
theorem tape_tuple_mass {π : X → ℝ} {K : Mat X} {π0 total K0 row st}
    (P : Measure (ℝ → X)) (law : hiddenLaw (tapeSkeleton π K π0 total K0 row st) P)
    {n : ℕ} (s : Fin (n + 1) → ℕ) (mono : Monotone s) (x : Fin (n + 1) → X) :
    P (tupleRead (fun i=>(s i:ℝ)) ⁻¹' {x}) =
      ENNReal.ofReal (π (x 0)) *
        ∏ i : Fin n,ENNReal.ofReal ((K^(s i.succ-s i.castSucc)) (x i.castSucc) (x i.succ)) := by
  let F := tapeSkeleton π K π0 total K0 row st
  let t (i : Fin (n+1)) : ℝ := s i
  let l := List.ofFn (fun i => (t i,({x i}:Set X)))
  have ordered : weakFrames l := by
    apply List.pairwise_ofFn.mpr
    intro i j e
    change (s i:ℝ) ≤ (s j:ℝ)
    exact_mod_cast mono e.le
  have event : tupleRead t ⁻¹' {x}=traceEvent l := by
    ext f
    change tupleRead t f=x ↔ ∀ q∈l,f q.1∈q.2
    rw [show (∀ q∈l,f q.1∈q.2) ↔ ∀ i,f (t i)=x i by
      dsimp only [l]
      rw [List.forall_mem_ofFn_iff]
      rfl]
    exact funext_iff
  have diag (u : ℝ) (a b : X) : F.step (some
    (u,a)) u b=@ite ℝ≥0∞ (a=b) (Classical.propDecidable _) 1 0 := by
    change ENNReal.ofReal ((K^(⌊u⌋₊-⌊u⌋₊)) a b)=_
    by_cases e : a=b <;> simp [e]
  change P (tupleRead t ⁻¹' {x})=_
  rw [event,hidden_weak_rectangles F law diag l ordered,trace_tuple_mass]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change ENNReal.ofReal ((K^(⌊(s i.succ:ℝ)⌋₊-⌊(s i.castSucc:ℝ)⌋₊)) (x i.castSucc) (x i.succ))=_
  simp only [Nat.floor_natCast]

open scoped Classical in
/-- The tape for the native positive-word CTMC, with actual pi and h²
refresh. This is a discrete chain, not a continuous-time assertion. -/
def wordTapeSkeleton (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (m : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    Skeleton (PositiveWord (idealGrid k c hc h) m) :=
  let P := idealGrid k c hc h
  let st := ideal_grid_stationary k c hc h
  tapeSkeleton (wordPi P m) (Matrix.of (refreshedWord P m (h^2)))
    (fun x=>(word_pi_pos P m x).le) (word_pi_total P m)
    (fun x y=>(refreshed_word_positive P m (by positivity : 0<h^2) (pow_le_one₀ h0.le h1) x y).le)
    (refreshed_word_row P st m _) (refreshed_word_stationary P st m _)

theorem exact_word_tape (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ∃ P : Measure (ℝ→PositiveWord (idealGrid k c hc h) m),
      IsProbabilityMeasure P ∧ hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P := by
  let _ := ideal_words_nontrivial k c hc h hm
  let seed : PositiveWord (idealGrid k c hc h) m := Classical.choice inferInstance
  obtain ⟨P,p,law,_⟩ := global_hidden_measure (wordTapeSkeleton k c hc m h0 h1) seed
  exact ⟨P,p,law⟩

private theorem refreshed_path_atom (V : Measure GridWord) (m n : ℕ) {δ : ℝ}
    (hp : 0 < δ) (hc : δ ≤ 1) (x : Fin (n + 1) → PositiveWord V m) :
    refreshedPathLaw V m n δ {x} =
      ENNReal.ofReal (wordPi V m (x 0)) *
        ∏ i : Fin n,ENNReal.ofReal (refreshedWord V m δ (x i.castSucc) (x i.succ)) := by
  rw [refreshedPathLaw,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  simp only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change ENNReal.ofReal (wordPi V m (x 0) *
      ∏ i : Fin n,refreshedWord V m δ ((Fin.cons (x 0) (Fin.tail x)) i.castSucc) (x i.succ))=_
  rw [Fin.cons_self_tail,ENNReal.ofReal_mul (word_pi_pos V m _).le,
    ENNReal.ofReal_prod_of_nonneg (fun i _=>(refreshed_word_positive V m hp hc _ _).le)]

/-- The actual refreshed-word matrix and its true pi at any monotone
sequence of integer tape reads. -/
theorem word_tape_tuple (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P : Measure (ℝ → PositiveWord (idealGrid k c hc h) m))
    (law : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P)
    {n : ℕ} (s : Fin (n + 1) → ℕ) (mono : Monotone s)
    (x : Fin (n + 1) → PositiveWord (idealGrid k c hc h) m) :
    let V := idealGrid k c hc h
    let K : Mat (PositiveWord V m) := Matrix.of (refreshedWord V m (h^2))
    P (tupleRead (fun i=>(s i:ℝ)) ⁻¹' {x}) =
      ENNReal.ofReal (wordPi V m (x 0)) *
        ∏ i : Fin n,ENNReal.ofReal ((K^(s i.succ-s i.castSucc)) (x i.castSucc) (x i.succ)) := by
  dsimp only
  let V := idealGrid k c hc h
  let st := ideal_grid_stationary k c hc h
  exact tape_tuple_mass (π:=wordPi V m) (K:=Matrix.of (refreshedWord V m (h^2)))
    (π0:=fun x=>(word_pi_pos V m x).le) (total:=word_pi_total V m)
    (K0:=fun x y=>(refreshed_word_positive V m
      (by positivity : 0<h^2) (pow_le_one₀ h0.le h1) x y).le)
    (row:=refreshed_word_row V st m _) (st:=refreshed_word_stationary V st m _) P law s mono x

/-- The stationary tape has exactly the finite CP63 path law at
all initial integer frames, not merely the same single-time weights. -/
theorem tape_prefix_law (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P : Measure (ℝ → PositiveWord (idealGrid k c hc h) m))
    (law : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P) (n : ℕ) :
    P.map (tupleRead (fun i : Fin (n+1)=>(i.val:ℝ))) =
      refreshedPathLaw (idealGrid k c hc h) m n (h^2) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (tupleRead_meas _) (measurableSet_singleton _)]
  have mono : Monotone (fun i : Fin (n+1)=>i.val) := fun _ _ e=>e
  rw [word_tape_tuple k c hc h0 h1 P law _ mono x,refreshed_path_atom _ _ _
    (by positivity) (pow_le_one₀ h0.le h1)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.add_sub_cancel_left,pow_one,Matrix.of_apply]

end
end U12B320
