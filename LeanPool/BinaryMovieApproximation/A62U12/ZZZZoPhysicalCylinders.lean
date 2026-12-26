/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZnCylinderIntegration

/-! Finite-dimensional identification on arbitrary physical observation
meshes, obtained by integrating the actual stopped movie. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Bridge
  A62U12.Family A62U12.Mark Matrix NormedSpace Filter
open scoped ENNReal NNReal Matrix.Norms.Operator Topology
/-- The trace has every prescribed color at its cumulative observation time. -/
def accepts (a : ℝ) : List (ℝ≥0×Bool)→(ℝ→Bool)→Prop
  | [],_ => True
  | (d,e)::ls,m => m (a+d)=e ∧ accepts (a+d) ls m
/-- Extend the finite movie by false outside its observation window. -/
def extendMovie (T : ℝ) (m : Icc 0 T → Bool) (t : ℝ) := if h : t∈Icc 0 T then m ⟨t,h⟩ else false
/-- Finite movies passing the specified sequence of mesh observations. -/
def meshEvent (T a : ℝ) (ls : List (ℝ≥0 × Bool)) : Set (Icc 0 T→Bool) := {m | accepts a ls
    (extendMovie T m)}
theorem meshEvent_meas (T a : ℝ) (ls : List (ℝ≥0 × Bool)) : MeasurableSet (meshEvent T a ls) := by
  induction ls generalizing a with
  | nil => exact MeasurableSet.univ
  | cons d ls ih =>
    change MeasurableSet {m | extendMovie T m (a+d.1)=d.2 ∧ m∈meshEvent T (a+d.1) ls}
    rw [Set.ofPred_and]
    apply MeasurableSet.inter _ (ih (a+d.1))
    apply measurableSet_eq_fun _ measurable_const
    unfold extendMovie;split <;> first | exact measurable_pi_apply _ | exact measurable_const
theorem clip_accepts (T a : ℝ) (ls : List (ℝ≥0 × Bool)) (ha : 0 ≤ a) (ht : meshStop a ls ≤ T) (m :
    ℝ → Bool) :
    (fun t : Icc 0 T => m t)∈meshEvent T a ls ↔ accepts a ls m := by
  induction ls generalizing a with
  | nil => rfl
  | cons d ls ih =>
    have h : a+d.1∈Icc 0 T := ⟨add_nonneg ha d.1.val_nonneg,(mesh_forward _ _).trans ht⟩
    change (extendMovie T _ (a+d.1)=d.2 ∧ _∈meshEvent T (a+d.1) ls) ↔ _
    simp [extendMovie,h,ih _ h.1 ht,accepts]
variable {W : Type*} [Fintype W]
omit [Fintype W] in
theorem accepts_route (c : W → Bool) (a : ℝ) (ls : List (ℝ≥0 × Bool)) (u : W) (l : Route W) :
    accepts a ls (painted c 0 (fun _ => c u) (gaps 0 l)) ↔ passes c a ls u l := by
  induction ls generalizing a with
  | nil => rfl
  | cons d ls ih => simp only [accepts,passes,paint_read c _ 0 l (fun _ => c u) u rfl,ih]
theorem partition_mono (a : ℝ) (ls : List (ℝ≥0 × Bool)) (F : Route W → ℝ≥0∞) :
    Monotone (fun n => partitionInt n a ls F) := by
  induction ls generalizing a F with
  | nil => exact monotone_const
  | cons d ls ih =>
    intro n m nm
    exact (abs_mono_cap a (a+d.1) _ nm).trans (abs_mono_test _ _ _ (fun l => ih _ (fun r => F
      (l++r)) nm))
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Stationary site weights restricted to one register state. -/
def initialBlock (u : W) (x : Site A) := if x.1.1=u then rho A x else 0
omit [DecidableEq L] [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem block_total (u : W) (K : Mat (Site A)) : rowTotal (initialBlock A u) K=atOrigin A u (testM K
    (fun _ => 1)) := by
  change (∑ x,∑ y,initialBlock A u x*K x y)=_
  rw [sum_site A]
  simp [initialBlock,atOrigin,testM,rho,ite_mul,Finset.mul_sum]
theorem microM_test (r : ℝ) (ls : Route W) :
    testM (stratumM (Sblock A) (gate A) r ls) (fun _ => 1)=micro A r ls := by
  induction ls with
  | nil => rfl
  | cons x l ih => funext y; simp only [stratumM,test_mul,ih,micro,silent,propM]
theorem global_scored (c : W → Bool) (ls : List (ℝ≥0 × Bool)) (u : W) (n : ℕ) :
    let T := meshStop 0 ls
    positiveSimplex n T (fun l r => ENNReal.ofReal (atOrigin A u (micro A r l))*
      eventPay T (meshEvent T 0 ls) (painted c 0 (fun _ => c u) l))=
    absInt n 0 T (scored A (initialBlock A u) c 0 ls u) := by
  classical
  dsimp only
  let T := meshStop 0 ls
  change positiveSimplex n T _=absInt n 0 T _
  conv_lhs => rw [←sub_zero T,simplex_absolute]
  congr 1;funext l
  have hh := (clip_accepts T 0 ls le_rfl le_rfl (painted c 0 (fun _ => c u)
    (gaps 0 l))).trans (accepts_route c 0 ls u l)
  dsimp only [T] at hh
  by_cases hit : passes c 0 ls u l
  · simp only [eventPay,Set.indicator_of_mem (hh.mpr
    hit),Pi.one_apply,mul_one,scored,hit,ite_true,block_total,
        ←abs_from_gaps,microM_test,T]
  · simp only [eventPay,Set.indicator_of_notMem (mt hh.mp hit),mul_zero,scored,hit,ite_false]
theorem scored_limit (c : W → Bool) (ls : List (ℝ≥0 × Bool)) (u : W) :
    (⨆ n,absInt n 0 (meshStop 0 ls) (scored A (initialBlock A u) c 0 ls u))=
    ENNReal.ofReal (rowTotal (initialBlock A u) (markedProduct (fun t => forward A t)
      (fun x => c x.1.1) ls)) := by
  have nn (x : Site A) : 0 ≤ initialBlock A u x := by
    unfold initialBlock;split <;> first | exact A.pi_nonneg .. | exact le_rfl
  have ss x (hn : x.1.1≠u) : initialBlock A u x=0 := by simp [initialBlock,hn]
  rw [←partition_sup]
  apply iSup_eq_of_tendsto (partition_mono ..)
  simp_rw [fun n => bin_integral A n c 0 ls u (initialBlock A u) nn ss]
  have h := (mesh_limit (Sblock A) (Eblock A) (fun x => c x.1.1) ls).comp (tendsto_add_atTop_nat 1)
  simp only [←full_split] at h
  have ck (n : ℕ) : cappedK A n = fun t : ℝ≥0 => partialP (Sblock A) (Eblock
    A) (n+1) t := by funext t;simp [cappedK,gates_partition]
  simp_rw [ck]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((rowTotal
    (initialBlock A u)).continuous.continuousAt.tendsto.comp h)
variable [MeasurableSpace W] [MeasurableSingletonClass W]
theorem movie_semigroup_mesh (c : W → Bool) (ls : List (ℝ≥0 × Bool)) :
    let T := meshStop 0 ls
    movieEvent (clockBase W) uniformFraction (clockBase W) c
      (draw (fun u => ENNReal.ofReal (A.ν u)) (rawRows (realRow A))) (regDraw (realMove A) (rawRows
        (realRow A))) T (meshEvent T 0 ls)=
    ∑ u,ENNReal.ofReal (rowTotal (initialBlock A u) (markedProduct (fun t => forward A t)
      (fun x => c x.1.1) ls)) := by
  dsimp only
  rw [killed_movie_event A c _ (mesh_forward ..) _ (meshEvent_meas ..)]
  simp_rw [global_scored A c ls,←ENNReal.finsetSum_iSup_of_monotone
    (fun _ => abs_mono_cap ..),scored_limit]
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A0" => wordMachine k u J B ha G cal
/-- Discrete measurable structure on register states for finite-mesh observations. -/
local instance : MeasurableSpace (Reg k) := ⊤
local instance : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem word_physical_mesh (ls : List (ℝ≥0 × Bool)) :
    let T := meshStop 0 ls
    movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
      (draw (pRow k) (timedRow k u J B ha G cal))
      (regDraw (fun x y => ENNReal.ofReal ((A0).reg x y))
        (timedRow k u J B ha G cal)) T (meshEvent T 0 ls)=
    ∑ w,ENNReal.ofReal (rowTotal (initialBlock A0 w) (markedProduct (fun t => forward A0 t)
      (fun x => x.1.1.1) ls)) := by
  have eq : timedRow k u J B ha G cal=rawRows (realRow A0) := by
    funext z;exact (s2_timed_row k u J B ha G cal z.1 z.2).symm
  rw [eq];exact movie_semigroup_mesh A0 Prod.fst ls
end A62U12.Path
