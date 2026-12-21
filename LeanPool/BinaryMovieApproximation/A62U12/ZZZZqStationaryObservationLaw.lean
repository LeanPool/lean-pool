/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZpPathDetermination

/-! The generator prescribes a unique normalized binary law on every closed
window. Existence and identification with the stopped movie are proved;
neither a Markov hypothesis for that movie nor cylinder agreement is an
input. No independently constructed bi-infinite hidden path object needed. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical A62U12.Bridge
  A62U12.Family A62U12.Mark Matrix NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Stationary probability of a marked mesh computed from the generator’s propagators. -/
def generatorWeight (c : W → Bool) (ls : List (ℝ≥0 × Bool)) :=
  ∑ u,ENNReal.ofReal (rowTotal (initialBlock A u) (markedProduct (fun t => forward A t)
    (fun x => c x.1.1) ls))
/-- Characterization uses ONLY the physical stationary row, generator
exponential and binary projections, not the renewal event law. -/
def realizesGenerator (c : W → Bool) (T : ℝ) (μ : Measure (Icc 0 T → Bool)) :=
  ∀ ls,meshStop 0 ls=T→μ (meshEvent T 0 ls)=generatorWeight A c ls
variable [MeasurableSpace W] [MeasurableSingletonClass W]
/-- Window-event weight obtained from the initial interval, its random origin fraction and
subsequent draws. -/
def lawEvent (c : W → Bool) (T : ℝ) (E : Set (Icc 0 T → Bool)) :=
  movieEvent (clockBase W) uniformFraction (clockBase W) c
    (draw (fun w => ENNReal.ofReal (A.ν w)) (rawRows (realRow A))) (regDraw (realMove A) (rawRows
      (realRow A))) T E
theorem physical_movie_mass (nm : (∑ x, rho A x) = 1) (T : ℝ) (ht : 0 ≤ T) (c : W → Bool) :
    lawEvent A c T univ=1 := by
  rw [lawEvent,killed_movie_event A c T ht univ MeasurableSet.univ]
  simp only [eventPay,Set.indicator_univ,Pi.one_apply,mul_one]
  rw [←ENNReal.finsetSum_iSup_of_monotone (fun _ => simplex_monotone ..)]
  have eq (u : W) (l : Route W) (r : ℝ) : atOrigin A u (micro A r l)=
      originFunctional A u (fun _ => 1) (stratumM (Sblock A)
        (gate A) r l) := by simp [functional_stratum]
  simp_rw [eq,fun u => unrestricted_simplex _ _ (silent_positive A) (gate_positive A) T ht _
    (functional_positive A u (fun _ => 1) (fun _ => zero_le_one)),gates_partition,←full_split]
  have row (x : Site A) : testM (forward A T) (fun _ => 1) x=1 := by
    have hx : (∑ y,forward A T x y)=1 := (full_stochastic A nm ⟨T,ht⟩ x).2
    simpa [testM] using hx
  have ed (u : W) : originFunctional A u (fun _ => 1) (forward A T)=atOrigin A u (fun _ => 1) := by
    change atOrigin A u _=_;rw [funext row]
  change (∑ u,ENNReal.ofReal (originFunctional A u (fun _ => 1) (forward A T)))=1
  simp_rw [ed]
  have pos u : 0≤atOrigin A u (fun _ =>
    1) := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => mul_nonneg (A.pi_nonneg u l
    i) zero_le_one
  rw [←ENNReal.ofReal_sum_of_nonneg (fun u _ => pos u)]
  rw [sum_site A] at nm;simpa [atOrigin,rho] using congrArg ENNReal.ofReal nm
theorem stationary_observation_law (nm : (∑ x, rho A x) = 1) (T : ℝ) (ht : 0 ≤ T) (c : W → Bool) :
    ∃ μ : Measure (Icc 0 T→Bool), IsProbabilityMeasure μ ∧ realizesGenerator A c T μ ∧
      (∀ E,MeasurableSet E→μ E=lawEvent A c T E) ∧ ∀ ν,realizesGenerator A c T ν→ν=μ := by
  have mf := rawRows_meas (W:=W) (f:=realRow A) (fun u => (density_meas A u).ennreal_ofReal)
  obtain ⟨μ,hμ⟩ := exists_movieMeasure (clockBase W) uniformFraction (clockBase
    W) c (measurable_of_countable _)
    _ (draw_meas _ _ mf) _ (regDraw_meas (realMove A) _ mf) T
  have val : ∀ E,MeasurableSet E→μ E=lawEvent A c T E := hμ
  have mass : IsProbabilityMeasure μ := ⟨(val _ MeasurableSet.univ).trans
    (physical_movie_mass A nm T ht c)⟩
  have law : realizesGenerator A c T μ := by
    intro ls h;subst T;exact (val _ (meshEvent_meas ..)).trans (movie_semigroup_mesh A c ls)
  refine ⟨μ,mass,law,val,?_⟩
  intro ν h;exact (window_ext ht μ ν (fun ls e => (law ls e).trans (h ls e).symm)).symm
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A0" => wordMachine k u J B ha G cal
/-- Discrete measurable structure for the finite-register observation law. -/
local instance : MeasurableSpace (Reg k) := ⊤
local instance : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem word_stationary_observation (hB : 0 < B) (T : ℝ) (ht : 0 ≤ T) :
    ∃ μ : Measure (Icc 0 T→Bool), IsProbabilityMeasure μ ∧ realizesGenerator A0 Prod.fst T μ ∧
      (∀ E,MeasurableSet E→μ E=movieEvent (clockBase (Reg k)) uniformFraction (clockBase
        (Reg k)) Prod.fst
        (draw (pRow k) (timedRow k u J B ha G cal))
        (regDraw (fun x y => ENNReal.ofReal ((A0).reg x y)) (timedRow k u J B ha G cal)) T E) ∧
      ∀ ν,realizesGenerator A0 Prod.fst T ν→ν=μ := by
  have nm : (∑ x,rho A0 x)=1 := combined_mass B J _ _ ha G _ (fun _ : Bool =>
    (1/2:ℝ)) (by intro i;norm_num)
    (wordRegister k J _ cal) hB (fun i => (u i).prob) (fun i => (u i).meas) (by norm_num)
  have eq : timedRow k u J B ha G cal=rawRows (realRow A0) := by
    funext z;exact (s2_timed_row k u J B ha G cal z.1 z.2).symm
  rw [eq];exact stationary_observation_law A0 nm T ht Prod.fst
end A62U12.Path
