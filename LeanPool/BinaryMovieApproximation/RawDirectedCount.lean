/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.RawClosure
public import LeanPool.BinaryMovieApproximation.U12B176.DirectedCount
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Genuine directed jump counts for the unrestricted stationary raw
finite-generator law underlying CP30. No auxiliary ticks are counted. -/

@[expose] public section
noncomputable section
namespace C195.RawDirectedCount
open Set MeasureTheory Filter Matrix NormedSpace A62U12.Path A62U12.Flow
  A62U12.Ideal U12B145 U12B176
open scoped ENNReal Topology Matrix.Norms.Operator



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Paths with prescribed states at both specified observation times. -/
def pairEvent (a b : ℝ) (x e : X) : Set (RegularPath X) :=
  {f | f.val a = x ∧ f.val b = e}

omit [DecidableEq X] in
omit [Fintype X] in
theorem pairEvent_meas [Finite X] (a b : ℝ) (x e : X) : MeasurableSet (pairEvent a b x e) := by
  classical
  let := Fintype.ofFinite X
  exact
    (regPin_meas a x).inter (regPin_meas b e)

/-- Two-time marginals given by stationary mass at the first state times the raw transition
probability. -/
def PairLaw (C : StationaryRates X) (P : Measure (RegularPath X)) : Prop :=
  ∀ a b : ℝ, a < b → ∀ x e : X,
      P (pairEvent a b x e) = ENNReal.ofReal (C.π x * propM (rawGenerator C) (b-a) x e)

variable (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val))

include law in
/-- Exact two-time marginal from the literal CP30 generator. -/
theorem raw_pair_mass {a b : ℝ} (hab : a < b) (x e : X) :
    P (pairEvent a b x e) =
      ENNReal.ofReal (C.π x * propM (rawGenerator C) (b-a) x e) := by
  let F (t : ℝ) : Set X := if t=a then {x} else {e}
  have h := law [a,b] (by simpa using hab) F
  rw [Measure.map_apply measurable_subtypeVal (coordEvent_meas F [a,b])] at h
  have read : Subtype.val ⁻¹' coordEvent F [a,b] = pairEvent a b x e := by
    ext f
    simp [coordEvent,F,hab.ne',pairEvent]
  rw [read] at h
  rw [h]
  simp only [rawFrames,rawStep,F,ite_true,Set.mem_singleton_iff,hab.ne',ite_false,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ]
  rw [ENNReal.ofReal_mul (C.weight_nonneg x)]

include law in
theorem pairLaw_of_raw : PairLaw C P :=
  fun _ _ h x e => raw_pair_mass C P law h x e

variable (pair : PairLaw C P)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem generator_offdiag (x e : X) (h : x ≠ e) :
    rawGenerator C x e = C.rate x e := by simp [rawGenerator,h]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem raw_offdiag_at_zero (x e : X) (h : x ≠ e) :
    propM (rawGenerator C) 0 x e = 0 := by simp [propM,h]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raw_edge_derivative (x e : X) (h : x ≠ e) :
    HasDerivAt (fun t : ℝ => C.π x * propM (rawGenerator C) t x e) (C.π x*C.rate x e) 0 := by
  have d := hasDerivAt_exp_smul_const' (rawGenerator C) (0:ℝ)
  have c := (hasDerivAt_pi.mp (hasDerivAt_pi.mp d x) e).const_mul (C.π x)
  change HasDerivAt (fun t : ℝ => C.π x * propM (rawGenerator C) t x e) _ 0 at c
  convert c using 1; simp [generator_offdiag C x e h]

include pair in
omit [MeasurableSingletonClass X] in
theorem raw_no_deterministic_jump (x e : X) (t : ℝ) :
    ∀ᵐ f ∂P, ¬Jump f x e t := by
  by_cases eq : x=e
  · exact Filter.Eventually.of_forall fun _ hj => hj.1 eq
  let B (n : ℕ) := pairEvent (approaching t n) t x e
  let U (N : ℕ) := ⋂ n : ℕ, B (N+n)
  have lim : Tendsto (fun n => P (B n)) atTop (𝓝 0) := by
    have dz : Tendsto (fun n => t-approaching t n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x:=t)).sub (approaching_lim t)
    have z := (raw_edge_derivative C x e eq).continuousAt.tendsto
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (z.comp dz)
    rw [show ENNReal.ofReal (C.π x * propM (rawGenerator C) 0 x e) = 0 from by
      rw [raw_offdiag_at_zero C x e eq,mul_zero,ENNReal.ofReal_zero]] at h
    apply h.congr
    intro n
    exact (pair _ _ (approaching_lt t n) x e).symm
  have u0 (N : ℕ) : P (U N) = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (lim.comp (tendsto_add_atTop_nat N))
    exact Filter.Eventually.of_forall fun n =>
      (measure_mono (iInter_subset (fun n => B (N+n)) n)).trans (by simp [add_comm])
  have cover : {f : RegularPath X | Jump f x e t} ⊆ ⋃ N,U N := by
    intro f hf
    obtain ⟨_,fe,l,lt,left⟩ := hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((approaching_lim t).eventually (Ioi_mem_nhds lt))
    refine mem_iUnion.mpr ⟨N,mem_iInter.mpr fun n=>?_⟩
    have g : l<approaching t (N+n) := hN (N+n) (by omega)
    exact ⟨left _ g (approaching_lt t _),fe⟩
  rw [ae_iff]
  simp only [not_not]
  exact measure_mono_null cover (le_antisymm ((measure_iUnion_le U).trans (by simp [u0])) bot_le)

/-- Count dyadic cells whose left and right states match the given distinct endpoints. -/
def endCellCount (n : ℕ) (x e : X) (f : RegularPath X) : ℝ≥0∞ :=
  if x=e then 0 else ∑ i : Fin (2^n),
    (pairEvent (beginning n i.val) (ending n i.val) x e).indicator (fun _=>1) f

omit [Fintype X] in
theorem endCellCount_meas [Finite X] (n : ℕ) (x e : X) : Measurable (endCellCount n x e) := by
  classical
  let := Fintype.ofFinite X
  unfold endCellCount
  split
  · exact measurable_const
  · exact Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (pairEvent_meas (beginning n i.val) (ending n i.val) x e)

include pair in
theorem expected_end_cells (n : ℕ) (x e : X) (ne : x ≠ e) :
    (∫⁻ f,endCellCount n x e f ∂P) =
      (2:ℝ≥0∞)^n * ENNReal.ofReal (C.π x * propM (rawGenerator C) (mesh n) x e) := by
  simp only [endCellCount, ne, ite_false]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (pairEvent_meas ..))]
  have v (i : Fin (2^n)) :
      (∫⁻ f,(pairEvent (beginning n i.val) (ending n i.val) x e).indicator (fun _=>1) f ∂P) =
        ENNReal.ofReal (C.π x * propM (rawGenerator C) (mesh n) x e) := by
    rw [lintegral_indicator (pairEvent_meas ..),setLIntegral_one,
      pair _ _ (by unfold ending; linarith [mesh_pos n])]
    simp [ending]
  simp_rw [v]
  simp [Finset.sum_const,nsmul_eq_mul]

include pair in
theorem end_cells_flux_limit (x e : X) :
    Tendsto (fun n=>∫⁻ f,endCellCount n x e f ∂P) atTop (𝓝 (ENNReal.ofReal
      (C.π x*C.rate x e))) := by
  by_cases eq : x=e
  · subst e
    simp [endCellCount,C.diagonal]
  have m : Tendsto mesh atTop (𝓝[Ioi (0:ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_lim,Filter.Eventually.of_forall fun n => mesh_pos n⟩
  have der := (raw_edge_derivative C x e eq).tendsto_slope_zero_right
  have d : Tendsto (fun h => (C.π x * propM (rawGenerator C) h x e)/h)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (C.π x*C.rate x e)) := by
    simpa [slope_def_field,raw_offdiag_at_zero C x e
      eq,div_eq_mul_inv,mul_comm,mul_left_comm] using der
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (d.comp m)
  apply h.congr
  intro n
  rw [expected_end_cells C P pair n x e eq]
  change ENNReal.ofReal (C.π x * propM (rawGenerator C) (mesh n) x e / mesh n) = _
  rw [mesh,div_div_eq_mul_div,div_one,mul_comm,ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^n)]
  simp


/-- Union of jump times over all directed state pairs. -/
def allJumpSet (f : RegularPath X) : Set ℝ :=
  ⋃ x : X, ⋃ e : X, jumpSet f x e

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [Fintype X] in
omit [MeasurableSpace X] in
theorem allJumpSet_finite (f : RegularPath X) [Finite X] : (allJumpSet f).Finite := by
  classical
  let := Fintype.ofFinite X
  exact
    Set.finite_iUnion fun x => Set.finite_iUnion fun e => finite_jumpSet f x e

theorem cell_start_nonneg (n i : ℕ) : 0 ≤ beginning n i :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le

theorem cell_end_le_one (n : ℕ) (i : Fin (2 ^ n)) : ending n i.val ≤ 1 := by
  have ib : ((i.val+1 : ℕ):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast i.isLt
  rw [ending_next,beginning,mesh]
  have h : 0 < (2:ℝ)^n := by positivity
  rwa [mul_one_div,div_le_one h]

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [DecidableEq X] in
theorem end_difference_gives_first [Finite X] (f : RegularPath X) (good : ∀ x e, Good f x e)
    (n : ℕ) (i : Fin (2 ^ n)) (x : X) (hx : f.val (beginning n i.val) = x)
    (neq : f.val (ending n i.val) ≠ x) :
    ∃ t j, First f (beginning n i.val) (ending n i.val) x j t := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let a := beginning n i.val
  let b := ending n i.val
  have ab : a < b := by dsimp [a,b,ending]; linarith [mesh_pos n]
  obtain ⟨_,l,lh,y,germ⟩ := f.property b
  have yb : y = f.val b := by
    by_contra h
    apply good y (f.val b) n (i.val+1)
    rw [←ending_next]
    exact ⟨h,rfl,l,lh,germ⟩
  have m : max a l < b := max_lt ab lh
  let s := (max a l+b)/2
  have ls : max a l < s := by dsimp [s]; linarith
  have sb : s < b := by dsimp [s]; linarith
  have h : f.val s ≠ x :=
    (germ s ((le_max_right ..).trans_lt ls) sb).trans yb ▸ neq
  exact first_exists_mismatch hx ⟨s,⟨(le_max_left ..).trans_lt ls,sb⟩,h⟩

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- On sufficiently fine cells, every actual first jump's right-hand
constant interval contains the right endpoint. All candidate times are
actual jumps in the finite compact movie, not arbitrary clock ticks. -/
theorem eventually_first_ends [Finite X] (f : RegularPath X) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (2^n)) x e t,
      First f (beginning n i.val) (ending n i.val) x e t →
        f.val (ending n i.val) = e := by
  classical
  let := Fintype.ofFinite X
  have J := allJumpSet_finite f
  choose r hp hr using fun t : ℝ => (f.property t).1
  have ready : ∀ᶠ n in atTop, ∀ t ∈ allJumpSet f, mesh n < r t - t := by
    apply (eventually_all_finite J).2
    intro t _
    exact mesh_lim.eventually (Iio_mem_nhds (sub_pos.mpr (hp t)))
  filter_upwards [ready] with n ready
  intro i x e t h
  have tj : t ∈ allJumpSet f := by
    apply mem_iUnion.mpr
    refine ⟨x,mem_iUnion.mpr ⟨e,?_⟩⟩
    exact ⟨⟨(cell_start_nonneg n i.val).trans_lt h.1.1,
      h.1.2.trans_le (cell_end_le_one n i)⟩,first_is_jump h⟩
  have small := ready t tj
  have last : ending n i.val < r t := by
    dsimp [ending]
    linarith [h.1.1]
  exact (hr t _ h.1.2.le last).trans h.2.2.2.1

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem eventual_end_eq_first [Finite X] (f : RegularPath X) (good : ∀ x e, Good f x e) (x e : X) :
    ∀ᶠ n in atTop, endCellCount n x e f = observedCount n x e f := by
  let : Fintype X := Fintype.ofFinite X
  filter_upwards [eventually_first_ends f] with n settle
  by_cases ne : x=e
  · subst e
    have bad (i : Fin (2^n)) : f ∉ cellEvent n i.val x x := by
      intro h
      obtain ⟨t,ht⟩ := (cell_event_literal n i.val x x f).mp h
      exact ht.2.2.1 rfl
    simp [endCellCount,observedCount,Set.indicator_of_notMem,bad]
  simp only [endCellCount,ne,ite_false,observedCount]
  apply Finset.sum_congr rfl
  intro i _
  have law : f ∈ pairEvent (beginning n i.val) (ending n
    i.val) x e ↔ f ∈ cellEvent n i.val x e := by
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨t,j,ht⟩ := end_difference_gives_first f good n i x hx (he ▸ Ne.symm ne)
      have eq : j = e := (settle i x j t ht).symm.trans he
      exact (cell_event_literal n i.val x e f).mpr ⟨t,eq ▸ ht⟩
    · intro h
      obtain ⟨t,ht⟩ := (cell_event_literal n i.val x e f).mp h
      exact ⟨ht.2.1,settle i x e t ht⟩
  by_cases h : f ∈ cellEvent n i.val x e
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (law.mpr h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun k => h (law.mp k))]

/-- Cardinality of the set of jump times on a specified directed edge. -/
def realCount (f : RegularPath X) (x e : X) : ℝ≥0∞ :=
  ((jumpSet f x e).ncard : ℝ≥0∞)

/-- Sum of directed jump counts over all state pairs. -/
def allCounts (f : RegularPath X) : ℝ≥0∞ := ∑ x, ∑ e, realCount f x e

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem endCellCount_le_all (f : RegularPath X) (good : ∀ x e, Good f x e)
    (n : ℕ) (x e : X) : endCellCount n x e f ≤ allCounts f := by
  by_cases ne : x=e
  · simp [endCellCount,ne]
  simp only [endCellCount,ne,ite_false]
  calc
    _ ≤ ∑ i : Fin (2^n), ∑ j : X, (cellEvent n i.val x j).indicator (fun _=>1) f := by
      apply Finset.sum_le_sum
      intro i _
      by_cases he : f ∈ pairEvent (beginning n i.val) (ending n i.val) x e
      · rw [Set.indicator_of_mem he]
        obtain ⟨t,j,ht⟩ := end_difference_gives_first f good n i x he.1 (he.2 ▸ Ne.symm ne)
        have event := (cell_event_literal n i.val x j f).mpr ⟨t,ht⟩
        have bound := Finset.single_le_sum
          (s:=(Finset.univ:Finset X)) (f:=fun j : X =>
            (cellEvent n i.val x j).indicator (fun _=>(1:ℝ≥0∞)) f)
            (fun _ _ => bot_le) (Finset.mem_univ j)
        rwa [Set.indicator_of_mem event] at bound
      · rw [Set.indicator_of_notMem he]
        exact bot_le
    _ = ∑ j : X, observedCount n x j f := Finset.sum_comm
    _ ≤ ∑ j : X, realCount f x j := by
      apply Finset.sum_le_sum
      intro j _
      unfold realCount
      rw [← count_sup_exact (good x j)]
      exact le_iSup (fun k => observedCount k x j f) n
    _ ≤ allCounts f := by
      unfold allCounts
      exact Finset.single_le_sum (f:=fun y : X => ∑ j, realCount f y j)
        (fun _ _ => zero_le) (Finset.mem_univ x)

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem eventual_end_eq_real [Finite X] (f : RegularPath X) (good : ∀ x e, Good f x e) (x e : X) :
    ∀ᶠ n in atTop, endCellCount n x e f = realCount f x e := by
  let : Fintype X := Fintype.ofFinite X
  filter_upwards [eventual_end_eq_first f good x e, all_jumps_eventually (good x e)] with n h j
  rw [h,count_is_card,j]
  rfl

include pair in
omit [MeasurableSingletonClass X] in
theorem all_good_ae : ∀ᵐ f ∂P, ∀ x e, Good f x e :=
  ae_all_iff.mpr fun x => ae_all_iff.mpr fun e =>
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
      raw_no_deterministic_jump C P pair x e (beginning n i)

include pair in
theorem realCount_lintegral_upper (x e : X) :
    (∫⁻ f,realCount f x e ∂P) ≤ ENNReal.ofReal (C.π x*C.rate x e) := by
  have g := all_good_ae C P pair
  rw [← (end_cells_flux_limit C P pair x e).liminf_eq]
  apply le_trans _ (lintegral_liminf_le (fun n => endCellCount_meas n x e))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [g] with f good
  exact ((tendsto_const_nhds (x:=realCount f x e)).congr'
      (eventual_end_eq_real f good x e |>.mono (fun _ h => h.symm))).liminf_eq.symm

include pair in
/-- Exact actual directed traversal count on the stationary unit window,
no reciprocal support, positive-exit, irreducibility or full-support
assumption. The raw hidden law is on the actual regular CTMC paths. -/
theorem expected_directed_count_unit_of_pairs (x e : X) :
    (∫⁻ f,realCount f x e ∂P) = ENNReal.ofReal (C.π x*C.rate x e) := by
  have g := all_good_ae C P pair
  have meas (x e : X) : AEMeasurable (fun f => realCount f x e) P := by
    refine (Measurable.iSup (fun n => observedCount_meas n x e)).aemeasurable.congr ?_
    exact g.mono (fun _ good => count_sup_exact (good x e))
  have fin : (∫⁻ f,allCounts f ∂P) ≠ ⊤ := by
    unfold allCounts
    rw [lintegral_finsetSum' Finset.univ (f:=fun x f => ∑ e, realCount f x e)
      (fun x _ => by
        have H := Finset.aemeasurable_sum (Finset.univ : Finset X) (fun e _ => meas x e)
        have E : (∑ e : X, fun f => realCount f x e) = (fun f => ∑ e : X, realCount f x e) := by
          funext f; rw [Finset.sum_apply]
        rwa [E] at H)]
    have inner (x : X) : (∫⁻ f,∑ e,realCount f x e ∂P) =
        ∑ e,∫⁻ f,realCount f x e ∂P :=
      lintegral_finsetSum' Finset.univ (f:=fun e f => realCount f x e) (fun e _ => meas x e)
    simp_rw [inner]
    exact ENNReal.sum_ne_top.mpr fun x _ =>
      ENNReal.sum_ne_top.mpr fun e _ =>
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (realCount_lintegral_upper C P pair x e)
  have lim := tendsto_lintegral_of_dominated_convergence (μ:=P) allCounts
    (fun n => endCellCount_meas n x e)
    (fun n => g.mono (fun f good => endCellCount_le_all f good n x e)) fin
    (g.mono (fun f good =>
      (tendsto_const_nhds (x:=realCount f x e)).congr' (eventual_end_eq_real f good x e |>.mono
        (fun _ h => h.symm))))
  exact tendsto_nhds_unique lim (end_cells_flux_limit C P pair x e)


/-- Read a regular path after the increasing affine time change `t ↦ a + W t`. -/
def affinePath (a W : ℝ) (hW : 0 < W) (f : RegularPath X) : RegularPath X := by
  refine ⟨fun t => f.val (a+W*t),?_⟩
  intro t
  obtain ⟨⟨b,tb,right⟩,l,lt,y,left⟩ := f.property (a+W*t)
  refine ⟨⟨(b-a)/W,(lt_div_iff₀ hW).2 (by linarith),?_⟩,
    (l-a)/W,(div_lt_iff₀ hW).2 (by linarith),y,?_⟩
  · intro s ts sb
    exact right _ (by linarith [mul_le_mul_of_nonneg_left ts hW.le])
      (by linarith [(lt_div_iff₀ hW).1 sb])
  · intro s hs st
    exact left _ (by linarith [(div_lt_iff₀ hW).1 hs])
      (by linarith [mul_lt_mul_of_pos_left st hW])

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
theorem affinePath_meas (a W : ℝ) (hW : 0 < W) : Measurable (affinePath (X:=X) a W hW) := by
  refine Measurable.subtype_mk ?_
  exact Measurable.of_eval (fun t => (measurable_pi_apply (a+W*t)).comp measurable_subtypeVal)

/-- Speed up all rates by the same nonnegative factor without changing stationary weights. -/
def scaledRates (C : StationaryRates X) (W : ℝ) (hW : 0 ≤ W) : StationaryRates X where
  π := C.π
  rate x e := W * C.rate x e
  weight_nonneg := C.weight_nonneg
  total := C.total
  nonneg x e := mul_nonneg hW (C.nonneg x e)
  diagonal x := by simp [C.diagonal]
  stationary x := by
    calc
      _ = W * (∑ j, C.π x * C.rate x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = W * (∑ j, C.π j * C.rate j x) := by rw [C.stationary]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem scaledGenerator (C : StationaryRates X) (W : ℝ) (hW : 0 ≤ W) :
    rawGenerator (scaledRates C W hW) = W • rawGenerator C := by
  ext i j
  by_cases h : i=j
  · simp [rawGenerator, scaledRates, h, Finset.mul_sum, mul_sub]
  · simp [rawGenerator, scaledRates, h]

theorem scaledPairLaw (C : StationaryRates X) (P : Measure (RegularPath X)) (p : PairLaw C P)
    (a W : ℝ) (hW : 0 < W) :
    PairLaw (scaledRates C W hW.le) (P.map (affinePath a W hW)) := by
  intro s t hst x e
  rw [Measure.map_apply (affinePath_meas _ _ _) (pairEvent_meas ..)]
  change P (pairEvent (a+W*s) (a+W*t) x e) = _
  rw [p _ _ (by linarith [mul_lt_mul_of_pos_left hst hW]) x e, scaledGenerator]
  have shift : (a+W*t)-(a+W*s) = (t-s)*W := by ring
  simp only [scaledRates,propM,smul_smul,shift]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem jump_affine_iff (f : RegularPath X) (a W : ℝ) (hW : 0 < W)
    (x e : X) (t : ℝ) :
    Jump (affinePath a W hW f) x e t ↔ Jump f x e (a+W*t) := by
  constructor
  · rintro ⟨ne,fe,l,lt,before⟩
    refine ⟨ne,fe,a+W*l,(by linarith [mul_lt_mul_of_pos_left lt hW]),?_⟩
    intro s ls st
    have h₁ : l < (s-a)/W := (lt_div_iff₀ hW).2 (by linarith)
    have h₂ : (s-a)/W < t := (div_lt_iff₀ hW).2 (by linarith)
    have o := before _ h₁ h₂
    change f.val (a+W*((s-a)/W)) = x at o
    have eq : a+W*((s-a)/W) = s := by field_simp; ring
    rwa [eq] at o
  · rintro ⟨ne,fe,l,lt,before⟩
    refine ⟨ne,fe,(l-a)/W,(div_lt_iff₀ hW).2 (by linarith),?_⟩
    intro s ls st
    exact before _ (by linarith [(div_lt_iff₀ hW).1 ls])
      (by linarith [mul_lt_mul_of_pos_left st hW])

/-- Number of directed jumps strictly inside the requested time window. -/
def intervalCount (f : RegularPath X) (a W : ℝ) (x e : X) : ℝ≥0∞ :=
  ({t | t ∈ Ioo a (a+W) ∧ Jump f x e t}.ncard : ℝ≥0∞)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem affineCount [Finite X] (f : RegularPath X) (a W : ℝ) (hW : 0 < W) (x e : X) :
    realCount (affinePath a W hW f) x e = intervalCount f a W x e := by
  let : Fintype X := Fintype.ofFinite X
  have inj : Function.Injective (fun t : ℝ => a+W*t) := by
    intro i j h
    exact (mul_right_inj' hW.ne').mp (add_left_cancel h)
  have eq : (fun t : ℝ => a+W*t) '' jumpSet (affinePath a W hW f) x e =
      {t | t ∈ Ioo a (a+W) ∧ Jump f x e t} := by
    ext t
    constructor
    · rintro ⟨s,⟨⟨s0,s1⟩,j⟩,rfl⟩
      exact ⟨⟨by linarith [mul_pos hW s0],by linarith [mul_lt_mul_of_pos_left s1 hW]⟩,
        (jump_affine_iff f a W hW x e s).mp j⟩
    · rintro ⟨⟨lo,hi⟩,j⟩
      let s := (t-a)/W
      have e₁ : a+W*s = t := by dsimp [s]; field_simp; ring
      exact ⟨s,⟨⟨div_pos (by linarith) hW,(div_lt_iff₀ hW).2 (by linarith)⟩,
        (jump_affine_iff f a W hW x e s).mpr (e₁.symm ▸ j)⟩,e₁⟩
  unfold realCount intervalCount
  rw [←eq, Set.ncard_image_of_injective _ inj]

include law in
/-- Genuine, directed CTMC traversals on any fixed positive physical
window: the expected count is π(x)q(x,e)W. This is on the literal
regular raw competitor law; the proof converges to actual state changes,
not equal-label self ticks or an endpoint-grid proxy. -/
theorem raw_expected_directed_count (a W : ℝ) (hW : 0 < W) (x e : X) :
    (∫⁻ f,intervalCount f a W x e ∂P) = ENNReal.ofReal (C.π x*C.rate x e*W) := by
  let S := affinePath (X:=X) a W hW
  let Q := P.map S
  let D := scaledRates C W hW.le
  have p : PairLaw D Q := scaledPairLaw C P (pairLaw_of_raw C P law) a W hW
  have m : AEMeasurable (fun f => realCount f x e) Q := by
    refine (Measurable.iSup (fun n => observedCount_meas n x e)).aemeasurable.congr ?_
    exact (all_good_ae D Q p).mono (fun _ good => count_sup_exact (good x e))
  calc
    _ = ∫⁻ f, realCount (S f) x e ∂P := lintegral_congr (fun f => (affineCount f a W hW x e).symm)
    _ = ∫⁻ f, realCount f x e ∂Q := (lintegral_map' m (affinePath_meas _ _ _).aemeasurable).symm
    _ = _ := by
      rw [expected_directed_count_unit_of_pairs D Q p x e]
      change ENNReal.ofReal (C.π x*(W*C.rate x e)) = _
      congr 1
      ring

end C195.RawDirectedCount
