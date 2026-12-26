/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B203.NativeBins
public import LeanPool.BinaryMovieApproximation.U12B203.EventEntropy

/-! The exact original finite-rival quantitative selected two-bin
obstruction, applied to the whole held forward/overlap law before
event partitioning. Robust limiting claims are not involved. -/

@[expose] public section
namespace U12B203
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B169 U12B194 U12B197
open U12B179 U12B182 U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal NNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

omit [DecidableEq X] [Fintype X] in
theorem gated_event_apply [Finite X] (d : X → Bool) (k : ℕ) {A : Set (AllTraces X)}
    (μ : Measure (AllTraces X))
    {D : Set ℝ} (mD : MeasurableSet D) :
    gatedCenter d k A μ D=μ ((center d k)⁻¹' D∩A) := by
  classical
  let := Fintype.ofFinite X
  rw [gatedCenter,Measure.map_apply (center_measurable d k) mD,
    Measure.restrict_apply ((center_measurable d k) mD)]

include law in
theorem normalized_midpoint_full_price (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let r : ℝ≥0 := ⟨∑ i : Inside d,entering C d i,r0.le⟩
    let L := r⁻¹ • U12B169.law C d k
    let M := r⁻¹ • overlap C d k
    L univ=1 ∧ M univ≤1 ∧ finiteLLR L M ∧
      (r:ℝ)*logEntropy L M≤(k:ℝ)*dissipation C := by
  intro r L M
  let A := U12B169.law C d k
  let B := overlap C d k
  have mass : A univ=(r:ℝ≥0∞) := by
    rw [←ENNReal.ofReal_coe_nnreal]
    exact original_held_total_mass C P law seed d k hk
  have dom : B univ≤A univ := overlap_mass_le C d k
  let _ : IsFiniteMeasure A := ⟨mass.trans_lt ENNReal.coe_lt_top⟩
  let _ : IsFiniteMeasure B := ⟨dom.trans_lt (mass.trans_lt ENNReal.coe_lt_top)⟩
  have raw := native_midpoint_price C P law seed d k hk r0
  have sc := log_entropy_smul r⁻¹ raw.1
  have rp : 0<(r:ℝ) := r0
  have rn : r≠0 := by exact_mod_cast rp.ne'
  have en : (r:ℝ≥0∞)≠0 := by exact_mod_cast rn
  have l1 : L univ=1 := by
    change (r⁻¹ • A) univ=1
    rw [Measure.coe_nnreal_smul_apply,ENNReal.coe_inv rn,mass,
      ENNReal.inv_mul_cancel en ENNReal.coe_ne_top]
  have m1 : M univ≤1 := by
    calc
      _≤L univ := by
        change (r⁻¹ • B) univ≤(r⁻¹ • A) univ
        rw [Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
        exact mul_le_mul_right dom _
      _=1 := l1
  refine ⟨l1,m1,sc.1,?_⟩
  change (r:ℝ)*logEntropy (r⁻¹ • A) (r⁻¹ • B)≤_
  rw [sc.2,NNReal.coe_inv,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul]
  rw [raw.2]
  have p := quantitative_price_bound C d k hk r0
  linarith

include law in
/-- The original finite-machine Bernoulli selected two-bin entropy
bound for actual equal-width residence bins in nonnegative time.
The formula includes y=1; x=0<y is impossible separately. -/
theorem original_selected_two_bin_price (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) {a b width : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ width) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let F := r⁻¹ • physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)
    let x := (F (Ioc a (a + width))).toReal
    let y := (F (Ioc b (b + width))).toReal
    x < y → 0 < x ∧ (r : ℝ) * bernPrice y x ≤ (k : ℝ) * dissipation C := by
  intro r F x y inc
  let I := Ioc a (a + width)
  let J := Ioc b (b + width)
  let L := r⁻¹ • U12B169.law C d k
  let M := r⁻¹ • overlap C d k
  let H := gatedCenter d k (chosen d k G) M
  let E := (center d k) ⁻¹' J ∩ chosen d k G
  have mE : MeasurableSet E :=
    ((center_measurable d k) measurableSet_Ioc).inter (chosen_measurable d k mG)
  have Fchart : gatedCenter d k (chosen d k G) L = F := by
    change gatedCenter d k (chosen d k G) (r⁻¹ • U12B169.law C d k) = _
    rw [gated_smul, ← sampledAnchor_read_held C P law seed d k hk,
      physical_selected_projection C P law seed d k hk mG]
  have fav : L E = F J := by
    have t := gated_event_apply d k (A := chosen d k G) L (D := J) measurableSet_Ioc
    change gatedCenter d k (chosen d k G) L J = L E at t
    rw [Fchart] at t
    exact t.symm
  have hav : M E = H J :=
    (gated_event_apply d k (A := chosen d k G) M (D := J) measurableSet_Ioc).symm
  have o : selectedPriceSpec C d k r F H :=
    original_physical_duration_price C P law seed d k hk r0 mG
  have bnd : M E ≤ F I := by
    rw [hav]
    exact
      (native_selected_overlap_bins C P law seed d hk r0 mG a0 ab w0).trans
        (Measure.le_iff.mp o.2.1 I measurableSet_Ioc)
  have hI : F I ≠ ∞ :=
    (measure_mono (subset_univ I)).trans_lt (o.2.2.1.trans_lt ENNReal.one_lt_top) |>.ne
  have raw := normalized_midpoint_full_price C P law seed d hk r0
  have l1 : L univ = 1 := raw.1
  have m1 : M univ ≤ 1 := raw.2.1
  let _ : IsFiniteMeasure L := ⟨l1.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure M := ⟨m1.trans_lt ENNReal.one_lt_top⟩
  have xx : (M E).toReal ≤ x := ENNReal.toReal_mono hI bnd
  have yy : (L E).toReal = y := congrArg ENNReal.toReal fav
  have pre := bernoulli_event_bound raw.2.2.1 l1 m1 mE xx (yy ▸ inc)
  rw [yy] at pre
  exact ⟨pre.1, (mul_le_mul_of_nonneg_left pre.2 r.val_nonneg).trans raw.2.2.2⟩

omit [DecidableEq X] [Fintype X] in
theorem diagonal_gated_sum [Finite X] (d : X → Bool) (k : ℕ) (μ : Measure (AllTraces X))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    gatedCenter d k (diagonalChoice d k G) μ =
      gatedCenter d k (chosen d k G) μ + gatedCenter d k (chosen d k Gᶜ) μ := by
  classical
  let := Fintype.ofFinite X
  apply Measure.ext
  intro D mD
  rw [_root_.add_apply, gated_event_apply d k μ mD, gated_event_apply d k μ mD,
    gated_event_apply d k μ mD]
  unfold diagonalChoice
  rw [Set.inter_union_distrib_left]
  apply measure_union ?_ (((center_measurable d k) mD).inter (chosen_measurable d k mG.compl))
  apply Set.disjoint_left.mpr
  rintro z ⟨_, a⟩ ⟨_, b⟩
  exact b.2.1 a.2.1

include law in
/-- Original both-pass/both-fail diagonal option: the actual
normalized overlap is the sum of two disjoint native exponential
mixtures, not an off-diagonal or independence assertion. -/
theorem original_diagonal_exponential_mixture (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    ∃ weight rate : (Inside (opp d) ⊕ Inside (opp d)) → ℝ,
      (∀ i, 0 ≤ weight i) ∧
        (∀ i, 0 < rate i) ∧
          (∑ i, weight i) ≤ 1 ∧
            gatedCenter d k (diagonalChoice d k G) (r⁻¹ • overlap C d k) =
              atomicExpMixture weight rate := by
  intro r
  let M := r⁻¹ • overlap C d k
  obtain ⟨p, l, p0, l0, _, hp⟩ :=
    original_selected_exponential_mixture C P law seed d hk r0 mG
  obtain ⟨q, s, q0, s0, _, hq⟩ :=
    original_selected_exponential_mixture C P law seed d hk r0 mG.compl
  let wt : (Inside (opp d) ⊕ Inside (opp d)) → ℝ := Sum.elim p q
  let rt : (Inside (opp d) ⊕ Inside (opp d)) → ℝ := Sum.elim l s
  have wn : ∀ i, 0 ≤ wt i := fun i => Sum.rec p0 q0 i
  have rn : ∀ i, 0 < rt i := fun i => Sum.rec l0 s0 i
  have eq : gatedCenter d k (diagonalChoice d k G) M = atomicExpMixture wt rt := by
    rw [diagonal_gated_sum d k M mG]
    have pn : gatedCenter d k (chosen d k G) M = atomicExpMixture p l := hp
    have qn : gatedCenter d k (chosen d k Gᶜ) M = atomicExpMixture q s := hq
    rw [pn, qn]
    simp [atomicExpMixture, wt, rt, Fintype.sum_sum_type]
  have pr := original_diagonal_selector_price C P law seed d k hk r0 mG
  have S : gatedCenter d k (diagonalChoice d k G) M univ ≤ 1 :=
    (Measure.le_iff.mp pr.2.1 univ MeasurableSet.univ).trans pr.2.2.1
  rw [eq, atomic_exp_total wt rt wn rn] at S
  have m : 0 ≤ ∑ i, wt i := Finset.sum_nonneg (fun i _ => wn i)
  have z : (∑ i, wt i) ≤ 1 := by
    simpa only [ENNReal.toReal_ofReal m, ENNReal.toReal_one] using
      (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) S)
  exact ⟨wt, rt, wn, rn, z, eq⟩

end
end U12B203
