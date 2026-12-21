/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B308.Packets
public import LeanPool.BinaryMovieApproximation.U12B303.OneDigit
public import LeanPool.BinaryMovieApproximation.U12B220.WeakRobust
public import LeanPool.BinaryMovieApproximation.U12B226.RawFamily

/-! Exact original one-digit selector in the literal CP54 packet
coordinates, including the genuine boundary-null inputs. -/

@[expose] public section
namespace U12B308
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path A62U12.Bridge A62U12.Family A62U12.Flow
open U12B105 U12B145 U12B226 U12B176 U12B182 U12B206 U12B209 U12B213 U12B216 U12B220 U12B229
  U12B232 U12B303
open scoped ENNReal NNReal Topology
noncomputable section



private theorem exp_clock_no_real_atom (x : ℝ) :
    expLaw ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' {x})=0 := by
  have m : MeasurableSet ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' ({x}:Set ℝ)) :=
    (measurableSet_singleton _).preimage measurable_coe_nnreal_real
  unfold expLaw
  apply withDensity_absolutelyContinuous
  have mt : Measurable Real.toNNReal := by fun_prop
  rw [clockVol,Measure.map_apply mt m,posVol,Measure.restrict_apply (m.preimage mt)]
  apply measure_mono_null _ (measure_singleton x)
  rintro t ⟨q,h⟩
  change ((t.toNNReal:ℝ):ℝ)∈({x}:Set ℝ) at q
  rwa [Real.coe_toNNReal _ h.le] at q

/-- The true packet comes from the same at-crossing law, so every
one-coordinate level set has zero measure, at every depth and order. -/
theorem packet_coordinate_null (k c hc) (l r : ℕ) (j : Fin (l + r)) (x : ℝ) :
    ((atCross k c hc true).map (rootPacket l r)) ((fun v=>v j) ⁻¹' {x})=0 := by
  let m : ℝ≥0→ℝ := fun t=>t
  have e : ((atCross k c hc true).map (rootPacket l r)).map (fun v=>v j)=expLaw.map m := by
    rw [Measure.map_map (measurable_pi_apply _) (root_packet_meas l r)]
    have h : (fun (v : Fin (l+r)→ℝ)=>v j) ∘ rootPacket l r=
        m ∘ (fun v : Lengths=>v ((j.val:ℤ)-(l:ℤ))) := rfl
    have mm : Measurable m := measurable_coe_nnreal_real
    have atj : Measurable (fun v : Lengths=>v ((j.val:ℤ)-(l:ℤ))) := measurable_pi_apply _
    rw [h,←Measure.map_map mm atj,crossing_time]
  have E := congrArg (fun (t : Measure ℝ)=>t {x}) e
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton _)] at E
  exact E.trans (exp_clock_no_real_atom x)

private theorem packet_interval_frontier_null (k c hc) (l r : ℕ) (j : Fin (l + r))
    {u v : ℝ} (lt : u < v) :
    ((atCross k c hc true).map (rootPacket l r)) (frontier ((fun w=>w j) ⁻¹' Ioc u v))=0 := by
  apply measure_mono_null ((continuous_apply j).frontier_preimage_subset _)
  rw [frontier_Ioc lt,show ({u,v}:Set ℝ)={u}∪{v} by ext x; simp [or_comm],preimage_union]
  exact measure_union_null (packet_coordinate_null k c hc l r j u) (packet_coordinate_null k c hc l
    r j v)

private theorem packet_gate_zero (k c hc) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) (h : ((atCross k c hc true).map (rootPacket l r)) G = 0) :
    wholeMean (idealPath k c hc) l r G=0 := by
  rw [Measure.map_apply (root_packet_meas l r) mG] at h
  rw [ideal_whole_packet_mean k c hc l r mG]
  simp [Measure.real,h]

/-- The same outward, first-digit, no-extra-constraint selector
on the actual native one-hold flank in either direction. -/
def digitGate : Set (Fin (2*1-1)→ℝ) := (fun v=>v 0) ⁻¹' Ioc 0 (Real.log 2)

theorem digit_gate_meas : MeasurableSet digitGate :=
  (continuous_apply 0).measurable (measurableSet_Ioc)

private theorem one_digit_root_gate (a b : ℝ) :
    rootPacket 1 2 ⁻¹' symmetricBinGate (k:=1) (by decide) digitGate (Ioc a b)=
      oneDigitGate (times a b) := rfl

private theorem one_digit_selected_packet (a b : ℝ) :
    symmetricBinGate (k:=1) (by decide) digitGate (Ioc a b)=
      ((fun v : Fin 3→ℝ=>v 0) ⁻¹' Ioc 0 (Real.log 2)) ∩
      (((fun v : Fin 3→ℝ=>v 2) ⁻¹' Ioc 0 (Real.log 2)) ∩ ((fun v :
        Fin 3→ℝ=>v 1) ⁻¹' Ioc a b)) := rfl

/-- Real whole physical marks, not just a latent marginal: the
native normalized CP54 x and y are the original explicit masses. -/
theorem ideal_one_digit_observed_bins (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    let P := idealPath 0 c hc
    let q := ∫ f, trueCount f ∂P
    observedBin P (k := 1) (by decide) digitGate (Ioc c (hi c)) q = 0 ∧
      observedBin P (k := 1) (by decide) digitGate (Ioc (hi c) (hi c + Real.log 2)) q =
        Real.exp (-c) / 16 := by
  have eq (a b : ℝ) :
    observedBin (idealPath 0 c hc) (k := 1) (by decide) digitGate (Ioc a b)
        (∫ f, trueCount f ∂idealPath 0 c hc) =
      (atCross 0 c hc true).real (oneDigitGate (times a b)) := by
    rw [observedBin, (ideal_oriented_rate 0 c hc).2]
    change
      wholeMean (idealPath 0 c hc) 1 2
            (symmetricBinGate (k := 1) (by decide) digitGate (Ioc a b)) /
          (1 / 2) =
        _
    rw [ideal_whole_packet_mean 0 c hc 1 2
        (symmetricBinGate_measurable (by decide) digit_gate_meas measurableSet_Ioc),
      one_digit_root_gate]
    ring
  dsimp only
  rw [eq, eq]
  obtain ⟨x, y⟩ := ideal_oneDigit_palm_contrast c hc
  unfold Measure.real
  rw [x, y, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (by norm_num))]
  exact ⟨rfl, rfl⟩

/-- The exact joint CP54 gate is Palm-boundary-null for every
nonempty central interval, by original exponential holding marginals. -/
theorem ideal_one_digit_joint_boundary (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {a b : ℝ} (lt : a < b) :
    wholeMean (idealPath 0 c hc) 1 2
      (frontier (symmetricBinGate (k:=1) (by decide) digitGate (Ioc a b)))=0 := by
  apply packet_gate_zero 0 c hc 1 2 isClosed_frontier.measurableSet
  rw [one_digit_selected_packet]
  apply null_frontier_inter
  · exact packet_interval_frontier_null 0 c hc 1 2 0 (Real.log_pos (by norm_num))
  · exact null_frontier_inter
      (packet_interval_frontier_null 0 c hc 1 2 2 (Real.log_pos (by norm_num)))
      (packet_interval_frontier_null 0 c hc 1 2 1 lt)

/-- Separately, the exact CP54 left and right side-frontier and
selected central-bin-frontier premises hold, without a joint density. -/
theorem ideal_one_digit_separate_boundaries (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {a b : ℝ} (lt : a < b) :
    wholeMean (idealPath 0 c hc) 1 2 (leftRead 1 ⁻¹' frontier digitGate)=0 ∧
    wholeMean (idealPath 0 c hc) 1 2 (rightRead 1 ⁻¹' frontier digitGate)=0 ∧
    wholeMean (idealPath 0 c hc) 1 2
      (symmetricBinGate (k:=1) (by decide) digitGate (frontier (Ioc a b)))=0 := by
  let μ := (atCross 0 c hc true).map (rootPacket 1 2)
  have hw : 0<Real.log 2 := Real.log_pos (by norm_num)
  have E : frontier digitGate ⊆ (fun v : Fin (2*1-1)→ℝ=>v 0) ⁻¹' ({0,Real.log 2}:Set ℝ) := by
    have C : Continuous (fun v : Fin (2*1-1)→ℝ=>v 0) := continuous_apply _
    simpa only [digitGate,frontier_Ioc hw] using C.frontier_preimage_subset (Ioc 0 (Real.log 2))
  have side (i : Fin 3) : μ ((fun v=>v i) ⁻¹' ({0,Real.log 2}:Set ℝ))=0 := by
    rw [show ({0,Real.log 2}:Set ℝ)={0}∪{Real.log 2} by ext z; simp [or_comm],preimage_union]
    exact measure_union_null (packet_coordinate_null 0 c hc 1 2 i 0) (packet_coordinate_null 0 c hc
      1 2 i _)
  refine ⟨packet_gate_zero 0 c hc 1 2 ((Measurable.of_eval fun _=>measurable_pi_apply _)
      (isClosed_frontier.measurableSet)) (measure_mono_null (preimage_mono E) (side 0)),
    packet_gate_zero 0 c hc 1 2 ((Measurable.of_eval fun _=>measurable_pi_apply _)
      (isClosed_frontier.measurableSet)) (measure_mono_null (preimage_mono E) (side 2)),?_⟩
  apply packet_gate_zero 0 c hc 1 2 (symmetricBinGate_measurable
    (by decide) digit_gate_meas isClosed_frontier.measurableSet)
  apply measure_mono_null (show symmetricBinGate (k:=1) (by decide) digitGate (frontier (Ioc a b)) ⊆
      (fun v : Fin 3→ℝ=>v 1) ⁻¹' (frontier (Ioc a b)) from fun _ h=>h.2.2)
  rw [frontier_Ioc lt,show ({a,b}:Set ℝ)={a}∪{b} by ext z; simp [or_comm],preimage_union]
  exact measure_union_null (packet_coordinate_null 0 c hc 1 2 1 a) (packet_coordinate_null 0 c hc 1
    2 1 b)

/-- The original raw arbitrary finite generators obey the literal CP54
two-bin obstruction at the one-digit target. A finite raw liminf
would give a finite-cost support-lifted subsequence, with exactly the
same observed words, to which the checked CP54 argument applies. -/
theorem ideal_one_digit_raw_words_infinite {S : ℕ → Type*} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)] (C : ∀ n, StationaryRates (S n))
    (b : ∀ n, S n → Bool) (P : ∀ n, Measure (ℝ → S n))
    (pl : ∀ n, rawHiddenLaw (C n) (P n)) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (wc :
      ∀ j,
        WordConverges (fun n => (P n).map (rivalGridWord (b n) (mesh j)))
          ((idealPath 0 c hc).map (sample (mesh j)))) :
    liminf (fun n => extendedEntropy (C n)) atTop = ⊤ := by
  let L := liminf (fun n => extendedEntropy (C n)) atTop
  by_contra bad
  have finite : L < ∞ := lt_of_le_of_ne le_top bad
  obtain ⟨s, slim, cf⟩ :=
    exists_seq_tendsto_liminf (f := atTop) (u := fun n : ℕ => extendedEntropy (C n))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slim.eventually (Iio_mem_nhds finite))
  let i (n : ℕ) := s (n + N)
  have addN : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    (show StrictMono (fun n : ℕ => n + N) from fun _ _ p =>
        Nat.add_lt_add_right p _).tendsto_atTop
  have ilim : Tendsto (fun n => extendedEntropy (C (i n))) atTop (𝓝 L) := slim.comp addN
  have itop : Tendsto i atTop atTop := cf.comp addN
  have recip (n : ℕ) : supportedReciprocal (C (i n)) := by
    have f : extendedEntropy (C (i n)) < ∞ := hN (n + N) (by omega)
    by_contra q
    rw [extendedEntropy, ite_eq_right q] at f
    exact lt_irrefl _ f
  let X (n : ℕ) := Lifted (C (i n))
  let _ (n : ℕ) : MeasurableSpace (X n) := ⊤
  let _ (n : ℕ) : MeasurableSingletonClass (X n) := ⟨fun _ => trivial⟩
  let R (n : ℕ) := liftRival (C (i n)) (recip n)
  have E (n : ℕ) :
    ∃ H : Measure (RegularPath (X n)),
      IsProbabilityMeasure H ∧
        hiddenLaw (rivalSkeleton (R n)) (H.map Subtype.val) ∧
          (H.map Subtype.val).map (eraseAux (C (i n))) = P (i n) :=
    stationary_lift_exists (C (i n)) (recip n) (P (i n)) (pl (i n))
  choose H hprob hlaw hproj using E
  let _ (n : ℕ) : IsProbabilityMeasure (H n) := hprob n
  let p (n : ℕ) := (H n).map Subtype.val
  let _ (n : ℕ) : IsProbabilityMeasure (p n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      inferInstance
  have Sx (n : ℕ) : Nonempty (X n) := by
    by_contra q
    let _ : IsEmpty (X n) := not_nonempty_iff.mp q
    have eq := (R n).norm
    simp at eq
  let seed (n : ℕ) := Classical.choice (Sx n)
  have J (j n : ℕ) :
    ∃ Q : Measure (RegularPath (X n)),
      IsProbabilityMeasure Q ∧
        hiddenLaw (rivalSkeleton (retimedRival (R n) (mesh j) (mesh_pos j)))
          (Q.map Subtype.val) := by
    obtain ⟨Q, q, law, _, _⟩ :=
      rival_cadlag_law (retimedRival (R n) (mesh j) (mesh_pos j)) (seed n)
    exact ⟨Q, q, law⟩
  choose Q qp ql using J
  let _ (j n : ℕ) : IsProbabilityMeasure (Q j n) := qp j n
  let d (n : ℕ) : X n → Bool := opp ((b (i n)) ∘ forget (C (i n)))
  have words (j : ℕ) :
    WordConverges (fun n => (p n).map (rivalGridWord (opp (d n)) (mesh j)))
      ((idealPath 0 c hc).map (sample (mesh j))) := by
    have eq (n : ℕ) :
      (p n).map (rivalGridWord (opp (d n)) (mesh j)) =
        (P (i n)).map (rivalGridWord (b (i n)) (mesh j)) := by
      change (p n).map (rivalGridWord (opp (opp ((b (i n)) ∘ forget (C (i n))))) (mesh j)) = _
      rw [opp_involution]
      exact raw_grid_lift_exact (C (i n)) (b (i n)) (mesh j) (P (i n)) (H n) (hproj n)
    simp_rw [eq]
    intro A a
    exact ((wc j) A a).comp itop
  have raw : Tendsto (fun n => dissipation (R n)) atTop (𝓝 L.toReal) := by
    have t := (ENNReal.tendsto_toReal finite.ne).comp ilim
    apply t.congr
    intro n
    change (extendedEntropy (C (i n))).toReal = dissipation (R n)
    rw [extendedEntropy, ite_eq_left (recip n), ← lift_entropy (C (i n)) (recip n)]
    exact ENNReal.toReal_ofReal (U12B150.native_entropy_nonneg (R n))
  have budget : ∃ᶠ n in atTop, dissipation (R n) ≤ L.toReal + 1 :=
    (raw.eventually (Iio_mem_nhds (lt_add_one _))).frequently.mono (fun _ h => h.le)
  let V := idealPath 0 c hc
  have st := ideal_native_stationary 0 c hc
  have hrate := ideal_oriented_rate 0 c hc
  have rp : 0 < ∫ f, trueCount f ∂V := by
    change 0 < ∫ f, trueCount f ∂idealPath 0 c hc
    rw [hrate.2]
    norm_num
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans hc
  have hw : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have I : c < c + Real.log 2 := lt_add_of_pos_right _ hw
  have J : hi c < hi c + Real.log 2 := lt_add_of_pos_right _ hw
  obtain ⟨zero, late⟩ := ideal_one_digit_observed_bins c hc
  have rise :
    observedBin V (k := 1) (by decide) digitGate (Ioc c (hi c)) (∫ f, trueCount f ∂V) <
      observedBin V (k := 1) (by decide) digitGate (Ioc (hi c) (hi c + Real.log 2))
        (∫ f, trueCount f ∂V) := by
    change observedBin (idealPath 0 c hc) _ _ _ _ < observedBin (idealPath 0 c hc) _ _ _ _
    rw [zero, late]
    positivity
  have q :=
    native_two_bin_frequent_budget R d seed p Q hlaw ql V st hrate.1 rp words (k := 1)
      (by decide) (ideal_proper_packets 0 c hc 1 2) digit_gate_meas (a := c) (b := hi c) (w :=
      Real.log 2) c0 I.le hw.le (ideal_one_digit_joint_boundary c hc I)
      (ideal_one_digit_joint_boundary c hc J) budget rise
  exact q.1.ne' zero

/-- Use the topology of the native film metric for path-law comparisons. -/
local instance : TopologicalSpace U12B206.Film := nativeTopology
/-- Use weak convergence of native Borel probability laws for the film comparison. -/
local instance : TopologicalSpace NativeBorelProbability := borelWeakTopology

/-- For every original finite stationary raw approximating family
whose actual observed laws converge in canonical local J1, its
extended dissipation diverges at the literal one-digit example.
This theorem does not assert that an approximating family exists. -/
theorem ideal_one_digit_raw_J1_divergence {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, StationaryRates (S n)) (b : ∀ n, S n → Bool)
    (P : ∀ n, Measure (RegularPath (S n))) [∀ n, IsProbabilityMeasure (P n)]
    (pl : ∀ n, rawHiddenLaw (C n) ((P n).map Subtype.val)) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (weak : Tendsto (fun n => liftCanonical (rawObservedProbability (P n) (b n))) atTop
      (𝓝 (liftCanonical ⟨idealPath 0 c hc, inferInstance⟩))) :
    liminf (fun n=>extendedEntropy (C n)) atTop=⊤ ∧
      Tendsto (fun n=>extendedEntropy (C n)) atTop (𝓝 ⊤) := by
  let V : ProbabilityMeasure U12B206.Film := ⟨idealPath 0 c hc,inferInstance⟩
  let Praw (n : ℕ) := (P n).map Subtype.val
  let _ (n : ℕ) : IsProbabilityMeasure (Praw n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have st : lineStationary (measuredCoordinates (liftCanonical V) : Measure U12B206.Film) := by
    rw [measuredCoordinates_lift]
    exact ideal_native_stationary 0 c hc
  have wc (j : ℕ) :
      WordConverges (fun n=>(Praw n).map (rivalGridWord (b n) (mesh j)))
        ((idealPath 0 c hc).map (sample (mesh j))) := by
    have w := j1_borel_words _ (liftCanonical V) weak st (mesh j)
    simp_rw [measuredCoordinates_lift] at w
    change WordConverges (fun n=>((P n).map (U12B213.colorFilm (b n))).map (sample (mesh j)))
      ((idealPath 0 c hc).map (sample (mesh j))) at w
    simp_rw [sample_actual_source] at w
    exact w
  have h := ideal_one_digit_raw_words_infinite C b Praw pl c hc wc
  exact ⟨h,tendsto_of_le_liminf_of_limsup_le h.ge le_top⟩

end
end U12B308
