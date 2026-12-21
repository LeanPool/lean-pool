/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B197.SelectedPrice

/-! The common selector really reads the two ordered vectors of
physical complete visits. Its central duration is the difference
of two actual crossing times in the observed regular path. -/

@[expose] public section
namespace U12B197
open Set MeasureTheory Filter A62U12.Ideal U12B169 U12B179 U12B182 U12B184 U12B188 U12B194
open A62U12.Path hiding density flux
open scoped ENNReal NNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem tag_rank_native (d : X → Bool) (m : PositiveRay X) (n : ℕ) (j : Fin (n + 1)) :
    runIndex d (readPrefix (n+1) m).1 j=switches d m j.val := by
  unfold runIndex switches
  calc
    _=∑ i : Fin n,if i.val < j.val then flipCount d m i.val else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [prefix_coord,prefix_coord]
      rfl
    _=(∑ i∈Finset.range n,if i < j.val then flipCount d m i else 0) := by
      rw [←Fin.sum_univ_eq_sum_range]
    _=_ := by
      rw [←Finset.sum_filter]
      have e : (Finset.range n).filter (fun i=>i < j.val)=Finset.range j.val := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_range]
        have jp := j.isLt
        omega
      rw [e]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem clock_sum (m : PositiveRay X) (n : ℕ) :
    clockTime m n=∑ j∈Finset.range n,nextGap j m := by
  induction n with
  | zero => simp [clockTime]
  | succ n ih => rw [clockTime,Finset.sum_range_succ,ih]

theorem consecutive_sum (w : ℕ → ℝ) {a b n : ℕ} (ab : a ≤ b) (bn : b ≤ n) :
    (∑ i∈Finset.range n,if a ≤ i ∧ i < b then w i else 0)=
      (∑ i∈Finset.range b,w i)-(∑ i∈Finset.range a,w i) := by
  rw [←Finset.sum_filter]
  have e : (Finset.range n).filter (fun i=>a ≤ i ∧ i < b)=
      (Finset.range b).filter (fun i=>¬i < a) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have f : (Finset.range b).filter (fun i=>i < a)=Finset.range a := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have split := Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun i=>i < a) w
  rw [f] at split
  rw [e]
  linarith

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switch_between_cuts (d : X → Bool) (m : PositiveRay X)
    (h : ∀ j, ∃ n, j ≤ switches d m n) (i j : ℕ) :
    switches d m i=j↔cut d m h j ≤ i ∧ i < cut d m h (j+1) := by
  constructor
  · intro e
    constructor
    · by_contra! bad
      have h0 := cut_before d m h bad
      omega
    · by_contra! bad
      have h0 := switches_mono d m bad
      rw [cut_at,e] at h0
      omega
  · rintro ⟨a,b⟩
    exact cut_plateau d m h a b

/-- Elapsed physical time between the microscopic cuts for two consecutive gate switches. -/
def physicalDuration (d : X → Bool) (m : PositiveRay X)
    (h : ∀ j, ∃ n, j ≤ switches d m n) (j : ℕ) :=
  clockTime m (cut d m h (j+1))-clockTime m (cut d m h j)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem literal_duration (d : X → Bool) (m : PositiveRay X)
    (h : ∀ j, ∃ n, j ≤ switches d m n) (n j : ℕ) (last : cut d m h (j + 1) ≤ n + 1) :
    duration d j (readPrefix (n+1) m).1=physicalDuration d m h j := by
  let a := cut d m h j
  let b := cut d m h (j+1)
  have ab : a ≤ b := (cut_strict d m h (Nat.lt_succ_self j)).le
  unfold duration
  calc
    _=∑ i : Fin (n+1),if a ≤ i.val ∧ i.val < b then nextGap i.val m else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [tag_rank_native,switch_between_cuts d m h i.val j,prefix_coord]
      rfl
    _=(∑ i∈Finset.range (n+1),if a ≤ i ∧ i < b then nextGap i m else 0) := by
      rw [←Fin.sum_univ_eq_sum_range]
    _=_ := by
      rw [consecutive_sum (fun i=>nextGap i m) ab last,←clock_sum,←clock_sum]
      rfl

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem enough_for_phase (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {k n : ℕ} (stop : m ∈ observedStop d k n univ) {i : ℕ} (hi : i ≤ 2 * (2 * k - 1)) :
    cut d m h (i + 1) ≤ n + 1 := by
  have b := (cut_strict d m h).monotone (Nat.succ_le_succ hi)
  rw [cuts_end_at_stop d m h stop] at b
  exact b

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem physical_gate_read (seed : X) (d : X → Bool) (m : PositiveRay X)
    (h : ∀ j, ∃ n, j ≤ switches d m n) {k n : ℕ} (stop : m ∈ observedStop d k n univ)
    (G : Set (Fin (2 * k - 1) → ℝ)) :
    taggedRead seed d k m ∈ chosen d k G ↔
      (fun i : Fin (2 * k - 1) => physicalDuration d m h (2 * k - 1 - (i.val + 1))) ∈ G ∧
        (fun i : Fin (2 * k - 1) => physicalDuration d m h (2 * k - 1 + (i.val + 1))) ∈ G := by
  rw [tagged_at seed d k n m stop]
  have acc : (readPrefix (n + 1) m).1 ∈ accepted d k := by
    change phases d (readPrefix (n + 1) m).1 = 2 * (2 * k - 1)
    rw [switches_phase]
    exact (stop_hit_succ d m stop).1
  have left (i : Fin (2 * k - 1)) :
    outwardLeft d (2 * k - 1) (readPrefix (n + 1) m).1 i =
      physicalDuration d m h (2 * k - 1 - (i.val + 1)) :=
    by exact literal_duration d m h n _ (enough_for_phase d m h stop (by omega))
  have right (i : Fin (2 * k - 1)) :
    outwardRight d (2 * k - 1) (readPrefix (n + 1) m).1 i =
      physicalDuration d m h (2 * k - 1 + (i.val + 1)) := by
    have x := i.isLt
    exact literal_duration d m h n _ (enough_for_phase d m h stop (by omega))
  change ((readPrefix (n + 1) m).1 ∈ accepted d k ∧ _ ∈ G ∧ _ ∈ G) ↔ _
  rw [show outwardLeft d (2 * k - 1) (readPrefix (n + 1) m).1 = _ from funext left,
    show outwardRight d (2 * k - 1) (readPrefix (n + 1) m).1 = _ from funext right]
  simp [acc]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem native_center_clock (seed : X) (d : X → Bool) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (root : ingress d f 0) {k n : ℕ} (pos : 0 < k) (stop : wholeMovie f ∈ observedStop d k n univ) :
    center d k (taggedRead seed d k (wholeMovie f))=
      U12B182.walk d true k (0,f)-toCentral d (k-1) (0,f) := by
  let m := wholeMovie f
  let h := physical_flip_reaches d f bd root hr
  have eqn : 2*k-1=2*(k-1)+1 := by omega
  have ek : 2*k-1+1=2*k := by omega
  rw [tagged_at seed d k n m stop]
  change duration d (2*k-1) (readPrefix (n+1) m).1=_
  rw [literal_duration d m h n _ (enough_for_phase d m h stop (by omega))]
  unfold physicalDuration
  rw [ek,even_cut_native d f hr bd root h k,eqn,odd_cut_native d f hr bd be root h (k-1)]

/-- The real phase entrances, expressed as the physical whole-path
reindex maps already built on true directional crossings. -/
def phaseClock (d : X → Bool) (j : ℕ) (f : RegularPath X) :=
  if j%2=0 then U12B182.walk d true (j/2) (0,f) else toCentral d (j/2) (0,f)

omit [DecidableEq X] in
theorem phase_clock_meas (d : X → Bool) (j : ℕ) : Measurable (phaseClock d j) := by
  classical
  unfold phaseClock
  by_cases p : j%2=0
  · simp only [p,ite_true]
    exact (walk_meas d true (j/2)).comp (measurable_prodMk_left (x:=(0:ℝ)))
  · simp only [p,ite_false]
    exact (toCentral_meas d (j/2)).comp (measurable_prodMk_left (x:=(0:ℝ)))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phase_clock_read (d : X → Bool) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (root : ingress d f 0) (h : ∀ j, ∃ n, j ≤ switches d (wholeMovie f) n) (j : ℕ) :
    phaseClock d j f=clockTime (wholeMovie f) (cut d (wholeMovie f) h j) := by
  by_cases p : j%2=0
  · have eq : 2*(j/2)=j := by omega
    have E := even_cut_native d f hr bd root h (j/2)
    rw [eq] at E
    simpa only [phaseClock,p,ite_true] using E.symm
  · have eq : 2*(j/2)+1=j := by omega
    have E := odd_cut_native d f hr bd be root h (j/2)
    rw [eq] at E
    simpa only [phaseClock,p,ite_false] using E.symm

/-- Duration of a phase as the difference of successive phase-clock readings. -/
def phaseSpan (d : X → Bool) (j : ℕ) (f : RegularPath X) :=
  phaseClock d (j+1) f-phaseClock d j f

omit [DecidableEq X] in
theorem phase_span_meas (d : X → Bool) (j : ℕ) : Measurable (phaseSpan d j) := by
  classical
  exact
    (phase_clock_meas d (j+1)).sub (phase_clock_meas d j)

/-- Phase durations on the chosen flank of a central phase, ordered from the center outward. -/
def physicalFlank (d : X → Bool) (l : ℕ) (right : Bool) (f : RegularPath X) : Fin l→ℝ :=
  fun i=>phaseSpan d (if right then l+(i.val+1) else l-(i.val+1)) f

omit [DecidableEq X] in
theorem physical_flank_meas (d : X → Bool) (l : ℕ) (right : Bool) :
    Measurable (physicalFlank d l right) := by
  classical
  exact
    Measurable.of_eval fun i=>phase_span_meas d (if right then l+(i.val+1) else l-(i.val+1))

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
/-- On the actual count-Palm anchor sample, the chart's selected event
and central duration are exactly the observed physical whole-line
flanks and true central holding interval. -/
theorem physical_selector_read_ae (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    ∀ᵐ f ∂U12B191.sampledAnchor C P law seed d,
      center d k (taggedRead seed d k (wholeMovie f)) = phaseSpan d (2 * k - 1) f ∧
        (taggedRead seed d k (wholeMovie f) ∈ chosen d k G ↔
          physicalFlank d (2 * k - 1) false f ∈ G ∧ physicalFlank d (2 * k - 1) true f ∈ G) := by
  apply
    anchor_ae_from_ingress C P law seed d (S :=
      {f |
        center d k (taggedRead seed d k (wholeMovie f)) = phaseSpan d (2 * k - 1) f ∧
          (taggedRead seed d k (wholeMovie f) ∈ chosen d k G ↔
            physicalFlank d (2 * k - 1) false f ∈ G ∧
              physicalFlank d (2 * k - 1) true f ∈ G)})
  · have native := (taggedRead_meas seed d k).comp wholeMovie_meas
    have mc :=
      measurableSet_eq_fun ((center_measurable d k).comp native)
        (phase_span_meas d (2 * k - 1))
    have mg :
      MeasurableSet {f : RegularPath X | taggedRead seed d k (wholeMovie f) ∈ chosen d k G} :=
      native (chosen_measurable d k mG)
    exact
      mc.inter
        (mg.iff
          (((physical_flank_meas d _ false) mG).inter ((physical_flank_meas d _ true) mG)))
  · filter_upwards [U12B191.outer_ready_recurrent C P law seed d] with f F t ti root
    obtain ⟨hr, bd, be, ing⟩ := F t ti root
    let g := timeShift t f
    let h := physical_flip_reaches d g bd ing hr
    obtain ⟨n, stop⟩ := physical_stopping_exists d g bd ing hr k hk
    have align (j : ℕ) : phaseSpan d j g = physicalDuration d (wholeMovie g) h j := by
      unfold phaseSpan physicalDuration
      rw [phase_clock_read d g hr bd be ing h (j + 1), phase_clock_read d g hr bd be ing h j]
    change center d k (taggedRead seed d k (wholeMovie g)) = phaseSpan d (2 * k - 1) g ∧ _
    constructor
    · rw [tagged_at seed d k n (wholeMovie g) stop, align]
      exact
        literal_duration d (wholeMovie g) h n _
          (enough_for_phase d (wholeMovie g) h stop (by omega))
    · change
        (taggedRead seed d k (wholeMovie g) ∈ chosen d k G ↔
          physicalFlank d (2 * k - 1) false g ∈ G ∧ physicalFlank d (2 * k - 1) true g ∈ G)
      have l :
        physicalFlank d (2 * k - 1) false g =
          (fun i : Fin (2 * k - 1) =>
            physicalDuration d (wholeMovie g) h (2 * k - 1 - (i.val + 1))) :=
        funext fun _ => align _
      have r :
        physicalFlank d (2 * k - 1) true g =
          (fun i : Fin (2 * k - 1) =>
            physicalDuration d (wholeMovie g) h (2 * k - 1 + (i.val + 1))) :=
        funext fun _ => align _
      rw [physical_gate_read seed d (wholeMovie g) h stop G, l, r]

/-- Direct physical construction of the retained duration measure:
restrict to the two genuinely read outward flanks, not to a
synthetic collection of independent visit variables. -/
def physicalSelected (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ))
    (μ : Measure (RegularPath X)) : Measure ℝ :=
  (μ.restrict {f | physicalFlank d l false f∈G ∧ physicalFlank d l true f∈G}).map (phaseSpan d l)

include law in
theorem physical_selected_projection (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) :
    gatedCenter d k (chosen d k G)
        ((U12B191.sampledAnchor C P law seed d).map (taggedRead seed d k ∘ wholeMovie)) =
      physicalSelected d (2 * k - 1) G (U12B191.sampledAnchor C P law seed d) := by
  let μ := U12B191.sampledAnchor C P law seed d
  let q := taggedRead seed d k ∘ wholeMovie
  have mq : Measurable q := (taggedRead_meas seed d k).comp wholeMovie_meas
  have mc := center_measurable (X := X) d k
  have ms := phase_span_meas d (2 * k - 1)
  let E := chosen d k G
  have mE : MeasurableSet E := chosen_measurable d k mG
  change ((μ.map q).restrict E).map (center d k) = _
  ext B mB
  rw [Measure.map_apply mc mB, Measure.restrict_apply (mc mB),
    Measure.map_apply mq ((mc mB).inter mE), physicalSelected, Measure.map_apply ms mB,
    Measure.restrict_apply (ms mB)]
  apply measure_congr
  filter_upwards [physical_selector_read_ae C P law seed d k hk mG] with f h
  change
    (center d k (q f) ∈ B ∧ q f ∈ E) ↔
      (phaseSpan d (2 * k - 1) f ∈ B ∧
        physicalFlank d (2 * k - 1) false f ∈ G ∧ physicalFlank d (2 * k - 1) true f ∈ G)
  have a : center d k (q f) = phaseSpan d (2 * k - 1) f := h.1
  have b :
    (q f ∈ E) =
      (physicalFlank d (2 * k - 1) false f ∈ G ∧ physicalFlank d (2 * k - 1) true f ∈ G) :=
    propext h.2
  rw [a, b]

include law in
/-- The selected D₀ theorem written directly in terms of native
crossing times and both physically read flanks. -/
theorem original_physical_duration_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let F := r⁻¹ • physicalSelected d (2 * k - 1) G (U12B191.sampledAnchor C P law seed d)
    let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
    selectedPriceSpec C d k r F H := by
  have e := original_matched_selector_price C P law seed d k hk r0 mG
  dsimp only at e
  rw [gated_smul, physical_selected_projection C P law seed d k hk mG] at e
  exact e

end
end U12B197
