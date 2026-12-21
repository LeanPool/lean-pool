/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.PhaseChronology
public import LeanPool.BinaryMovieApproximation.U12B220.SegmentCount
public import LeanPool.BinaryMovieApproximation.U12B216.WholeTransfer

/-! Exact identification of the observed central whole-packet
count with the native outer-rooted physical entrance measure. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Ideal A62U12.Path
open U12B176 U12B179 U12B182 U12B188 U12B191 U12B197 U12B206 U12B209 U12B216
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Chronological vector of phase spans with room for both flanks and the central duration. -/
def outerVector (d : X → Bool) (k : ℕ) (f : RegularPath X) : Fin ((2*k-1)+2*k)→ℝ :=
  fun i=>phaseSpan d i.val f

omit [DecidableEq X] in
theorem outerVector_measurable (d : X → Bool) (k : ℕ) :
    Measurable (outerVector d k) := by
  classical
  exact
    Measurable.of_eval (fun j=>phase_span_meas d j.val)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem outer_to_central_packet (d : X → Bool) {k : ℕ} (hk : 0 < k) (f : RegularPath X) {t : ℝ}
    (root : ingress (opp d) f t) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (ready : fullReady (wholeAfter (toOuter d (k - 1) (t, f)) f)) :
    let a := toOuter d (k-1) (t,f)
    ∃ p : Packet (U12B213.colorFilm (opp d) f) (2*k-1) (2*k) t,
      blockDurations p.time=outerVector d k (timeShift a f) := by
  dsimp only
  let a := toOuter d (k-1) (t,f)
  let g := timeShift a f
  have back := (physical_reroot_match d (k-1) f bd be).backward t root
  have g0 : ingress d g 0 := (ingress_shift d f a 0).mpr (by simpa only [add_zero] using back.1)
  have gA := bilateral_timeShift d f a bd
  have gB := bilateral_timeShift (opp d) f a be
  have gc : U12B213.colorFilm (opp d) g=timeShift a (U12B213.colorFilm (opp d) f) :=
    Subtype.ext (by rfl)
  have strict := phaseClock_strict d g ready gA gB g0
  let v : Fin ((2*k-1)+2*k+1)→ℝ := fun j=>a+phaseClock d j.val g
  have v0 : v ⟨2*k-1,by omega⟩=t := by
    change a+phaseClock d (2*k-1) g=t
    rw [phaseClock_center d hk]
    have eq := toCentral_eqv d (k-1) a 0 f
    rw [add_zero] at eq
    exact eq.symm.trans back.2
  have jmp (j : Fin ((2*k-1)+2*k+1)) : ∃ x e,Jump (U12B213.colorFilm (opp d) f) x e (v j) := by
    obtain ⟨x,e,h⟩:=phaseClock_is_visible_jump d g gA gB g0 j.val
    rw [gc] at h
    exact ⟨x,e,jump_shift.mp h⟩
  have mono (j : Fin ((2*k-1)+2*k)) : v j.castSucc<v j.succ := by
    change a+phaseClock d j.val g<a+phaseClock d (j.val+1) g
    exact add_lt_add_right (strict (Nat.lt_succ_self j.val)) a
  have none (j : Fin ((2*k-1)+2*k)) (s : ℝ)
      (hs : s∈Ioo (v j.castSucc) (v j.succ)) (x e : Bool) :
      ¬Jump (U12B213.colorFilm (opp d) f) x e s := by
    intro h
    have vS : s-a∈Ioo (phaseClock d j.val g) (phaseClock d (j.val+1) g) := by
      change a+phaseClock d j.val g<s ∧ s<a+phaseClock d (j.val+1) g at hs
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have jj : Jump (U12B213.colorFilm (opp d) g) x e (s-a) := by
      rw [gc,jump_shift,show a+(s-a)=s by ring]
      exact h
    exact phaseClock_no_visible_jump d g ready gA gB g0 j.val vS x e jj
  refine ⟨⟨v,v0,jmp,mono,none⟩,?_⟩
  funext j
  change (a+phaseClock d (j.val+1) g)-(a+phaseClock d j.val g)=
    phaseClock d (j.val+1) g-phaseClock d j.val g
  ring

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
include law in
theorem outer_ready_at_central (seed : X) (d : X → Bool) (n : ℕ) :
    ∀ᵐ f ∂P,∀ t∈unitCell 0,ingress (opp d) f t→fullReady (wholeAfter (toOuter d n (t,f)) f) := by
  let Bad : Set (RegularPath X) := {g | ¬fullReady (wholeMovie g)}
  have mBad : MeasurableSet Bad := fullReady_meas.compl.preimage wholeMovie_meas
  have z : (∫⁻ f,nativeCount d 0 (anchored Bad) f ∂P)=0 := by
    calc
      _=∫⁻ _f : RegularPath X,0 ∂P := lintegral_congr_ae
        ((outer_full_ready C P law seed d).mono fun f ready=>by
          have empty : retainedIngress d 0 (anchored Bad) f=∅ := by
            ext t
            exact ⟨fun h=>(h.2.2 (ready t h.1 h.2.1)).elim,fun h=>h.elim⟩
          simp [nativeCount,empty])
      _=0 := lintegral_zero
  let H := pullMark (toOuter d n) (anchored Bad)
  have eq := native_outer_central_transport C P law seed d n mBad
  rw [z] at eq
  have ae := (lintegral_eq_zero_iff' (native_count_ae C P law seed (opp d) 0
    (pullMark_meas (toOuter_meas d n) (anchored_meas mBad)))).mp eq.symm
  filter_upwards [ae] with f hz t tw ig
  by_contra no
  let S := retainedIngress (opp d) 0 H f
  have e : (S.ncard:ℝ≥0∞)=0 := hz
  have z : S.ncard=0 := by exact_mod_cast e
  have em : S=∅ := (Set.ncard_eq_zero (retainedIngress_finite (opp d) 0 H f)).mp z
  have q : t∈S := ⟨tw,ig,no⟩
  rw [em] at q
  exact q.elim

include law in
theorem native_whole_chart_ae (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    (G : Set (Fin ((2 * k - 1) + 2 * k) → ℝ)) :
    ∀ᵐ f ∂P,
      ENNReal.ofReal (fullNativeMarks (2 * k - 1) (2 * k) G (U12B213.colorFilm (opp d) f)) =
        nativeCount (opp d) 0
          (pullMark (toOuter d (k - 1)) (anchored (outerVector d k ⁻¹' G))) f := by
  have ar : ∀ᵐ f ∂P, Bilateral d f :=
    eventually_all.mpr (fun fw => native_recurrent C P law seed d fw)
  have br : ∀ᵐ f ∂P, Bilateral (opp d) f :=
    eventually_all.mpr (fun fw => native_recurrent C P law seed (opp d) fw)
  have endpoints (j : ℝ) : ∀ᵐ f ∂P, ¬ingress (opp d) f j := by
    have ne : ∀ᵐ f ∂P, ∀ x e : X, ¬Jump f x e j :=
      ae_all_iff.mpr fun x => ae_all_iff.mpr fun e => no_deterministic_jump C P law x e j
    exact ne.mono (fun f h ⟨x, e, _, _, j⟩ => h x e j)
  filter_upwards [ar, br, outer_ready_at_central C P law seed d (k - 1), endpoints 0,
    endpoints 1] with f bd be ready n0 n1
  let F := U12B213.colorFilm (opp d) f
  let H := pullMark (toOuter d (k - 1)) (anchored (outerVector d k ⁻¹' G))
  have eq (t : ℝ) : t ∈ upJumps F 0 1 ↔ t ∈ unitCell 0 ∧ ingress (opp d) f t := by
    constructor
    · intro p
      have j := (visible_up (opp d) f t).mp p.2
      have q : t < 1 := p.1.2.lt_of_ne (fun e => n1 (e ▸ j))
      exact ⟨⟨p.1.1.le, by simpa only [zero_add] using q⟩, j⟩
    · rintro ⟨p, j⟩
      have q : t < 1 := by simpa only [zero_add] using p.2
      exact ⟨⟨p.1.lt_of_ne (fun e => n0 (e.symm ▸ j)), q.le⟩, (visible_up (opp d) f t).mpr j⟩
  have path :=
    whole_packet_card F (2 * k - 1) (2 * k) G (fun t => (t, f) ∈ H)
      (by
        intro t jt
        obtain ⟨u, ig⟩ := (eq t).mp jt
        obtain ⟨p, pa⟩ := outer_to_central_packet d hk f ig bd be (ready t u ig)
        refine ⟨p, ?_⟩
        rw [pa]
        rfl)
  have sets : {t | t ∈ upJumps F 0 1 ∧ (t, f) ∈ H} = retainedIngress (opp d) 0 H f := by
    ext t
    simp only [mem_ofPred_eq, retainedIngress, eq t, and_assoc]
  change ENNReal.ofReal (fullNativeMarks (2 * k - 1) (2 * k) G F) = nativeCount (opp d) 0 H f
  rw [path, sets, nativeCount, ENNReal.ofReal_natCast]

include law in
theorem native_whole_outer_vector (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin ((2 * k - 1) + 2 * k) → ℝ)} (mG : MeasurableSet G) :
    ENNReal.ofReal (wholeMean (P.map (U12B213.colorFilm (opp d))) (2 * k - 1) (2 * k) G) =
      (sampledAnchor C P law seed d).map (outerVector d k) G := by
  let F := U12B213.colorFilm (opp d)
  let mF := U12B213.colorFilm_measurable (opp d)
  let V := P.map F
  let J := fullNativeMarks (2 * k - 1) (2 * k) G
  have fin := (actual_color_count_flux C (opp d) P law).1
  have I : Integrable J V := whole_integrable V fin _ _ mG
  have nn : 0 ≤ᵐ[V] J := Eventually.of_forall (fun f => (fullNativeMarks_bounds _ _ G f).1)
  have meas : Measurable (fun f => ENNReal.ofReal (J f)) :=
    ENNReal.measurable_ofReal.comp (fullNativeMarks_measurable _ _ mG)
  change ENNReal.ofReal (∫ f, J f ∂V) = _
  rw [ofReal_integral_eq_lintegral_ofReal I nn, lintegral_map meas mF,
    lintegral_congr_ae (native_whole_chart_ae C P law seed d hk G), ←
    native_outer_central_transport C P law seed d (k - 1)
      (mG.preimage (outerVector_measurable d k)),
    Measure.map_apply (outerVector_measurable d k) mG,
    sampledAnchor_apply C P law seed d (mG.preimage (outerVector_measurable d k))]

end
end U12B220
