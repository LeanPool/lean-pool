/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.IdealMovie
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeErgodicity

/-! Supports the binary-movie formalization, beginning with `paperWidth`. -/

@[expose] public section
noncomputable section
namespace C195.JoinedRates
open Set Filter MeasureTheory
open A62U12.Mark A62U12.Accuracy A62U12.Ideal A62U12.Family A62U12.Path A62U12.Bridge
  A62U12.Physical A62U12.Palm A62U12.Flow
open U12B145 U12FiniteWitness C195.ActualJump C195.IdealMovie C195.PalmAllocation
open scoped ENNReal NNReal






/-- Observation width used in the manuscript, including both flank reaches and the central time
allowance. -/
def paperWidth (k : ℕ) (u v z c : ℝ) :=
  2*reach k v z+u+hi c+Real.log 2

theorem paperWidth_eq (k u v z c) :
    paperWidth k u v z c=reach k v z+outerR k u v z c := by
  unfold paperWidth outerR
  ring

/-- Window law of the ideal Boolean film at the given depth and threshold. -/
def targetMovie (k c hc) (W : ℝ) := (idealFilm k c hc).map (readWindow id 0 W)

/-- Window law obtained by labeling and cropping a regular hidden path. -/
def rawMovie {X : Type*} [MeasurableSpace X] (P : Measure (RegularPath X))
    (d : X → Bool) (W : ℝ) := P.map (readWindow d 0 W ∘ Subtype.val)

/-- Entropy-production lower-bound coefficient, one half of the inverse numerator. -/
def sigmaLower (k u v z c) := inverseNumerator k u v z c/2
/-- Mean-jump lower-bound coefficient from the guard mass and upper bin endpoint. -/
def jumpLower (k u v z c) := (hi c)^2*u*(perGuard k u v z c)^2*(3*Real.log 3-2)/8
/-- Peak-rate lower-bound coefficient obtained from the guard mass and the logarithmic
separation constant. -/
def peakLower (k u v z c) := (hi c)*(u*perGuard k u v z c)^2*Real.log (45/13)/256

theorem positive_constants (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (u v z : ℝ) (hu : 0 < u)
    (hv :
    u < v) (hz : 0 < z) :
    0<sigmaLower k u v z c ∧ 0<jumpLower k u v z c ∧ 0<peakLower k u v z c := by
  have cp : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have wp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have bp : 0<hi c := by unfold hi;linarith
  have gp := perGuard_pos (c:=c) k hu hv hz
  have sp := signal_pos (c:=c) k hu hv hz
  have l : 2<3*Real.log 3 := by
    have h := Real.log_lt_sub_one_of_pos (show 0<(3:ℝ)⁻¹ by norm_num) (show (3:ℝ)⁻¹≠1 by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have l' : 0<Real.log (45/13) := Real.log_pos (by norm_num)
  exact ⟨by unfold sigmaLower inverseNumerator;positivity,
    by unfold jumpLower;positivity,
    by unfold peakLower;positivity⟩

section Entropy
variable {X : Type*} [Fintype X] [DecidableEq X] (C : StationaryRates X)

omit [DecidableEq X] in
theorem infinity_exact :
    extendedEntropy C=⊤ ↔ ∃ i j,0<C.π i*C.rate i j ∧ C.π j*C.rate j i=0 := by
  by_cases h : supportedReciprocal C
  · rw [extendedEntropy,ite_eq_left h]
    constructor
    · exact fun e=>(ENNReal.ofReal_ne_top e).elim
    · rintro ⟨i,j,ij,ji⟩
      have q := (reciprocal_stationary_flow C).mp h i j ij
      linarith
  · rw [extendedEntropy,ite_eq_right h]
    refine ⟨fun _=>?_,fun _=>rfl⟩
    rw [reciprocal_stationary_flow] at h
    push Not at h
    obtain ⟨i,j,ij,ji⟩ := h
    exact ⟨i,j,ij,le_antisymm ji (mul_nonneg (C.weight_nonneg j) (C.nonneg j i))⟩

omit [DecidableEq X] in
/-- The one-half double sum of pair currents, with zero flows
contributing zero, matches the code's directed sum in the finite case. -/
theorem finite_entropy_pair_current (rec : supportedReciprocal C) :
    rawDissipation C = (∑ i,∑ j,
      (C.π i*C.rate i j-C.π j*C.rate j i)*
      Real.log ((C.π i*C.rate i j)/(C.π j*C.rate j i)))/2 := by
  let f : X→X→ℝ := fun i j=>C.π i*C.rate i j
  change (∑ i,∑ j,f i j*Real.log (f i j/f j i)) =
    (∑ i,∑ j,(f i j-f j i)*Real.log (f i j/f j i))/2
  have pair (i j : X) : (f i j-f j i)*Real.log (f i j/f j i)=
      f i j*Real.log (f i j/f j i)+f j i*Real.log (f j i/f i j) := by
    by_cases h : f j i=0
    · simp [h]
    · have nj : 0<f j i := lt_of_le_of_ne (mul_nonneg (C.weight_nonneg j)
      (C.nonneg j i)) (Ne.symm h)
      have ni : 0<f i j := (reciprocal_stationary_flow C).mp rec j i nj
      rw [Real.log_div ni.ne' nj.ne',Real.log_div nj.ne' ni.ne']
      ring
  simp_rw [pair,Finset.sum_add_distrib]
  rw [show (∑ i,∑ j,f j i*Real.log (f j i/f i j)) = ∑ i,∑ j,f i j*Real.log
    (f i j/f j i) from Finset.sum_comm]
  ring

end Entropy

/-- One uniform positive entropy radius, rather than selecting separate
radii after seeing a competitor's state type or graph. -/
theorem raw_entropy_lower_at_zero (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    ∃ δ : ℝ,0<δ ∧ ∀ ε : ℝ,0<ε→ε≤δ→
    ∀ {X : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
      (C : StationaryRates X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
      (_law : rawHiddenLaw C (P.map Subtype.val)) (d : X→Bool),
    eventTV (targetMovie k c hc (paperWidth k u v z c)) (rawMovie P d
      (paperWidth k u v z c))≤ENNReal.ofReal ε →
    ENNReal.ofReal (sigmaLower k u v z c/ε)≤extendedEntropy C := by
  obtain ⟨δ,pδ,lower⟩ := original_uncapped_W_lower k c hc u v z hu hv hcut hz hshort
  refine ⟨δ,pδ,?_⟩
  intro ε pe se X _ _ _ _ C P pP law d tv
  by_cases rec : supportedReciprocal C
  · let P' := P.map Subtype.val
    have hP' : IsProbabilityMeasure P' := by dsimp [P'];infer_instance
    let _ : MeasurableSpace (Lifted C) := ⊤
    let _ : MeasurableSingletonClass (Lifted C) := ⟨fun _=>trivial⟩
    obtain ⟨H,pH,hL,e⟩ := stationary_lift_exists C rec P' law
    let _ : IsProbabilityMeasure H := pH
    let L := reach k v z
    let W := paperWidth k u v z c
    have native : eventTV ((idealFilm k c hc).map (readWindow id (-L) W))
        (H.map (readWindow (d∘forget C) (-L) W ∘ Subtype.val))≤ENNReal.ofReal ε := by
      rw [lift_window C d H P' e,translated_ideal,←translated_ideal k c hc 0 W]
      dsimp only [P']
      rw [Measure.map_map (readWindow_meas ..) measurable_subtypeVal,
        translated_native P (fun t=>(raw_stationary C P law t).map_eq) d (-L) W]
      exact tv
    have lower' := lower ε pe se (liftRival C rec) (d∘forget C) H hL ((paperWidth_eq k u v z c) ▸
      native)
    rw [extendedEntropy,ite_eq_left rec,←lift_entropy C rec]
    exact ENNReal.ofReal_le_ofReal lower'
  · rw [extendedEntropy,ite_eq_right rec]
    exact le_top

theorem all_raw_lower (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    ∃ δ : ℝ,
      0 < δ ∧
        δ ≤ 1 ∧
          ∀ ε : ℝ,
            0 < ε →
              ε ≤ δ →
                ∀ {X : Type} [Fintype X] [DecidableEq X] [MeasurableSpace X]
                  [MeasurableSingletonClass X] (C : StationaryRates X)
                  (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
                  (_law : rawHiddenLaw C (P.map Subtype.val)) (d : X → Bool),
                  eventTV (targetMovie k c hc (paperWidth k u v z c))
                        (rawMovie P d (paperWidth k u v z c)) ≤
                      ENNReal.ofReal ε →
                    ENNReal.ofReal (sigmaLower k u v z c / ε) ≤ extendedEntropy C ∧
                      jumpLower k u v z c / ε ≤ traffic C ∧
                        ∃ x : Support C,
                          (∀ y : Support C, (∑ j, C.rate y j) ≤ ∑ j, C.rate x j) ∧
                            peakLower k u v z c / ε ^ 2 ≤ ∑ j, C.rate x j := by
  obtain ⟨δσ, pδσ, Lσ⟩ := raw_entropy_lower_at_zero k c hc u v z hu hv hcut hz hshort
  let γ := perGuard k u v z c
  let w := Real.log 2
  let δP := peakRadius k u v z c
  let δK := (u * γ) * (w / 2) / 4
  let δ := min δσ (min 1 (min (δP / 2) δK))
  have wp : 0 < w := Real.log_pos (by norm_num)
  have γp : 0 < γ := perGuard_pos k hu hv hz
  have pP : 0 < δP := positive_peak_radius k hu hv hz hc
  have pK : 0 < δK := by dsimp [δK]; positivity
  refine ⟨δ, by dsimp [δ]; positivity, (min_le_right ..).trans (min_le_left ..), ?_⟩
  intro ε pe se X _ _ _ _ C P pprob law d tv
  have es : ε ≤ δσ := se.trans (min_le_left ..)
  have ek : ε ≤ δK :=
    ((se.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  have ep : ε < δP :=
    lt_of_le_of_lt
      (((se.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..))
      (by linarith)
  have fit : 4 * ε / (u * γ) ≤ w / 2 := by
    apply (div_le_iff₀ (mul_pos hu γp)).mpr
    dsimp [δK] at ek
    nlinarith only [ek]
  obtain ⟨j, x, xx, px⟩ :=
    raw_kinetic_and_peak C P law d k c hc u v z ε hu hv hcut hz hshort pe fit ep tv
  refine ⟨Lσ ε pe es C P law d tv, ?_, x, xx, ?_⟩
  · convert j using 1
    unfold jumpLower
    ring
  · convert px using 1
    unfold peakLower
    ring


section Word
variable {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}

/-- Rival realized by a certified word tier at its specified depth and phase count. -/
def tierRival (T : NativeWordTier k c hc) :=
  wordRival k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
    T.guarantees (s2_cal k c hc) (by positivity) T.mass_one

/-- Stationary physical-site rates of the rival constructed from a word tier. -/
def tierRates (T : NativeWordTier k c hc) : StationaryRates (Site T.machine) :=
  nativeRates (tierRival T)

theorem tierRate_exact (T : NativeWordTier k c hc) :
    (tierRates T).π=rho T.machine ∧ (tierRates T).rate=physical T.machine := ⟨rfl,rfl⟩

theorem tier_raw_law (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    rawHiddenLaw (tierRates T) (H.map Subtype.val) := by
  have r : hiddenLaw (rivalSkeleton (tierRival T)) (H.map Subtype.val) := by
    unfold tierRival wordRival
    exact array_law _ _ _ _ _ _ law
  intro l ordered F
  rw [tierRates,nativeRates_frames]
  exact r l ordered F

theorem tier_entropy_exact (T : NativeWordTier k c hc) :
    extendedEntropy (tierRates T)=ENNReal.ofReal (entropy T.machine) := by
  have r : supportedReciprocal (tierRates T) := fun i j => (tierRival T).reciprocal i j
  rw [extendedEntropy,ite_eq_left r]
  rfl

theorem tier_actual_traffic (T : NativeWordTier k c hc) :
    traffic (tierRates T)=∑ x,∑ y,flow T.machine x y := rfl

theorem tier_bidirected (T : NativeWordTier k c hc) (i j : Site T.machine) :
    0<(tierRates T).rate i j ↔ 0<(tierRates T).rate j i :=
  ⟨(tierRival T).reciprocal i j,(tierRival T).reciprocal j i⟩

theorem tier_reach (T : NativeWordTier k c hc) (i j : Site T.machine) :
    0<(tierRates T).rate i j ∨ ∃ t,0<(tierRates T).rate i t ∧ 0<(tierRates T).rate t j :=
  path_at_most_two k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
    T.guarantees (s2_cal k c hc) i j

theorem tier_support (T : NativeWordTier k c hc) (x : Site T.machine) : 0<(tierRates T).π x :=
  (tierRival T).positive x

theorem tier_exact_reversal (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    [IsProbabilityMeasure H] (law : hiddenLaw (physicalSkeleton T.machine T.mass_one)
      (H.map Subtype.val)) :
    (((H.map Subtype.val).map (fun f t=>T.color (f t))).map backwards)=
      (H.map Subtype.val).map (fun f t=>T.color (f t)) := by
  exact native_untruncated_observed_reversal k (s2 k c hc) T.depth (2^(4*T.depth))
    (minMass_pos k) T.guarantees (s2_cal k c hc) (by positivity) T.mass_one law

/-- The native physical complete-duration crossing-Palm test for the
same finite tier and the same actual hidden path H. -/
def tierPalm (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (E : List (Option (Set ℝ))) (b : Bool) (a : ℝ) : ℝ≥0∞ :=
  ∑ w : Buffer k, ∑ l, ∑ i, ENNReal.ofReal
    (2*∑ z : Site T.machine, rho T.machine z * cross T.machine z ⟨((b,w),l),i⟩) *
    pinned (tierRival T) H a ⟨((b,w),l),i⟩
      (observeReg T.color ⁻¹' completeBandEvent a b (E.map (fun e=>e.getD univ)))

theorem tier_palm_selected (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine))) [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val))
    (E : List (Option (Set ℝ))) (b : Bool) (a : ℝ) (ha : 0 ≤ a)
    (sel : (inspectedColors b E).length ≤ 2 * (k + 1) ∨ ∃ q, ∀ r ∈ inspectedColors b E, r = q)
    (me : ∀ e, some e ∈ E → MeasurableSet e) :
    tierPalm T H E b a = (E.map (fun e => e.elim 1 expBand)).prod := by
  have r : hiddenLaw (rivalSkeleton (tierRival T)) (H.map Subtype.val) := by
    unfold tierRival wordRival
    exact array_law _ _ _ _ _ _ law
  exact
    native_palm_selected_exp k (s2 k c hc) T.depth (2 ^ (4 * T.depth)) (minMass_pos k)
      T.guarantees (s2_cal k c hc) (by positivity) T.mass_one H r E b a ha
      (standard_inspections_admissible k b E sel) me

end Word

theorem coeff_nonnegative (k : ℕ) {a : ℝ} (U : (b : Bool) → Design (alphabet k b) a) :
    0≤coeff k U := by
  unfold coeff
  apply Finset.sum_nonneg
  intro i _
  have n : 0≤((U i).D.card:ℝ) := Nat.cast_nonneg _
  linarith

/-- All three upper coefficients come from a *single* calibrated
finite wordMachine with its own actual stationary CTMC path and binary
projection; not three optimizer choices or an entropy-only witness. -/
theorem native_simultaneous_upper (k : ℕ) (c W : ℝ) (hc : Real.log (3 / 2) ≤ c) (hW : 0 ≤ W) :
    ∃ Cσ CK CΛ : ℝ, 0<Cσ ∧ 0<CK ∧ 0<CΛ ∧ ∀ ε : ℝ,0<ε→ε≤1→
    ∃ (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine))),
      IsProbabilityMeasure H ∧
      hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val) ∧
      rawHiddenLaw (tierRates T) (H.map Subtype.val) ∧
      (∀ a,H.map (timeShift a)=H) ∧
      (∀ a,eventTV ((idealFilm k c hc).map (readWindow id a W))
        (H.map (readWindow T.color a W ∘ Subtype.val))≤ENNReal.ofReal ε) ∧
      extendedEntropy (tierRates T)≤ENNReal.ofReal (Cσ/ε) ∧
      traffic (tierRates T)≤CK/ε ∧
      (∀ x, (∑ j,(tierRates T).rate x j)≤CΛ/ε^2) ∧
      (((H.map Subtype.val).map (fun f t=>T.color (f t))).map backwards)=
        (H.map Subtype.val).map (fun f t=>T.color (f t)) := by
  obtain ⟨F,K,pF,upper⟩ := physical_to_physical k c W hc hW
  let cf := coeff k (s2 k c hc)
  have cf0 : 0≤cf := coeff_nonnegative k (s2 k c hc)
  let D := Real.log 2*cf+3*((25+3*(K:ℝ))*Real.log 2)
  have pp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have inner : 0<(25+3*(K:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have Dp : 0<D :=
    add_pos_of_nonneg_of_pos (mul_nonneg pp.le cf0)
      (mul_pos (by norm_num) (mul_pos inner pp))
  have twoF : 0<2*F := mul_pos (by norm_num) ((zero_lt_one : (0:ℝ)<1).trans_le pF)
  have oneCf : 0<1+cf := add_pos_of_pos_of_nonneg zero_lt_one cf0
  refine ⟨D*(2*F),(1+cf)*(2*F),4*(2*F)^2,mul_pos Dp twoF,mul_pos oneCf twoF,
    mul_pos (by norm_num) (sq_pos_of_pos twoF),?_⟩
  intro ε pe se
  obtain ⟨J,depth,G,nm,tt,ss,ee,H,pp,hl,stationary,obs⟩ := upper ε pe se
  let T : NativeWordTier k c hc := ⟨J,G,nm⟩
  have law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val) := hl nm
  let _ : IsProbabilityMeasure H := pp
  refine ⟨T,H,pp,law,tier_raw_law T H law,stationary,obs,?_,?_,?_,tier_exact_reversal T H law⟩
  · rw [tier_entropy_exact]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc]
    exact ss
  · rw [tier_actual_traffic,mul_div_assoc]
    exact tt
  · intro x
    rw [mul_div_assoc,←div_pow]
    exact ee x



section MoreWitness
variable {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}

/-- No common multiplier fits both specified parity-bin masses to the unit-rate holding law. -/
def certifiedNonproduct (T : NativeWordTier k c hc) : Prop :=
  ¬∃ p : ℝ,0≤p ∧
    nativeTierParityMass T (Ioc c (hi c))=p*(A62U12.Stopped.waitLaw 1).real (Ioc c (hi c)) ∧
    nativeTierParityMass T (Ioc (hi c) (hi c+Real.log 2))=
      p*(A62U12.Stopped.waitLaw 1).real (Ioc (hi c) (hi c+Real.log 2))

/-- The nonproduct criterion holds for every adequately deep
calibrated tier, not just the different robust-minimum sequence. -/
theorem nonproduct_uniform_depth (k c hc) :
    ∃ N : ℕ,∀ T : NativeWordTier k c hc,N≤T.depth→certifiedNonproduct T := by
  by_contra! h
  choose T depth bad using h
  have deep : Tendsto (fun n=>(T n).depth) atTop atTop :=
    tendsto_atTop_mono depth tendsto_id
  have e : ∀ᶠ j in atTop,certifiedNonproduct (T j) := physical_parity_not_product k c hc T deep
  obtain ⟨n,nproof⟩ := e.exists
  exact bad n nproof

theorem tier_geometric_cap (T : NativeWordTier k c hc) (x : Site T.machine) :
    (∑ j,(tierRates T).rate x j)≤(4:ℝ)^(T.depth+1) := by
  change (∑ y,physical T.machine x y)≤_
  rw [show (∑ y,physical T.machine x y)=(4:ℝ)^(x.1.2.val+1) from
    exact_escape k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
      T.guarantees (s2_cal k c hc) (by positivity) x]
  exact pow_le_pow_right₀ (by norm_num) (by have h:=x.1.2.isLt;omega)

theorem native_window_nonproduct (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    ∃ δ : ℝ,0<δ ∧ ∀ ε : ℝ,0<ε→ε≤δ→ ∀ (T : NativeWordTier k c hc)
      (H : Measure (RegularPath (Site T.machine))) [IsProbabilityMeasure H]
      (_law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)),
    eventTV (targetMovie k c hc (paperWidth k u v z c))
      (rawMovie H T.color (paperWidth k u v z c))≤ENNReal.ofReal ε →
    certifiedNonproduct T := by
  obtain ⟨N,grade⟩ := nonproduct_uniform_depth k c hc
  obtain ⟨δ,pδ,δ1,lower⟩ := all_raw_lower k c hc u v z hu hv hcut hz hshort
  let p:=peakLower k u v z c
  let a:=(4:ℝ)^(N+1)
  have ap : 0<a := by dsimp [a];positivity
  have pp : 0<p := (positive_constants k c hc u v z hu hv hz).2.2
  refine ⟨min δ (p/(2*a)),lt_min pδ (by positivity),?_⟩
  intro ε pe se T H _ law tv
  have ed : ε≤δ := se.trans (min_le_left ..)
  have pa : ε≤p/(2*a) := se.trans (min_le_right ..)
  apply grade T
  by_contra! h
  obtain ⟨_,_,x,_,l⟩ := lower ε pe ed (tierRates T) H (tier_raw_law T H law) T.color tv
  have cap := (tier_geometric_cap T x.val).trans
    (show (4:ℝ)^(T.depth+1)≤a from pow_le_pow_right₀ (by norm_num) (by omega))
  have excess : p≤a*ε^2 := (div_le_iff₀ (sq_pos_of_pos pe)).mp (l.trans cap)
  have ea : ε^2≤ε := by nlinarith only [mul_nonneg pe.le (sub_nonneg.mpr (ed.trans δ1))]
  have con := mul_le_mul_of_nonneg_left ea ap.le
  have ep := (le_div_iff₀ (by positivity : 0<2*a)).mp pa
  nlinarith only [excess,con,ep,pp]

/-- Both color directions have rate 1/2 in the exact upper model.
The quantity is the stationary physical cross-edge flux, with no
uniformization count. -/
theorem native_cross_flux_half (T : NativeWordTier k c hc) (b : Bool) :
    (∑ x : Site T.machine, if T.color x=b then
      (tierRates T).π x * (∑ y : Site T.machine, cross T.machine x y) else 0) = (1/2:ℝ) := by
  let A:=T.machine
  simp only [total_cross_row]
  rw [sum_site A,Fintype.sum_prod_type]
  have sumAt (v : Bool) (w : Buffer k) : (∑ l,∑ i,
      if v=b then rho A ⟨((v,w),l),i⟩*(A.D (A.mark (v,w)) l).exit i else 0)=
      if v=b then A.ν (v,w) else 0 := by
    by_cases h : v=b
    · simpa only [h,ite_true,rho] using A.exit_flux (v,w)
    · simp [h]
  change (∑ v : Bool,∑ w : Buffer k,∑ l,∑ i,
      if v=b then rho A ⟨((v,w),l),i⟩*(A.D (A.mark (v,w)) l).exit i else 0)=_
  simp_rw [sumAt]
  have row (v : Bool) (w : Buffer k) : A.ν (v,w)=palmRow (Buffer k) (v,w) := rfl
  simp_rw [row,palmRow]
  cases b <;> simp [unif] <;> field_simp

end MoreWitness

/-- Scope of additional checked nuisance facts on the very same
epsilon-selected rate witness. The finite path law is H throughout. -/
structure WitnessExtras {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c} (T : NativeWordTier k c hc)
    (H : Measure (RegularPath (Site T.machine))) (W ε : ℝ) : Prop where
  positive : ∀ x,0<(tierRates T).π x
  bidirected : ∀ x y,0<(tierRates T).rate x y ↔ 0<(tierRates T).rate y x
  reach : ∀ x y,0<(tierRates T).rate x y ∨ ∃ t,0<(tierRates T).rate x t ∧ 0<(tierRates T).rate t y
  crossingFlux : ∀ b,(∑ x : Site T.machine,if T.color x=b then
      (tierRates T).π x*(∑ y : Site T.machine,cross T.machine x y) else 0)=(1/2:ℝ)
  palm : ∀ (E : List (Option (Set ℝ))) (b : Bool) (a : ℝ),0≤a →
    ((inspectedColors b E).length≤2*(k+1) ∨ ∃ q,∀ r∈inspectedColors b E,r=q) →
    (∀ e,some e∈E→MeasurableSet e) →
    tierPalm T H E b a=(E.map (fun e=>e.elim 1 expBand)).prod
  nonproduct : certifiedNonproduct T
  shortMovie : ∀ τ : ℝ,0≤τ→τ≤lo c→τ≤W→
    eventTV (equilibriumUnitTelegraph.map (restrictFilm τ)) (rawMovie H T.color τ)≤ENNReal.ofReal ε

/-- Same extended cost domain for the three actual unbounded finite-model
infima, so empty feasible sets and infinite entropy are not lost. -/
structure Competitor where
  /-- Carrier of the candidate finite-state model. -/
  X : Type
  /-- Finite-state enumeration for the candidate model. -/
  finite : Fintype X
  /-- Decidable equality on the candidate state space. -/
  dec : DecidableEq X
  /-- Measurable structure on the candidate state space. -/
  ms : MeasurableSpace X
  single : @MeasurableSingletonClass X ms
  /-- Stationary jump rates and occupancies of the competitor. -/
  rates : @StationaryRates X finite
  /-- Measure on regular hidden paths carrying the competitor dynamics. -/
  path : let _ := ms; Measure (RegularPath X)
  prob : let _ := ms; IsProbabilityMeasure path
  law : let _ := ms; let _ := finite; let _ := dec
    rawHiddenLaw rates (path.map Subtype.val)
  /-- Boolean observation assigned to each hidden state. -/
  label : X→Bool

/-- Observed finite-window movie law of the competitor. -/
def Competitor.movie (M : Competitor) (W : ℝ) : Measure (Icc 0 W→Bool) :=
  let _ := M.ms
  rawMovie M.path M.label W

/-- Extended entropy-production rate computed from the stationary rates. -/
def Competitor.diss (M : Competitor) : ℝ≥0∞ :=
  let _ := M.finite
  let _ := M.dec
  extendedEntropy M.rates

/-- Mean stationary jump traffic as an extended nonnegative cost. -/
def Competitor.jumps (M : Competitor) : ℝ≥0∞ :=
  let _ := M.finite
  ENNReal.ofReal (traffic M.rates)

/-- Supremum of total escape rates over the stationary support. -/
def Competitor.peak (M : Competitor) : ℝ≥0∞ :=
  let _ := M.finite
  ⨆ x : Support M.rates,ENNReal.ofReal (∑ j,M.rates.rate x j)

/-- Infimum of a resource cost over competitors within event total-variation tolerance. -/
def optCost {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε : ℝ) (cost : Competitor → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ M : {M : Competitor // eventTV I (M.movie W)≤ENNReal.ofReal ε},cost M.val

/-- Package the tier’s exact rates and a compatible regular hidden path law as a competitor. -/
def exactNativeModel {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (p : IsProbabilityMeasure H)
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) : Competitor where
  X := Site T.machine
  finite := inferInstance
  dec := inferInstance
  ms := inferInstance
  single := inferInstance
  rates := tierRates T
  path := H
  prob := p
  law := tier_raw_law T H law
  label := T.color

theorem same_one_window_telegraph {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    {T0 W ε : ℝ} (p0 : 0 ≤ T0) (d0 : T0 ≤ lo c) (mid : T0 ≤ W)
    (tv : eventTV (targetMovie k c hc W) (rawMovie H T.color W) ≤ ENNReal.ofReal ε) :
    eventTV (U12FiniteWitness.equilibriumUnitTelegraph.map (restrictFilm T0))
      (rawMovie H T.color T0)≤ENNReal.ofReal ε := by
  have both := eventTV_crop mid (targetMovie k c hc W) (rawMovie H T.color W) (ENNReal.ofReal ε) tv
  unfold targetMovie rawMovie at both
  rw [Measure.map_map (cropMovie_meas mid) (readWindow_meas ..),
    Measure.map_map (cropMovie_meas mid) ((readWindow_meas ..).comp measurable_subtypeVal)] at both
  change eventTV (targetMovie k c hc T0) (rawMovie H T.color T0)≤ENNReal.ofReal ε at both
  rw [targetMovie,translated_ideal,native_short_window_telegraph k c hc T0 p0 d0] at both
  exact both

/-- All three true all-competitor infima of Eq. (5), on one frozen
ideal film and one exact physical window and error. A single *same*
literal native competitor realizes all three upper bounds. The witness
is not presumed to attain any infimum. -/
theorem raw_rate_core (k c hc u v z) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) :
    ∃ Cσ CK CΛ δ : ℝ,
      0 < Cσ ∧
        0 < CK ∧
          0 < CΛ ∧
            0 < δ ∧
              (0 < sigmaLower k u v z c ∧ 0 < jumpLower k u v z c ∧ 0 < peakLower k u v z c) ∧
                ∀ ε : ℝ,
                  0 < ε →
                    ε ≤ δ →
                      let W := paperWidth k u v z c
                      let I := targetMovie k c hc W
                      (ENNReal.ofReal (sigmaLower k u v z c / ε) ≤
                            optCost I ε Competitor.diss ∧
                          optCost I ε Competitor.diss ≤ ENNReal.ofReal (Cσ / ε)) ∧
                        (ENNReal.ofReal (jumpLower k u v z c / ε) ≤
                              optCost I ε Competitor.jumps ∧
                            optCost I ε Competitor.jumps ≤ ENNReal.ofReal (CK / ε)) ∧
                          (ENNReal.ofReal (peakLower k u v z c / ε ^ 2) ≤
                                optCost I ε Competitor.peak ∧
                              optCost I ε Competitor.peak ≤ ENNReal.ofReal (CΛ / ε ^ 2)) ∧
                            ∃ (T : NativeWordTier k c hc) (H :
                              Measure (RegularPath (Site T.machine))) (pH :
                              IsProbabilityMeasure H) (law :
                              hiddenLaw (physicalSkeleton T.machine T.mass_one)
                                (H.map Subtype.val)),
                              let M := exactNativeModel T H pH law
                              eventTV I (M.movie W) ≤ ENNReal.ofReal ε ∧
                                M.diss ≤ ENNReal.ofReal (Cσ / ε) ∧
                                  M.jumps ≤ ENNReal.ofReal (CK / ε) ∧
                                    M.peak ≤ ENNReal.ofReal (CΛ / ε ^ 2) ∧
                                      ((((H.map Subtype.val).map
                                                (fun f t => T.color (f t))).map
                                            backwards) =
                                          (H.map Subtype.val).map
                                            (fun f t => T.color (f t))) ∧
                                        WitnessExtras T H W ε := by
  let W := paperWidth k u v z c
  have w0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c0 : 0 ≤ c := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans hc
  have b0 : 0 < hi c := by unfold hi; linarith
  have v0 := hu.trans hv
  have hW : 0 ≤ W := by dsimp [W, paperWidth, reach]; positivity
  obtain ⟨δ, pδ, sδ, low⟩ := all_raw_lower k c hc u v z hu hv hcut hz hshort
  obtain ⟨Cσ, CK, CΛ, pCσ, pCK, pCΛ, same⟩ := native_simultaneous_upper k c W hc hW
  obtain ⟨ζ, pζ, nonprod⟩ := native_window_nonproduct k c hc u v z hu hv hcut hz hshort
  refine
    ⟨Cσ, CK, CΛ, min δ ζ, pCσ, pCK, pCΛ, lt_min pδ pζ,
      positive_constants k c hc u v z hu hv hz, ?_⟩
  intro ε pe smaller
  have se : ε ≤ δ := smaller.trans (min_le_left ..)
  have seζ : ε ≤ ζ := smaller.trans (min_le_right ..)
  let I := targetMovie k c hc W
  have inequalities (M : Competitor) (tv : eventTV I (M.movie W) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (sigmaLower k u v z c / ε) ≤ M.diss ∧
      ENNReal.ofReal (jumpLower k u v z c / ε) ≤ M.jumps ∧
        ENNReal.ofReal (peakLower k u v z c / ε ^ 2) ≤ M.peak := by
    let _ := M.finite
    let _ := M.dec
    let _ := M.ms
    let _ := M.single
    let _ := M.prob
    obtain ⟨s, j, x, _, p⟩ := low ε pe se M.rates M.path M.law M.label tv
    refine ⟨s, ENNReal.ofReal_le_ofReal j, ?_⟩
    have selected : ENNReal.ofReal (∑ i, M.rates.rate x.val i) ≤ M.peak := by
      unfold Competitor.peak
      dsimp only
      exact le_iSup (fun y : Support M.rates => ENNReal.ofReal (∑ i, M.rates.rate y.val i)) x
    exact (ENNReal.ofReal_le_ofReal p).trans selected
  obtain ⟨T, H, pH, law, _, _, tv, sd, kd, ld, rev⟩ := same ε pe (se.trans sδ)
  let M := exactNativeModel T H pH law
  have feasible : eventTV I (M.movie W) ≤ ENNReal.ofReal ε := tv 0
  have upS : M.diss ≤ ENNReal.ofReal (Cσ / ε) := sd
  have upK : M.jumps ≤ ENNReal.ofReal (CK / ε) := ENNReal.ofReal_le_ofReal kd
  have upL : M.peak ≤ ENNReal.ofReal (CΛ / ε ^ 2) := by
    change (⨆ x : Support (tierRates T), ENNReal.ofReal (∑ j, (tierRates T).rate x.val j)) ≤ _
    exact iSup_le (fun x => ENNReal.ofReal_le_ofReal (ld x.val))
  let Q : { M : Competitor // eventTV I (M.movie W) ≤ ENNReal.ofReal ε } := ⟨M, feasible⟩
  let _ : IsProbabilityMeasure H := pH
  have extras : WitnessExtras T H W ε :=
    ⟨tier_support T, tier_bidirected T, tier_reach T, native_cross_flux_half T,
      fun E b a ha sel me => tier_palm_selected T H law E b a ha sel me,
      nonprod ε pe seζ T H law (tv 0), fun τ pτ τlo τW =>
      same_one_window_telegraph T H pτ τlo τW (tv 0)⟩
  refine
    ⟨⟨le_iInf (fun a => (inequalities a.val a.property).1), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, T, H, pH,
      law, feasible, upS, upK, upL, rev, extras⟩
  · unfold optCost
    exact (iInf_le (fun a => a.val.diss) Q).trans upS
  · exact le_iInf (fun a => (inequalities a.val a.property).2.1)
  · exact (iInf_le (fun a => a.val.jumps) Q).trans upK
  · exact le_iInf (fun a => (inequalities a.val a.property).2.2)
  · exact (iInf_le (fun a => a.val.peak) Q).trans upL


end C195.JoinedRates
