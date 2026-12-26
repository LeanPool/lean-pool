/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.RawDirectedCount
public import LeanPool.BinaryMovieApproximation.ActualJump
public import LeanPool.BinaryMovieApproximation.U12B182.NativeCounting
public import LeanPool.BinaryMovieApproximation.U12B182.Transport

/-! Bounded actual-visit allocation for C195 Appendix A.1. A selected
visit contributes its true internal jumps and its genuine terminal
crossing at most once; stationarity removes the window overhang. -/

@[expose] public section
noncomputable section
namespace C195.PalmAllocation
open Set MeasureTheory Filter A62U12.Path A62U12.Ideal U12B145 U12B176
open C195.RawDirectedCount
open scoped ENNReal Topology Function



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem raw_shift_frames (C : StationaryRates X) (a : ℝ) (p : Option (ℝ × X))
    (F : ℝ → Set X) (l : List ℝ) :
    rawFrames C (fun t => F (t-a)) (translatePrior a p) (l.map (·+a)) =
      rawFrames C F p l := by
  classical
  have st (p : Option (ℝ×X)) (t : ℝ) (x : X) :
      rawStep C (translatePrior a p) (t+a) x = rawStep C p t x := by
    cases p with
    | none => rfl
    | some q =>
      obtain ⟨d,y⟩ := q
      simp [translatePrior,rawStep]
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,rawFrames,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro x _
    rw [st,← ih (some (t,x))]
    rfl

theorem raw_shift_law (C : StationaryRates X) (P : Measure (ℝ → X))
    (law : rawHiddenLaw C P) (a : ℝ) :
    rawHiddenLaw C (P.map (translatePath a)) := by
  intro l h F
  rw [Measure.map_apply (translate_meas a) (coordEvent_meas F l)]
  have eq : translatePath a ⁻¹' coordEvent F l =
      coordEvent (fun t => F (t-a)) (l.map (·+a)) := by
    ext f
    simp [coordEvent,translatePath]
  rw [eq,law _ (h.map (·+a) (fun _ _ hr => by linarith))]
  exact raw_shift_frames C a none F l

/-- Physical time shifts preserve the raw competitor law, not just the
special reciprocal native model. -/
theorem raw_stationary (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val)) (a : ℝ) :
    MeasurePreserving (timeShift a) P P := by
  refine ⟨timeShift_meas a,?_⟩
  apply regular_law_ext
  rw [Measure.map_map measurable_subtypeVal (timeShift_meas a)]
  change P.map (translatePath a ∘ Subtype.val) = P.map Subtype.val
  rw [← Measure.map_map (translate_meas a) measurable_subtypeVal]
  exact raw_law_unique C _ _ (raw_shift_law C _ law a) law

/-- There is a jump from a false-labeled state to a true-labeled state at the given time. -/
def Enters (b : X → Bool) (f : RegularPath X) (t : ℝ) : Prop :=
  ∃ x e, b x = false ∧ b e = true ∧ Jump f x e t

/-- There is a jump from a true-labeled state to a false-labeled state at the given time. -/
def Exits (b : X → Bool) (f : RegularPath X) (t : ℝ) : Prop :=
  ∃ x e, b x = true ∧ b e = false ∧ Jump f x e t

/-- The observed label is true throughout the half-open interval from `t` to `u`. -/
def Stays (b : X → Bool) (f : RegularPath X) (t u : ℝ) : Prop :=
  ∀ s ∈ Ico t u, b (f.val s) = true

/-- A true-labeled visit bracketed by an entrance and an exit no more than `H` apart. -/
structure Visit (b : X → Bool) (f : RegularPath X) (H t u : ℝ) : Prop where
  enters : Enters b f t
  finishes : Exits b f u
  ordered : t < u
  deadline : u ≤ t+H
  stays : Stays b f t u

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Time s cannot be charged to two genuine entrances of the central
color. The pre-entry color immediately before the later candidate
contradicts continuous residence since the earlier candidate. -/
theorem entrance_unique {b : X → Bool} {f : RegularPath X} {s t t' : ℝ}
    (ent : Enters b f t) (ent' : Enters b f t')
    (ht : t < s) (ht' : t' < s)
    (first : Stays b f t s) (second : Stays b f t' s) :
    t=t' := by
  have reject {a b' : ℝ} (ab : a<b') (bs : b'<s)
      (stay : Stays b f a s) (enter : Enters b f b') : False := by
    obtain ⟨i,j,bi,_,_,_,l,lb,germ⟩ := enter
    let v := (max a l+b')/2
    have less : max a l<b' := max_lt ab lb
    have left : max a l<v := by dsimp [v]; linarith
    have right : v<b' := by dsimp [v]; linarith
    have color := stay v ⟨(le_max_left ..).trans left.le,right.trans bs⟩
    rw [germ v ((le_max_right ..).trans_lt left) right,bi] at color
    contradiction
  rcases lt_trichotomy t t' with h|h|h
  · exact (reject h ht' first ent').elim
  · exact h
  · exact (reject h ht second ent).elim

/-- Hold ends are events, not synthetic clock positions. One pair stores
its entrance and actual directed hold end; the mark sees the whole
entrance-anchored path. Completion is required before the visit horizon. -/
def Allocated (b : X → Bool) (gate : Set (RegularPath X))
    (H a L : ℝ) (x e : X) (f : RegularPath X) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico a (a+L) ∧ timeShift p.1 f ∈ gate ∧
    tEnd b f H p.1 p.2 ∧ b x = true ∧ Jump f x e p.2}
where
  /-- The time `s` is strictly after entry and no later than the exit of a qualifying visit. -/
  tEnd b f H t s := ∃ u, Visit b f H t u ∧ t<s ∧ s≤u

/-- Number of directed jumps allocated to qualifying visits in the specified window. -/
def allocatedCount (b : X → Bool) (gate : Set (RegularPath X))
    (H a L : ℝ) (x e : X) (f : RegularPath X) : ℝ≥0∞ :=
  ((Allocated b gate H a L x e f).ncard : ℝ≥0∞)

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem allocated_snd_injective [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (H a L : ℝ) (x e : X) (f : RegularPath X) :
    InjOn Prod.snd (Allocated b gate H a L x e f) := by
  let : Fintype X := Fintype.ofFinite X
  rintro ⟨t,s⟩ ⟨_,_,⟨u,v,ts,su⟩,_,_⟩ ⟨t',s'⟩ ⟨_,_,⟨u',v',ts',su'⟩,_,_⟩ eq
  change s=s' at eq
  subst s'
  have q := entrance_unique v.enters v'.enters ts ts'
    (fun r hr => v.stays r ⟨hr.1,hr.2.trans_le su⟩)
    (fun r hr => v'.stays r ⟨hr.1,hr.2.trans_le su'⟩)
  exact Prod.ext q rfl

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem interval_jump_finite [Finite X] (f : RegularPath X) (a W : ℝ) (w : 0 < W) (x e : X) :
    {t | t ∈ Ioo a (a+W) ∧ Jump f x e t}.Finite := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have eq : (fun t : ℝ => a+W*t) '' jumpSet (affinePath a W w f) x e =
      {t | t ∈ Ioo a (a+W) ∧ Jump f x e t} := by
    ext t
    constructor
    · rintro ⟨s,⟨⟨s0,s1⟩,j⟩,rfl⟩
      exact ⟨⟨by linarith [mul_pos w s0],by linarith [mul_lt_mul_of_pos_left s1 w]⟩,
        (jump_affine_iff f a W w x e s).mp j⟩
    · rintro ⟨⟨lo,hi⟩,j⟩
      let s := (t-a)/W
      have q : a+W*s=t := by dsimp [s];field_simp;ring
      exact ⟨s,⟨⟨div_pos (by linarith) w,(div_lt_iff₀ w).2 (by linarith)⟩,
        (jump_affine_iff f a W w x e s).mpr (q.symm ▸ j)⟩,q⟩
  rw [←eq]
  exact (finite_jumpSet _ x e).image _

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem allocated_mapsTo (b : X → Bool) (gate : Set (RegularPath X))
    (H a L : ℝ) (x e : X) (f : RegularPath X) :
    MapsTo Prod.snd (Allocated b gate H a L x e f)
      {t | t ∈ Ioo a (a+(L+H)) ∧ Jump f x e t} := by
  rintro ⟨t,s⟩ ⟨l,_,⟨u,v,ts,su⟩,_,js⟩
  exact ⟨⟨l.1.trans_lt ts,by linarith [l.2,v.deadline]⟩,js⟩

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [Fintype X] in
omit [MeasurableSpace X] in
theorem allocated_finite (b : X → Bool) (gate : Set (RegularPath X)) (H a L : ℝ) (x e : X)
    (f : RegularPath X) (w : 0 < L + H) [Finite X] : (Allocated b gate H a L x e f).Finite := by
  classical
  let := Fintype.ofFinite X
  exact
    (interval_jump_finite f a (L + H) w x e).of_injOn (allocated_mapsTo b gate H a L x e f)
        (allocated_snd_injective b gate H a L x e f)

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem allocatedCount_le_edges [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (H a L : ℝ) (x e : X) (f : RegularPath X) (w : 0 < L + H) :
    allocatedCount b gate H a L x e f ≤ intervalCount f a (L + H) x e := by
  classical
  let : Fintype X := Fintype.ofFinite X
  unfold allocatedCount intervalCount
  exact_mod_cast
    ncard_le_ncard_of_injOn Prod.snd (allocated_mapsTo b gate H a L x e f)
      (allocated_snd_injective b gate H a L x e f) (interval_jump_finite f a (L + H) w x e)


omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem shift_jump {f : RegularPath X} {d t : ℝ} {x e : X} :
    Jump (timeShift d f) x e t ↔ Jump f x e (t+d) := by
  change (x≠e ∧ f.val (t+d)=e ∧ ∃ l<t,∀ s,l<s→s<t→f.val (s+d)=x) ↔ _
  constructor
  · rintro ⟨ne,fe,l,lt,v⟩
    refine ⟨ne,fe,l+d,by linarith,fun r lr rt=>?_⟩
    simpa using v (r-d) (by linarith) (by linarith)
  · rintro ⟨ne,fe,l,lt,v⟩
    exact ⟨ne,fe,l-d,by linarith,fun r lr rt=>v (r+d) (by linarith) (by linarith)⟩

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem shift_enters [Finite X] {b : X → Bool} {f : RegularPath X} {d t : ℝ} :
    Enters b (timeShift d f) t ↔ Enters b f (t+d) := by
  let : Fintype X := Fintype.ofFinite X
  simp only [Enters,shift_jump]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem shift_exits [Finite X] {b : X → Bool} {f : RegularPath X} {d t : ℝ} :
    Exits b (timeShift d f) t ↔ Exits b f (t+d) := by
  let : Fintype X := Fintype.ofFinite X
  simp only [Exits,shift_jump]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem shift_visit [Finite X] {b : X → Bool} {f : RegularPath X} {H d t u : ℝ} :
    Visit b (timeShift d f) H t u ↔ Visit b f H (t+d) (u+d) := by
  let : Fintype X := Fintype.ofFinite X
  constructor
  · intro v
    refine ⟨shift_enters.mp v.enters,shift_exits.mp v.finishes,by linarith [v.ordered],
      by linarith [v.deadline],?_⟩
    intro s hs
    have q := v.stays (s-d) (show s-d ∈ Ico t u from ⟨by linarith [hs.1],by linarith [hs.2]⟩)
    change b (f.val ((s-d)+d))=true at q
    simpa using q
  · intro v
    refine ⟨shift_enters.mpr v.enters,shift_exits.mpr v.finishes,by linarith [v.ordered],
      by linarith [v.deadline],?_⟩
    intro s hs
    exact v.stays (s+d) ⟨by linarith [hs.1], by linarith [hs.2]⟩

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem shift_allocated_iff [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (H a L d : ℝ) (x e : X) (f : RegularPath X) (p : ℝ × ℝ) :
    p ∈ Allocated b gate H a L x e (timeShift d f) ↔
      (p.1+d,p.2+d) ∈ Allocated b gate H (a+d) L x e f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rcases p with ⟨t,s⟩
  have g : timeShift t (timeShift d f) = timeShift (t+d) f := (timeShift_action t d f).2
  constructor
  · rintro ⟨l,m,⟨u,v,ts,su⟩,bx,j⟩
    exact ⟨⟨by linarith [l.1],by linarith [l.2]⟩,g ▸ m,
      ⟨u+d,shift_visit.mp v,by linarith,by linarith⟩,bx,shift_jump.mp j⟩
  · rintro ⟨l,m,⟨v,h,ts,sv⟩,bx,j⟩
    have hv : v-d+d=v := by ring
    have visit : Visit b f H (t+d) ((v-d)+d) := hv.symm ▸ h
    exact ⟨⟨by linarith [l.1],by linarith [l.2]⟩,g.symm ▸ m,
      ⟨v-d,shift_visit.mpr visit,by linarith,by linarith⟩,bx,shift_jump.mpr j⟩

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem allocatedCount_shift [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (H a L d : ℝ) (x e : X) (f : RegularPath X) :
    allocatedCount b gate H a L x e (timeShift d f) =
    allocatedCount b gate H (a+d) L x e f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let v (p : ℝ×ℝ) := (p.1+d,p.2+d)
  have inj : Function.Injective v := by
    intro p q h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  have eq : v '' Allocated b gate H a L x e (timeShift d f) =
      Allocated b gate H (a+d) L x e f := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (shift_allocated_iff b gate H a L d x e f q).mp hq
    · intro h
      let q : ℝ×ℝ := (p.1-d,p.2-d)
      have heq : v q=p := by ext <;> simp [q,v]
      have hq : v q ∈ Allocated b gate H (a+d) L x e f := by rwa [heq]
      exact ⟨q,(shift_allocated_iff b gate H a L d x e f q).mpr hq,heq⟩
  unfold allocatedCount
  rw [←eq,Set.ncard_image_of_injective _ inj]

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem allocated_tile_sum_le [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (H : ℝ) (hH : 0 ≤ H) (N : ℕ) (hN : 0 < N) (x e : X) (f : RegularPath X) :
    (∑ i : Fin N, allocatedCount b gate H (i.val:ℝ) 1 x e f) ≤
      intervalCount f 0 (N+H) x e := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let L (i : Fin N) := Allocated b gate H (i.val:ℝ) 1 x e f
  have disj : Pairwise (Disjoint on L) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    rcases lt_or_gt_of_ne hij with lt|lt
    · have hle : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
        exact_mod_cast (show i.val+1 ≤ j.val from lt)
      exact (hi.1.2.trans_le hle).not_ge hj.1.1
    · have hle : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by
        exact_mod_cast (show j.val+1 ≤ i.val from lt)
      exact (hj.1.2.trans_le hle).not_ge hi.1.1
  have sub : (⋃ i, L i) ⊆ Allocated b gate H 0 N x e f := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have a : (0:ℝ) ≤ i.val := by positivity
    have c : (i.val:ℝ)+1≤N := by exact_mod_cast i.isLt
    exact ⟨⟨a.trans hi.1.1,by simpa using hi.1.2.trans_le c⟩,hi.2⟩
  have hn : (0:ℝ)<N+H := by positivity
  calc
    _ = (((⋃ i,L i) : Set (ℝ×ℝ)).ncard:ℝ≥0∞) := by
      have fin (i : Fin N) : (L i).Finite :=
        allocated_finite b gate H i.val 1 x e f (by positivity)
      rw [ncard_iUnion_of_finite fin disj,finsum_eq_sum_of_fintype,Nat.cast_sum]
      rfl
    _ ≤ allocatedCount b gate H 0 N x e f := by
      unfold allocatedCount
      exact_mod_cast ncard_le_ncard sub (allocated_finite b gate H 0 N x e f hn)
    _ ≤ _ := allocatedCount_le_edges b gate H 0 N x e f hn

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem allocated_aemeas_of_unit [Finite X] (P : Measure (RegularPath X))
    (stat : ∀ d : ℝ, MeasurePreserving (timeShift d) P P)
    (b : X→Bool) (gate : Set (RegularPath X)) (H : ℝ) (x e : X)
    (meas : AEMeasurable (allocatedCount b gate H 0 1 x e) P) (d : ℝ) :
    AEMeasurable (allocatedCount b gate H d 1 x e) P := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have h := meas.comp_quasiMeasurePreserving (stat d).quasiMeasurePreserving
  have eq : allocatedCount b gate H 0 1 x e ∘ timeShift d =
      allocatedCount b gate H d 1 x e := by
    funext f
    simpa only [Function.comp_apply,zero_add] using allocatedCount_shift b gate H 0 1 d x e f
  rwa [eq] at h

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem allocated_integral_shift_unit [Finite X] (P : Measure (RegularPath X))
    (stat : ∀ d : ℝ, MeasurePreserving (timeShift d) P P) (b : X → Bool)
    (gate : Set (RegularPath X)) (H : ℝ) (x e : X)
    (meas : AEMeasurable (allocatedCount b gate H 0 1 x e) P) (d : ℝ) :
    (∫⁻ f, allocatedCount b gate H d 1 x e f ∂P) =
      ∫⁻ f, allocatedCount b gate H 0 1 x e f ∂P := by
  classical
  let : Fintype X := Fintype.ofFinite X
  calc
    _ = ∫⁻ f, allocatedCount b gate H 0 1 x e (timeShift d f) ∂P := by
      apply lintegral_congr
      intro f
      simpa only [zero_add] using (allocatedCount_shift b gate H 0 1 d x e f).symm
    _ = ∫⁻ f, allocatedCount b gate H 0 1 x e f ∂(P.map (timeShift d)) := by
      symm
      exact
        lintegral_map' (by simpa only [(stat d).map_eq] using meas)
          (stat d).measurable.aemeasurable
    _ = _ := by rw [(stat d).map_eq]

/-- Stationary bounded-completed-visit Campbell inequality. It proves a
per-unit charge bound for the actual selected hold ends, not a bound
on an abstract arbitrary random count. The gate-count measurability is
explicit until the raw stopped crossing measure is identified. -/
theorem allocated_per_unit_le_flux (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val))
    (b : X → Bool) (gate : Set (RegularPath X)) (H : ℝ) (hH : 0 ≤ H) (x e : X)
    (meas : AEMeasurable (allocatedCount b gate H 0 1 x e) P) :
    (∫⁻ f,allocatedCount b gate H 0 1 x e f ∂P) ≤ ENNReal.ofReal (C.π x*C.rate x e) := by
  let M := ∫⁻ f,allocatedCount b gate H 0 1 x e f ∂P
  let F := C.π x*C.rate x e
  have F0 : 0≤F := mul_nonneg (C.weight_nonneg x) (C.nonneg x e)
  have st := raw_stationary C P law
  have grow (N : ℕ) (hN : 0<N) : (N:ℝ≥0∞)*M ≤ ENNReal.ofReal (F*(N+H)) := by
    have calc_sum :
        (∫⁻ f,∑ i : Fin N,allocatedCount b gate H (i.val:ℝ) 1 x e f ∂P) =
          (N:ℝ≥0∞)*M := by
      rw [lintegral_finsetSum' Finset.univ (f:=fun i : Fin N => allocatedCount b gate H
        (i.val:ℝ) 1 x e)
        (fun i _ => allocated_aemeas_of_unit P st b gate H x e meas i.val)]
      simp [allocated_integral_shift_unit P st b gate H x e meas,Finset.sum_const,nsmul_eq_mul,M]
    rw [←calc_sum,←raw_expected_directed_count C P law 0 (N+H) (by positivity) x e]
    exact lintegral_mono (allocated_tile_sum_le b gate H hH N hN x e)
  have mf : M ≠ ⊤ := by
    have one := grow 1 Nat.one_pos
    simp only [Nat.cast_one,one_mul] at one
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top one
  change M ≤ ENNReal.ofReal F
  rw [← ENNReal.ofReal_toReal mf]
  apply ENNReal.ofReal_le_ofReal
  by_contra! gt
  have sep : 0 < M.toReal-F := sub_pos.mpr gt
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (F*H/(M.toReal-F)))
  have N0 : (0:ℝ)<N := (le_max_left ..).trans_lt hN
  have big := (div_lt_iff₀ sep).mp ((le_max_right ..).trans_lt hN)
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top (grow N (by exact_mod_cast N0))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at q
  nlinarith only [q,big]


open C195.ActualJump

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Exactly internal central flux plus entrances, by stationarity of the
physical flows, equals the outgoing intensity of the central color. -/
theorem outgoing_central_eq (C : StationaryRates X) (b : X → Bool) :
    (∑ x,∑ e,if b x = true then C.π x*C.rate x e else 0) =
      centralTraffic C b + entrance C b := by
  have st (x : X) :
      (∑ e,if b x = true then C.π x*C.rate x e else 0) =
      (∑ e,if b x = true then C.π e*C.rate e x else 0) := by
    by_cases hx : b x = true
    · simpa only [hx,ite_true] using C.stationary x
    · simp [hx]
  simp_rw [st]
  rw [Finset.sum_comm]
  unfold centralTraffic entrance
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : b x <;> cases k : b e <;> simp

/-- Total allocated directed jumps over all edges for the unit-length entrance window. -/
def allocatedTotal (b : X → Bool) (gate : Set (RegularPath X)) (H : ℝ)
    (f : RegularPath X) : ℝ≥0∞ :=
  ∑ x,∑ e,allocatedCount b gate H 0 1 x e f

/-- Sum the actual central state changes, including each selected
visit's single terminal crossing. This is an entrance-intensity budget,
not a normalized conditional Palm expectation. Zero entrance intensity
is allowed. -/
theorem central_hold_budget (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val)) (b : X → Bool)
    (gate : Set (RegularPath X)) (H : ℝ) (hH : 0 ≤ H)
    (meas : ∀ x e, AEMeasurable (allocatedCount b gate H 0 1 x e) P) :
    (∫⁻ f, allocatedTotal b gate H f ∂P) ≤
      ENNReal.ofReal (centralTraffic C b + entrance C b) := by
  unfold allocatedTotal
  have inner (x : X) :
    (∫⁻ f, ∑ e, allocatedCount b gate H 0 1 x e f ∂P) =
      ∑ e, ∫⁻ f, allocatedCount b gate H 0 1 x e f ∂P :=
    lintegral_finsetSum' Finset.univ (f := fun e f => allocatedCount b gate H 0 1 x e f)
      (fun e _ => meas x e)
  rw [lintegral_finsetSum' Finset.univ (f := fun x f =>
      ∑ e, allocatedCount b gate H 0 1 x e f)
      (fun x _ => by
        have h := Finset.aemeasurable_sum (Finset.univ : Finset X) (fun e _ => meas x e)
        have eq :
          (∑ e : X, allocatedCount b gate H 0 1 x e) =
            (fun f => ∑ e : X, allocatedCount b gate H 0 1 x e f) :=
          by funext f; rw [Finset.sum_apply]
        rwa [eq] at h)]
  simp_rw [inner]
  rw [← outgoing_central_eq C b,
    ENNReal.ofReal_sum_of_nonneg
      (fun x _ =>
        Finset.sum_nonneg
          (fun e _ => by
            split <;>
              first
              | positivity
              | exact mul_nonneg (C.weight_nonneg x) (C.nonneg x e)))]
  apply Finset.sum_le_sum
  intro x _
  rw [ENNReal.ofReal_sum_of_nonneg
      (fun e _ => by
        split <;>
          first
          | positivity
          | exact mul_nonneg (C.weight_nonneg x) (C.nonneg x e))]
  apply Finset.sum_le_sum
  intro e _
  by_cases hx : b x = true
  · simpa only [hx, ite_true] using
      allocated_per_unit_le_flux C P law b gate H hH x e (meas x e)
  · have empty (f : RegularPath X) : Allocated b gate H 0 1 x e f = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun p hp => hx hp.2.2.2.1
    simp [hx, allocatedCount, empty]


/-- Pairs of time and path with the time lying after entry and through exit of a gated visit. -/
def endMark (b : X → Bool) (gate : Set (RegularPath X)) (H a L : ℝ) :
    Set (ℝ×RegularPath X) :=
  {z | ∃ t u, t∈Ico a (a+L) ∧ timeShift t z.2 ∈ gate ∧
     Visit b z.2 H t u ∧ t<z.1 ∧ z.1≤u}

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The full continuous stay is tested at rational interior points using
only the defining right local constancy of the actual physical path. -/
theorem stays_iff_rational (b : X → Bool) (f : RegularPath X) (t u : ℝ) :
    Stays b f t u ↔ ∀ q : ℚ, t<(q:ℝ) → (q:ℝ)<u → b (f.val q)=true := by
  constructor
  · exact fun h q hq h' => h q ⟨hq.le,h'⟩
  · intro h s hs
    obtain ⟨v,sv,right⟩ := (f.property s).1
    obtain ⟨q,sq,qmin⟩ := exists_rat_btwn (lt_min hs.2 sv)
    have eq := right q sq.le ((lt_min_iff.mp qmin).2)
    rw [←eq]
    exact h q (hs.1.trans_lt sq) (lt_min_iff.mp qmin).1

/-- Code for a directed jump using its two endpoint states and a pair of rational times. -/
abbrev EdgeCode (X : Type*) := X × X × ℚ × ℚ
/-- Time recovered by the observation clock from the rational interval and source state of an
edge code. -/
def codeTime (r : EdgeCode X) (f : RegularPath X) : ℝ :=
  U12B182.clock r.2.2.1 r.2.2.2 r.1 f
/-- Paths on which the coded edge fires within its specified rational interval. -/
def codeFired (r : EdgeCode X) : Set (RegularPath X) :=
  U12B182.fired r.2.2.1 r.2.2.2 r.1 r.2.1

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem jump_as_code [Finite X] (f : RegularPath X) (x e : X) (t : ℝ) :
    Jump f x e t ↔ ∃ r : EdgeCode X,
      r.1=x ∧ r.2.1=e ∧ f∈codeFired r ∧ codeTime r f=t := by
  let : Fintype X := Fintype.ofFinite X
  constructor
  · intro h
    obtain ⟨a,b,hf,at'⟩ := (U12B182.jump_clock_iff f x e t).mp h
    exact ⟨(x,e,a,b),rfl,rfl,hf,at'⟩
  · rintro ⟨⟨i,j,a,b⟩,rfl,rfl,hf,ht⟩
    exact (U12B182.jump_clock_iff f i j t).mpr ⟨a,b,hf,ht⟩

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem code_jump [Finite X] (r : EdgeCode X) (f : RegularPath X) (h : f ∈ codeFired r) :
    Jump f r.1 r.2.1 (codeTime r f) := by
  classical
  let := Fintype.ofFinite X
  exact
    (jump_as_code f r.1 r.2.1 _).mpr ⟨r,rfl,rfl,h,rfl⟩

omit [DecidableEq X] [Fintype X] in
theorem endMark_meas [Finite X] (b : X → Bool) (gate : Set (RegularPath X))
    (mg : MeasurableSet gate)
    (H a L : ℝ) : MeasurableSet (endMark b gate H a L) := by
  classical
  let := Fintype.ofFinite X
  let Q (ri ro : EdgeCode X) : Set (ℝ×RegularPath X) :=
    {z | let t := codeTime ri z.2; let u := codeTime ro z.2
         z.2∈codeFired ri ∧ z.2∈codeFired ro ∧
           (b ri.1=false ∧ b ri.2.1=true) ∧ (b ro.1=true ∧ b ro.2.1=false) ∧
           t∈Ico a (a+L) ∧ timeShift t z.2∈gate ∧ t<u ∧ u≤t+H ∧
           Stays b z.2 t u ∧ t<z.1 ∧ z.1≤u}
  have eq : endMark b gate H a L = ⋃ ri, ⋃ ro, Q ri ro := by
    ext z
    simp only [endMark,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨t,u,l,g,v,ts,su⟩
      obtain ⟨i,j,bi,bj,h⟩:=v.enters
      obtain ⟨x,e,bx,be,h'⟩:=v.finishes
      obtain ⟨ri,hi,hj,fi,ti⟩:=(jump_as_code z.2 i j t).mp h
      obtain ⟨ro,hx,he,fo,tout⟩:=(jump_as_code z.2 x e u).mp h'
      refine ⟨ri,ro,?_⟩
      change _ ∧ _ ∧ _ ∧ _ ∧ codeTime ri z.2∈Ico a (a+L) ∧ _
      rw [hi,hj,hx,he,ti,tout]
      exact ⟨fi,fo,⟨bi,bj⟩,⟨bx,be⟩,l,g,v.ordered,v.deadline,v.stays,ts,su⟩
    · rintro ⟨ri,ro,h⟩
      rcases h with ⟨fi,fo,⟨bi,bj⟩,⟨bx,be⟩,l,g,ord,deadline,stay,ts,su⟩
      refine ⟨codeTime ri z.2, codeTime ro z.2,l,g,?_ ,ts,su⟩
      exact ⟨⟨_,_,bi,bj,code_jump ri z.2 fi⟩,⟨_,_,bx,be,code_jump ro z.2 fo⟩,
        ord,deadline,stay⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro ri
  apply MeasurableSet.iUnion
  intro ro
  let t (z : ℝ×RegularPath X) := codeTime ri z.2
  let u (z : ℝ×RegularPath X) := codeTime ro z.2
  have mt : Measurable t := (U12B182.clock_meas _ _ _).comp measurable_snd
  have mu : Measurable u := (U12B182.clock_meas _ _ _).comp measurable_snd
  have stay : MeasurableSet {z : ℝ×RegularPath X | Stays b z.2 (t z) (u z)} := by
    rw [show {z : ℝ×RegularPath X | Stays b z.2 (t z) (u z)} =
      ⋂ q : ℚ, {z | t z < (q:ℝ)}ᶜ ∪ ({z | (q:ℝ) < u z}ᶜ ∪ {z | b (z.2.val q) = true}) from by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, stays_iff_rational]
        constructor
        · intro h q
          by_cases h₁ : t z < (q:ℝ)
          · by_cases h₂ : (q:ℝ) < u z
            · exact Or.inr (Or.inr (h q h₁ h₂))
            · exact Or.inr (Or.inl h₂)
          · exact Or.inl h₁
        · intro h q h₁ h₂
          rcases h q with no|no|yes
          · exact (no h₁).elim
          · exact (no h₂).elim
          · exact yes]
    apply MeasurableSet.iInter
    intro q
    exact (measurableSet_lt mt measurable_const).compl.union
      ((measurableSet_lt measurable_const mu).compl.union
        (measurableSet_eq_fun ((measurable_of_countable b).comp
          ((measurable_pi_apply (q:ℝ)).comp
            (measurable_subtypeVal.comp measurable_snd))) measurable_const))
  have m₁ : MeasurableSet {z : ℝ×RegularPath X | z.2∈codeFired ri} :=
    (U12B182.fired_meas _ _ _ _).preimage measurable_snd
  have m₂ : MeasurableSet {z : ℝ×RegularPath X | z.2∈codeFired ro} :=
    (U12B182.fired_meas _ _ _ _).preimage measurable_snd
  have m₃ : MeasurableSet { z : ℝ×RegularPath X | b ri.1=false ∧ b ri.2.1=true} :=
    MeasurableSet.const _
  have m₄ : MeasurableSet { z : ℝ×RegularPath X | b ro.1=true ∧ b ro.2.1=false} :=
    MeasurableSet.const _
  have m₅ : MeasurableSet {z : ℝ×RegularPath X | t z∈Ico a (a+L)} := measurableSet_Ico.preimage mt
  have m₆ : MeasurableSet {z : ℝ×RegularPath X | timeShift (t z) z.2∈gate} :=
    (U12B182.anchored_meas mg).preimage (mt.prodMk measurable_snd)
  have m₇ := measurableSet_lt mt mu
  have m₈ := measurableSet_le mu (mt.add (measurable_const : Measurable (fun _ :
    ℝ×RegularPath X => H)))
  have m₉ := measurableSet_lt mt measurable_fst
  have m₁₀ := measurableSet_le measurable_fst mu
  exact m₁.inter (m₂.inter (m₃.inter (m₄.inter (m₅.inter
    (m₆.inter (m₇.inter (m₈.inter (stay.inter (m₉.inter m₁₀)))))))))


theorem raw_marked_edge_count_ae (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (W : ℝ) (hw : 0 < W) (x e : X)
    {D : Set (ℝ × RegularPath X)} (mD : MeasurableSet D) :
    AEMeasurable (fun f =>
        ({s | (s∈Ioo 0 W ∧ Jump f x e s) ∧ (s,f)∈D}.ncard : ℝ≥0∞)) P := by
  let S := affinePath (X:=X) 0 W hw
  let T := affinePath (X:=X) 0 W⁻¹ (inv_pos.mpr hw)
  let Q := P.map S
  let C' := scaledRates C W hw.le
  have raw : PairLaw C' Q := scaledPairLaw C P (pairLaw_of_raw C P law) 0 W hw
  have rev (f : RegularPath X) : T (S f)=f := by
    apply Subtype.ext
    funext t
    change f.val (0+W*(0+W⁻¹*t))=f.val t
    simp [hw.ne']
  let Z : Set (ℝ×RegularPath X) := (fun z : ℝ×RegularPath X => (W*z.1,T z.2)) ⁻¹' D
  have mZ : MeasurableSet Z :=
    mD.preimage ((measurable_fst.const_mul W).prodMk ((affinePath_meas _ _ _).comp measurable_snd))
  have a : AEMeasurable (fun f => (((jumpSet f x e) ∩ U12B182.sectionMark Z f).ncard:ℝ≥0∞)) Q := by
    apply (Measurable.iSup (fun n => U12B182.dyadic_joint_count_meas n x e mZ)).aemeasurable.congr
    exact (all_good_ae C' Q raw).mono (fun f good => marked_count_sup (good x e)
      (U12B182.sectionMark Z f))
  have stamp := a.comp_aemeasurable (affinePath_meas (X:=X) 0 W hw).aemeasurable
  apply stamp.congr
  apply Filter.Eventually.of_forall
  intro f
  have eq : (fun t : ℝ => W*t) '' (jumpSet (S f) x e ∩ U12B182.sectionMark Z (S f)) =
      {s | (s∈Ioo 0 W ∧ Jump f x e s) ∧ (s,f)∈D} := by
    ext s
    constructor
    · rintro ⟨t,⟨⟨⟨ht0,ht1⟩,j⟩,m⟩,rfl⟩
      have jr := (jump_affine_iff f 0 W hw x e t).mp j
      change (W*t,T (S f))∈D at m
      rw [rev] at m
      exact ⟨⟨⟨mul_pos hw ht0,by simpa using mul_lt_mul_of_pos_left ht1 hw⟩,
        (by simpa using jr)⟩,m⟩
    · rintro ⟨⟨⟨hs,hsW⟩,j⟩,m⟩
      have eq : W*(s/W)=s := mul_div_cancel₀ s hw.ne'
      refine ⟨s/W,⟨⟨⟨div_pos hs hw,(div_lt_one hw).2 hsW⟩,?_⟩,?_⟩,eq⟩
      · apply (jump_affine_iff f 0 W hw x e (s/W)).mpr
        simpa only [zero_add,eq] using j
      · change (W*(s/W),T (S f))∈D
        rwa [eq,rev]
  change (((jumpSet (S f) x e ∩ U12B182.sectionMark Z (S f)).ncard):ℝ≥0∞) =
    (({s | (s∈Ioo 0 W ∧ Jump f x e s) ∧ (s,f)∈D}.ncard):ℝ≥0∞)
  rw [←eq,Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hw.ne' h)]

theorem allocatedCount_meas (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val))
    (b : X → Bool) (gate : Set (RegularPath X)) (mg : MeasurableSet gate)
    (H : ℝ) (hH : 0 ≤ H) (x e : X) :
    AEMeasurable (allocatedCount b gate H 0 1 x e) P := by
  by_cases hx : b x=true
  · apply (raw_marked_edge_count_ae C P law (1+H)
    (by positivity) x e (endMark_meas b gate mg H 0 1)).congr
    apply Filter.Eventually.of_forall
    intro f
    have eq : Prod.snd '' Allocated b gate H 0 1 x e f =
        {s | (s∈Ioo 0 (1+H) ∧ Jump f x e s) ∧ (s,f)∈endMark b gate H 0 1} := by
      ext s
      constructor
      · rintro ⟨p,hp,rfl⟩
        have j := allocated_mapsTo b gate H 0 1 x e f hp
        have m : (p.2,f)∈endMark b gate H 0 1 := by
          obtain ⟨l,g,⟨u,v,ts,su⟩,_,_⟩:=hp
          exact ⟨p.1,u,l,g,v,ts,su⟩
        change p.2∈Ioo 0 (0+(1+H)) ∧ Jump f x e p.2 at j
        rw [zero_add] at j
        exact ⟨j,m⟩
      · rintro ⟨⟨_,j⟩,⟨t,u,l,g,v,ts,su⟩⟩
        exact ⟨(t,s),⟨l,g,⟨u,v,ts,su⟩,hx,j⟩,rfl⟩
    change (({s | (s∈Ioo 0 (1+H) ∧ Jump f x e s) ∧ (s,f)∈endMark b gate H 0 1}.ncard):ℝ≥0∞)
      = ((Allocated b gate H 0 1 x e f).ncard:ℝ≥0∞)
    rw [←eq,(allocated_snd_injective b gate H 0 1 x e f).ncard_image]
  · have empty (f : RegularPath X) : Allocated b gate H 0 1 x e f = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p hp => hx hp.2.2.2.1
    apply (aemeasurable_const : AEMeasurable (fun _ : RegularPath X => (0:ℝ≥0∞)) P).congr
    exact Filter.Eventually.of_forall (fun f => by simp [allocatedCount,empty f])

theorem measurable_central_hold_budget (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val))
    (b : X → Bool) (gate : Set (RegularPath X)) (mg : MeasurableSet gate) (H : ℝ) (hH : 0 ≤ H) :
    (∫⁻ f,allocatedTotal b gate H f ∂P) ≤ ENNReal.ofReal (centralTraffic C b + entrance C b) :=
  central_hold_budget C P law b gate H hH (allocatedCount_meas C P law b gate mg H hH)


omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem allocated_horizon_mono (b : X → Bool) (gate : Set (RegularPath X))
    {H K : ℝ} (h : H ≤ K) (a L : ℝ) (x e : X) (f : RegularPath X) :
    Allocated b gate H a L x e f ⊆ Allocated b gate K a L x e f := by
  rintro p ⟨l,g,⟨u,v,t,s⟩,c,j⟩
  exact ⟨l,g,⟨u,⟨v.enters,v.finishes,v.ordered,v.deadline.trans (by linarith),v.stays⟩,t,s⟩,c,j⟩

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem allocatedTotal_monotone (b : X → Bool) (gate : Set (RegularPath X))
    (f : RegularPath X) : Monotone (fun n : ℕ => allocatedTotal b gate n f) := by
  classical
  intro n m nm
  unfold allocatedTotal
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro e _
  unfold allocatedCount
  exact_mod_cast ncard_le_ncard
    (allocated_horizon_mono b gate (by exact_mod_cast nm) 0 1 x e f)
    (allocated_finite b gate m 0 1 x e f (by positivity))

theorem allocatedTotal_ae (C : StationaryRates X) (P : Measure (RegularPath X))
    (law : rawHiddenLaw C (P.map Subtype.val)) (b : X → Bool) (gate : Set (RegularPath X))
    (mg : MeasurableSet gate) (H : ℝ) (hH : 0 ≤ H) :
    AEMeasurable (allocatedTotal b gate H) P := by
  unfold allocatedTotal
  exact Finset.aemeasurable_fun_sum _ (fun x _ => Finset.aemeasurable_fun_sum _
    (fun e _ => allocatedCount_meas C P law b gate mg H hH x e))

/-- Taking a nondecreasing cutoff does not charge probability to late
or censored records. The bound also controls exhaustion through
arbitrarily long genuinely complete central visits. It does not impose
the cutoff on the conditional clock law used in the KL step. -/
theorem exhausted_central_hold_budget (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val))
    (b : X → Bool) (gate : Set (RegularPath X)) (mg : MeasurableSet gate) :
    (∫⁻ f,⨆ n : ℕ,allocatedTotal b gate n f ∂P) ≤ ENNReal.ofReal (centralTraffic C b +
      entrance C b) := by
  rw [lintegral_iSup' (fun n => allocatedTotal_ae C P law b gate mg _ (by positivity))
    (Filter.Eventually.of_forall (allocatedTotal_monotone b gate))]
  exact iSup_le (fun n => measurable_central_hold_budget C P law b gate mg n (by positivity))

end C195.PalmAllocation
