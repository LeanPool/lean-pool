/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompileSweep

/-!
# Compiling numeric track machines: the simulation theorem

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Every physical run
prefix of the compiled machine lies on the way to the boundary configuration
of a numeric run; this gives acceptance, halting, determinism and the space
bound of the frozen statement `TrackCompileStatement`.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type} [Fintype F] [DecidableEq F] [Fintype Λ]

/-- Holzer, Theorem 6: a source halt has no physical successor,
including the accepting halt. -/
theorem track_halt_terminal (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (b : Bool) (h : P.op c.label = .halt b) :
    (trackCompile P).Terminal w (trackBoundary c) := by
  intro z hz
  obtain ⟨a, ha, _⟩ := hz
  change a ∈ trackPhysicalTable P (.ready c.label) (readInput w c.input)
    .origin at ha
  rw [track_boundary_halt P c.label b h] at ha
  exact (Finset.notMem_empty _ ha).elim

theorem track_choose_step (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (hc : TrackValid w c)
    (S : Finset Λ) (hop : P.op c.label = .choose S)
    (z : TrackPhysical F Λ) :
    (trackCompile P).Step w (trackBoundary c) z ↔
      ∃ l ∈ S, z = trackBoundary { c with label := l } := by
  classical
  change (∃ a ∈ trackBoundaryTable P c.label (readInput w c.input) .origin,
    z = (trackCompile P).execute w (trackBoundary c) a) ↔ _
  simp only [trackBoundaryTable, hop]
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨l, hl, hz.trans ?_⟩
    exact track_keep_execute P w (.ready c.label) (.ready l)
      c.input 0 (trackTape (trackRows c.width c.reg)) .stay hc.2.1
  · rintro ⟨l, hl, hz⟩
    refine ⟨trackStayAction (.ready l) .origin .stay,
      Finset.mem_image.mpr ⟨l, hl, rfl⟩, hz.trans ?_⟩
    exact (track_keep_execute P w (.ready c.label) (.ready l)
      c.input 0 (trackTape (trackRows c.width c.reg)) .stay hc.2.1).symm

/-- Update a track configuration after reading a marked input symbol. -/
def trackSenseDest (w : List Bool) (c : TrackConfig F Λ)
    (next : InputSymbol → Move × Λ) : TrackConfig F Λ :=
  { c with
    label := (next (readInput w c.input)).2
    input := min ((next (readInput w c.input)).1.apply c.input) (w.length + 1) }

theorem track_sense_step (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (next : InputSymbol → Move × Λ)
    (hop : P.op c.label = .sense next) :
    ∀ z : TrackPhysical F Λ,
      (trackCompile P).Step w (trackBoundary c) z ↔
        z = trackBoundary (trackSenseDest w c next) := by
  apply track_single_step P w _ _
    ⟨.ready (next (readInput w c.input)).2, .origin,
      (next (readInput w c.input)).1, .stay⟩
  · change trackBoundaryTable P c.label (readInput w c.input) .origin = _
    simp only [trackBoundaryTable, hop]
  · change trackAt (.ready (next (readInput w c.input)).2)
      (min ((next (readInput w c.input)).1.apply c.input) (w.length + 1))
      0 (Function.update (trackTape (trackRows c.width c.reg)) 0 .origin) =
        trackBoundary (trackSenseDest w c next)
    have he : Function.update (trackTape (trackRows c.width c.reg)) 0 .origin =
        trackTape (trackRows c.width c.reg) :=
      Function.update_eq_self _ _
    rw [he]
    rfl

theorem track_sweep_suffix (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (op : TrackOp F Λ) (hop : P.op c.label = op)
    (hc : TrackValid w c) :
    ∃ r ≤ 2 * c.width + 4,
      TrackChain P w (trackSweepDest c op).width r
        (trackAt (.scan c.label true) c.input 1
          (trackTape (trackRows c.width c.reg)))
        (trackBoundary (trackSweepDest c op)) := by
  have hw : ([] : List (F → Bool)).length + (trackRows c.width c.reg).length +
      trackExtra op ≤ (trackSweepDest c op).width := by
    simp only [List.length_nil, Nat.zero_add, trackRows_length, trackSweepDest_width]
    exact le_rfl
  obtain ⟨r, hr, h⟩ := track_scan_chain P w c.label op hop c.input
    (trackSweepDest c op).width hc.2.1 (trackRows c.width c.reg) [] true hw
  have he : trackSweepExit c.label op c.input [] (trackRows c.width c.reg) true =
      trackBoundary (trackSweepDest c op) := by
    unfold trackSweepExit trackBoundary
    rw [trackSweepDest_rows]
    rfl
  rw [he] at h
  refine ⟨r, ?_, h⟩
  simpa only [List.length_nil, Nat.zero_add, trackRows_length] using hr

/-- A macro is split at its very first physical transition.
The remaining transitions are forced and contain no intermediate
boundary. The width bound is that of the destination, not the entry. -/
def TrackMacro (P : TrackMachine F Λ) (w : List Bool)
    (c d : TrackConfig F Λ) (z : TrackPhysical F Λ) (r : ℕ) : Prop :=
  r + 1 ≤ 4 * (c.width + 2) ∧
    TrackChain P w d.width r z (trackBoundary d)

private theorem track_macro_immediate (P : TrackMachine F Λ) (w : List Bool)
    (c d : TrackConfig F Λ) :
    TrackMacro P w c d (trackBoundary d) 0 := by
  refine ⟨by omega, .done _ ?_⟩
  change 0 < d.width + 2
  omega

private theorem track_macro_sweep (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (hc : TrackValid w c)
    (op : TrackOp F Λ) (hop : P.op c.label = op) (hs : TrackSweeps op) :
    (∀ d, P.Step w c d → ∃ z r,
      (trackCompile P).Step w (trackBoundary c) z ∧
        TrackMacro P w c d z r) ∧
    (∀ z : TrackPhysical F Λ, (trackCompile P).Step w (trackBoundary c) z →
      ∃ d r, P.Step w c d ∧ TrackMacro P w c d z r) := by
  let z := trackAt (.scan c.label true) c.input 1
    (trackTape (trackRows c.width c.reg))
  let d := trackSweepDest c op
  obtain ⟨r, hr, hchain⟩ := track_sweep_suffix P w c op hop hc
  have hm : TrackMacro P w c d z r := ⟨by omega, hchain⟩
  have hd : P.Step w c d := (trackSweep_step_iff P w c d op hc hop hs).mpr rfl
  have hz : (trackCompile P).Step w (trackBoundary c) z :=
    (track_sweep_entry P w c op hop hc hs z).mpr rfl
  constructor
  · intro u hu
    have he : u = d := (trackSweep_step_iff P w c u op hc hop hs).mp hu
    subst u
    exact ⟨z, r, hz, hm⟩
  · intro u hu
    have he : u = z := (track_sweep_entry P w c op hop hc hs u).mp hu
    subst u
    exact ⟨d, r, hd, hm⟩

/-- Both directions of the local simulation. At a blocked boundary
neither direction requires an artificial continuation. -/
theorem track_macro_cases (P : TrackMachine F Λ) (w : List Bool)
    (c : TrackConfig F Λ) (hc : TrackValid w c) :
    (∀ d, P.Step w c d → ∃ z r,
      (trackCompile P).Step w (trackBoundary c) z ∧
        TrackMacro P w c d z r) ∧
    (∀ z : TrackPhysical F Λ, (trackCompile P).Step w (trackBoundary c) z →
      ∃ d r, P.Step w c d ∧ TrackMacro P w c d z r) := by
  cases hop : P.op c.label with
  | halt b =>
      constructor
      · intro d hd
        simp [TrackMachine.Step, hop] at hd
      · intro z hz
        exact (track_halt_terminal P w c b hop z hz).elim
  | choose S =>
      constructor
      · intro d hd
        rw [TrackMachine.Step, hop] at hd
        obtain ⟨l, hl, rfl⟩ := hd
        exact ⟨_, 0, (track_choose_step P w c hc S hop _).mpr ⟨l, hl, rfl⟩,
          track_macro_immediate P w c _⟩
      · intro z hz
        obtain ⟨l, hl, rfl⟩ := (track_choose_step P w c hc S hop z).mp hz
        refine ⟨{ c with label := l }, 0, ?_, track_macro_immediate P w c _⟩
        rw [TrackMachine.Step, hop]
        exact ⟨l, hl, rfl⟩
  | sense next =>
      let d := trackSenseDest w c next
      have hs : ∀ u, P.Step w c u ↔ u = d := by
        intro u
        rw [TrackMachine.Step, hop]
        rfl
      constructor
      · intro u hu
        have he := (hs u).mp hu
        subst u
        exact ⟨trackBoundary d, 0, (track_sense_step P w c next hop _).mpr rfl,
          track_macro_immediate P w c d⟩
      · intro z hz
        have he := (track_sense_step P w c next hop z).mp hz
        subst z
        exact ⟨d, 0, (hs d).mpr rfl, track_macro_immediate P w c d⟩
  | inc t next => exact track_macro_sweep P w c hc _ hop trivial
  | dec t next => exact track_macro_sweep P w c hc _ hop trivial
  | isZero t next => exact track_macro_sweep P w c hc _ hop trivial
  | copy s t next => exact track_macro_sweep P w c hc _ hop trivial
  | extend t next => exact track_macro_sweep P w c hc _ hop trivial

theorem trackChain_next (P : TrackMachine F Λ) (w : List Bool)
    {W r : ℕ} {x y z : TrackPhysical F Λ}
    (h : TrackChain P w W r x z) (hs : (trackCompile P).Step w x y) :
    (r = 0 ∧ x = z) ∨ ∃ s, r = s + 1 ∧ TrackChain P w W s y z := by
  cases h with
  | done _ _ => exact Or.inl ⟨rfl, rfl⟩
  | @more n x u z _ _ he hr =>
      have hy := (he y).mp hs
      subst y
      exact Or.inr ⟨n, rfl, hr⟩

theorem trackChain_boundary (P : TrackMachine F Λ) (w : List Bool)
    {W r : ℕ} {x z : TrackPhysical F Λ}
    (h : TrackChain P w W r x z) (l : Λ) (hl : x.state = .ready l) :
    x = z := by
  cases h with
  | done _ _ => rfl
  | more _ hi _ _ =>
      rw [hl] at hi
      exact hi.elim

/-- The cumulative time budget depends only on the number of numeric
steps. Each numeric step increases width by at most one. -/
def trackBudget : ℕ → ℕ
  | 0 => 4
  | t + 1 => trackBudget t + 4 * (t + 3)

theorem trackBudget_mono {a b : ℕ} (h : a ≤ b) :
    trackBudget a ≤ trackBudget b := by
  induction b with
  | zero =>
      have he : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases he : a = b + 1
      · rw [he]
      · have hab : a ≤ b := by omega
        apply (ih hab).trans
        change trackBudget b ≤ trackBudget b + 4 * (b + 3)
        omega

theorem logspaceRun_zero_inv (M : Machine) (w : List Bool) {z : M.Config}
    (h : M.Run w 0 z) : z = M.initial := by
  cases h
  rfl

theorem logspaceRun_succ_inv (M : Machine) (w : List Bool) {n : ℕ} {z : M.Config}
    (h : M.Run w (n + 1) z) : ∃ x, M.Run w n x ∧ M.Step w x z := by
  cases h with
  | succ hx hs => exact ⟨_, hx, hs⟩

/-- All physical prefixes admit a reachable numeric destination and
a forced suffix to its boundary. This includes boot and partially
written extensions. The time budget charges the entire current
macro, not only its executed part. -/
theorem trackCompile_run_repr (P : TrackMachine F Λ) (w : List Bool)
    {n : ℕ} {z : TrackPhysical F Λ} (h : (trackCompile P).Run w n z) :
    ∃ (t : ℕ) (c : TrackConfig F Λ) (r : ℕ),
      P.Run w t c ∧ TrackChain P w c.width r z (trackBoundary c) ∧
        n + r ≤ trackBudget t := by
  induction n generalizing z with
  | zero =>
      have hz := logspaceRun_zero_inv _ w h
      subst hz
      exact ⟨0, P.initial, 4, .zero, track_boot_chain P w, by decide⟩
  | succ n ih =>
    obtain ⟨x, hx, hs⟩ := logspaceRun_succ_inv _ w h
    · obtain ⟨t, c, r, hc, hchain, ht⟩ := ih hx
      rcases trackChain_next P w hchain hs with ⟨hr, he⟩ | ⟨s, hr, htail⟩
      · subst r
        rw [he] at hs
        obtain ⟨d, s, hd, hm⟩ :=
          (track_macro_cases P w c (track_run_valid P w hc)).2 z hs
        obtain ⟨hb, hnext⟩ := hm
        refine ⟨t + 1, d, s, .succ hc hd, hnext, ?_⟩
        have hw := track_run_width P w hc
        change n + 1 + s ≤ trackBudget t + 4 * (t + 3)
        omega
      · exact ⟨t, c, s, hc, htail, by omega⟩

/-- Conversely, every numeric run lifts to a physical run that
ends at the corresponding boundary. -/
theorem trackCompile_run_lift (P : TrackMachine F Λ) (w : List Bool)
    {t : ℕ} {c : TrackConfig F Λ} (h : P.Run w t c) :
    ∃ n, (trackCompile P).Run w n (trackBoundary c) := by
  induction h with
  | zero =>
      have hzero : (trackCompile P).Run w 0 (trackCompile P).initial := .zero
      exact ⟨4, trackChain_run P w (track_boot_chain P w) hzero⟩
  | @succ t c d hc hs ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨z, r, hz, hm⟩ :=
        (track_macro_cases P w c (track_run_valid P w hc)).1 d hs
      have hstep : (trackCompile P).Run w (n + 1) z := .succ hn hz
      exact ⟨n + 1 + r, trackChain_run P w hm.2 hstep⟩

theorem trackCompile_accepts (P : TrackMachine F Λ) (w : List Bool) :
    (trackCompile P).Accepts w ↔ P.Accepts w := by
  constructor
  · rintro ⟨n, z, hz, _, ha⟩
    change trackPhysicalAccept P z.state = true at ha
    obtain ⟨l, hl, hf⟩ := (track_accept_state P z.state).mp ha
    obtain ⟨t, c, r, hc, hchain, _⟩ := trackCompile_run_repr P w hz
    have he := trackChain_boundary P w hchain l hl
    rw [he] at hl
    change TrackPhase.ready c.label = TrackPhase.ready l at hl
    have hlabel : c.label = l := TrackPhase.ready.inj hl
    exact ⟨t, c, hc, by rw [hlabel]; exact hf⟩
  · rintro ⟨t, c, hc, hf⟩
    obtain ⟨n, hn⟩ := trackCompile_run_lift P w hc
    refine ⟨n, trackBoundary c, hn, track_halt_terminal P w c true hf, ?_⟩
    change trackPhysicalAccept P (.ready c.label) = true
    simp only [trackPhysicalAccept, hf]

theorem trackCompile_halts (P : TrackMachine F Λ) (w : List Bool)
    (h : P.HaltsOn w) : (trackCompile P).HaltsOn w := by
  obtain ⟨H, hH⟩ := h
  refine ⟨trackBudget H, ?_⟩
  intro n z hz
  obtain ⟨t, c, r, hc, _, ht⟩ := trackCompile_run_repr P w hz
  have hle := hH t c hc
  exact (show n ≤ trackBudget t by omega).trans (trackBudget_mono hle)

theorem trackCompile_space (P : TrackMachine F Λ) (w : List Bool) (W : ℕ)
    (h : P.WidthBound w W) : (trackCompile P).UsesSpace w (W + 2) := by
  intro n z hz
  obtain ⟨t, c, r, hc, hchain, _⟩ := trackCompile_run_repr P w hz
  have hs := trackChain_space P w c.width r z (trackBoundary c) hchain
  have hw := h t c hc
  omega

/-- Holzer, Theorem 6: the numeric track interpreter preserves
acceptance, all-branch halting and the exact width-plus-two bound. -/
theorem trackCompile_holds : TrackCompileStatement := by
  intro F Λ _ _ _ P
  exact ⟨trackCompile P, trackCompile_det P, trackCompile_accepts P,
    trackCompile_halts P, trackCompile_space P⟩


end Agafonov.Holzer.Logspace
