/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BranchingProgramProof

/-!
# Local routing for the converse of Lemma 12

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Lemma 12.
A length-indexed schedule can test a complete address without
destroying the stored positions: a reflected walk to the left
marker is reversed after its central test. No numerical head
position is an input to an instruction.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Positions of the heads of a branching program on a marked tape. -/
abbrev BpPositions (k n : ℕ) := Fin k → Fin (n + 2)
/-- Branching-program control state and head positions. -/
abbrev BpConfiguration (σ : Type) (k n : ℕ) := σ × BpPositions k n
/-- One move direction per head. -/
abbrev BpMotion (k : ℕ) := Fin k → HolzerDir
/-- Allowed next control states and motions for each state and tape view. -/
abbrev BpTable (σ : Type) (k : ℕ) :=
  σ → HolzerView Bool k → List (σ × BpMotion k)

/-- Motion leaving every input head in place. -/
def bpStay (k : ℕ) : BpMotion k := fun _ => .stay

/-- View a deterministic instruction as a singleton transition table. -/
def bpSingle {σ : Type} {k : ℕ}
    (f : σ → HolzerView Bool k → σ × BpMotion k) : BpTable σ k :=
  fun s v => [f s v]

/-- A table for which each control state and observation has at most one action. -/
def BpFunctional {σ : Type} {k : ℕ} (δ : BpTable σ k) : Prop :=
  ∀ s v a b, a ∈ δ s v → b ∈ δ s v → a = b

/-- Relation for a single transition of a branching-program table. -/
def BpStep {σ : Type} {k : ℕ} (w : List Bool) (δ : BpTable σ k)
    (c d : BpConfiguration σ k w.length) : Prop :=
  ∃ m : BpMotion k,
    (d.1, m) ∈ δ c.1 (fun i => HolzerRead w (c.2 i)) ∧
    ∀ i, ((d.2 i).val : ℤ) = ((c.2 i).val : ℤ) + HolzerOffset (m i)

/-- Execute the successive transition tables in a finite program. -/
def BpExec {σ : Type} {k : ℕ} (w : List Bool) :
    List (BpTable σ k) →
      BpConfiguration σ k w.length → BpConfiguration σ k w.length → Prop
  | [], c, d => d = c
  | δ :: P, c, d => ∃ r, BpStep w δ c r ∧ BpExec w P r d

theorem bpSingle_functional {σ : Type} {k : ℕ}
    (f : σ → HolzerView Bool k → σ × BpMotion k) :
    BpFunctional (bpSingle f) := by
  intro s v a b ha hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

theorem bpStep_single {σ : Type} {k : ℕ} (w : List Bool)
    (f : σ → HolzerView Bool k → σ × BpMotion k)
    (c d : BpConfiguration σ k w.length)
    (hs : d.1 = (f c.1 (fun i => HolzerRead w (c.2 i))).1)
    (hm : ∀ i, ((d.2 i).val : ℤ) = ((c.2 i).val : ℤ) +
      HolzerOffset ((f c.1 (fun j => HolzerRead w (c.2 j))).2 i)) :
    BpStep w (bpSingle f) c d := by
  refine ⟨(f c.1 (fun j => HolzerRead w (c.2 j))).2, ?_, hm⟩
  change (d.1, (f c.1 (fun j => HolzerRead w (c.2 j))).2) ∈
    [f c.1 (fun j => HolzerRead w (c.2 j))]
  exact List.mem_singleton.mpr (Prod.ext hs rfl)

theorem bpStep_unique {σ : Type} {k : ℕ} (w : List Bool)
    {δ : BpTable σ k} (h : BpFunctional δ)
    {c d e : BpConfiguration σ k w.length}
    (hd : BpStep w δ c d) (he : BpStep w δ c e) : d = e := by
  obtain ⟨m, hm, hp⟩ := hd
  obtain ⟨l, hl, hq⟩ := he
  have hab := h _ _ _ _ hm hl
  have hst : d.1 = e.1 := congrArg (fun a : σ × BpMotion k => a.1) hab
  have hml : m = l := congrArg (fun a : σ × BpMotion k => a.2) hab
  subst l
  apply Prod.ext
  · exact hst
  · funext i
    apply Fin.ext
    have hp' := hp i
    have hq' := hq i
    omega

theorem bpExec_single {σ : Type} {k : ℕ} (w : List Bool)
    (δ : BpTable σ k) (c d : BpConfiguration σ k w.length) :
    BpExec w [δ] c d ↔ BpStep w δ c d := by
  constructor
  · rintro ⟨e, he, hde⟩
    change d = e at hde
    subst d
    exact he
  · intro h
    exact ⟨d, h, rfl⟩

theorem bpExec_append {σ : Type} {k : ℕ} (w : List Bool)
    (P Q : List (BpTable σ k)) (c d : BpConfiguration σ k w.length) :
    BpExec w (P ++ Q) c d ↔
      ∃ r, BpExec w P c r ∧ BpExec w Q r d := by
  induction P generalizing c with
  | nil =>
      constructor
      · intro h
        exact ⟨c, rfl, h⟩
      · rintro ⟨r, hr, hd⟩
        change r = c at hr
        subst r
        exact hd
  | cons δ P ih =>
      constructor
      · rintro ⟨s, hs, htail⟩
        obtain ⟨r, hr, hd⟩ := (ih s).mp htail
        exact ⟨r, ⟨s, hs, hr⟩, hd⟩
      · rintro ⟨r, ⟨s, hs, hr⟩, hd⟩
        exact ⟨s, hs, (ih s).mpr ⟨r, hr, hd⟩⟩

theorem bpExec_unique {σ : Type} {k : ℕ} (w : List Bool)
    (P : List (BpTable σ k))
    (h : ∀ δ ∈ P, BpFunctional δ)
    {c d e : BpConfiguration σ k w.length}
    (hd : BpExec w P c d) (he : BpExec w P c e) : d = e := by
  induction P generalizing c d e with
  | nil =>
      change d = c at hd
      change e = c at he
      exact hd.trans he.symm
  | cons δ P ih =>
      obtain ⟨r, hr, hd'⟩ := hd
      obtain ⟨s, hs, he'⟩ := he
      have hrs := bpStep_unique w (h δ (List.mem_cons_self)) hr hs
      subst s
      exact ih (fun η hη => h η (List.mem_cons_of_mem _ hη)) hd' he'

theorem bpExec_range {σ : Type} {k : ℕ} (w : List Bool)
    (f : ℕ → BpTable σ k) (c : ℕ → BpConfiguration σ k w.length)
    (N : ℕ) (h : ∀ t < N, BpStep w (f t) (c t) (c (t + 1))) :
    BpExec w ((List.range N).map f) (c 0) (c N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.map_append]
      exact (bpExec_append w _ _ _ _).mpr
        ⟨c N, ih (fun t ht => h t (by omega)),
          (bpExec_single w _ _ _).mpr (h N (by omega))⟩

theorem bpExec_range_reverse {σ : Type} {k : ℕ} (w : List Bool)
    (f : ℕ → BpTable σ k) (c : ℕ → BpConfiguration σ k w.length)
    (N : ℕ) (h : ∀ t < N, BpStep w (f t) (c (t + 1)) (c t)) :
    BpExec w ((List.range N).reverse.map f) (c N) (c 0) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.reverse_append, List.map_append]
      exact (bpExec_append w _ _ _ _).mpr
        ⟨c N, (bpExec_single w _ _ _).mpr (h N (by omega)),
          ih (fun t ht => h t (by omega))⟩

/-- The address is bounded by exactly the available configuration slots
(Lemma 12), without using any additional head. -/
theorem bp_address_embedding (k C n b : ℕ)
    (h : b ≤ C * (n + 2) ^ k) :
    Nonempty (Fin b ↪ ProgramSlot k C n) := by
  have hcard : b ≤ Fintype.card (ProgramSlot k C n) := by
    rw [programSlot_card]
    exact h
  let lift : Fin b → Fin (Fintype.card (ProgramSlot k C n)) :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcard⟩
  refine ⟨⟨fun i => (programSlotCode k C n).symm (lift i), ?_⟩⟩
  intro i j hij
  have he : lift i = lift j := (programSlotCode k C n).symm.injective hij
  apply Fin.ext
  exact congrArg (fun x : Fin (Fintype.card (ProgramSlot k C n)) => x.val) he

theorem bp_read_left (w : List Bool) (p : Fin (w.length + 2)) :
    HolzerRead w p = .left ↔ p.val = 0 := by
  by_cases hl : p.val = 0
  · simp [HolzerRead, hl]
  · by_cases hr : p.val = w.length + 1
    · simp [HolzerRead, hr]
    · simp [HolzerRead, hl, hr]

theorem bp_read_right (w : List Bool) (p : Fin (w.length + 2)) :
    HolzerRead w p = .right ↔ p.val = w.length + 1 := by
  by_cases hl : p.val = 0
  · simp [HolzerRead, hl]
  · by_cases hr : p.val = w.length + 1
    · simp [HolzerRead, hr]
    · simp [HolzerRead, hl, hr]

/-- Signed bounded displacement implies the marker legality condition. -/
theorem bp_motion_legal {k : ℕ} (w : List Bool)
    (p q : BpPositions k w.length) (m : BpMotion k)
    (h : ∀ i, ((q i).val : ℤ) = ((p i).val : ℤ) + HolzerOffset (m i)) :
    HolzerLegal (fun i => HolzerRead w (p i)) m := by
  intro i
  constructor
  · intro hl hm
    have hz := (bp_read_left w (p i)).mp hl
    have hd := h i
    rw [hm, HolzerOffset] at hd
    omega
  · intro hr hm
    have hz := (bp_read_right w (p i)).mp hr
    have hq := (q i).isLt
    have hd := h i
    rw [hm, HolzerOffset] at hd
    omega

/-- Numbering of a finite branching-program control type. -/
noncomputable def bpCode (σ : Type) [Fintype σ] :
    σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ

/-- Encode a branching-program configuration as a multihead machine configuration. -/
noncomputable def bpConfig {σ : Type} [Fintype σ] {k n : ℕ}
    (c : BpConfiguration σ k n) : HolzerConfig k (Fintype.card σ) n :=
  ⟨bpCode σ c.1, c.2⟩

/-- Encode a branching-program transition table as a multihead instruction. -/
noncomputable def bpInstruction {σ : Type} [Fintype σ] {k : ℕ}
    (δ : BpTable σ k) : HolzerInstruction Bool k (Fintype.card σ) := by
  classical
  exact fun s v => ((δ ((bpCode σ).symm s) v).map
    (fun a => (bpCode σ a.1, a.2))).toFinset

theorem bpInstruction_mem {σ : Type} [Fintype σ] {k : ℕ}
    (δ : BpTable σ k) (s : σ) (v : HolzerView Bool k)
    (a : σ × BpMotion k) :
    (bpCode σ a.1, a.2) ∈ bpInstruction δ (bpCode σ s) v ↔ a ∈ δ s v := by
  classical
  unfold bpInstruction
  rw [(bpCode σ).symm_apply_apply]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    have hstate := (bpCode σ).injective (congrArg Prod.fst he)
    have hmove := congrArg Prod.snd he
    have hab : b = a := Prod.ext hstate hmove
    exact hab ▸ hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem bpInstruction_det {σ : Type} [Fintype σ] {k : ℕ}
    (δ : BpTable σ k) (h : BpFunctional δ) :
    HolzerDeterministic (bpInstruction δ) := by
  intro s v a b ha hb
  let r := (bpCode σ).symm s
  let u : σ × BpMotion k := ((bpCode σ).symm a.1, a.2)
  let z : σ × BpMotion k := ((bpCode σ).symm b.1, b.2)
  have hs : bpCode σ r = s := (bpCode σ).apply_symm_apply _
  have hu : (bpCode σ u.1, u.2) = a :=
    Prod.ext ((bpCode σ).apply_symm_apply _) rfl
  have hz : (bpCode σ z.1, z.2) = b :=
    Prod.ext ((bpCode σ).apply_symm_apply _) rfl
  have hm : u ∈ δ r v := (bpInstruction_mem δ r v u).mp
    (by rw [hs, hu]; exact ha.1)
  have hn : z ∈ δ r v := (bpInstruction_mem δ r v z).mp
    (by rw [hs, hz]; exact hb.1)
  have he := h r v u z hm hn
  exact hu.symm.trans ((congrArg (fun p : σ × BpMotion k =>
    (bpCode σ p.1, p.2)) he).trans hz)

theorem bpStep_instruction {σ : Type} [Fintype σ] {k : ℕ}
    (w : List Bool) (δ : BpTable σ k)
    (c d : BpConfiguration σ k w.length) :
    BpStep w δ c d ↔
      ∃ a, HolzerLocalStep (bpInstruction δ) w (bpConfig c) a (bpConfig d) := by
  constructor
  · rintro ⟨m, hm, hp⟩
    refine ⟨(bpCode σ d.1, m), ⟨?_, bp_motion_legal w c.2 d.2 m hp⟩, rfl, ?_⟩
    · exact (bpInstruction_mem δ c.1 _ (d.1,m)).mpr hm
    · intro i
      exact hp i
  · rintro ⟨a, ha, hs, hp⟩
    refine ⟨a.2, ?_, fun i => hp i⟩
    change bpCode σ d.1 = a.1 at hs
    apply (bpInstruction_mem δ c.1 _ (d.1,a.2)).mp
    rw [hs]
    exact ha.1

/-! A folded walk has a one-bit reflected-direction register per head.
The register is cleared again by the inverse walk. -/

/-- Program control together with a flag for each probing head. -/
abbrev BpProbeState (σ : Type) (k : ℕ) := σ × (Fin k → Bool)

/-- All flags clear at the start of a probe. -/
def bpClear (k : ℕ) : Fin k → Bool := fun _ => false

/-- Position of a head after the specified number of folding steps. -/
def bpFoldCell {n : ℕ} (p a : Fin (n + 2)) (t : ℕ) : Fin (n+2) :=
  ⟨if min t a.val ≤ p.val then p.val - min t a.val
    else min t a.val - p.val - 1, by
      have hp := p.isLt
      have ha := a.isLt
      have hm := Nat.min_le_right t a.val
      split <;> omega⟩

/-- Whether the head has advanced during the folded scan. -/
def bpFoldFlag {n : ℕ} (p a : Fin (n + 2)) (t : ℕ) : Bool :=
  decide (p.val < min t a.val)

/-- One step of the forward folding scan. -/
def bpAdvance (t a : ℕ) (b : Bool) (v : HolzerTapeSym Bool) :
    Bool × HolzerDir :=
  if t < a then
    if b then (true, .right)
    else if v = .left then (true, .stay) else (false, .left)
  else (b, .stay)

/-- One step of the backward restoration scan. -/
def bpRetreat (t a : ℕ) (b : Bool) (v : HolzerTapeSym Bool) :
    Bool × HolzerDir :=
  if t < a then
    if b then
      if v = .left then (false, .stay) else (true, .left)
    else (false, .right)
  else (b, .stay)

/-- The two local instructions follow and reverse the same folded
coordinate path. The arithmetic includes the stationary reflection at zero. -/
theorem bp_fold_coordinate (w : List Bool)
    (p a : Fin (w.length + 2)) (t : ℕ) :
    (bpAdvance t a.val (bpFoldFlag p a t) (HolzerRead w (bpFoldCell p a t))).1 =
        bpFoldFlag p a (t+1) ∧
    ((bpFoldCell p a (t+1)).val : ℤ) = ((bpFoldCell p a t).val : ℤ) +
        HolzerOffset (bpAdvance t a.val (bpFoldFlag p a t)
          (HolzerRead w (bpFoldCell p a t))).2 ∧
    (bpRetreat t a.val (bpFoldFlag p a (t+1))
        (HolzerRead w (bpFoldCell p a (t+1)))).1 = bpFoldFlag p a t ∧
    ((bpFoldCell p a t).val : ℤ) = ((bpFoldCell p a (t+1)).val : ℤ) +
        HolzerOffset (bpRetreat t a.val (bpFoldFlag p a (t+1))
          (HolzerRead w (bpFoldCell p a (t+1)))).2 := by
  by_cases h : t < a.val
  · have hm : min t a.val = t := Nat.min_eq_left h.le
    have hms : min (t+1) a.val = t+1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
    have hc : (bpFoldCell p a t).val =
        (if t ≤ p.val then p.val-t else t-p.val-1) := by
      change (if min t a.val ≤ p.val then p.val-min t a.val
        else min t a.val-p.val-1) = _
      rw [hm]
    have hcs : (bpFoldCell p a (t+1)).val =
        (if t+1 ≤ p.val then p.val-(t+1) else t+1-p.val-1) := by
      change (if min (t+1) a.val ≤ p.val then p.val-min (t+1) a.val
        else min (t+1) a.val-p.val-1) = _
      rw [hms]
    by_cases hlt : t < p.val
    · have hle : t+1 ≤ p.val := Nat.succ_le_of_lt hlt
      have hf : bpFoldFlag p a t = false := by
        simp [bpFoldFlag, hm, show ¬ p.val < t by omega]
      have hfs : bpFoldFlag p a (t+1) = false := by
        simp [bpFoldFlag, hms, show ¬ p.val < t+1 by omega]
      rw [ite_eq_left hlt.le] at hc
      rw [ite_eq_left hle] at hcs
      have hr : HolzerRead w (bpFoldCell p a t) ≠ .left := by
        intro hz
        have hz' := (bp_read_left w _).mp hz
        rw [hc] at hz'
        omega
      rw [hf, hfs, hc, hcs]
      simp [bpAdvance, bpRetreat, h, hr, HolzerOffset]
      omega
    · by_cases he : t = p.val
      · have hf : bpFoldFlag p a t = false := by
          simp [bpFoldFlag, hm, show ¬ p.val < t by omega]
        have hfs : bpFoldFlag p a (t+1) = true := by
          simp [bpFoldFlag, hms, show p.val < t+1 by omega]
        have hc' : (bpFoldCell p a t).val = 0 := by
          rw [hc, ite_eq_left (by omega : t ≤ p.val)]
          omega
        have hcs' : (bpFoldCell p a (t+1)).val = 0 := by
          rw [hcs, ite_eq_right (by omega : ¬ t+1 ≤ p.val)]
          omega
        have hr := (bp_read_left w (bpFoldCell p a t)).mpr hc'
        have hrs := (bp_read_left w (bpFoldCell p a (t+1))).mpr hcs'
        rw [hf, hfs, hc', hcs']
        simp [bpAdvance, bpRetreat, h, hr, hrs, HolzerOffset]
      · have hp : p.val < t := by omega
        have hf : bpFoldFlag p a t = true := by simp [bpFoldFlag, hm, hp]
        have hfs : bpFoldFlag p a (t+1) = true := by
          simp [bpFoldFlag, hms, show p.val < t+1 by omega]
        rw [ite_eq_right (by omega : ¬ t ≤ p.val)] at hc
        rw [ite_eq_right (by omega : ¬ t+1 ≤ p.val)] at hcs
        have hr : HolzerRead w (bpFoldCell p a (t+1)) ≠ .left := by
          intro hz
          have hz' := (bp_read_left w _).mp hz
          rw [hcs] at hz'
          omega
        rw [hf, hfs, hc, hcs]
        simp [bpAdvance, bpRetreat, h, hr, HolzerOffset]
        omega
  · have hm : min t a.val = a.val := Nat.min_eq_right (by omega)
    have hms : min (t+1) a.val = a.val := Nat.min_eq_right (by omega)
    have hc : bpFoldCell p a (t+1) = bpFoldCell p a t := by
      apply Fin.ext
      simp [bpFoldCell, hm, hms]
    have hf : bpFoldFlag p a (t+1) = bpFoldFlag p a t := by
      simp [bpFoldFlag, hm, hms]
    rw [hc, hf]
    simp [bpAdvance, bpRetreat, h, HolzerOffset]

/-- Folded positions and flags of all heads at the same time index. -/
def bpFoldAt {σ : Type} {k n : ℕ} (s : σ) (p a : BpPositions k n)
    (t : ℕ) : BpConfiguration (BpProbeState σ k) k n :=
  ((s, fun i => bpFoldFlag (p i) (a i) t), fun i => bpFoldCell (p i) (a i) t)

theorem bpFoldAt_zero {σ : Type} {k n : ℕ} (s : σ)
    (p a : BpPositions k n) : bpFoldAt s p a 0 = ((s, bpClear k),p) := by
  apply Prod.ext
  · apply Prod.ext rfl
    funext i
    change bpFoldFlag (p i) (a i) 0 = false
    simp [bpFoldFlag]
  · funext i
    apply Fin.ext
    simp [bpFoldAt, bpFoldCell]

/-- Transition table advancing the folding scan for one step. -/
def bpFoldTable {σ : Type} {k n : ℕ} (a : BpPositions k n) (t : ℕ) :
    BpTable (BpProbeState σ k) k :=
  bpSingle (fun s v =>
    ((s.1, fun i => (bpAdvance t (a i).val (s.2 i) (v i)).1),
      fun i => (bpAdvance t (a i).val (s.2 i) (v i)).2))

/-- Transition table restoring head positions for one step. -/
def bpUnfoldTable {σ : Type} {k n : ℕ} (a : BpPositions k n) (t : ℕ) :
    BpTable (BpProbeState σ k) k :=
  bpSingle (fun s v =>
    ((s.1, fun i => (bpRetreat t (a i).val (s.2 i) (v i)).1),
      fun i => (bpRetreat t (a i).val (s.2 i) (v i)).2))

theorem bpFold_step {σ : Type} {k : ℕ} (w : List Bool) (s : σ)
    (p a : BpPositions k w.length) (t : ℕ) :
    BpStep w (bpFoldTable a t) (bpFoldAt s p a t) (bpFoldAt s p a (t+1)) := by
  apply bpStep_single
  · apply Prod.ext
    · rfl
    · funext i
      exact (bp_fold_coordinate w (p i) (a i) t).1.symm
  · intro i
    exact (bp_fold_coordinate w (p i) (a i) t).2.1

theorem bpUnfold_step {σ : Type} {k : ℕ} (w : List Bool) (s : σ)
    (p a : BpPositions k w.length) (t : ℕ) :
    BpStep w (bpUnfoldTable a t) (bpFoldAt s p a (t+1)) (bpFoldAt s p a t) := by
  apply bpStep_single
  · apply Prod.ext
    · rfl
    · funext i
      exact (bp_fold_coordinate w (p i) (a i) t).2.2.1.symm
  · intro i
    exact (bp_fold_coordinate w (p i) (a i) t).2.2.2

theorem bp_fold_match (w : List Bool) {k : ℕ}
    (p a : BpPositions k w.length) :
    (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
      HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left) ↔ p = a := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    have ha := (a i).isLt
    have hmin : min (w.length+1) (a i).val = (a i).val :=
      Nat.min_eq_right (by omega)
    obtain ⟨hf, hz⟩ := h i
    have hp : (a i).val ≤ (p i).val := by
      simpa [bpFoldFlag, hmin] using hf
    have hcell := (bp_read_left w _).mp hz
    change (if min (w.length+1) (a i).val ≤ (p i).val then
      (p i).val - min (w.length+1) (a i).val
      else min (w.length+1) (a i).val - (p i).val - 1) = 0 at hcell
    rw [hmin, ite_eq_left hp] at hcell
    omega
  · rintro rfl i
    have ha := (p i).isLt
    have hmin : min (w.length+1) (p i).val = (p i).val :=
      Nat.min_eq_right (by omega)
    simp [bpFoldFlag, bpFoldCell, bp_read_left, hmin]

/-- Read the probed bit into control at the middle of the scan. -/
noncomputable def bpProbeMiddle {σ : Type} {k : ℕ}
    (f : σ → Bool → σ) : BpTable (BpProbeState σ k) k := by
  classical
  exact bpSingle (fun s v =>
    ((f s.1 (decide (∀ i, s.2 i = false ∧ v i = .left)), s.2), bpStay k))

/-- Program that probes an input bit and restores the head positions. -/
noncomputable def bpProbe {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    List (BpTable (BpProbeState σ k) k) :=
  (((List.range (n+1)).map (bpFoldTable a)) ++ [bpProbeMiddle f]) ++
    ((List.range (n+1)).reverse.map (bpUnfoldTable a))

theorem bpProbe_length {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    (bpProbe a f).length = 2*(n+1)+1 := by
  simp [bpProbe]
  omega

theorem bpProbe_functional {σ : Type} {k n : ℕ}
    (a : BpPositions k n) (f : σ → Bool → σ) :
    ∀ δ ∈ bpProbe a f, BpFunctional δ := by
  intro δ h
  simp only [bpProbe, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (⟨t, _, rfl⟩ | rfl) | ⟨t, _, rfl⟩
  · exact bpSingle_functional _
  · unfold bpProbeMiddle
    exact bpSingle_functional _
  · exact bpSingle_functional _

/-- Exact non-destructive coordinate test, using only local tape symbols
and a fixed finite flag vector. The test is available to arbitrary
finite control, and all heads return to their original positions. -/
theorem bpProbe_correct {σ : Type} {k : ℕ} (w : List Bool)
    (a p : BpPositions k w.length) (f : σ → Bool → σ) (s : σ)
    (d : BpConfiguration (BpProbeState σ k) k w.length) :
    BpExec w (bpProbe a f) ((s, bpClear k),p) d ↔
      d = ((f s (by classical exact decide (p = a)), bpClear k), p) := by
  classical
  let N := w.length+1
  let z := f s (decide (p = a))
  have hf := bpExec_range w (bpFoldTable a) (bpFoldAt s p a) N
    (fun t _ => bpFold_step w s p a t)
  have hb := bpExec_range_reverse w (bpUnfoldTable a) (bpFoldAt z p a) N
    (fun t _ => bpUnfold_step w z p a t)
  rw [bpFoldAt_zero] at hf hb
  have htest :
      (decide (∀ i, bpFoldFlag (p i) (a i) N = false ∧
        HolzerRead w (bpFoldCell (p i) (a i) N) = .left)) =
        decide (p = a) := by
    change (decide (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
      HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left)) = decide (p = a)
    by_cases h : p = a
    · have hm := (bp_fold_match w p a).mpr h
      exact (decide_eq_true hm).trans (decide_eq_true h).symm
    · have hm : ¬ (∀ i, bpFoldFlag (p i) (a i) (w.length+1) = false ∧
          HolzerRead w (bpFoldCell (p i) (a i) (w.length+1)) = .left) :=
        fun he => h ((bp_fold_match w p a).mp he)
      exact (decide_eq_false hm).trans (decide_eq_false h).symm
  have hm : BpStep w (bpProbeMiddle f) (bpFoldAt s p a N) (bpFoldAt z p a N) := by
    unfold bpProbeMiddle
    apply bpStep_single
    · apply Prod.ext
      · change z = f s (decide (∀ i, bpFoldFlag (p i) (a i) N = false ∧
          HolzerRead w (bpFoldCell (p i) (a i) N) = .left))
        rw [htest]
      · rfl
    · intro i
      change ((bpFoldCell (p i) (a i) N).val : ℤ) =
        ((bpFoldCell (p i) (a i) N).val : ℤ) + 0
      exact (add_zero _).symm
  have hex : BpExec w (bpProbe a f) ((s,bpClear k),p) ((z,bpClear k),p) := by
    unfold bpProbe
    apply (bpExec_append w _ _ _ _).mpr
    refine ⟨bpFoldAt z p a N, ?_, hb⟩
    exact (bpExec_append w _ _ _ _).mpr
      ⟨bpFoldAt s p a N, hf, (bpExec_single w _ _ _).mpr hm⟩
  constructor
  · intro hd
    exact bpExec_unique w _ (bpProbe_functional a f) hd hex
  · intro hd
    change d = ((z,bpClear k),p) at hd
    subst d
    exact hex

end Agafonov.Holzer
