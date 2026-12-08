/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LemmaTwelveRouting

/-!
# Scheduled walks and nonuniform execution
Holzer (2002), Lemma 12. Walks between prescribed addresses use
simultaneous unit moves and preserve the finite-control state.
The compiled list semantics is exactly completed Nu execution.
-/

@[expose] public section



namespace Agafonov.Holzer

theorem bpExec_prefix_eq {σ : Type} {k : ℕ} (w : List Bool)
    (P Q : List (BpTable σ k)) (c e d : BpConfiguration σ k w.length)
    (h : ∀ r, BpExec w P c r ↔ r = e) :
    BpExec w (P ++ Q) c d ↔ BpExec w Q e d := by
  rw [bpExec_append]
  constructor
  · rintro ⟨r, hr, hd⟩
    have he := (h r).mp hr
    subst r
    exact hd
  · intro hd
    exact ⟨e, (h e).mpr rfl, hd⟩

/-- Change control without moving any input head. -/
def bpStationary {σ : Type} {k : ℕ}
    (f : σ → HolzerView Bool k → List σ) : BpTable σ k :=
  fun s v => (f s v).map (fun r => (r,bpStay k))

theorem bpStationary_functional {σ : Type} {k : ℕ}
    (f : σ → HolzerView Bool k → List σ)
    (h : ∀ s v a b, a ∈ f s v → b ∈ f s v → a = b) :
    BpFunctional (bpStationary f) := by
  intro s v a b ha hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
  rw [h s v u z hu hz]

theorem bpStationary_step {σ : Type} {k : ℕ} (w : List Bool)
    (f : σ → HolzerView Bool k → List σ)
    (c d : BpConfiguration σ k w.length) :
    BpStep w (bpStationary f) c d ↔
      d.1 ∈ f c.1 (fun i => HolzerRead w (c.2 i)) ∧ d.2 = c.2 := by
  constructor
  · rintro ⟨m, hm, hp⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    have hs : r = d.1 := congrArg Prod.fst he
    have hmove : bpStay k = m := congrArg Prod.snd he
    subst r
    subst m
    refine ⟨hr, ?_⟩
    funext i
    apply Fin.ext
    have hi := hp i
    simp [bpStay, HolzerOffset] at hi
    omega
  · rintro ⟨hs, hp⟩
    refine ⟨bpStay k, List.mem_map.mpr ⟨d.1, hs, rfl⟩, ?_⟩
    intro i
    rw [hp]
    simp [bpStay, HolzerOffset]

/-- Deterministic control update leaving the input heads in place. -/
def bpUpdate {σ : Type} {k : ℕ} (f : σ → σ) : BpTable σ k :=
  bpStationary (fun s _ => [f s])

theorem bpUpdate_functional {σ : Type} {k : ℕ} (f : σ → σ) :
    BpFunctional (bpUpdate (k := k) f) := by
  apply bpStationary_functional
  intro _ _ a b ha hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

theorem bpUpdate_correct {σ : Type} {k : ℕ} (w : List Bool)
    (f : σ → σ) (c d : BpConfiguration σ k w.length) :
    BpExec w [bpUpdate f] c d ↔ d = (f c.1,c.2) := by
  rw [bpExec_single, bpUpdate, bpStationary_step]
  constructor
  · rintro ⟨hs, hp⟩
    exact Prod.ext (List.mem_singleton.mp hs) hp
  · rintro rfl
    exact ⟨List.mem_singleton.mpr rfl, rfl⟩

/-- Position after moving toward a target for at most the allotted steps. -/
def bpTravelCell {n : ℕ} (p q : Fin (n + 2)) (t : ℕ) : Fin (n+2) :=
  ⟨if p.val ≤ q.val then p.val + min t (q.val-p.val)
    else p.val - min t (p.val-q.val), by
      have hp := p.isLt
      have hq := q.isLt
      have hm := Nat.min_le_right t (q.val-p.val)
      split <;> omega⟩

/-- Direction of travel at one time index on a walk to a target. -/
def bpTravelDir (p q t : ℕ) : HolzerDir :=
  if p ≤ q then
    if t < q-p then .right else .stay
  else if t < p-q then .left else .stay

theorem bpTravel_zero {n : ℕ} (p q : Fin (n + 2)) :
    bpTravelCell p q 0 = p := by
  apply Fin.ext
  by_cases h : p.val ≤ q.val <;> simp [bpTravelCell, h]

theorem bpTravel_end {n : ℕ} (p q : Fin (n + 2)) :
    bpTravelCell p q (n+1) = q := by
  apply Fin.ext
  have hp := p.isLt
  have hq := q.isLt
  by_cases h : p.val ≤ q.val
  · have hm : min (n+1) (q.val-p.val) = q.val-p.val := Nat.min_eq_right (by omega)
    simp [bpTravelCell, *]
  · have hm : min (n+1) (p.val-q.val) = p.val-q.val := Nat.min_eq_right (by omega)
    simp [bpTravelCell, *]
    omega

theorem bpTravel_step {n : ℕ} (p q : Fin (n + 2)) (t : ℕ) :
    ((bpTravelCell p q (t+1)).val : ℤ) = ((bpTravelCell p q t).val : ℤ) +
      HolzerOffset (bpTravelDir p.val q.val t) := by
  by_cases h : p.val ≤ q.val
  · by_cases hlt : t < q.val-p.val
    · have hm : min t (q.val-p.val) = t := Nat.min_eq_left hlt.le
      have hms : min (t+1) (q.val-p.val) = t+1 := Nat.min_eq_left (by omega)
      simp [bpTravelCell, bpTravelDir, HolzerOffset, *]
      omega
    · have hm : min t (q.val-p.val) = q.val-p.val := Nat.min_eq_right (by omega)
      have hms : min (t+1) (q.val-p.val) = q.val-p.val := Nat.min_eq_right (by omega)
      simp [bpTravelCell, bpTravelDir, HolzerOffset, *]
  · by_cases hlt : t < p.val-q.val
    · have hm : min t (p.val-q.val) = t := Nat.min_eq_left hlt.le
      have hms : min (t+1) (p.val-q.val) = t+1 := Nat.min_eq_left (by omega)
      simp [bpTravelCell, bpTravelDir, HolzerOffset, *]
      omega
    · have hm : min t (p.val-q.val) = p.val-q.val := Nat.min_eq_right (by omega)
      have hms : min (t+1) (p.val-q.val) = p.val-q.val := Nat.min_eq_right (by omega)
      simp [bpTravelCell, bpTravelDir, HolzerOffset, *]

/-- One transition table of a synchronized walk of the input heads. -/
def bpWalkTable {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) (t : ℕ) :
    BpTable σ k :=
  bpSingle (fun s _ => (s, fun i => match f s with
    | none => .stay
    | some (p,q) => bpTravelDir (p i).val (q i).val t))

/-- Finite program for routing heads between prescribed positions. -/
def bpWalk {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    List (BpTable σ k) :=
  (List.range (n+1)).map (bpWalkTable f)

theorem bpWalk_length {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    (bpWalk f).length = n+1 := by simp [bpWalk]

theorem bpWalk_functional {σ : Type} {k n : ℕ}
    (f : σ → Option (BpPositions k n × BpPositions k n)) :
    ∀ δ ∈ bpWalk f, BpFunctional δ := by
  intro δ h
  change δ ∈ (List.range (n+1)).map (bpWalkTable f) at h
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  exact bpSingle_functional _

theorem bpWalk_none {σ : Type} {k : ℕ} (w : List Bool)
    (f : σ → Option (BpPositions k w.length × BpPositions k w.length))
    (s : σ) (p : BpPositions k w.length) (h : f s = none)
    (d : BpConfiguration σ k w.length) :
    BpExec w (bpWalk f) (s,p) d ↔ d = (s,p) := by
  have he : BpExec w (bpWalk f) (s,p) (s,p) := by
    unfold bpWalk
    apply bpExec_range w (bpWalkTable f) (fun _ => (s,p))
    intro t _
    apply bpStep_single
    · rfl
    · intro i
      simp [h, HolzerOffset]
  constructor
  · intro hd
    exact bpExec_unique w _ (bpWalk_functional f) hd he
  · rintro rfl
    exact he

/-- Lemma 12: a selected branch moves from a known address to its
prescribed destination, retaining its control state. -/
theorem bpWalk_some {σ : Type} {k : ℕ} (w : List Bool)
    (f : σ → Option (BpPositions k w.length × BpPositions k w.length))
    (s : σ) (p q : BpPositions k w.length) (h : f s = some (p, q))
    (d : BpConfiguration σ k w.length) :
    BpExec w (bpWalk f) (s,p) d ↔ d = (s,q) := by
  let c : ℕ → BpConfiguration σ k w.length :=
    fun t => (s, fun i => bpTravelCell (p i) (q i) t)
  have hs : c 0 = (s,p) := Prod.ext rfl (funext (fun i => bpTravel_zero _ _))
  have ht : c (w.length+1) = (s,q) :=
    Prod.ext rfl (funext (fun i => bpTravel_end _ _))
  have hr := bpExec_range w (bpWalkTable f) c (w.length+1) (by
    intro t _
    apply bpStep_single
    · rfl
    · intro i
      dsimp only [c]
      rw [h]
      exact bpTravel_step (p i) (q i) t)
  rw [hs, ht] at hr
  constructor
  · intro hd
    exact bpExec_unique w _ (bpWalk_functional f) hd hr
  · rintro rfl
    exact hr

theorem bpConfig_injective {σ : Type} [Fintype σ] {k n : ℕ} :
    Function.Injective (bpConfig (σ := σ) (k := k) (n := n)) := by
  intro c d h
  apply Prod.ext
  · apply (bpCode σ).injective
    exact congrArg HolzerConfig.state h
  · exact congrArg HolzerConfig.pos h

theorem bpConfig_surjective {σ : Type} [Fintype σ] {k n : ℕ} :
    Function.Surjective (bpConfig (σ := σ) (k := k) (n := n)) := by
  rintro ⟨s,p⟩
  refine ⟨((bpCode σ).symm s,p), ?_⟩
  simp [bpConfig]

/-- Nonuniform machine obtained by encoding a branching program for each input length. -/
noncomputable def bpMachine {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C * (n + 1) ^ d) :
    HolzerNonuniformMachine Bool k (Fintype.card σ) := by
  classical
  exact {
    start := bpCode σ s
    final := Finset.univ.filter (fun r => F ((bpCode σ).symm r))
    program := fun n => (P n).map bpInstruction
    polynomial := by
      obtain ⟨C,d,hC,hb⟩ := hp
      exact ⟨C,d,hC,fun n => by simpa only [List.length_map] using hb n⟩ }

theorem bpMachine_det {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C * (n + 1) ^ d)
    (hd : ∀ n δ, δ ∈ P n → BpFunctional δ) :
    HolzerNuDeterministic (bpMachine P s F hp) := by
  intro n δ h
  change δ ∈ (P n).map bpInstruction at h
  obtain ⟨η, hη, rfl⟩ := List.mem_map.mp h
  exact bpInstruction_det η (hd n η hη)

/-- Start every input head immediately to the right of the left endmarker. -/
def bpInitialPos (k n : ℕ) : BpPositions k n :=
  fun _ => ⟨1, by omega⟩

private theorem bpMachine_slot {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C * (n + 1) ^ d)
    (w : List Bool) (t : ℕ) (ht : t < (P w.length).length) :
    (HolzerNonuniformExecution (bpMachine P s F hp)).instructionAt w.length t =
      some (bpInstruction ((P w.length)[t])) := by
  change ((P w.length).map bpInstruction)[t]? = _
  rw [List.getElem?_map, getElem?_pos (P w.length) t ht]
  rfl

private theorem bpStep_timed {σ : Type} [Fintype σ] {k : ℕ}
    (E : HolzerExecution Bool k (Fintype.card σ)) (w : List Bool) (t : ℕ)
    (δ : BpTable σ k) (h : E.instructionAt w.length t = some (bpInstruction δ))
    (c d : BpConfiguration σ k w.length) :
    HolzerStep E w t (bpConfig c) (bpConfig d) ↔ BpStep w δ c d := by
  rw [bpStep_instruction]
  constructor
  · rintro ⟨a,η,hη,ha⟩
    have he := Option.some.inj (hη.symm.trans h)
    subst η
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,bpInstruction δ,h,ha⟩

theorem bpMachine_prefix {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C * (n + 1) ^ d)
    (w : List Bool) (t : ℕ) (ht : t ≤ (P w.length).length)
    (d : BpConfiguration σ k w.length) :
    HolzerRun (HolzerNonuniformExecution (bpMachine P s F hp)) w t (bpConfig d) ↔
      BpExec w ((P w.length).take t) (s,bpInitialPos k w.length) d := by
  induction t generalizing d with
  | zero =>
      change bpConfig d = bpConfig (s,bpInitialPos k w.length) ↔
        d = (s,bpInitialPos k w.length)
      exact ⟨fun he => bpConfig_injective (σ := σ) (k := k) (n := w.length) he,
        congrArg bpConfig⟩
  | succ t ih =>
      have hlt : t < (P w.length).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, bpExec_append]
      constructor
      · rintro ⟨r, hr, hs⟩
        obtain ⟨c,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) r
        exact ⟨c,(ih (d := c) (by omega)).mp hr,
          (bpExec_single w _ _ _).mpr
            ((bpStep_timed _ w t _ (bpMachine_slot P s F hp w t hlt) c d).mp hs)⟩
      · rintro ⟨c, hc, hs⟩
        exact ⟨bpConfig c,(ih (d := c) (by omega)).mpr hc,
          (bpStep_timed _ w t _ (bpMachine_slot P s F hp w t hlt) c d).mpr
            ((bpExec_single w _ _ _).mp hs)⟩

/-- Lemma 12: only the completed instruction list determines acceptance. -/
theorem bpMachine_accepts {σ : Type} [Fintype σ] {k : ℕ}
    (P : ℕ → List (BpTable σ k)) (s : σ) (F : σ → Prop)
    (hp : ∃ C d : ℕ, 0 < C ∧ ∀ n, (P n).length ≤ C * (n + 1) ^ d)
    (w : List Bool) :
    HolzerNonuniformAccepts (bpMachine P s F hp) w ↔
      ∃ d, BpExec w (P w.length) (s,bpInitialPos k w.length) d ∧ F d.1 := by
  classical
  have hlen : ((bpMachine P s F hp).program w.length).length = (P w.length).length := by
    change ((P w.length).map bpInstruction).length = _
    simp
  unfold HolzerNonuniformAccepts
  rw [hlen]
  have hprefix (d : BpConfiguration σ k w.length) :=
    bpMachine_prefix P s F hp w (P w.length).length le_rfl d
  have haccept (d : BpConfiguration σ k w.length) :
      (bpConfig d).state ∈ (bpMachine P s F hp).final ↔ F d.1 := by
    change bpCode σ d.1 ∈ Finset.univ.filter
      (fun r => F ((bpCode σ).symm r)) ↔ F d.1
    simp
  constructor
  · rintro ⟨c,hc,hf⟩
    obtain ⟨d,rfl⟩ := bpConfig_surjective (σ := σ) (k := k) c
    refine ⟨d,?_,(haccept d).mp hf⟩
    have he := (hprefix d).mp hc
    rwa [List.take_length] at he
  · rintro ⟨d,hd,hf⟩
    refine ⟨bpConfig d, (hprefix d).mpr ?_, (haccept d).mpr hf⟩
    rwa [List.take_length]

end Agafonov.Holzer
