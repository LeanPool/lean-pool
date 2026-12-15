/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Trajectory

/-!
# Common trajectories and legal successors

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations* (2002), Definition 1 and Lemma 2. Padded reachability
is inhabited at every time. Equality of source and successor positions
determines the signed move vector.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- At any time there is a genuine reachable configuration or a
previously blocked configuration retained by padding. -/
theorem HolzerPaddedReach_exists {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ) :
    ∃ c, HolzerPaddedReach E w t c := by
  classical
  induction t with
  | zero =>
      exact ⟨HolzerInitial E.start, Or.inl rfl⟩
  | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      rcases hc with hr | ⟨s, hst, hs⟩
      · by_cases he : ∃ d, HolzerStep E w t c d
        · obtain ⟨d, hd⟩ := he
          exact ⟨d, Or.inl ⟨c, hr, hd⟩⟩
        · exact ⟨c, Or.inr ⟨t, Nat.le_succ t, hr,
            fun d hd => he ⟨d, hd⟩⟩⟩
      · exact ⟨c, Or.inr ⟨s, hst.trans (Nat.le_succ t), hs⟩⟩

/-- The signed displacement distinguishes the three movements. -/
private theorem holzerOffset_injective : Function.Injective HolzerOffset := by
  intro a b h
  cases a <;> cases b <;> simp [HolzerOffset] at h ⊢

private theorem holzer_position_exists {n : ℕ} (p : Fin (n + 2)) (m : HolzerDir)
    (hl : p.val = 0 → m ≠ .left) (hr : p.val = n + 1 → m ≠ .right) :
    ∃ p' : Fin (n+2), Int.ofNat p'.val = Int.ofNat p.val + HolzerOffset m := by
  have hb := p.isLt
  cases m with
  | left =>
      have hp : 0 < p.val := by
        by_cases hz : p.val = 0
        · exact (hl hz rfl).elim
        · omega
      refine ⟨⟨p.val-1, by omega⟩, ?_⟩
      change ((p.val - 1 : ℕ) : ℤ) = (p.val : ℤ) + HolzerOffset .left
      have hoff : HolzerOffset .left = -1 := rfl
      rw [hoff]
      omega
  | stay =>
      exact ⟨p, by simp [HolzerOffset]⟩
  | right =>
      have hp : p.val < n+1 := by
        by_cases hz : p.val = n+1
        · exact (hr hz rfl).elim
        · omega
      refine ⟨⟨p.val+1,by omega⟩,?_⟩
      change ((p.val + 1 : ℕ) : ℤ) = (p.val : ℤ) + HolzerOffset .right
      have hoff : HolzerOffset .right = 1 := rfl
      rw [hoff]
      omega

/-- A legal action can be executed within the bounded marked tape. -/
theorem HolzerLocalStep_exists {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (w : List α)
    (c : HolzerConfig k q w.length) (a : HolzerAction k q)
    (ha : HolzerEnabled δ c.state (HolzerObserve w c) a) :
    ∃ d, HolzerLocalStep δ w c a d := by
  classical
  have hex (i : Fin k) : ∃ p : Fin (w.length + 2),
      Int.ofNat p.val = Int.ofNat (c.pos i).val + HolzerOffset (a.2 i) := by
    apply holzer_position_exists (c.pos i) (a.2 i)
    · intro hz
      apply HolzerLegal_no_left ha.2 i
      have he : c.pos i = ⟨0, by omega⟩ := Fin.ext hz
      change HolzerRead w (c.pos i) = .left
      exact (congrArg (HolzerRead w) he).trans (HolzerRead_left w)
    · intro hz
      apply HolzerLegal_no_right ha.2 i
      have he : c.pos i = ⟨w.length + 1, by omega⟩ := Fin.ext hz
      change HolzerRead w (c.pos i) = .right
      exact (congrArg (HolzerRead w) he).trans (HolzerRead_right w)
  exact ⟨⟨a.1,fun i => Classical.choose (hex i)⟩,ha,rfl,fun i => Classical.choose_spec (hex i)⟩

/-- A common defined-time trajectory determines the moves of all
enabled actions, including actions into blocked configurations. -/
theorem HolzerP_commonMoves {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} (h : HolzerP E) : HolzerCommonMoves E := by
  intro w v hlen t c c' d d' a b hc hd ha hb
  have hc' : HolzerRun E w (t + 1) c' := ⟨c, hc, a, ha⟩
  have hd' : HolzerRun E v (t + 1) d' := ⟨d, hd, b, hb⟩
  have hs := h w v hlen t c d hc hd
  have ht := h w v hlen (t + 1) c' d' hc' hd'
  obtain ⟨_, _, _, _, hma⟩ := ha
  obtain ⟨_, _, _, _, hmb⟩ := hb
  funext i
  apply holzerOffset_injective
  have hsi : (c.pos i).val = (d.pos i).val := congrFun hs i
  have hti : (c'.pos i).val = (d'.pos i).val := congrFun ht i
  have hai := hma i
  have hbi := hmb i
  rw [hsi, hti] at hai
  exact add_left_cancel (hai.symm.trans hbi)

/-- Lemma 2: uniqueness at realized times, uniqueness and existence
for padded times, and the common-movement conclusion. -/
theorem HolzerLemmaTwoStatement_holds : HolzerLemmaTwoStatement := by
  classical
  intro α _hfin hne k q _hk E
  constructor
  · intro hp
    refine ⟨?_, HolzerP_commonMoves hp⟩
    intro n t p p' hp' hq'
    obtain ⟨w, c, hw, hc, hpc⟩ := hp'
    obtain ⟨v, d, hv, hd, hpd⟩ := hq'
    exact hpc.symm.trans ((hp w v (hw.trans hv.symm) t c d hc hd).trans hpd)
  · intro hf n t
    obtain ⟨x⟩ := hne
    let w : List α := List.replicate n x
    have hw : w.length = n := List.length_replicate
    obtain ⟨c, hc⟩ := HolzerPaddedReach_exists E w t
    refine ⟨HolzerPositions c, ⟨w, c, hw, hc, rfl⟩, ?_⟩
    intro p hp
    obtain ⟨v, d, hv, hd, hpd⟩ := hp
    exact hpd.symm.trans (hf v w (hv.trans hw.symm) t d c hd hc)

end Agafonov.Holzer
