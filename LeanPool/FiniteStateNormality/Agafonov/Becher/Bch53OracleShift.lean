/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

-- Agafonov/Becher/Bch53OracleShift.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch53OracleUse

/-!
# Replay and charging lemmas for oracle use

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput.
Syst. 62 (2018), Lemmas 5.2 and 5.3.

This module isolates the cursor-shift simulation, the maximality
contradiction for an oracle-only occurrence segment, and the finite
charging estimate. The remaining interval-extraction step is described
after the declarations.
-/

@[expose] public section



namespace Agafonov.Becher

/-- A finite run is unchanged if the two input streams agree on every
letter consumed by its endpoint. -/
private theorem runFrom_congr_local {b l : ℕ} (M : Transducer b l)
    (x x' : Fin l → ℕ → Fin b) (z c : Config M) (t : ℕ)
    (hc : runFrom M x z t = some c)
    (hagree : ∀ j, ∀ i < c.pos j, x j i = x' j i) :
    runFrom M x' z t = some c := by
  induction t generalizing c with
  | zero =>
      change some z = some c at hc
      exact hc
  | succ t ih =>
      cases hd : runFrom M x z t with
      | none =>
          simp [runFrom, hd] at hc
      | some d =>
          have hn : M.next x d = some c := by
            change (runFrom M x z t).bind (M.next x) = some c at hc
            rw [hd] at hc
            exact hc
          cases hs : M.step d.state (fun i => x i.val (d.pos i.val)) with
          | none =>
              simp [Transducer.next, hs] at hn
          | some r =>
              have he : (⟨r.1,
                  fun j => if j ∈ M.mask d.state then d.pos j + 1 else d.pos j,
                  d.out ++ r.2⟩ : Config M) = c := by
                apply Option.some.inj
                calc
                  _ = M.next x d := by simp [Transducer.next, hs]
                  _ = some c := hn
              have hpos (j : Fin l) : c.pos j =
                  if j ∈ M.mask d.state then d.pos j + 1 else d.pos j :=
                (congrArg (fun e : Config M => e.pos j) he).symm
              have hmono (j : Fin l) : d.pos j ≤ c.pos j := by
                rw [hpos]
                by_cases hm : j ∈ M.mask d.state
                · rw [ite_eq_left hm]
                  omega
                · rw [ite_eq_right hm]
              have hd' : runFrom M x' z t = some d :=
                ih d hd (fun j i hi => hagree j i (hi.trans_le (hmono j)))
              have hletters :
                  (fun i : ↥(M.mask d.state) => x' i.val (d.pos i.val)) =
                    fun i => x i.val (d.pos i.val) := by
                funext i
                symm
                apply hagree i.val (d.pos i.val)
                rw [hpos, ite_eq_left i.property]
                omega
              have hn' : M.next x' d = M.next x d := by
                unfold Transducer.next
                rw [hletters]
              calc
                runFrom M x' z (t + 1) =
                    (runFrom M x' z t).bind (M.next x') := rfl
                _ = M.next x' d := by rw [hd']; rfl
                _ = M.next x d := hn'
                _ = some c := hn

/-- The position on a tape never decreases during a defined finite run. -/
private theorem next_pos {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) (c d : Config M)
    (h : M.next x c = some d) (j : Fin l) :
    d.pos j = if j ∈ M.mask c.state then c.pos j + 1 else c.pos j := by
  cases hs : M.step c.state (fun i => x i.val (c.pos i.val)) with
  | none =>
      simp [Transducer.next, hs] at h
  | some r =>
      have he : (⟨r.1,
          fun k => if k ∈ M.mask c.state then c.pos k + 1 else c.pos k,
          c.out ++ r.2⟩ : Config M) = d := by
        apply Option.some.inj
        calc
          _ = M.next x c := by simp [Transducer.next, hs]
          _ = some d := h
      exact (congrArg (fun z : Config M => z.pos j) he).symm

private theorem runFrom_pos_mono {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) (c d : Config M) (t : ℕ)
    (h : runFrom M x c t = some d) (j : Fin l) :
    c.pos j ≤ d.pos j := by
  induction t generalizing d with
  | zero =>
      have he : c = d := Option.some.inj h
      subst d
      exact le_rfl
  | succ t ih =>
      cases hd : runFrom M x c t with
      | none =>
          simp [runFrom, hd] at h
      | some e =>
          have hn : M.next x e = some d := by
            change (runFrom M x c t).bind (M.next x) = some d at h
            rw [hd] at h
            exact h
          have hmono : c.pos j ≤ e.pos j := ih e hd
          rw [next_pos M x e d hn j]
          by_cases hm : j ∈ M.mask e.state
          · rw [ite_eq_left hm]
            omega
          · rw [ite_eq_right hm]
            exact hmono

/-- If the primary cursor is unchanged, every transition reads the
oracle, since every enabled transition reads at least one tape. -/
private theorem runFrom_oracle_pos_of_primary_frozen {b : ℕ}
    (M : Transducer b 2) (x : Fin 2 → ℕ → Fin b)
    (c d : Config M) (t : ℕ)
    (h : runFrom M x c t = some d)
    (hprimary : d.pos 0 = c.pos 0) :
    d.pos 1 = c.pos 1 + t := by
  induction t generalizing d with
  | zero =>
      have he : c = d := Option.some.inj h
      subst d
      simp
  | succ t ih =>
      cases hd : runFrom M x c t with
      | none =>
          simp [runFrom, hd] at h
      | some e =>
          have hn : M.next x e = some d := by
            change (runFrom M x c t).bind (M.next x) = some d at h
            rw [hd] at h
            exact h
          have hce : c.pos 0 ≤ e.pos 0 :=
            runFrom_pos_mono M x c e t hd 0
          have hed : e.pos 0 ≤ d.pos 0 := by
            rw [next_pos M x e d hn 0]
            by_cases hm : (0 : Fin 2) ∈ M.mask e.state
            · rw [ite_eq_left hm]
              omega
            · rw [ite_eq_right hm]
          have heq : e.pos 0 = c.pos 0 := by omega
          have hnot : (0 : Fin 2) ∉ M.mask e.state := by
            intro hm
            have hp := next_pos M x e d hn (0 : Fin 2)
            rw [ite_eq_left hm] at hp
            omega
          cases hs : M.step e.state (fun i => x i.val (e.pos i.val)) with
          | none =>
              simp [Transducer.next, hs] at hn
          | some r =>
              have hstep :
                  (M.step e.state (fun i => x i.val (e.pos i.val))).isSome := by
                simp [hs]
              obtain ⟨j, hj⟩ :=
                M.mask_nonempty e.state (fun i => x i.val (e.pos i.val)) hstep
              have hj0 : j ≠ (0 : Fin 2) := by
                intro hz
                apply hnot
                rw [hz] at hj
                exact hj
              have hj1 : j = (1 : Fin 2) := by
                apply Fin.ext
                have hlt := j.isLt
                have hne : j.val ≠ 0 := by
                  intro hz
                  apply hj0
                  exact Fin.ext hz
                omega
              have hmem : (1 : Fin 2) ∈ M.mask e.state := by
                rw [← hj1]
                exact hj
              have hp1 := next_pos M x e d hn (1 : Fin 2)
              rw [ite_eq_left hmem] at hp1
              have hrec := ih e hd heq
              omega

private theorem runFrom_add {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) (c : Config M) (m n : ℕ) :
    runFrom M x c (m + n) =
      (runFrom M x c m).bind (fun d => runFrom M x d n) := by
  induction n with
  | zero =>
      simp [runFrom]
  | succ n ih =>
      change (runFrom M x c (m + n)).bind (M.next x) =
        (runFrom M x c m).bind
          (fun d => (runFrom M x d n).bind (M.next x))
      rw [ih]
      cases hm : runFrom M x c m with
      | none => simp
      | some d => simp

private theorem runFrom_pos_le_of_prefix {b l : ℕ}
    (M : Transducer b l) (x : Fin l → ℕ → Fin b)
    (c d e : Config M) (m n : ℕ)
    (hsmall : runFrom M x c m = some d)
    (hlarge : runFrom M x c (m + n) = some e) (j : Fin l) :
    d.pos j ≤ e.pos j := by
  have htail : runFrom M x d n = some e := by
    rw [runFrom_add M x c m n] at hlarge
    rw [hsmall] at hlarge
    exact hlarge
  exact runFrom_pos_mono M x d e n htail j

private theorem next_shift_control {b : ℕ} (M : Transducer b 2)
    (x y : ℕ → Fin b) (P O : ℕ)
    (c d e : Config M)
    (hstate : c.state = d.state)
    (hpos0 : c.pos 0 = P + d.pos 0)
    (hpos1 : c.pos 1 = O + d.pos 1)
    (he : M.next (input2 x y) c = some e) :
    ∃ f, M.next (input2 (fun i => x (P + i)) (fun i => y (O + i))) d =
      some f ∧
      f.state = e.state ∧
      e.pos 0 = P + f.pos 0 ∧
      e.pos 1 = O + f.pos 1 := by
  have hletters :
      (fun i : ↥(M.mask d.state) => input2 x y i.val (c.pos i.val)) =
        fun i => input2 (fun i => x (P + i)) (fun i => y (O + i))
          i.val (d.pos i.val) := by
    funext i
    by_cases hzero : i.val = 0
    · rw [hzero]
      change x (c.pos 0) = x (P + d.pos 0)
      exact congrArg x hpos0
    · have hone : i.val = 1 := by
        apply Fin.ext
        have hlt := i.val.isLt
        have hne : i.val.val ≠ 0 := by
          intro hz
          apply hzero
          exact Fin.ext hz
        omega
      rw [hone]
      change y (c.pos 1) = y (O + d.pos 1)
      exact congrArg y hpos1
  have hstepEq :
      M.step c.state (fun i => input2 x y i.val (c.pos i.val)) =
        M.step d.state
          (fun i => input2 (fun i => x (P + i)) (fun i => y (O + i))
            i.val (d.pos i.val)) := by
    rw [hstate]
    exact congrArg (M.step d.state) hletters
  cases hstep : M.step c.state (fun i => input2 x y i.val (c.pos i.val)) with
  | none =>
      simp [Transducer.next, hstep] at he
  | some r =>
      have hstep' :
          M.step d.state
            (fun i => input2 (fun i => x (P + i)) (fun i => y (O + i))
              i.val (d.pos i.val)) = some r := by
        rw [← hstepEq]
        exact hstep
      have heq :
          (⟨r.1,
            fun j => if j ∈ M.mask c.state then c.pos j + 1 else c.pos j,
            c.out ++ r.2⟩ : Config M) = e := by
        apply Option.some.inj
        calc
          _ = M.next (input2 x y) c := by simp [Transducer.next, hstep]
          _ = some e := he
      let f : Config M :=
        ⟨r.1,
          fun j => if j ∈ M.mask d.state then d.pos j + 1 else d.pos j,
          d.out ++ r.2⟩
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · simp [f, Transducer.next, hstep']
      · change r.1 = e.state
        exact congrArg (fun z : Config M => z.state) heq
      · have hp' :
            (if (0 : Fin 2) ∈ M.mask c.state then c.pos 0 + 1 else c.pos 0) =
              e.pos 0 :=
          congrArg (fun z : Config M => z.pos 0) heq
        calc
          e.pos 0 =
              (if (0 : Fin 2) ∈ M.mask c.state then c.pos 0 + 1 else c.pos 0) :=
            hp'.symm
          _ = P +
              (if (0 : Fin 2) ∈ M.mask d.state then d.pos 0 + 1 else d.pos 0) := by
            rw [hstate, hpos0]
            by_cases hm : (0 : Fin 2) ∈ M.mask d.state
            · simp only [ite_eq_left hm]
              omega
            · simp only [ite_eq_right hm]
          _ = P + f.pos 0 := rfl
      · have hp' :
            (if (1 : Fin 2) ∈ M.mask c.state then c.pos 1 + 1 else c.pos 1) =
              e.pos 1 :=
          congrArg (fun z : Config M => z.pos 1) heq
        calc
          e.pos 1 =
              (if (1 : Fin 2) ∈ M.mask c.state then c.pos 1 + 1 else c.pos 1) :=
            hp'.symm
          _ = O +
              (if (1 : Fin 2) ∈ M.mask d.state then d.pos 1 + 1 else d.pos 1) := by
            rw [hstate, hpos1]
            by_cases hm : (1 : Fin 2) ∈ M.mask d.state
            · simp only [ite_eq_left hm]
              omega
            · simp only [ite_eq_right hm]
          _ = O + f.pos 1 := rfl

/-- A finite run from arbitrary cursor offsets is simulated from zero
offsets on the correspondingly shifted input streams. The conclusion
records state and cursor agreement; output prefixes are intentionally
not compared. -/
theorem runFrom_shift_control {b : ℕ} (M : Transducer b 2)
    (x y : ℕ → Fin b) (P O : ℕ)
    (c : Config M) (hc0 : c.pos 0 = P) (hc1 : c.pos 1 = O)
    (t : ℕ) (e : Config M)
    (he : runFrom M (input2 x y) c t = some e) :
    ∃ f, runFrom M
      (input2 (fun i => x (P + i)) (fun i => y (O + i)))
      ⟨c.state, fun _ => 0, []⟩ t = some f ∧
      f.state = e.state ∧
      e.pos 0 = P + f.pos 0 ∧
      e.pos 1 = O + f.pos 1 := by
  induction t generalizing e with
  | zero =>
      have heq : c = e := Option.some.inj he
      subst e
      refine ⟨⟨c.state, fun _ => 0, []⟩, rfl, rfl, ?_, ?_⟩
      · rw [hc0]
        exact (Nat.add_zero P).symm
      · rw [hc1]
        exact (Nat.add_zero O).symm
  | succ t ih =>
      cases hprev : runFrom M (input2 x y) c t with
      | none =>
          simp [runFrom, hprev] at he
      | some d =>
          have hnext : M.next (input2 x y) d = some e := by
            change (runFrom M (input2 x y) c t).bind
              (M.next (input2 x y)) = some e at he
            rw [hprev] at he
            exact he
          obtain ⟨f, hf, hstate, hp0, hp1⟩ := ih d hprev
          obtain ⟨g, hg, hstate', hp0', hp1'⟩ :=
            next_shift_control M x y P O d f e hstate.symm hp0 hp1 hnext
          refine ⟨g, ?_, hstate', hp0', hp1'⟩
          change (runFrom M
            (input2 (fun i => x (P + i)) (fun i => y (O + i)))
            ⟨c.state, fun _ => 0, []⟩ t).bind
              (M.next (input2 (fun i => x (P + i)) (fun i => y (O + i)))) =
            some g
          rw [hf]
          change M.next
            (input2 (fun i => x (P + i)) (fun i => y (O + i))) f = some g
          exact hg

private theorem forwardWordStream_prefixList {b : ℕ} (a₀ : Fin b)
    (z : ℕ → Fin b) (n i : ℕ) (hi : i < n) :
    forwardWordStream a₀ (Agafonov.prefixList z n) i = z i := by
  simp [forwardWordStream, Agafonov.prefixList, hi]

private theorem forwardCard_lt_of_extra_pair {b : ℕ} (C : Transducer b 2)
    (a₀ : Fin b) (v v' : List (Fin b))
    (hpre : WordPrefix v v') (p : Fin C.size) (a : Fin b)
    (hold : ¬ forwardPlus C a₀ v p a)
    (hnew : forwardPlus C a₀ v' p a) :
    forwardCard C a₀ v < forwardCard C a₀ v' := by
  classical
  let S : Finset (Fin C.size × Fin b) :=
    Finset.univ.filter (fun z => forwardPlus C a₀ v z.1 z.2)
  let T : Finset (Fin C.size × Fin b) :=
    Finset.univ.filter (fun z => forwardPlus C a₀ v' z.1 z.2)
  have hsub : S ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzu, hzv⟩
      exact Finset.mem_filter.mpr
        ⟨hzu, forwardPlus_prefix C a₀ v v' hpre z.1 z.2 hzv⟩
    · intro heq
      have hmemT : (p, a) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩
      have hmemS : (p, a) ∈ S := by
        rw [heq]
        exact hmemT
      exact hold (Finset.mem_filter.mp hmemS).2
  have hlt : S.card < T.card := Finset.card_lt_card hsub
  change
    ((Finset.univ : Finset (Fin C.size × Fin b)).filter
      (fun z => forwardPlus C a₀ v z.1 z.2)).card <
    ((Finset.univ : Finset (Fin C.size × Fin b)).filter
      (fun z => forwardPlus C a₀ v' z.1 z.2)).card at hlt
  exact hlt

private theorem not_forwardPlus_of_oracle_run {b : ℕ}
    (C : Transducer b 2) (a₀ : Fin b) (v : List (Fin b))
    (x y : ℕ → Fin b) (P O : ℕ) (q : Fin C.size) (d₀ : Config C)
    (hword : Agafonov.prefixList (fun i => y (O + i)) v.length = v)
    (hdShift : runFrom C (input2 (fun i => x (P + i)) (fun i => y (O + i)))
      ⟨q, fun _ => 0, []⟩ v.length = some d₀)
    (hdPos0' : d₀.pos 0 = 0) (hdPos1' : d₀.pos 1 = v.length) :
    ¬ forwardPlus C a₀ v q (x P) := by
  let xshift : ℕ → Fin b := fun i => x (P + i)
  let yshift : ℕ → Fin b := fun i => y (O + i)
  let init : Config C := ⟨q, fun _ => 0, []⟩
  intro hpair
  rcases hpair with ⟨xw, _hxw, t, e, hrun, he0, he1, hm, hnext⟩
  have hepos : e.pos 1 = t := by
    have h := runFrom_oracle_pos_of_primary_frozen C
      (input2 xw (forwardWordStream a₀ v)) init e t hrun he0
    change e.pos 1 = 0 + t at h
    omega
  have ht : t < v.length := by omega
  have hrunW :
      runFrom C (input2 xw (forwardWordStream a₀ v)) init v.length = some d₀ := by
    apply runFrom_congr_local C
      (input2 xshift yshift)
      (input2 xw (forwardWordStream a₀ v))
      init d₀ v.length hdShift
    intro j i hi
    by_cases hj : j = 0
    · subst j
      rw [hdPos0'] at hi
      omega
    · have hj1 : j = 1 := by
        apply Fin.ext
        have hlt := j.isLt
        have hne : j.val ≠ 0 := by
          intro hz
          apply hj
          exact Fin.ext hz
        omega
      have hi1 : i < d₀.pos 1 := by
        rw [hj1] at hi
        exact hi
      rw [hj1]
      change yshift i = forwardWordStream a₀ v i
      have hi' : i < v.length := by
        rw [hdPos1'] at hi1
        exact hi1
      have hpoint := forwardWordStream_prefixList a₀ yshift v.length i hi'
      rw [hword] at hpoint
      exact hpoint.symm
  cases hnext' : C.next (input2 xw (forwardWordStream a₀ v)) e with
  | none =>
      simp [hnext'] at hnext
  | some f =>
      have hsmall :
          runFrom C (input2 xw (forwardWordStream a₀ v)) init (t + 1) =
            some f := by
        change (runFrom C (input2 xw (forwardWordStream a₀ v))
          (⟨q, fun _ => 0, []⟩ : Config C) t).bind
            (C.next (input2 xw (forwardWordStream a₀ v))) = some f
        rw [hrun]
        change C.next (input2 xw (forwardWordStream a₀ v)) e = some f
        exact hnext'
      obtain ⟨q, hq⟩ :=
        Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ht)
      have hlarge :
          runFrom C (input2 xw (forwardWordStream a₀ v)) init ((t + 1) + q) =
            some d₀ := by
        change runFrom C (input2 xw (forwardWordStream a₀ v)) init
          (Nat.succ t + q) = some d₀
        rw [← hq]
        exact hrunW
      have hle := runFrom_pos_le_of_prefix C
        (input2 xw (forwardWordStream a₀ v)) init f d₀ (t + 1) q
        hsmall hlarge (0 : Fin 2)
      have hfpos : f.pos 0 = 1 := by
        have hp := next_pos C (input2 xw (forwardWordStream a₀ v)) e f
          hnext' (0 : Fin 2)
        rw [ite_eq_left hm, he0] at hp
        exact hp
      have hle0 : f.pos 0 ≤ 0 := by
        rw [hdPos0'] at hle
        exact hle
      omega

/-- Step B of the replay argument, in a finite-run interface.

The first hypothesis is an oracle-only segment consuming exactly v from
offset O. The second is a continuation from the same starting
configuration which has still not read the primary tape, has consumed
at least v.length oracle symbols, and is poised at a defined primary-read
transition. Such a continuation is supplied by acceptance. Maximality
makes these two hypotheses incompatible. -/
theorem maximality_excludes_oracle_only_block {b : ℕ}
    (C : Transducer b 2) (y : ℕ → Fin b)
    (a₀ : Fin b) (v : List (Fin b)) (_hv : v ≠ [])
    (hmax : ∀ v', forwardCard C a₀ v' ≤ forwardCard C a₀ v)
    (x : ℕ → Fin b) (P O : ℕ) (c₀ : Config C)
    (hc0 : c₀.pos 0 = P) (hc1 : c₀.pos 1 = O)
    (hword : Agafonov.prefixList (fun i => y (O + i)) v.length = v)
    (hsegment : ∃ d, runFrom C (input2 x y) c₀ v.length = some d ∧
      d.pos 0 = P ∧ d.pos 1 = O + v.length)
    (hfuture : ∃ k w,
      runFrom C (input2 x y) c₀ (v.length + k) = some w ∧
      w.pos 0 = P ∧ O + v.length ≤ w.pos 1 ∧
      (0 : Fin 2) ∈ C.mask w.state ∧
      (C.next (input2 x y) w).isSome) :
    False := by
  classical
  rcases hsegment with ⟨d, hsegmentRun, hd0, hd1⟩
  rcases hfuture with ⟨k, w, hfutureRun, hw0, _hw1, hwMask, hwNext⟩
  let xshift : ℕ → Fin b := fun i => x (P + i)
  let yshift : ℕ → Fin b := fun i => y (O + i)
  let init : Config C := ⟨c₀.state, fun _ => 0, []⟩
  obtain ⟨d₀, hdShift, hdState, hdPos0, hdPos1⟩ :=
    runFrom_shift_control C x y P O c₀ hc0 hc1 v.length d hsegmentRun
  have hdPos0' : d₀.pos 0 = 0 := by omega
  have hdPos1' : d₀.pos 1 = v.length := by omega
  have hnot : ¬ forwardPlus C a₀ v c₀.state (x P) :=
    not_forwardPlus_of_oracle_run C a₀ v x y P O c₀.state d₀ hword hdShift hdPos0' hdPos1'
  let n : ℕ := v.length + k
  obtain ⟨w₀, hwShift, hwState, hwPos0, hwPos1⟩ :=
    runFrom_shift_control C x y P O c₀ hc0 hc1 n w hfutureRun
  have hwPos0' : w₀.pos 0 = 0 := by omega
  have hcursor1 : d₀.pos 1 ≤ w₀.pos 1 :=
    runFrom_pos_le_of_prefix C (input2 xshift yshift) init d₀ w₀
      v.length k hdShift hwShift (1 : Fin 2)
  have hlen : v.length ≤ w₀.pos 1 := by
    calc
      v.length = d₀.pos 1 := hdPos1'.symm
      _ ≤ w₀.pos 1 := hcursor1
  let v' : List (Fin b) := Agafonov.prefixList yshift (w₀.pos 1 + 1)
  have hpre : WordPrefix v v' := by
    have hwordShift : Agafonov.prefixList yshift v.length = v := by
      simpa [yshift] using hword
    refine ⟨Agafonov.prefixList (fun i => y (O + v.length + i))
      (w₀.pos 1 + 1 - v.length), ?_⟩
    have htail :
        (fun i => y (O + v.length + i)) =
          (fun i => yshift (v.length + i)) := by
      funext i
      simp [yshift, Nat.add_assoc]
    calc
      v ++ Agafonov.prefixList (fun i => y (O + v.length + i))
          (w₀.pos 1 + 1 - v.length) =
        Agafonov.prefixList yshift v.length ++
          Agafonov.prefixList (fun i => y (O + v.length + i))
            (w₀.pos 1 + 1 - v.length) :=
        (congrArg
          (fun u : List (Fin b) =>
            u ++ Agafonov.prefixList (fun i => y (O + v.length + i))
              (w₀.pos 1 + 1 - v.length))
          hwordShift).symm
      _ = Agafonov.prefixList yshift v.length ++
          Agafonov.prefixList (fun i => yshift (v.length + i))
            (w₀.pos 1 + 1 - v.length) := by
        rw [htail]
      _ = Agafonov.prefixList yshift
          (v.length + (w₀.pos 1 + 1 - v.length)) := by
        rw [← Agafonov.prefix_add yshift v.length (w₀.pos 1 + 1 - v.length)]
      _ = Agafonov.prefixList yshift (w₀.pos 1 + 1) := by
        congr 1
        omega
  have hrunCand :
      runFrom C (input2 xshift (forwardWordStream a₀ v')) init n = some w₀ := by
    apply runFrom_congr_local C
      (input2 xshift yshift)
      (input2 xshift (forwardWordStream a₀ v'))
      init w₀ n hwShift
    intro j i hi
    by_cases hj : j = 0
    · subst j
      change xshift i = xshift i
      rfl
    · have hj1 : j = 1 := by
        apply Fin.ext
        have hlt := j.isLt
        have hne : j.val ≠ 0 := by
          intro hz
          apply hj
          exact Fin.ext hz
        omega
      have hi1 : i < w₀.pos 1 := by
        rw [hj1] at hi
        exact hi
      rw [hj1]
      change yshift i = forwardWordStream a₀ v' i
      change yshift i =
        forwardWordStream a₀ (Agafonov.prefixList yshift (w₀.pos 1 + 1)) i
      exact (forwardWordStream_prefixList a₀ yshift (w₀.pos 1 + 1)
        i (Nat.lt_succ_of_lt hi1)).symm
  have hnextActual :
      (C.next (input2 xshift yshift) w₀).isSome := by
    cases hnextOrig : C.next (input2 x y) w with
    | none =>
        simp [hnextOrig] at hwNext
    | some z =>
        obtain ⟨z₀, hz₀, _, _, _⟩ :=
          next_shift_control C x y P O w w₀ z hwState.symm hwPos0 hwPos1 hnextOrig
        rw [hz₀]
        simp
  have hnextEq :
      C.next (input2 xshift (forwardWordStream a₀ v')) w₀ =
        C.next (input2 xshift yshift) w₀ := by
    have hletters :
        (fun i : ↥(C.mask w₀.state) =>
          input2 xshift (forwardWordStream a₀ v') i.val (w₀.pos i.val)) =
        fun i => input2 xshift yshift i.val (w₀.pos i.val) := by
      funext i
      by_cases hzero : i.val = 0
      · rw [hzero]
        simp [input2]
      · have hone : i.val = 1 := by
          apply Fin.ext
          have hlt := i.val.isLt
          have hne : i.val.val ≠ 0 := by
            intro hz
            apply hzero
            exact Fin.ext hz
          omega
        rw [hone]
        change forwardWordStream a₀ v' (w₀.pos 1) = yshift (w₀.pos 1)
        change forwardWordStream a₀
          (Agafonov.prefixList yshift (w₀.pos 1 + 1)) (w₀.pos 1) =
            yshift (w₀.pos 1)
        exact forwardWordStream_prefixList a₀ yshift (w₀.pos 1 + 1)
          (w₀.pos 1) (Nat.lt_succ_self _)
    unfold Transducer.next
    rw [hletters]
  have hnextCand :
      (C.next (input2 xshift (forwardWordStream a₀ v')) w₀).isSome := by
    rw [hnextEq]
    exact hnextActual
  have hmask0 : (0 : Fin 2) ∈ C.mask w₀.state := by
    rw [hwState]
    exact hwMask
  have hnew : forwardPlus C a₀ v' c₀.state (x P) := by
    refine ⟨xshift, ?_, n, w₀, hrunCand, hwPos0', ?_, hmask0, hnextCand⟩
    · simp [xshift]
    · change w₀.pos 1 <
        (Agafonov.prefixList yshift (w₀.pos 1 + 1)).length
      simp
  have hlt := forwardCard_lt_of_extra_pair C a₀ v v' hpre
    c₀.state (x P) hnot hnew
  exact (Nat.not_le_of_gt hlt) (hmax v')

private theorem card_filter_eq_sum {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, if P a then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp

private theorem card_le_filter_of_injective {α : Type*}
    (s : Finset α) (n : ℕ) (f : α → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b)
    (hbound : ∀ a ∈ s, f a < n)
    (hpred : ∀ a ∈ s, P (f a)) :
    s.card ≤ ((Finset.range n).filter P).card := by
  classical
  let T := (Finset.range n).filter P
  let g : {a // a ∈ s} → {k // k ∈ T} := fun a =>
    ⟨f a.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hbound a.val a.property), hpred a.val a.property⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact hinj a.val a.property b.val b.property (congrArg Subtype.val hab)
  have hc := Fintype.card_le_of_injective g hg
  simpa [T] using hc

/-- The number of primary-reading transitions in the first t steps of
an accepting run is exactly its primary cursor at time t. -/
theorem primary_read_count {b : ℕ} (C : Transducer b 2)
    (x : Fin 2 → ℕ → Fin b) (hacc : C.Accepts x)
    (t : ℕ) (c : Config C) (hc : C.config x t = some c) :
    (∑ s ∈ Finset.range t,
      if (0 : Fin 2) ∈ C.mask ((C.config x s).getD C.init).state
        then 1 else 0) = c.pos 0 := by
  induction t generalizing c with
  | zero =>
      change some C.init = some c at hc
      have heq : c = C.init := (Option.some.inj hc).symm
      subst c
      simp [Transducer.init]
  | succ t ih =>
      cases hprev : C.config x t with
      | none =>
          have hsome : (C.config x t).isSome := hacc.1 t
          rw [hprev] at hsome
          simp at hsome
      | some d =>
          have hnext : C.next x d = some c := by
            change (C.config x t).bind (C.next x) = some c at hc
            rw [hprev] at hc
            exact hc
          have hih := ih d hprev
          have hstate :
              ((C.config x t).getD C.init).state = d.state := by
            rw [hprev]
            rfl
          rw [Finset.sum_range_succ]
          rw [hih]
          rw [hstate]
          rw [next_pos C x d c hnext (0 : Fin 2)]
          by_cases hm : (0 : Fin 2) ∈ C.mask d.state
          · simp [hm]
          · simp [hm]

/-- Step C: an injective assignment of aligned occurrences to distinct
primary-reading times below t bounds their number by the primary cursor. -/
theorem count_primary_read_charges {b : ℕ} {α : Type*}
    (C : Transducer b 2) (x : Fin 2 → ℕ → Fin b)
    (hacc : C.Accepts x) (t : ℕ) (c : Config C)
    (hc : C.config x t = some c)
    (s : Finset α) (charge : α → ℕ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, charge a = charge b → a = b)
    (hbelow : ∀ a ∈ s, charge a < t)
    (hread : ∀ a ∈ s,
      (0 : Fin 2) ∈ C.mask ((C.config x (charge a)).getD C.init).state) :
    s.card ≤ c.pos 0 := by
  classical
  let readsPrimary : ℕ → Prop :=
    fun q => (0 : Fin 2) ∈ C.mask ((C.config x q).getD C.init).state
  have hle := card_le_filter_of_injective s t charge readsPrimary
    hinj hbelow hread
  have hcard := card_filter_eq_sum (Finset.range t) readsPrimary
  have hcount := primary_read_count C x hacc t c hc
  calc
    s.card ≤ ((Finset.range t).filter readsPrimary).card := hle
    _ = ∑ q ∈ Finset.range t, if readsPrimary q then 1 else 0 := hcard
    _ = c.pos 0 := by
      change (∑ q ∈ Finset.range t,
        if (0 : Fin 2) ∈ C.mask ((C.config x q).getD C.init).state
          then 1 else 0) = c.pos 0
      exact hcount

/-
## Remaining integration obligation

The three exported lemmas above isolate the shift, maximality, and
finite-counting parts. The missing statement is the Step A extraction
lemma for a global accepting prefix: for each j below c.pos 1 / v.length
whose aligned block equals v, construct the first and last oracle-read
times, prove that their transition intervals are ordered and disjoint,
and, in the case of no primary read in the interval, produce the
hsegment and hfuture witnesses required by
maximality_excludes_oracle_only_block. One must then select the primary
read in each interval and prove that the resulting charge map is
injective and takes values below t.

Until that interval-extraction and injection statement is proved,
OracleBlockBound C y v and oracle_use_rate are not declared here.
-/

end Agafonov.Becher
