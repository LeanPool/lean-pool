/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

-- Agafonov/Becher/Bch22Ratios.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import Mathlib.Basic.ENNReal.Inv

/-!
# Basic compression ratio inequalities

Becher, Carton and Heiber, *Finite-state independence*,
Theory Comput. Syst. 62 (2018), Section 3; see also the compression
conventions in docs/becher/A1-paper-phase.md, Section 3.3.

Finite simulation depends only on the letters actually consumed.
The one-state copier gives the unit bound. Adding an oracle tape
whose symbols are ignored preserves the complete unary run,
including undefined transitions, and therefore its compression ratio.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter
open scoped ENNReal

/-- An accepting deterministic run determines its infinite output uniquely. -/
theorem Transducer.computes_unique {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (y y' : ℕ → Fin b)
    (h : M.Computes x y) (h' : M.Computes x y') : y = y' := by
  funext i
  obtain ⟨t,c,hc,hi⟩ := h.1.2.2 (i+1)
  have he : prefixList y c.out.length = prefixList y' c.out.length :=
    (h.2 t c hc).symm.trans (h'.2 t c hc)
  have hlt : i<c.out.length := by omega
  have H : (prefixList y c.out.length)[i]? =
      (prefixList y' c.out.length)[i]? :=
    congrArg (fun w : List (Fin b) => w[i]?) he
  simp only [prefixList,List.getElem?_ofFn,dite_eq_left hlt] at H
  exact Option.some.inj H

/-- The configuration after a successful finite run depends only
on the consumed portions of its input tapes (Section 2.3). -/
theorem Transducer.config_congr {b ℓ : ℕ} (M : Transducer b ℓ)
    (x x' : Fin ℓ → ℕ → Fin b) (t : ℕ) (c : Config M)
    (hc : M.config x t = some c)
    (hagree : ∀ j, ∀ i < c.pos j, x j i = x' j i) :
    M.config x' t = some c := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
      cases hd : M.config x t with
      | none =>
          have H : M.config x (t+1) = none := by
            simp [Transducer.config,hd]
          rw [H] at hc
          cases hc
      | some d =>
          have hn : M.next x d = some c := by
            calc
              _ = M.config x (t+1) := by simp [Transducer.config,hd]
              _ = _ := hc
          cases hs : M.step d.state (fun i => x i.val (d.pos i.val)) with
          | none =>
              have H : M.next x d = none := by
                unfold Transducer.next
                rw [hs]
                rfl
              rw [H] at hn
              cases hn
          | some r =>
              have he : (⟨r.1,
                  fun j => if j ∈ M.mask d.state then d.pos j+1 else d.pos j,
                  d.out++r.2⟩ : Config M) = c := by
                apply Option.some.inj
                calc
                  _ = M.next x d := by
                    unfold Transducer.next
                    rw [hs]
                    rfl
                  _ = _ := hn
              have hpos (j : Fin ℓ) : c.pos j =
                  if j ∈ M.mask d.state then d.pos j+1 else d.pos j :=
                (congrArg (fun e : Config M => e.pos j) he).symm
              have hmono (j : Fin ℓ) : d.pos j≤c.pos j := by
                rw [hpos]
                split <;> omega
              have hd' : M.config x' t=some d :=
                ih d hd (fun j i hi => hagree j i (hi.trans_le (hmono j)))
              have hletters :
                  (fun i : ↥(M.mask d.state) => x' i.val (d.pos i.val)) =
                    fun i => x i.val (d.pos i.val) := by
                funext i
                symm
                apply hagree i.val (d.pos i.val)
                rw [hpos,ite_eq_left i.property]
                exact Nat.lt_succ_self _
              have hn' : M.next x' d=M.next x d := by
                unfold Transducer.next
                rw [hletters]
              calc
                M.config x' (t+1)=M.next x' d := by
                  simp [Transducer.config,hd']
                _=M.next x d := hn'
                _=some c := hn

/-- The one-state transducer that copies its input letter by letter. -/
def copyTransducer (b : ℕ) : Transducer b 1 where
  size := 1
  start := 0
  mask := fun _ => Finset.univ
  step := fun _ a => some (0,[a ⟨0,Finset.mem_univ _⟩])
  mask_nonempty := fun _ _ _ => ⟨0,Finset.mem_univ _⟩

private def copyConfig (b : ℕ) (x : ℕ → Fin b) (t : ℕ) :
    Config (copyTransducer b) :=
  ⟨(copyTransducer b).start,fun _ => t,prefixList x t⟩

private theorem copyTransducer_config (b : ℕ) (x : ℕ → Fin b) (t : ℕ) :
    (copyTransducer b).config (input1 x) t=some (copyConfig b x t) := by
  induction t with
  | zero => simp [Transducer.config,Transducer.init,copyConfig,prefixList]
  | succ t ih =>
      have hsingle : prefixList (fun i => x (t+i)) 1=[x t] := by
        simp [prefixList]
      have hword : prefixList x (t+1)=prefixList x t++[x t] := by
        rw [prefix_add,hsingle]
      rw [Transducer.config,ih,Option.bind_some]
      simp only [Transducer.next,copyConfig,copyTransducer,input1,Option.map_some,
        Finset.mem_univ,ite_true,hword]

/-- Every stream is the accepted output of its one-state copier. -/
theorem copyTransducer_computes (b : ℕ) (x : ℕ → Fin b) :
    (copyTransducer b).Computes (input1 x) x := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t
    rw [copyTransducer_config]
    rfl
  · intro j N
    exact ⟨N,copyConfig b x N,copyTransducer_config b x N,le_rfl⟩
  · intro N
    refine ⟨N,copyConfig b x N,copyTransducer_config b x N,?_⟩
    change N≤(prefixList x N).length
    rw [prefix_length]
  · intro t c hc
    have he : copyConfig b x t=c :=
      Option.some.inj ((copyTransducer_config b x t).symm.trans hc)
    subst c
    change prefixList x t=prefixList x (prefixList x t).length
    rw [prefix_length]

/-- The identity copier realizes an injective map of streams. -/
theorem copyTransducer_oneToOne (b : ℕ) : OneToOne (copyTransducer b) := by
  intro x x' y hx hx'
  have h := (copyTransducer b).computes_unique (input1 x) x y
    (copyTransducer_computes b x) hx
  have h' := (copyTransducer b).computes_unique (input1 x') x' y
    (copyTransducer_computes b x') hx'
  exact h.trans h'.symm

/-- Except at time zero the copier's output and input lengths are equal. -/
theorem copyTransducer_ratio (b : ℕ) (x : ℕ → Fin b) :
    (copyTransducer b).ratio Nat.one_pos (input1 x) = 1 := by
  unfold Transducer.ratio
  calc
    _ = liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop := by
      apply Filter.liminf_congr
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      rw [copyTransducer_config]
      change (if t=0 then 0 else
        ((prefixList x t).length : ℝ≥0∞)/(t : ℝ≥0∞))=1
      have ht0 : t≠0 := by omega
      rw [ite_eq_right ht0,prefix_length]
      have hcast : (t : ℝ≥0∞)≠0 := by exact_mod_cast ht0
      exact ENNReal.div_self hcast (ENNReal.natCast_ne_top t)
    _ = _ := Filter.liminf_const _

/-- An accepted one-to-one machine supplies one candidate for the infimum. -/
theorem rho_le_ratio {b : ℕ} (M : Transducer b 1) (hM : OneToOne M) (x : ℕ → Fin b)
    (hx : M.Accepts (input1 x)) : rho x ≤ M.ratio Nat.one_pos (input1 x) := by
  unfold rho
  apply iInf_le_of_le M
  apply iInf_le_of_le hM
  exact iInf_le _ hx

/-- The identity copier bounds every plain compression ratio by one. -/
theorem rho_le_one {b : ℕ} (x : ℕ → Fin b) : rho x ≤ 1 := by
  calc
    rho x≤(copyTransducer b).ratio Nat.one_pos (input1 x) :=
      rho_le_ratio (copyTransducer b) (copyTransducer_oneToOne b) x
        (copyTransducer_computes b x).1
    _=1 := copyTransducer_ratio b x

/-- Lift the primary mask to two tapes and include the oracle tape.
When the unary mask is empty its transition table cannot be enabled. -/
private def oracleMask {b : ℕ} (M : Transducer b 1) (p : Fin M.size) :
    Finset (Fin 2) :=
  if (0 : Fin 1) ∈ M.mask p then Finset.univ else {1}

private theorem unaryMask_zero {b : ℕ} (M : Transducer b 1)
    (p : Fin M.size) (i : ↥(M.mask p)) : (0 : Fin 1) ∈ M.mask p := by
  have hi : i.val=0 := Subsingleton.elim _ _
  rw [← hi]
  exact i.property

private theorem oracleMask_primary {b : ℕ} (M : Transducer b 1)
    (p : Fin M.size) (i : ↥(M.mask p)) : (0 : Fin 2) ∈ oracleMask M p := by
  have H := unaryMask_zero M p i
  simp [oracleMask,H]

private theorem oracleMask_oracle {b : ℕ} (M : Transducer b 1) (p : Fin M.size) :
    (1 : Fin 2) ∈ oracleMask M p := by
  unfold oracleMask
  split <;> simp

/-- The oracle extension uses the same states and original output
table, restricted to the primary letter. The oracle letter is ignored. -/
private def oracleLift {b : ℕ} (M : Transducer b 1) : Transducer b 2 where
  size := M.size
  start := M.start
  mask := oracleMask M
  step := fun p a => M.step p (fun i => a ⟨0,oracleMask_primary M p i⟩)
  mask_nonempty := fun p _ _ => ⟨1,oracleMask_oracle M p⟩

/-- The two cursors coincide on the lifted run. -/
private def oracleConfig {b : ℕ} (M : Transducer b 1) (c : Config M) :
    Config (oracleLift M) :=
  ⟨c.state,fun _ => c.pos 0,c.out⟩

private theorem oracleLift_next {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) (c : Config M) :
    (oracleLift M).next (input2 x y) (oracleConfig M c) =
      (M.next (input1 x) c).map (oracleConfig M) := by
  have htable :
      (oracleLift M).step (oracleConfig M c).state
        (fun i => input2 x y i.val ((oracleConfig M c).pos i.val)) =
      M.step c.state (fun i => input1 x i.val (c.pos i.val)) := by
    change M.step c.state (fun _ : ↥(M.mask c.state) => x (c.pos 0)) =
      M.step c.state (fun i => x (c.pos i.val))
    apply congrArg (M.step c.state)
    funext i
    exact congrArg (fun j : Fin 1 => x (c.pos j)) (Subsingleton.elim 0 i.val)
  unfold Transducer.next
  rw [htable]
  cases hs : M.step c.state (fun i => input1 x i.val (c.pos i.val)) with
  | none => rfl
  | some r =>
      obtain ⟨i,hi⟩ := M.mask_nonempty c.state
        (fun i => input1 x i.val (c.pos i.val)) (by simp [hs])
      have hzero : (0 : Fin 1) ∈ M.mask c.state :=
        unaryMask_zero M c.state ⟨i,hi⟩
      change some (⟨r.1,fun j : Fin 2 =>
          if j ∈ oracleMask M c.state then c.pos 0+1 else c.pos 0,
          c.out++r.2⟩ : Config (oracleLift M)) =
        some ⟨r.1,fun _ : Fin 2 =>
          if (0 : Fin 1) ∈ M.mask c.state then c.pos 0+1 else c.pos 0,
          c.out++r.2⟩
      simp [oracleMask,hzero]

private theorem oracleLift_config {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) (t : ℕ) :
    (oracleLift M).config (input2 x y) t =
      (M.config (input1 x) t).map (oracleConfig M) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [Transducer.config,ih]
      cases M.config (input1 x) t with
      | none => rfl
      | some c => exact oracleLift_next M x y c

private theorem oracleLift_config_defined {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) (t : ℕ) :
    ((oracleLift M).config (input2 x y) t).isSome =
      (M.config (input1 x) t).isSome := by
  rw [oracleLift_config]
  cases M.config (input1 x) t <;> rfl

private theorem oracleLift_config_some {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) (t : ℕ) (c : Config M)
    (hc : M.config (input1 x) t = some c) :
    (oracleLift M).config (input2 x y) t=some (oracleConfig M c) := by
  rw [oracleLift_config,hc]
  rfl

private theorem oracleLift_config_inv {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) (t : ℕ) (d : Config (oracleLift M))
    (hd : (oracleLift M).config (input2 x y) t = some d) :
    ∃ c, M.config (input1 x) t=some c ∧ d=oracleConfig M c := by
  cases hc : M.config (input1 x) t with
  | none =>
      have H : (oracleLift M).config (input2 x y) t=none := by
        rw [oracleLift_config,hc]
        rfl
      rw [H] at hd
      cases hd
  | some c =>
      have H := oracleLift_config_some M x y t c hc
      refine ⟨c,?_,Option.some.inj (hd.symm.trans H)⟩
      rfl

/-- Acceptance is preserved in both directions, including the
unboundedness of the oracle cursor in the lifted machine. -/
private theorem oracleLift_accepts_iff {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) :
    (oracleLift M).Accepts (input2 x y) ↔ M.Accepts (input1 x) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t
      rw [← oracleLift_config_defined M x y t]
      exact h.1 t
    · intro j N
      obtain ⟨t,d,hd,hN⟩ := h.2.1 0 N
      obtain ⟨c,hc,rfl⟩ := oracleLift_config_inv M x y t d hd
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      exact ⟨t,c,hc,hN⟩
    · intro N
      obtain ⟨t,d,hd,hN⟩ := h.2.2 N
      obtain ⟨c,hc,rfl⟩ := oracleLift_config_inv M x y t d hd
      exact ⟨t,c,hc,hN⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t
      rw [oracleLift_config_defined M x y t]
      exact h.1 t
    · intro _j N
      obtain ⟨t,c,hc,hN⟩ := h.2.1 0 N
      exact ⟨t,oracleConfig M c,oracleLift_config_some M x y t c hc,hN⟩
    · intro N
      obtain ⟨t,c,hc,hN⟩ := h.2.2 N
      exact ⟨t,oracleConfig M c,oracleLift_config_some M x y t c hc,hN⟩

private theorem oracleLift_computes_iff {b : ℕ} (M : Transducer b 1)
    (x y z : ℕ → Fin b) :
    (oracleLift M).Computes (input2 x y) z ↔ M.Computes (input1 x) z := by
  constructor
  · intro h
    refine ⟨(oracleLift_accepts_iff M x y).mp h.1,?_⟩
    intro t c hc
    exact h.2 t (oracleConfig M c) (oracleLift_config_some M x y t c hc)
  · intro h
    refine ⟨(oracleLift_accepts_iff M x y).mpr h.1,?_⟩
    intro t d hd
    obtain ⟨c,hc,rfl⟩ := oracleLift_config_inv M x y t d hd
    exact h.2 t c hc

private theorem oracleLift_compressor {b : ℕ} (M : Transducer b 1)
    (hM : OneToOne M) : Compressor (oracleLift M) := by
  intro x x' y z hx hx'
  exact hM x x' z ((oracleLift_computes_iff M x y z).mp hx)
    ((oracleLift_computes_iff M x' y z).mp hx')

/-- The ratio at every time, including undefined configurations
and the zero-denominator convention, is unchanged. -/
private theorem oracleLift_ratio {b : ℕ} (M : Transducer b 1)
    (x y : ℕ → Fin b) :
    (oracleLift M).ratio Nat.two_pos (input2 x y) =
      M.ratio Nat.one_pos (input1 x) := by
  unfold Transducer.ratio
  apply congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop)
  funext t
  rw [oracleLift_config]
  cases M.config (input1 x) t <;> rfl

/-- Every accepted unary compressor is also available with an
ignored oracle, without any change of compression ratio. -/
theorem rhoCond_le_rho {b : ℕ} (x y : ℕ → Fin b) : rhoCond x y ≤ rho x := by
  unfold rho
  apply le_iInf
  intro M
  apply le_iInf
  intro hM
  apply le_iInf
  intro hx
  have hc : Compressor (oracleLift M) := oracleLift_compressor M hM
  have ha : (oracleLift M).Accepts (input2 x y) :=
    (oracleLift_accepts_iff M x y).mpr hx
  calc
    rhoCond x y≤(oracleLift M).ratio Nat.two_pos (input2 x y) := by
      unfold rhoCond
      apply iInf_le_of_le (oracleLift M)
      apply iInf_le_of_le hc
      exact iInf_le _ ha
    _=M.ratio Nat.one_pos (input1 x) := oracleLift_ratio M x y

/-- The conditional ratio is nonnegative in the extended
nonnegative real numbers. -/
theorem rhoCond_nonneg {b : ℕ} (x y : ℕ → Fin b) : 0 ≤ rhoCond x y :=
  zero_le

end Agafonov.Becher
