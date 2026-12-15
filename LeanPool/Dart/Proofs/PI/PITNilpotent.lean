/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIPrimeUniformDimension
public import LeanPool.Dart.Proofs.RingProperties.P97.Def
public import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # PI rings: left and right T-nilpotence of an ideal coincide

**Theorem** (V. T. Markov, *On B-rings with a polynomial identity*, Trudy Sem. Petrovsk. **7**
(1981) 232–238; Engl. transl. J. Soviet Math. **31** (1985) 3238–3242, **Proposition 1.7**, proof in
§3).  A ring without `1` satisfying a multilinear identity is right T-nilpotent iff it is left
T-nilpotent.  Here the "ring without `1`" is a two-sided ideal `J` of a unital ring `A`, taken
modulo a two-sided ideal `K` (so the induction can pass to quotients), and the identity is any
multilinear `∑_σ c_σ x_{σ0} ⋯ x_{σ(d-1)}` with `c_1 = 1` (Markov asks for coefficients `±1`; only
`c_1 = 1` is used).  Consequence: `P51 R → (P97.right R ↔ P97.left R)`.

**Proof** (Markov's, with the transfinite annihilator series replaced by a single "killed" ideal).
Write `rChain a x n = x a₀ ⋯ a_{n-1}` and `lChain a x n = a_{n-1} ⋯ a₀ x`.  Assume every
`rChain`-product of elements of `J` eventually lies in `K` (`IdxNil`); we show the same for every
`lChain`-product (`RevNil`).  Let `S = kill K` be the elements `x` with every `lChain a x n`
eventually in `K` (`a` in `J`): a two-sided ideal containing `K`, with `J x ⊆ S → x ∈ S`, and
`RevNil` holds once `J ⊆ S`.  If `x ∈ J \ S`, then by `IdxNil` some `y ∈ J \ S` has `y J ⊆ S`
(otherwise build `x z₁ z₂ ⋯ ∉ S` forever).  Peeling the last variable of the identity
(`partialPI`), `f_m(r) y ∈ S` for all such `y`, i.e. `f_m` vanishes modulo
`annI K = {x | x y ∈ S for all y ∈ J with y J ⊆ S}`; by induction on `m`, `RevNil` holds modulo
`annI K`.  But from `y ∈ J \ S` with `y J ⊆ S` one builds `r_n ⋯ r₁ y ∉ S` forever (as `J w ⊆ S`
forces `w ∈ S`), while some `r_n ⋯ r₁ ∈ annI K` gives `r_n ⋯ r₁ y ∈ S`.  The base `m = 0` is
`f_0 = c_1 = 1 ∈ K`. -/

@[expose] public section



namespace DartLean

namespace PITNil

open MulOpposite

variable {A : Type*} [Ring A]

/-- `lChain a x n = a (n-1) * ⋯ * a 0 * x`. -/
def lChain (a : ℕ → A) (x : A) : ℕ → A
  | 0 => x
  | n + 1 => a n * lChain a x n

/-- `rChain a x n = x * a 0 * ⋯ * a (n-1)`. -/
def rChain (a : ℕ → A) (x : A) : ℕ → A
  | 0 => x
  | n + 1 => rChain a x n * a n

@[simp] theorem lChain_zero (a : ℕ → A) (x : A) : lChain a x 0 = x := rfl

@[simp] theorem lChain_succ (a : ℕ → A) (x : A) (n : ℕ) :
    lChain a x (n + 1) = a n * lChain a x n := rfl

@[simp] theorem rChain_zero (a : ℕ → A) (x : A) : rChain a x 0 = x := rfl

@[simp] theorem rChain_succ (a : ℕ → A) (x : A) (n : ℕ) :
    rChain a x (n + 1) = rChain a x n * a n := rfl

theorem lChain_mul (a : ℕ → A) (u x : A) (n : ℕ) : lChain a (u * x) n = lChain a u n * x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, mul_assoc]

theorem lChain_add (a : ℕ → A) (x y : A) (n : ℕ) :
    lChain a (x + y) n = lChain a x n + lChain a y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, mul_add]

theorem lChain_neg (a : ℕ → A) (x : A) (n : ℕ) : lChain a (-x) n = -lChain a x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem lChain_shift (a : ℕ → A) (x : A) (n : ℕ) :
    lChain a x (n + 1) = lChain (fun i => a (i + 1)) (a 0 * x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lChain_succ, ih]; rfl

theorem rChain_shift (a : ℕ → A) (x : A) (n : ℕ) :
    rChain a x (n + 1) = rChain (fun i => a (i + 1)) (x * a 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rChain_succ, ih]; rfl

theorem op_lChain (a : ℕ → A) (x : A) (n : ℕ) :
    op (lChain a x n) = rChain (fun i => op (a i)) (op x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem op_rChain (a : ℕ → A) (x : A) (n : ℕ) :
    op (rChain a x n) = lChain (fun i => op (a i)) (op x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem rChain_one_eq_prod (a : ℕ → A) (n : ℕ) :
    rChain a 1 n = (List.ofFn fun i : Fin n => a i).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rChain_succ, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    rfl

theorem lChain_mem_add {K : TwoSidedIdeal A} {a : ℕ → A} {x : A} {n : ℕ}
    (h : lChain a x n ∈ K) (k : ℕ) : lChain a x (n + k) ∈ K := by
  induction k with
  | zero => exact h
  | succ k ih => exact K.mul_mem_left _ _ ih

/-- Dependent choice, right-multiplicative form. -/
theorem exists_seq_right (J : Set A) (P : A → Prop) (step : ∀ w, P w → ∃ r ∈ J, P (w * r))
    {x : A} (hx : P x) : ∃ a : ℕ → A, (∀ i, a i ∈ J) ∧ ∀ n, P (rChain a x n) := by
  choose f hfJ hfP using fun w : {w // P w} => step w.val w.property
  let seq : ℕ → {w // P w} := fun n =>
    Nat.rec ⟨x, hx⟩ (fun _ w => (⟨w.val * f w, hfP w⟩ : {w // P w})) n
  have key : ∀ n, (seq n).val = rChain (fun n => f (seq n)) x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· * f (seq n)) ih
  exact ⟨fun n => f (seq n), fun n => hfJ _, fun n => key n ▸ (seq n).property⟩

/-- Dependent choice, left-multiplicative form. -/
theorem exists_seq_left (J : Set A) (P : A → Prop) (step : ∀ w, P w → ∃ r ∈ J, P (r * w))
    {x : A} (hx : P x) : ∃ a : ℕ → A, (∀ i, a i ∈ J) ∧ ∀ n, P (lChain a x n) := by
  choose f hfJ hfP using fun w : {w // P w} => step w.val w.property
  let seq : ℕ → {w // P w} := fun n =>
    Nat.rec ⟨x, hx⟩ (fun _ w => (⟨f w * w.val, hfP w⟩ : {w // P w})) n
  have key : ∀ n, (seq n).val = lChain (fun n => f (seq n)) x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (f (seq n) * ·) ih
  exact ⟨fun n => f (seq n), fun n => hfJ _, fun n => key n ▸ (seq n).property⟩

variable (J : Set A)

/-- `J` is left T-nilpotent modulo `K` in the index-order spelling of `P97.left`:
every product `a 0 * ⋯ * a (n-1)` of a sequence in `J` eventually lies in `K`. -/
def IdxNil (K : TwoSidedIdeal A) : Prop :=
  ∀ a : ℕ → A, (∀ i, a i ∈ J) → ∃ n, rChain a 1 n ∈ K

/-- The reverse-order version: every `a (n-1) * ⋯ * a 0` eventually lies in `K`. -/
def RevNil (K : TwoSidedIdeal A) : Prop :=
  ∀ a : ℕ → A, (∀ i, a i ∈ J) → ∃ n, lChain a 1 n ∈ K

variable {J}

theorem IdxNil.mono {K K' : TwoSidedIdeal A} (h : IdxNil J K) (hle : K ≤ K') : IdxNil J K' :=
  fun a ha => (h a ha).imp fun _ hn => hle hn

variable (hJl : ∀ r x, x ∈ J → r * x ∈ J) (hJr : ∀ x r, x ∈ J → x * r ∈ J)

/-- The elements killed by all left `J`-chains modulo `K`: a two-sided ideal
(Markov's `S(_R R)`, without the transfinite series). -/
def kill (K : TwoSidedIdeal A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ∀ a : ℕ → A, (∀ i, a i ∈ J) → ∃ n, lChain a x n ∈ K}
    (fun a _ => ⟨0, K.zero_mem⟩)
    (by
      intro x y hx hy a ha
      obtain ⟨n, hn⟩ := hx a ha
      obtain ⟨m, hm⟩ := hy a ha
      refine ⟨n + m, ?_⟩
      rw [lChain_add]
      exact K.add_mem (lChain_mem_add hn m) (by rw [add_comm]; exact lChain_mem_add hm n))
    (by
      intro x hx a ha
      obtain ⟨n, hn⟩ := hx a ha
      exact ⟨n, by rw [lChain_neg]; exact K.neg_mem hn⟩)
    (by
      intro r x hx a ha
      classical
      let a' : ℕ → A := fun i => if i = 0 then a 0 * r else a i
      have ha' : ∀ i, a' i ∈ J := by
        intro i
        by_cases hi : i = 0
        · simp only [a', hi, ite_true]; exact hJr _ _ (ha 0)
        · simp only [a', hi, ite_false]; exact ha i
      obtain ⟨n, hn⟩ := hx a' ha'
      refine ⟨n + 1, ?_⟩
      have h1 := lChain_mem_add hn 1
      rw [lChain_shift] at h1 ⊢
      have e : (fun i => a' (i + 1)) = fun i => a (i + 1) := by
        funext i; simp [a']
      rw [e, show a' 0 = a 0 * r by simp [a'], mul_assoc] at h1
      exact h1)
    (by
      intro x r hx a ha
      obtain ⟨n, hn⟩ := hx a ha
      exact ⟨n, by rw [lChain_mul]; exact K.mul_mem_right _ _ hn⟩)

include hJr in
theorem mem_kill {K : TwoSidedIdeal A} {x : A} :
    x ∈ kill hJr K ↔ ∀ a : ℕ → A, (∀ i, a i ∈ J) → ∃ n, lChain a x n ∈ K :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem le_kill (K : TwoSidedIdeal A) : K ≤ kill hJr K :=
  fun _ hx => (mem_kill hJr).mpr fun _ _ => ⟨0, hx⟩

/-- `J x ⊆ kill K → x ∈ kill K`. -/
theorem mem_kill_of_forall {K : TwoSidedIdeal A} {x : A} (h : ∀ r ∈ J, r * x ∈ kill hJr K) :
    x ∈ kill hJr K := by
  rw [mem_kill]
  intro a ha
  obtain ⟨n, hn⟩ := (mem_kill hJr).mp (h (a 0) (ha 0)) (fun i => a (i + 1)) fun i => ha _
  exact ⟨n + 1, by rw [lChain_shift]; exact hn⟩

theorem revNil_of_subset {K : TwoSidedIdeal A} (h : ∀ x ∈ J, x ∈ kill hJr K) : RevNil J K := by
  intro a ha
  obtain ⟨n, hn⟩ := (mem_kill hJr).mp (h (a 0) (ha 0)) (fun i => a (i + 1)) fun i => ha _
  exact ⟨n + 1, by rw [lChain_shift, mul_one]; exact hn⟩

/-- Elements `y ∈ J` with `y J ⊆ kill K` (Markov's `ann(R, R_R)` in `R / S(_R R)`). -/
def Ann (K : TwoSidedIdeal A) : Set A := {y | y ∈ J ∧ ∀ z ∈ J, y * z ∈ kill hJr K}

/-- The ideal `{x | x * Ann K ⊆ kill K}` (Markov's `I`). -/
def annI (K : TwoSidedIdeal A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ∀ y ∈ Ann hJr K, x * y ∈ kill hJr K}
    (fun y _ => by rw [zero_mul]; exact (kill hJr K).zero_mem)
    (fun hx hy y hy' => by rw [add_mul]; exact (kill hJr K).add_mem (hx y hy') (hy y hy'))
    (fun hx y hy => by rw [neg_mul]; exact (kill hJr K).neg_mem (hx y hy))
    (fun {r x} hx y hy => by rw [mul_assoc]; exact (kill hJr K).mul_mem_left _ _ (hx y hy))
    (fun {x r} hx y hy => by
      rw [mul_assoc]
      refine hx (r * y) ⟨hJl r y hy.1, fun z hz => ?_⟩
      rw [mul_assoc]
      exact (kill hJr K).mul_mem_left _ _ (hy.2 z hz))

theorem mem_annI {K : TwoSidedIdeal A} {x : A} :
    x ∈ annI hJl hJr K ↔ ∀ y ∈ Ann hJr K, x * y ∈ kill hJr K :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem kill_le_annI (K : TwoSidedIdeal A) : kill hJr K ≤ annI hJl hJr K :=
  fun _ hx => (mem_annI hJl hJr).mpr fun _ _ => (kill hJr K).mul_mem_right _ _ hx

/-- **Markov's inductive step** (Prop. 1.7, §3): if `J` is index-order T-nilpotent modulo `K`
and reverse-order T-nilpotent modulo `annI K`, it is reverse-order T-nilpotent modulo `K`. -/
theorem revNil_of_revNil_annI {K : TwoSidedIdeal A} (hidx : IdxNil J K)
    (ih : RevNil J (annI hJl hJr K)) : RevNil J K := by
  set S := kill hJr K with hS
  apply revNil_of_subset hJr
  intro x hxJ
  by_contra hxS
  -- some `y ∈ J \ S` with `y J ⊆ S`
  have hy : ∃ y ∈ Ann hJr K, y ∉ S := by
    by_contra hno
    push Not at hno
    obtain ⟨a, haJ, haP⟩ := exists_seq_right J (fun w => w ∈ J ∧ w ∉ S)
      (fun w ⟨hwJ, hwS⟩ => by
        have : ¬ ∀ z ∈ J, w * z ∈ S := fun h => hwS (hno w ⟨hwJ, h⟩)
        push Not at this
        obtain ⟨z, hz, hwz⟩ := this
        exact ⟨z, hz, hJr w z hwJ, hwz⟩) ⟨hxJ, hxS⟩
    classical
    let a' : ℕ → A := fun i => if i = 0 then x else a (i - 1)
    have ha' : ∀ i, a' i ∈ J := by
      intro i
      by_cases hi : i = 0
      · simp only [a', hi, ite_true]; exact hxJ
      · simp only [a', hi, ite_false]; exact haJ _
    obtain ⟨n, hn⟩ := hidx a' ha'
    cases n with
    | zero =>
      exact hxS (le_kill hJr K (by simpa using K.mul_mem_left x 1 hn))
    | succ n =>
      rw [rChain_shift] at hn
      have e : (fun i => a' (i + 1)) = a := by funext i; simp [a']
      rw [e, show a' 0 = x by simp [a'], one_mul] at hn
      exact (haP n).2 (le_kill hJr K hn)
  obtain ⟨y, hyAnn, hyS⟩ := hy
  obtain ⟨r, hrJ, hrP⟩ := exists_seq_left J (fun w => w ∈ Ann hJr K ∧ w ∉ S)
    (fun w ⟨⟨hwJ, hwz⟩, hwS⟩ => by
      have : ¬ ∀ r ∈ J, r * w ∈ S := fun h => hwS (mem_kill_of_forall hJr h)
      push Not at this
      obtain ⟨r, hr, hrw⟩ := this
      refine ⟨r, hr, ⟨hJl r w hwJ, fun z hz => ?_⟩, hrw⟩
      rw [mul_assoc]
      exact S.mul_mem_left _ _ (hwz z hz)) ⟨hyAnn, hyS⟩
  obtain ⟨n, hn⟩ := ih r hrJ
  apply (hrP n).2
  rw [← one_mul y, lChain_mul]
  exact (mem_annI hJl hJr).mp hn y hyAnn

include hJr in
/-- A list of elements of `J` whose `dropLast` contains some `y` with `y J ⊆ S` has product in
`S`. -/
theorem prod_mem_of_mem_dropLast (S : TwoSidedIdeal A) {y : A} (hy : ∀ z ∈ J, y * z ∈ S) :
    ∀ l : List A, (∀ x ∈ l, x ∈ J) → y ∈ l.dropLast → l.prod ∈ S
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: u :: t, hl, h => by
    rw [List.dropLast_cons_cons] at h
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · refine hy _ ?_
      rw [List.prod_cons]
      exact hJr _ _ (hl u (by simp))
    · exact S.mul_mem_left _ _
        (prod_mem_of_mem_dropLast S hy (u :: t) (fun z hz => hl z (List.mem_cons_of_mem _ hz)) h')

include hJr in
open P51 in
/-- **Peeling the last variable**: if `f_{m+1}` maps `J` into the ideal `U`, then
`f_m(V) * y ∈ U` for `V` in `J` and every `y ∈ J` with `y J ⊆ U`. -/
theorem partialPI_mul_mem {U : TwoSidedIdeal A} {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} {m : ℕ}
    (hm : m + 1 ≤ d) (h : ∀ V : Fin d → A, (∀ i, V i ∈ J) → partialPI c (m + 1) hm V ∈ U)
    (V : Fin d → A) (hV : ∀ i, V i ∈ J) {y : A} (hyJ : y ∈ J) (hyz : ∀ z ∈ J, y * z ∈ U) :
    partialPI c m (Nat.le_of_succ_le hm) V * y ∈ U := by
  classical
  set S := U
  set a : Fin d := ⟨m, hm⟩ with ha
  set W := Function.update V a y with hW
  have hWmem : ∀ i, W i ∈ J := by
    intro i
    by_cases hi : i = a
    · subst hi; simpa [hW] using hyJ
    · simpa [hW, Function.update_of_ne hi] using hV i
  have hsplit : ∀ σ : Equiv.Perm (Fin d),
      (List.ofFn fun i : Fin (m + 1) => W (σ (Fin.castLE hm i))).prod =
        (List.ofFn fun i : Fin m => W (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod *
          W (σ a) := by
    intro σ
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl
  have hfix : ∀ σ ∈ fixAbove d m,
      (List.ofFn fun i : Fin m => W (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod =
        (List.ofFn fun i : Fin m => V (σ (Fin.castLE (Nat.le_of_succ_le hm) i))).prod := by
    intro σ hσ
    congr 1
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    have hlt := lt_of_mem_fixAbove hσ (i := Fin.castLE (Nat.le_of_succ_le hm) i) i.isLt
    have hne : σ (Fin.castLE (Nat.le_of_succ_le hm) i) ≠ a := by
      intro h; rw [h] at hlt; simp [ha] at hlt
    simp [hW, Function.update_of_ne hne]
  have hsub : fixAbove d m ⊆ fixAbove d (m + 1) := by
    intro σ hσ
    rw [mem_fixAbove] at hσ ⊢
    exact fun i hi => hσ i (by omega)
  have hfixa : ∀ σ ∈ fixAbove d m, σ a = a := fun σ hσ => mem_fixAbove.mp hσ a le_rfl
  have hrest : ∀ σ ∈ fixAbove d (m + 1) \ fixAbove d m,
      c σ • (List.ofFn fun i : Fin (m + 1) => W (σ (Fin.castLE hm i))).prod ∈ S := by
    intro σ hσ
    rw [Finset.mem_sdiff] at hσ
    have hσa : σ a ≠ a := by
      intro h
      apply hσ.2
      rw [mem_fixAbove]
      intro i hi
      rcases Nat.lt_or_ge (i : ℕ) (m + 1) with h' | h'
      · have : i = a := Fin.ext (by simp [ha]; omega)
        rw [this, h]
      · exact mem_fixAbove.mp hσ.1 i h'
    have hsymm : σ.symm ∈ fixAbove d (m + 1) := by
      rw [mem_fixAbove]
      intro i hi
      rw [Equiv.symm_apply_eq]
      exact (mem_fixAbove.mp hσ.1 i hi).symm
    set j := σ.symm a with hj
    have hjlt : (j : ℕ) < m + 1 := lt_of_mem_fixAbove hsymm (i := a) (by simp [ha])
    have hja : j ≠ a := by
      intro h
      apply hσa
      have : σ j = a := by simp [hj]
      rwa [h] at this
    have hjm : (j : ℕ) < m := by
      have : (j : ℕ) ≠ m := fun h' => hja (Fin.ext (by simp [ha, h']))
      omega
    refine zsmul_mem ?_ _
    refine prod_mem_of_mem_dropLast hJr S hyz _ (fun x hx => ?_) ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hWmem _
    · rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat, List.mem_ofFn]
      refine ⟨⟨j, hjm⟩, ?_⟩
      have e : Fin.castLE hm (Fin.castSucc ⟨(j : ℕ), hjm⟩) = j := Fin.ext rfl
      change W (σ (Fin.castLE hm (Fin.castSucc ⟨(j : ℕ), hjm⟩))) = y
      rw [e, hj, Equiv.apply_symm_apply, hW, Function.update_self]
  have hW0 := h W hWmem
  simp only [partialPI] at hW0
  rw [← Finset.sum_sdiff hsub] at hW0
  have hmain : (∑ σ ∈ fixAbove d m, c σ •
      (List.ofFn fun i : Fin (m + 1) => W (σ (Fin.castLE hm i))).prod) =
        partialPI c m (Nat.le_of_succ_le hm) V * y := by
    rw [partialPI, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hsplit, hfix σ hσ, hfixa σ hσ, smul_mul_assoc]
    simp [hW]
  rw [hmain] at hW0
  have := S.sub_mem hW0 (sum_mem fun σ hσ => hrest σ hσ)
  rwa [add_sub_cancel_left] at this

open P51 in
/-- **Peeling the last variable modulo `annI`**: if `f_{m+1}` vanishes modulo `K` on `J`, then
`f_m` vanishes modulo `annI K` on `J`. -/
theorem partialPI_mem_annI {K : TwoSidedIdeal A} {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} {m : ℕ}
    (hm : m + 1 ≤ d) (h : ∀ V : Fin d → A, (∀ i, V i ∈ J) → partialPI c (m + 1) hm V ∈ K)
    (V : Fin d → A) (hV : ∀ i, V i ∈ J) :
    partialPI c m (Nat.le_of_succ_le hm) V ∈ annI hJl hJr K := by
  rw [mem_annI]
  rintro y ⟨hyJ, hyz⟩
  exact partialPI_mul_mem hJr hm (fun W hW => le_kill hJr K (h W hW)) V hV hyJ hyz

include hJl hJr in
open P51 in
/-- **Markov, Prop. 1.7** (for an ideal `J` modulo `K`): a multilinear identity with `c_1 = 1`
holding on `J` makes index-order T-nilpotence of `J` modulo `K` imply reverse-order
T-nilpotence. -/
theorem revNil_of_idxNil {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin d → A, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {K : TwoSidedIdeal A} (hK : IdxNil J K) : RevNil J K := by
  classical
  have key : ∀ m (hm : m ≤ d) (K : TwoSidedIdeal A),
      (∀ V : Fin d → A, (∀ i, V i ∈ J) → partialPI c m hm V ∈ K) → IdxNil J K → RevNil J K := by
    intro m
    induction m with
    | zero =>
      intro hm K h _ a ha
      refine ⟨0, ?_⟩
      have h0 := h (fun _ => a 0) fun _ => ha 0
      simp only [partialPI] at h0
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at h0
      · simpa [hc] using h0
      · intro σ hσ h1
        exact absurd (Equiv.ext fun i => mem_fixAbove.mp hσ i (Nat.zero_le _)) h1
      · intro h1
        exact absurd (mem_fixAbove.mpr fun _ _ => rfl) h1
    | succ m ih =>
      intro hm K h hK
      exact revNil_of_revNil_annI hJl hJr hK
        (ih (Nat.le_of_succ_le hm) _ (fun V hV => partialPI_mem_annI hJl hJr hm h V hV)
          (hK.mono ((le_kill hJr K).trans (kill_le_annI hJl hJr K))))
  refine key d le_rfl K (fun V _ => ?_) hK
  have h1 : fixAbove d d = Finset.univ :=
    Finset.filter_true_of_mem fun σ _ i hi => absurd i.isLt (by omega)
  simp only [partialPI, h1]
  convert K.zero_mem
  exact hid V

end PITNil

open PITNil MulOpposite

variable {R : Type*} [Ring R]

/-- A PI ring with index-order T-nilpotent radical has reverse-order T-nilpotent radical:
`P51 R → P97.left R → P97.right R`. -/
theorem P97_right_of_P97_left_of_P51 (hPI : P51 R) (h : P97.left R) : P97.right R := by
  obtain ⟨d, c, hc, hid⟩ := P51.Regev.exists_perm_identity hPI
  have hJl : ∀ r x, x ∈ (Ring.jacobson R : Set R) → r * x ∈ (Ring.jacobson R : Set R) :=
    fun r x hx => (Ring.jacobson R).mul_mem_left r hx
  have hJr : ∀ x r, x ∈ (Ring.jacobson R : Set R) → x * r ∈ (Ring.jacobson R : Set R) :=
    fun x r hx => (Ring.jacobson R).mul_mem_right r hx
  have hidx : IdxNil (Ring.jacobson R : Set R) ⊥ := by
    intro a ha
    obtain ⟨n, hn⟩ := h a ha
    exact ⟨n + 1, by rw [rChain_one_eq_prod, hn]; exact (⊥ : TwoSidedIdeal R).zero_mem⟩
  have hrev := revNil_of_idxNil hJl hJr hc hid hidx
  intro g hg
  obtain ⟨n, hn⟩ := hrev (fun i => (g i).unop)
    fun i => TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hg i)
  refine ⟨n, ?_⟩
  rw [TwoSidedIdeal.mem_bot] at hn
  have := op_lChain (fun i => (g i).unop) 1 (n + 1)
  rw [lChain_succ, hn, mul_zero, op_zero, op_one] at this
  simp only [op_unop] at this
  rw [← rChain_one_eq_prod, ← this]

/-- **Markov, Prop. 1.7, for the radical**: in a PI ring the Jacobson radical is right
T-nilpotent iff it is left T-nilpotent. -/
theorem P97_right_iff_left_of_P51 (hPI : P51 R) : P97.right R ↔ P97.left R := by
  refine ⟨fun h => ?_, P97_right_of_P97_left_of_P51 hPI⟩
  exact P97.well_defined (RingEquiv.opOp R).symm
    (P97_right_of_P97_left_of_P51 (P51.symmetric hPI) h)

end DartLean
