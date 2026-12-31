/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.Reals

/-!
# Construction of a Dedekind-Complete Ordered Field Inside Any `N ⊨ ZFC`

We construct an explicit internal Dedekind-complete ordered field `realFieldM N :
  CompleteOrderedFieldM N`
inside any model `N ⊨ ZFC` via the sign-free Landau–Dedekind tower `ℕ_N → ℚ⁺_N → ℝ⁺_N → ℝ_N`:

1. `mulM` on `omegaM N`, giving `NatM N := {x : N // x ∈ₘ omegaM N}` a `CommSemiring` and
  `LinearOrder`.
2. Positive rationals `QPosSet N := (ω⁺ ×ₘ ω⁺) / ~` with `+`, `*`, `⁻¹`, `<`, density,
  and Archimedean steps.
3. Positive Dedekind cuts `RPosSet N ⊆ₘ powersetM (QPosSet N)` with `+`, `*`, `⁻¹`, `⊆`,
  subtraction on `<`,
   and Dedekind supremum given literally by `sUnionM`.
4. Grothendieck difference `RSet N := (RPosSet N ×ₘ RPosSet N) / ~`, yielding
   `realFieldM N : CompleteOrderedFieldM N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section NatMul

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Internal multiplication `a * b` on `omegaM N`, defined via `omega_rec` (`0 ↦ 0`, `k+1 ↦ x
  + a`). -/
noncomputable def mulFuncM (a : N) : N :=
  Classical.choose (omega_rec (emptyM N) (DefFn2.fix_right defFn2_addM a))

lemma mulFuncM_spec (a : N) :
    IsFuncM (mulFuncM a) (omegaM N) (ranM (mulFuncM a)) ∧
    (mulFuncM a ⬝ₘ emptyM N) = emptyM N ∧
    ∀ k : N, k ∈ₘ omegaM N → (mulFuncM a ⬝ₘ succOrdM k) = addM (mulFuncM a ⬝ₘ k) a :=
  Classical.choose_spec (omega_rec (emptyM N) (DefFn2.fix_right defFn2_addM a))

/-- Multiplication of internal natural numbers. -/
noncomputable def mulM (a b : N) : N := mulFuncM a ⬝ₘ b

lemma mulM_zero (a : N) : mulM a (emptyM N) = emptyM N := (mulFuncM_spec a).2.1

lemma mulM_succ (a : N) {b : N} (hb : b ∈ₘ omegaM N) :
    mulM a (succOrdM b) = addM (mulM a b) a := (mulFuncM_spec a).2.2 b hb

lemma defFn2_mulM : DefFn2 N (mulM (N := N)) := by
  -- Graph `mulM a b = c` via unique recursion approximation `f : ω → ω` with `f(0) = 0, f(k+1) =
  -- f(k) + a`:
  have hisMulF : Def2 N (fun a f =>
      IsFuncM f (omegaM N) (ranM f) ∧ (f ⬝ₘ emptyM N) = emptyM N ∧
      ∀ k : N, k ∈ₘ omegaM N → (f ⬝ₘ succOrdM k) = addM (f ⬝ₘ k) a) := by
    have hfn : Def2 N (fun _ f => IsFuncM f (omegaM N) (ranM f)) := by
      have h3 : Def3 N (fun f B A => IsFuncM f A B) :=
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_isFuncM (M :=
          N))).iff_of_equiv fun _ => Iff.rfl
      exact Def2.of_def1_right ((Def1.ex_of_def2 (defFn1_ranM.and (Def2.of_def3_third
        (omegaM N) h3))).iff_of_equiv
        fun f => ⟨fun ⟨r, hr, hf⟩ => hr ▸ hf, fun hf => ⟨ranM f, rfl, hf⟩⟩)
    have h0 : Def2 N (fun _ f => (f ⬝ₘ emptyM N) = emptyM N) :=
      Def2.of_def1_right ((Def1.eq_const (emptyM N)).comp_fn (DefFn2.fix_right defFn2_appM
        (emptyM N)))
    have happ_succ : Def3 N (fun f k y => (f ⬝ₘ succOrdM k) = y) :=
      (Definable.ex ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_succOrdM).and
        (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM))).iff_of_equiv
        fun xs => by
          constructor
          · rintro ⟨s, hs, h⟩
            change succOrdM (xs 1) = s at hs; change (xs 0 ⬝ₘ s) = xs 2 at h
            rw [← hs] at h; exact h
          · intro h; exact ⟨succOrdM (xs 1), rfl, h⟩
    have hst : Def3 N (fun a f k => (f ⬝ₘ succOrdM k) = addM (f ⬝ₘ k) a) := by
      have h1 : Definable N (k := 5) (fun zs => (zs 1 ⬝ₘ succOrdM (zs 2)) = zs 3) :=
        Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) happ_succ
      have h2 : Definable N (k := 5) (fun zs => (zs 1 ⬝ₘ zs 2) = zs 4) :=
        Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 5)) defFn2_appM
      have h3 : Definable N (k := 5) (fun zs => addM (zs 4) (zs 0) = zs 3) :=
        Definable.reindex (g := (![4, 0, 3] : Fin 3 → Fin 5)) defFn2_addM
      exact (Definable.ex (Definable.ex (h1.and (h2.and h3)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨x, y, e1, e2, e3⟩
          change (xs 1 ⬝ₘ succOrdM (xs 2)) = x at e1
          change (xs 1 ⬝ₘ xs 2) = y at e2
          change addM y (xs 0) = x at e3
          rw [e1, ← e3, e2]
        · intro h; exact ⟨_, _, rfl, rfl, h.symm⟩
    exact hfn.and (h0.and (Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const (omegaM N))).imp hst)))
  have huniq : ∀ a f₁ f₂ : N,
      (IsFuncM f₁ (omegaM N) (ranM f₁) ∧ (f₁ ⬝ₘ emptyM N) = emptyM N ∧
        ∀ k : N, k ∈ₘ omegaM N → (f₁ ⬝ₘ succOrdM k) = addM (f₁ ⬝ₘ k) a) →
      (IsFuncM f₂ (omegaM N) (ranM f₂) ∧ (f₂ ⬝ₘ emptyM N) = emptyM N ∧
        ∀ k : N, k ∈ₘ omegaM N → (f₂ ⬝ₘ succOrdM k) = addM (f₂ ⬝ₘ k) a) → f₁ = f₂ :=
          fun a f₁ f₂ h1 h2 => by
    have hP : Def1 N (fun k => (f₁ ⬝ₘ k) = (f₂ ⬝ₘ k)) :=
      DefFn1.eq_fn (DefFn2.fix_left defFn2_appM f₁) (DefFn2.fix_left defFn2_appM f₂)
    have hag : ∀ k : N, k ∈ₘ omegaM N → (f₁ ⬝ₘ k) = (f₂ ⬝ₘ k) :=
      omegaM_ind hP (h1.2.1.trans h2.2.1.symm) fun k hk ih => by rw [h1.2.2 k hk, h2.2.2 k hk, ih]
    have hran : ranM f₁ = ranM f₂ := extM fun y => by
      rw [mem_ranM, mem_ranM]
      constructor
      · rintro ⟨k, hk⟩
        have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (h1.1.1 _ hk)).1
        have hy : y = (f₁ ⬝ₘ k) := (appM_eq_of_mem h1.1 hk).symm
        exact ⟨k, by rw [hy, hag k hkω]; exact opairM_appM_mem h2.1 hkω⟩
      · rintro ⟨k, hk⟩
        have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (h2.1.1 _ hk)).1
        have hy : y = (f₂ ⬝ₘ k) := (appM_eq_of_mem h2.1 hk).symm
        exact ⟨k, by rw [hy, ← hag k hkω]; exact opairM_appM_mem h1.1 hkω⟩
    exact func_extM h1.1 (hran ▸ h2.1) hag
  have h4 : Definable N (k := 4) (fun xs =>
      (IsFuncM (xs 3) (omegaM N) (ranM (xs 3)) ∧ (xs 3 ⬝ₘ emptyM N) = emptyM N ∧
        ∀ k : N, k ∈ₘ omegaM N → (xs 3 ⬝ₘ succOrdM k) = addM (xs 3 ⬝ₘ k) (xs 0)) ∧
      (xs 3 ⬝ₘ xs 1) = xs 2) :=
    (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hisMulF).and
      (Definable.reindex (g := (![3, 1, 2] : Fin 3 → Fin 4)) defFn2_appM)
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨f, hf, heq⟩
      have hfeq : f = mulFuncM (xs 0) := huniq (xs 0) f (mulFuncM (xs 0)) hf (mulFuncM_spec (xs 0))
      change (f ⬝ₘ xs 1) = xs 2 at heq
      rw [hfeq] at heq; exact heq
    · intro h; exact ⟨mulFuncM (xs 0), mulFuncM_spec (xs 0), h⟩

lemma mulM_mem_omegaM {a b : N} (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N) :
    mulM a b ∈ₘ omegaM N := by
  have hP : Def1 N (fun b => mulM a b ∈ₘ omegaM N) :=
    (Def1.mem_const (omegaM N)).comp_fn (DefFn2.fix_left defFn2_mulM a)
  refine omegaM_ind hP (by rw [mulM_zero]; exact mem_omegaM_zero) (fun m hm ih => ?_) b hb
  rw [mulM_succ a hm]; exact addM_mem_omegaM ih ha

lemma mulM_zero_left {b : N} (hb : b ∈ₘ omegaM N) : mulM (emptyM N) b = emptyM N := by
  have hP : Def1 N (fun b => mulM (emptyM N) b = emptyM N) :=
    (Def1.eq_const (emptyM N)).comp_fn (DefFn2.fix_left defFn2_mulM (emptyM N))
  refine omegaM_ind hP (mulM_zero _) (fun m hm ih => ?_) b hb
  rw [mulM_succ _ hm, ih, addM_zero]

lemma mulM_one {a : N} (ha : a ∈ₘ omegaM N) : mulM a (succOrdM (emptyM N)) = a := by
  rw [mulM_succ a mem_omegaM_zero, mulM_zero, addM_zero_left ha]

lemma mulM_succ_left {a b : N} (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N) :
    mulM (succOrdM a) b = addM (mulM a b) b := by
  have hP : Def1 N (fun b => mulM (succOrdM a) b = addM (mulM a b) b) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_mulM (succOrdM a))
      (DefFn1.comp2 (h := addM) (DefFn2.fix_left defFn2_mulM a) Def2.eq defFn2_addM)
  refine omegaM_ind hP (by rw [mulM_zero, mulM_zero, addM_zero]) (fun m hm ih => ?_) b hb
  rw [mulM_succ _ hm, ih, mulM_succ _ hm, addM_succ _ ha, addM_succ _ hm,
      addM_assoc hm ha, addM_comm hm ha, ← addM_assoc ha hm]

lemma mulM_comm {a b : N} (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N) : mulM a b = mulM b a := by
  have hP : Def1 N (fun b => mulM a b = mulM b a) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_mulM a) (DefFn2.fix_right defFn2_mulM a)
  refine omegaM_ind hP (by rw [mulM_zero, mulM_zero_left ha]) (fun m hm ih => ?_) b hb
  rw [mulM_succ a hm, ih, mulM_succ_left hm ha]

lemma mulM_left_distrib {a b c : N} (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N) (hc : c ∈ₘ omegaM N) :
    mulM a (addM b c) = addM (mulM a b) (mulM a c) := by
  have hP : Def1 N (fun c => mulM a (addM b c) = addM (mulM a b) (mulM a c)) :=
    DefFn1.eq_fn (DefFn1.comp (DefFn2.fix_left defFn2_addM b) (DefFn2.fix_left defFn2_mulM a))
      (DefFn1.comp (DefFn2.fix_left defFn2_mulM a) (DefFn2.fix_left defFn2_addM (mulM a b)))
  refine omegaM_ind hP (by rw [addM_zero, mulM_zero, addM_zero]) (fun m hm ih => ?_) c hc
  rw [addM_succ b hm, mulM_succ a (addM_mem_omegaM hb hm), ih, mulM_succ a hm,
      addM_assoc (mulM_mem_omegaM ha hm) ha]

lemma mulM_assoc {a b c : N} (ha : a ∈ₘ omegaM N) (hb : b ∈ₘ omegaM N) (hc : c ∈ₘ omegaM N) :
    mulM (mulM a b) c = mulM a (mulM b c) := by
  have hP : Def1 N (fun c => mulM (mulM a b) c = mulM a (mulM b c)) :=
    DefFn1.eq_fn (DefFn2.fix_left defFn2_mulM (mulM a b))
      (DefFn1.comp (DefFn2.fix_left defFn2_mulM b) (DefFn2.fix_left defFn2_mulM a))
  refine omegaM_ind hP (by rw [mulM_zero, mulM_zero, mulM_zero]) (fun m hm ih => ?_) c hc
  rw [mulM_succ _ hm, ih, mulM_succ b hm, mulM_left_distrib ha (mulM_mem_omegaM hb hm) hb]

/-- Wrapper type `NatM N := {x : N // x ∈ₘ omegaM N}` as a Mathlib `CommSemiring` + `LinearOrder`!
-/
structure NatM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] where
  /-- The von Neumann ordinal representing the internal natural number. -/
  val : N
  mem : val ∈ₘ omegaM N

namespace NatM

@[ext] lemma ext {a b : NatM N} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

noncomputable instance : Zero (NatM N) := ⟨⟨emptyM N, mem_omegaM_zero⟩⟩
noncomputable instance : One (NatM N) := ⟨⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero⟩⟩
noncomputable instance : Add (NatM N) := ⟨fun a b => ⟨addM a.val b.val, addM_mem_omegaM a.mem
  b.mem⟩⟩
noncomputable instance : Mul (NatM N) := ⟨fun a b => ⟨mulM a.val b.val, mulM_mem_omegaM a.mem
  b.mem⟩⟩
instance : LE (NatM N) := ⟨fun a b => a.val ⊆ₘ b.val⟩
instance : LT (NatM N) := ⟨fun a b => a.val ∈ₘ b.val⟩

noncomputable instance : CommSemiring (NatM N) where
  add := (· + ·)
  add_assoc := fun a b c => ext (addM_assoc b.mem c.mem)
  zero := 0
  zero_add := fun a => ext (addM_zero_left a.mem)
  add_zero := fun a => ext (addM_zero a.val)
  nsmul := nsmulRec
  add_comm := fun a b => ext (addM_comm a.mem b.mem)
  mul := (· * ·)
  left_distrib := fun a b c => ext (mulM_left_distrib a.mem b.mem c.mem)
  right_distrib := fun a b c => ext (by
    change mulM (addM a.val b.val) c.val = addM (mulM a.val c.val) (mulM b.val c.val)
    rw [mulM_comm (addM_mem_omegaM a.mem b.mem) c.mem, mulM_left_distrib c.mem a.mem b.mem,
        mulM_comm c.mem a.mem, mulM_comm c.mem b.mem])
  zero_mul := fun a => ext (mulM_zero_left a.mem)
  mul_zero := fun a => ext (mulM_zero a.val)
  mul_assoc := fun a b c => ext (mulM_assoc a.mem b.mem c.mem)
  one := 1
  one_mul := fun a => ext (by
    change mulM (succOrdM (emptyM N)) a.val = a.val
    rw [mulM_comm (mem_omegaM_succ mem_omegaM_zero) a.mem]; exact mulM_one a.mem)
  mul_one := fun a => ext (mulM_one a.mem)
  mul_comm := fun a b => ext (mulM_comm a.mem b.mem)

noncomputable instance : LinearOrder (NatM N) := by
  classical
  exact {
    le := (· ≤ ·)
    lt := (· < ·)
    le_refl := fun a => subM_refl a.val
    le_trans := fun _ _ _ => subM_trans
    le_antisymm := fun a b h1 h2 => ext (extM fun z => ⟨h1 z, h2 z⟩)
    le_total := fun a b => by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal a.mem) (isOrdinalM_mem
        omegaM_isOrdinal b.mem) with h | h | h
      · exact Or.inl ((isOrdinalM_mem omegaM_isOrdinal b.mem).1 a.val h)
      · exact Or.inl (by change a.val ⊆ₘ b.val; rw [h]; exact subM_refl _)
      · exact Or.inr ((isOrdinalM_mem omegaM_isOrdinal a.mem).1 b.val h)
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro h
        refine ⟨(isOrdinalM_mem omegaM_isOrdinal b.mem).1 a.val h, fun hba => mem_irreflM a.val
          (hba a.val h)⟩
      · rintro ⟨hab, hn⟩
        rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal a.mem) (isOrdinalM_mem
          omegaM_isOrdinal b.mem)).mp hab with h | h
        · exact h
        · exact (hn (by change b.val ⊆ₘ a.val; rw [h]; exact subM_refl _)).elim
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _
  }

lemma zero_lt_of_ne_zero {a : NatM N} (ha : a ≠ 0) : (0 : NatM N) < a := by
  rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal a.mem) with h | h | h
  · exact h
  · exact (ha (ext h.symm)).elim
  · exact (notMem_emptyM _ h).elim

lemma add_lt_add_left' {a b : NatM N} (h : a < b) (c : NatM N) : c + a < c + b :=
  addM_lt_addM_left c.mem a.mem b.mem h

lemma add_lt_add_right' {a b : NatM N} (h : a < b) (c : NatM N) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left' h c

lemma mul_pos' {a b : NatM N} (ha : 0 < a) (hb : 0 < b) : (0 : NatM N) < a * b := by
  have hP : Def1 N (fun b => emptyM N ∈ₘ b → emptyM N ∈ₘ mulM a.val b) :=
    (Def1.const_mem (emptyM N)).imp ((Def1.const_mem (emptyM N)).comp_fn (DefFn2.fix_left
      defFn2_mulM a.val))
  refine omegaM_ind hP (fun h => (notMem_emptyM _ h).elim) (fun m hm _ _ => ?_) b.val b.mem hb
  rw [mulM_succ a.val hm]
  have hlt := addM_lt_addM_left (mulM_mem_omegaM a.mem hm) mem_omegaM_zero a.mem ha
  rw [addM_zero] at hlt
  rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem omegaM_isOrdinal (mulM_mem_omegaM a.mem
    hm)) with h0 | h0 | h0
  · exact ord_mem_trans (isOrdinalM_mem omegaM_isOrdinal (addM_mem_omegaM (mulM_mem_omegaM a.mem
    hm) a.mem)) h0 hlt
  · rw [← h0] at hlt ⊢; exact hlt
  · exact (notMem_emptyM _ h0).elim

lemma mul_lt_mul_of_pos_right' {a b c : NatM N} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hex : ∃ d : NatM N, 0 < d ∧ a + d = b := by
    have hP : Def1 N (fun b => a.val ∈ₘ b → ∃ d : N, d ∈ₘ omegaM N ∧ emptyM N ∈ₘ d ∧ addM a.val d
      = b) := by
      have h3 : Def3 N (fun b d _ => d ∈ₘ omegaM N ∧ emptyM N ∈ₘ d ∧ addM a.val d = b) :=
        (Def3.of_def1_1 (Def1.mem_const (omegaM N))).and
          ((Def3.of_def1_1 (Def1.const_mem (emptyM N))).and (Def3.of_def2_01 (DefFn2.fix_left
            defFn2_addM a.val).swap))
      exact (Def1.const_mem a.val).imp (Def1.ex_of_def2 (Def2.of_def3_third (emptyM N) h3))
    obtain ⟨d, hdω, hd0, hEq⟩ := omegaM_ind hP (fun h => (notMem_emptyM _ h).elim)
      (fun m hm ih ham => by
        rcases mem_succOrdM.mp ham with rfl | ham'
        · exact ⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero, mem_succOrdM.mpr
          (Or.inl rfl),
            by rw [addM_succ _ mem_omegaM_zero, addM_zero]⟩
        · obtain ⟨d, hdω, hd0, hEq⟩ := ih ham'
          exact ⟨succOrdM d, mem_omegaM_succ hdω,
            mem_succOrdM.mpr (Or.inr hd0), by rw [addM_succ _ hdω, hEq]⟩) b.val b.mem hab
    exact ⟨⟨d, hdω⟩, hd0, ext hEq⟩
  obtain ⟨d, hd0, rfl⟩ := hex
  rw [right_distrib]
  have hdc : 0 < d * c := mul_pos' hd0 hc
  have hlt := add_lt_add_left' hdc (a * c)
  rwa [add_zero] at hlt

lemma mul_right_cancel' {a b c : NatM N} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  rcases lt_trichotomy a b with hlt | hEq | hgt
  · exact (ne_of_lt (mul_lt_mul_of_pos_right' hlt hc) h).elim
  · exact hEq
  · exact (ne_of_gt (mul_lt_mul_of_pos_right' hgt hc) h).elim

lemma mul_lt_mul_of_pos_left' {a b c : NatM N} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_of_pos_right' hab hc

lemma le_add_right' (a b : NatM N) : a ≤ a + b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero]
  · have hlt := add_lt_add_left' (zero_lt_of_ne_zero hb) a
    rw [add_zero] at hlt
    exact le_of_lt hlt

lemma add_right_cancel' {a b c : NatM N} (h : a + c = b + c) : a = b :=
  ext (addM_cancel_right a.mem b.mem c.mem (congrArg NatM.val h))

lemma add_left_cancel' {a b c : NatM N} (h : c + a = c + b) : a = b :=
  ext (addM_cancel_left c.mem a.mem b.mem (congrArg NatM.val h))

end NatM

end NatMul

/-! ### 2. Positive Rationals `ℚ⁺_N` Inside `N ⊨ ZFC` -/

section QPos

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Positive internal natural numbers `ω⁺ := omegaM N \ {∅}`. -/
noncomputable def omegaPosM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  omegaM N \ₘ singM (emptyM N)

lemma mem_omegaPosM {x : N} : x ∈ₘ omegaPosM N ↔ x ∈ₘ omegaM N ∧ x ≠ emptyM N := by
  rw [omegaPosM, mem_sdiffM, mem_singM]

/-- Equivalence class `[(a, b)]` of positive fraction `a / b` inside `N`. -/
noncomputable def qClassM (a b : N) : N :=
  sepM (omegaPosM N ×ₘ omegaPosM N)
    (DefFn1.eq_fn
      (DefFn1.comp defFn1_sndM (DefFn2.fix_left defFn2_mulM a))
      (DefFn1.comp defFn1_fstM (DefFn2.fix_left defFn2_mulM b)))

lemma mem_qClassM {a b p : N} :
    p ∈ₘ qClassM a b ↔
      ∃ c d : N, c ∈ₘ omegaPosM N ∧ d ∈ₘ omegaPosM N ∧ p = opairM c d ∧ mulM a d = mulM b c := by
  unfold qClassM
  rw [mem_sepM, mem_prodM]
  constructor
  · rintro ⟨⟨c, hc, d, hd, rfl⟩, heq⟩
    rw [fstM_opairM, sndM_opairM] at heq
    exact ⟨c, d, hc, hd, rfl, heq⟩
  · rintro ⟨c, d, hc, hd, rfl, heq⟩
    exact ⟨⟨c, hc, d, hd, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact heq⟩

lemma defFn2_qClassM : DefFn2 N (qClassM (N := N)) := by
  have h4 : Definable N (k := 4) (fun xs => xs 3 ∈ₘ xs 2 ↔
      xs 3 ∈ₘ (omegaPosM N ×ₘ omegaPosM N) ∧ mulM (xs 0) (sndM (xs 3)) = mulM (xs 1) (fstM
        (xs 3))) := by
    have hl : Definable N (k := 4) (fun xs => xs 3 ∈ₘ xs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have hr1 : Definable N (k := 4) (fun xs => xs 3 ∈ₘ (omegaPosM N ×ₘ omegaPosM N)) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (omegaPosM N ×ₘ omegaPosM N))
    have hr2 : Definable N (k := 4) (fun xs => mulM (xs 0) (sndM (xs 3)) = mulM (xs 1) (fstM
      (xs 3))) := by
      have hm1 : Definable N (k := 7) (fun ys => sndM (ys 3) = ys 4) :=
        Definable.reindex (g := (![3, 4] : Fin 2 → Fin 7)) defFn1_sndM
      have hm2 : Definable N (k := 7) (fun ys => fstM (ys 3) = ys 5) :=
        Definable.reindex (g := (![3, 5] : Fin 2 → Fin 7)) defFn1_fstM
      have hm3 : Definable N (k := 7) (fun ys => mulM (ys 0) (ys 4) = ys 6) :=
        Definable.reindex (g := (![0, 4, 6] : Fin 3 → Fin 7)) defFn2_mulM
      have hm4 : Definable N (k := 7) (fun ys => mulM (ys 1) (ys 5) = ys 6) :=
        Definable.reindex (g := (![1, 5, 6] : Fin 3 → Fin 7)) defFn2_mulM
      exact (Definable.ex (Definable.ex (Definable.ex (hm1.and (hm2.and
        (hm3.and hm4)))))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨s, f, m, e1, e2, e3, e4⟩
          change sndM (xs 3) = s at e1; change fstM (xs 3) = f at e2
          change mulM (xs 0) s = m at e3; change mulM (xs 1) f = m at e4
          rw [← e1] at e3; rw [← e2] at e4; exact e3.trans e4.symm
        · intro h; exact ⟨sndM (xs 3), fstM (xs 3), mulM (xs 0) (sndM (xs 3)), rfl, rfl, rfl,
          h.symm⟩
    exact hl.iff (hr1.and hr2)
  exact (Definable.all h4).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro p
      have hp := h p
      change (p ∈ₘ xs 2 ↔ p ∈ₘ (omegaPosM N ×ₘ omegaPosM N) ∧ mulM (xs 0) (sndM p) = mulM (xs 1)
        (fstM p)) at hp
      rw [qClassM, mem_sepM]; exact hp.symm
    · intro h p
      change (p ∈ₘ xs 2 ↔ p ∈ₘ (omegaPosM N ×ₘ omegaPosM N) ∧ mulM (xs 0) (sndM p) = mulM (xs 1)
        (fstM p))
      rw [← h, qClassM, mem_sepM]

/-- The internal set `QPosSet N` of all positive rationals. -/
noncomputable def QPosSet (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  imageM (omegaPosM N ×ₘ omegaPosM N)
    (DefFn1.comp2 (h := qClassM) defFn1_fstM defFn1_sndM defFn2_qClassM)

lemma mem_QPosSet {q : N} :
    q ∈ₘ QPosSet N ↔ ∃ a b : N, a ∈ₘ omegaPosM N ∧ b ∈ₘ omegaPosM N ∧ q = qClassM a b := by
  unfold QPosSet
  rw [mem_imageM]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_prodM.mp hp with ⟨a, ha, b, hb, rfl⟩
    rw [fstM_opairM, sndM_opairM]
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨opairM a b, opairM_mem_prodM.mpr ⟨ha, hb⟩, by rw [fstM_opairM, sndM_opairM]⟩

/-- Element wrapper for `QPosSet N`. -/
structure QPosM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] where
  /-- The internal equivalence class representing the positive rational number. -/
  val : N
  mem : val ∈ₘ QPosSet N

namespace QPosM

@[ext] lemma ext {p q : QPosM N} (h : p.val = q.val) : p = q := by cases p; cases q; cases h; rfl

/-- The positive rational represented by an internal fraction. -/
noncomputable def frac (a b : NatM N) (ha : 0 < a) (hb : 0 < b) : QPosM N :=
  ⟨qClassM a.val b.val, mem_QPosSet.mpr ⟨a.val, b.val,
    mem_omegaPosM.mpr ⟨a.mem, fun h => notMem_emptyM (emptyM N) (by
      have h' : emptyM N ∈ₘ a.val := ha
      rwa [h] at h')⟩,
    mem_omegaPosM.mpr ⟨b.mem, fun h => notMem_emptyM (emptyM N) (by
      have h' : emptyM N ∈ₘ b.val := hb
      rwa [h] at h')⟩, rfl⟩⟩

@[simp] lemma frac_val (a b : NatM N) (ha : 0 < a) (hb : 0 < b) :
    (frac a b ha hb).val = qClassM a.val b.val := rfl

lemma frac_eq_iff {a b c d : NatM N} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    frac a b ha hb = frac c d hc hd ↔ a * d = b * c := by
  have h1 : ∀ {x : NatM N}, 0 < x → x.val ≠ emptyM N := fun {x} hx h =>
    notMem_emptyM (emptyM N) (by have h' : emptyM N ∈ₘ x.val := hx; rwa [h] at h')
  have ha' : a.val ∈ₘ omegaPosM N := mem_omegaPosM.mpr ⟨a.mem, h1 ha⟩
  have hb' : b.val ∈ₘ omegaPosM N := mem_omegaPosM.mpr ⟨b.mem, h1 hb⟩
  have hc' : c.val ∈ₘ omegaPosM N := mem_omegaPosM.mpr ⟨c.mem, h1 hc⟩
  have hd' : d.val ∈ₘ omegaPosM N := mem_omegaPosM.mpr ⟨d.mem, h1 hd⟩
  constructor
  · intro h
    have hval : qClassM a.val b.val = qClassM c.val d.val := congrArg QPosM.val h
    have hmem : opairM c.val d.val ∈ₘ qClassM a.val b.val := by
      have : opairM c.val d.val ∈ₘ qClassM c.val d.val :=
        mem_qClassM.mpr ⟨c.val, d.val, hc', hd', rfl, mulM_comm c.mem d.mem⟩
      rwa [← hval] at this
    rcases mem_qClassM.mp hmem with ⟨c', d', _, _, hEq, hmul⟩
    rcases opairM_inj hEq with ⟨rfl, rfl⟩
    exact NatM.ext hmul
  · intro hEq
    apply ext; apply extM; intro p
    simp only [frac_val, mem_qClassM]
    constructor
    · rintro ⟨x, y, hx, hy, rfl, h1⟩
      have hxω : x ∈ₘ omegaM N := (mem_omegaPosM.mp hx).1
      have hyω : y ∈ₘ omegaM N := (mem_omegaPosM.mp hy).1
      let X : NatM N := ⟨x, hxω⟩; let Y : NatM N := ⟨y, hyω⟩
      have h1' : a * Y = b * X := NatM.ext h1
      have h2 : (c * Y) * b = (d * X) * b := by
        calc (c * Y) * b = (b * c) * Y := by ring
          _ = (a * d) * Y := by rw [← hEq]
          _ = d * (a * Y) := by ring
          _ = d * (b * X) := by rw [h1']
          _ = (d * X) * b := by ring
      exact ⟨x, y, hx, hy, rfl, congrArg NatM.val (NatM.mul_right_cancel' hb h2)⟩
    · rintro ⟨x, y, hx, hy, rfl, h1⟩
      have hxω : x ∈ₘ omegaM N := (mem_omegaPosM.mp hx).1
      have hyω : y ∈ₘ omegaM N := (mem_omegaPosM.mp hy).1
      let X : NatM N := ⟨x, hxω⟩; let Y : NatM N := ⟨y, hyω⟩
      have h1' : c * Y = d * X := NatM.ext h1
      have h2 : (a * Y) * d = (b * X) * d := by
        calc (a * Y) * d = (a * d) * Y := by ring
          _ = (b * c) * Y := by rw [hEq]
          _ = b * (c * Y) := by ring
          _ = b * (d * X) := by rw [h1']
          _ = (b * X) * d := by ring
      exact ⟨x, y, hx, hy, rfl, congrArg NatM.val (NatM.mul_right_cancel' hd h2)⟩

lemma exists_rep (q : QPosM N) : ∃ a b : NatM N, ∃ (ha : 0 < a) (hb : 0 < b), q = frac a b ha hb
  := by
  rcases mem_QPosSet.mp q.mem with ⟨a, b, ha, hb, hEq⟩
  rcases mem_omegaPosM.mp ha with ⟨haω, hane⟩
  rcases mem_omegaPosM.mp hb with ⟨hbω, hbne⟩
  exact ⟨⟨a, haω⟩, ⟨b, hbω⟩,
    NatM.zero_lt_of_ne_zero (fun h => hane (congrArg NatM.val h)),
    NatM.zero_lt_of_ne_zero (fun h => hbne (congrArg NatM.val h)), ext hEq⟩

/-- The numerator of a chosen representative. -/
noncomputable def num (q : QPosM N) : NatM N := Classical.choose (exists_rep q)
/-- The denominator of a chosen representative. -/
noncomputable def den (q : QPosM N) : NatM N := Classical.choose (Classical.choose_spec
  (exists_rep q))
lemma num_pos (q : QPosM N) : 0 < num q :=
  (Classical.choose_spec (Classical.choose_spec (exists_rep q))).1
lemma den_pos (q : QPosM N) : 0 < den q :=
  (Classical.choose_spec (Classical.choose_spec (exists_rep q))).2.1
lemma frac_num_den (q : QPosM N) : frac (num q) (den q) (num_pos q) (den_pos q) = q :=
  (Classical.choose_spec (Classical.choose_spec (exists_rep q))).2.2.symm

noncomputable instance : One (QPosM N) :=
  ⟨frac 1 1 (mem_succOrdM.mpr (Or.inl rfl)) (mem_succOrdM.mpr (Or.inl rfl))⟩

noncomputable instance : Add (QPosM N) :=
  ⟨fun p q => frac (num p * den q + num q * den p) (den p * den q)
    (by have h1 := NatM.mul_pos' (num_pos p) (den_pos q)
        exact lt_of_lt_of_le h1 (NatM.le_add_right' _ _))
    (NatM.mul_pos' (den_pos p) (den_pos q))⟩

noncomputable instance : Mul (QPosM N) :=
  ⟨fun p q => frac (num p * num q) (den p * den q)
    (NatM.mul_pos' (num_pos p) (num_pos q))
    (NatM.mul_pos' (den_pos p) (den_pos q))⟩

noncomputable instance : Inv (QPosM N) :=
  ⟨fun p => frac (den p) (num p) (den_pos p) (num_pos p)⟩

instance : LT (QPosM N) := ⟨fun p q => num p * den q < num q * den p⟩
instance : LE (QPosM N) := ⟨fun p q => num p * den q ≤ num q * den p⟩

lemma add_frac {a b c d : NatM N} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    frac a b ha hb + frac c d hc hd =
      frac (a * d + c * b) (b * d)
        (lt_of_lt_of_le (NatM.mul_pos' ha hd) (NatM.le_add_right' _ _))
        (NatM.mul_pos' hb hd) := by
  set p := frac a b ha hb; set q := frac c d hc hd
  have hp : num p * b = den p * a := (frac_eq_iff (num_pos p) (den_pos p) ha hb).mp (frac_num_den p)
  have hq : num q * d = den q * c := (frac_eq_iff (num_pos q) (den_pos q) hc hd).mp (frac_num_den q)
  rw [show p + q = frac (num p * den q + num q * den p) (den p * den q) _ _ from rfl, frac_eq_iff]
  calc (num p * den q + num q * den p) * (b * d)
      = (num p * b) * (den q * d) + (num q * d) * (den p * b) := by ring
    _ = (den p * a) * (den q * d) + (den q * c) * (den p * b) := by rw [hp, hq]
    _ = den p * den q * (a * d + c * b) := by ring

lemma mul_frac {a b c d : NatM N} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    frac a b ha hb * frac c d hc hd =
      frac (a * c) (b * d) (NatM.mul_pos' ha hc) (NatM.mul_pos' hb hd) := by
  set p := frac a b ha hb; set q := frac c d hc hd
  have hp : num p * b = den p * a := (frac_eq_iff (num_pos p) (den_pos p) ha hb).mp (frac_num_den p)
  have hq : num q * d = den q * c := (frac_eq_iff (num_pos q) (den_pos q) hc hd).mp (frac_num_den q)
  rw [show p * q = frac (num p * num q) (den p * den q) _ _ from rfl, frac_eq_iff]
  calc (num p * num q) * (b * d) = (num p * b) * (num q * d) := by ring
    _ = (den p * a) * (den q * c) := by rw [hp, hq]
    _ = den p * den q * (a * c) := by ring

lemma inv_frac {a b : NatM N} (ha : 0 < a) (hb : 0 < b) :
    (frac a b ha hb)⁻¹ = frac b a hb ha := by
  set p := frac a b ha hb
  have hp : num p * b = den p * a := (frac_eq_iff (num_pos p) (den_pos p) ha hb).mp (frac_num_den p)
  rw [show p⁻¹ = frac (den p) (num p) _ _ from rfl, frac_eq_iff]
  calc den p * a = num p * b := hp.symm
    _ = num p * b := rfl

lemma lt_frac_iff {a b c d : NatM N} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    frac a b ha hb < frac c d hc hd ↔ a * d < c * b := by
  set p := frac a b ha hb; set q := frac c d hc hd
  have hp : num p * b = den p * a := (frac_eq_iff (num_pos p) (den_pos p) ha hb).mp (frac_num_den p)
  have hq : num q * d = den q * c := (frac_eq_iff (num_pos q) (den_pos q) hc hd).mp (frac_num_den q)
  change num p * den q < num q * den p ↔ a * d < c * b
  have hbd : 0 < b * d := NatM.mul_pos' hb hd
  have hdpq : 0 < den p * den q := NatM.mul_pos' (den_pos p) (den_pos q)
  constructor
  · intro hlt
    have h1 := NatM.mul_lt_mul_of_pos_right' hlt hbd
    have hl : (num p * den q) * (b * d) = (a * d) * (den p * den q) := by
      calc (num p * den q) * (b * d) = (num p * b) * (den q * d) := by ring
        _ = (den p * a) * (den q * d) := by rw [hp]
        _ = (a * d) * (den p * den q) := by ring
    have hr : (num q * den p) * (b * d) = (c * b) * (den p * den q) := by
      calc (num q * den p) * (b * d) = (num q * d) * (den p * b) := by ring
        _ = (den q * c) * (den p * b) := by rw [hq]
        _ = (c * b) * (den p * den q) := by ring
    rw [hl, hr] at h1
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hgt
    · exact ne_of_lt h1 (by rw [hEq])
    · exact not_lt_of_gt h1 (NatM.mul_lt_mul_of_pos_right' hgt hdpq)
  · intro hlt
    have h1 := NatM.mul_lt_mul_of_pos_right' hlt hdpq
    have hl : (a * d) * (den p * den q) = (num p * den q) * (b * d) := by
      calc (a * d) * (den p * den q) = (den p * a) * (den q * d) := by ring
        _ = (num p * b) * (den q * d) := by rw [← hp]
        _ = (num p * den q) * (b * d) := by ring
    have hr : (c * b) * (den p * den q) = (num q * den p) * (b * d) := by
      calc (c * b) * (den p * den q) = (den q * c) * (den p * b) := by ring
        _ = (num q * d) * (den p * b) := by rw [← hq]
        _ = (num q * den p) * (b * d) := by ring
    rw [hl, hr] at h1
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hgt
    · exact ne_of_lt h1 (by rw [hEq])
    · exact not_lt_of_gt h1 (NatM.mul_lt_mul_of_pos_right' hgt hbd)

lemma add_comm' (p q : QPosM N) : p + q = q + p := by
  rw [← frac_num_den p, ← frac_num_den q, add_frac, add_frac, frac_eq_iff]; ring

lemma add_assoc' (p q r : QPosM N) : (p + q) + r = p + (q + r) := by
  rw [← frac_num_den p, ← frac_num_den q, ← frac_num_den r, add_frac, add_frac, add_frac,
    add_frac, frac_eq_iff]; ring

lemma mul_comm' (p q : QPosM N) : p * q = q * p := by
  rw [← frac_num_den p, ← frac_num_den q, mul_frac, mul_frac, frac_eq_iff]; ring

lemma mul_assoc' (p q r : QPosM N) : (p * q) * r = p * (q * r) := by
  rw [← frac_num_den p, ← frac_num_den q, ← frac_num_den r, mul_frac, mul_frac, mul_frac,
    mul_frac, frac_eq_iff]; ring

lemma mul_one' (p : QPosM N) : p * 1 = p := by
  rw [← frac_num_den p, show (1 : QPosM N) = frac 1 1 _ _ from rfl, mul_frac, frac_eq_iff]; ring

lemma mul_inv_cancel' (p : QPosM N) : p * p⁻¹ = 1 := by
  rw [← frac_num_den p, inv_frac, mul_frac, show (1 : QPosM N) = frac 1 1 _ _ from rfl,
    frac_eq_iff]; ring

lemma left_distrib' (p q r : QPosM N) : p * (q + r) = p * q + p * r := by
  rw [← frac_num_den p, ← frac_num_den q, ← frac_num_den r, add_frac, mul_frac, mul_frac,
    mul_frac, add_frac, frac_eq_iff]; ring

lemma right_distrib' (p q r : QPosM N) : (p + q) * r = p * r + q * r := by
  rw [mul_comm', left_distrib', mul_comm' r p, mul_comm' r q]

noncomputable instance : LinearOrder (QPosM N) := by
  classical
  exact {
    le := (· ≤ ·)
    lt := (· < ·)
    le_refl := fun p => le_rfl (a := num p * den p)
    le_trans := fun p q r hpq hqr => by
      have hpq' : num p * den q ≤ num q * den p := hpq
      have hqr' : num q * den r ≤ num r * den q := hqr
      have h1 : (num p * den q) * den r ≤ (num q * den p) * den r := by
        rcases eq_or_lt_of_le hpq' with h | h
        · rw [h]
        · exact le_of_lt (NatM.mul_lt_mul_of_pos_right' h (den_pos r))
      have h2 : (num q * den r) * den p ≤ (num r * den q) * den p := by
        rcases eq_or_lt_of_le hqr' with h | h
        · rw [h]
        · exact le_of_lt (NatM.mul_lt_mul_of_pos_right' h (den_pos p))
      have h3 : (num p * den r) * den q ≤ (num r * den p) * den q := by
        have e1 : (num p * den q) * den r = (num p * den r) * den q := by ring
        have e2 : (num q * den p) * den r = (num q * den r) * den p := by ring
        have e3 : (num r * den q) * den p = (num r * den p) * den q := by ring
        rw [← e1, ← e3]; exact le_trans h1 (e2 ▸ h2)
      change num p * den r ≤ num r * den p
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge h3 (NatM.mul_lt_mul_of_pos_right' hgt (den_pos q))
    le_antisymm := fun p q hpq hqp => by
      rw [← frac_num_den p, ← frac_num_den q, frac_eq_iff]
      exact le_antisymm (by rw [mul_comm (den p)]; exact hpq) (by rw [mul_comm (den p)]; exact hqp)
    le_total := fun p q => le_total (num p * den q) (num q * den p)
    lt_iff_le_not_ge := fun p q => lt_iff_le_not_ge (a := num p * den q) (b := num q * den p)
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _
  }

lemma lt_add_right (p q : QPosM N) : p < p + q := by
  rw [← frac_num_den p, ← frac_num_den q, add_frac, lt_frac_iff]
  have h1 : 0 < num q * den p * den p := NatM.mul_pos' (NatM.mul_pos' (num_pos q) (den_pos p))
    (den_pos p)
  have h2 := NatM.add_lt_add_left' h1 (num p * den q * den p)
  have e1 : num p * (den p * den q) = num p * den q * den p := by ring
  have e2 : (num p * den q + num q * den p) * den p = num p * den q * den p + num q * den p * den
    p := by ring
  rw [e1, e2]; rwa [add_zero] at h2

lemma add_lt_add_right' {p q : QPosM N} (h : p < q) (r : QPosM N) : p + r < q + r := by
  rw [← frac_num_den p, ← frac_num_den q, ← frac_num_den r, add_frac, add_frac, lt_frac_iff]
  have hlt : num p * den q < num q * den p := h
  have hrr : 0 < den r * den r := NatM.mul_pos' (den_pos r) (den_pos r)
  have h1 := NatM.mul_lt_mul_of_pos_right' hlt hrr
  have h2 := NatM.add_lt_add_right' h1 (num r * den p * den q * den r)
  have e1 : (num p * den r + num r * den p) * (den q * den r) =
      (num p * den q) * (den r * den r) + num r * den p * den q * den r := by ring
  have e2 : (num q * den r + num r * den q) * (den p * den r) =
      (num q * den p) * (den r * den r) + num r * den p * den q * den r := by ring
  rw [e1, e2]; exact h2

lemma mul_lt_mul_right' {p q : QPosM N} (h : p < q) (r : QPosM N) : p * r < q * r := by
  rw [← frac_num_den p, ← frac_num_den q, ← frac_num_den r, mul_frac, mul_frac, lt_frac_iff]
  have hnr : 0 < num r * den r := NatM.mul_pos' (num_pos r) (den_pos r)
  have h1 := NatM.mul_lt_mul_of_pos_right' (show num p * den q < num q * den p from h) hnr
  have e1 : num p * num r * (den q * den r) = num p * den q * (num r * den r) := by ring
  have e2 : num q * num r * (den p * den r) = num q * den p * (num r * den r) := by ring
  rw [e1, e2]; exact h1

lemma exists_add_of_lt {p q : QPosM N} (h : p < q) : ∃ r : QPosM N, p + r = q := by
  have hlt : num p * den q < num q * den p := h
  have hex : ∃ d : NatM N, 0 < d ∧ num p * den q + d = num q * den p := by
    have hP : Def1 N (fun b => (num p * den q).val ∈ₘ b → ∃ d : N, d ∈ₘ omegaM N ∧ emptyM N ∈ₘ d ∧
      addM (num p * den q).val d = b) := by
      have h3 : Def3 N (fun b d _ => d ∈ₘ omegaM N ∧ emptyM N ∈ₘ d ∧ addM (num p * den q).val d =
        b) :=
        (Def3.of_def1_1 (Def1.mem_const (omegaM N))).and
          ((Def3.of_def1_1 (Def1.const_mem (emptyM N))).and (Def3.of_def2_01 (DefFn2.fix_left
            defFn2_addM (num p * den q).val).swap))
      exact (Def1.const_mem (num p * den q).val).imp (Def1.ex_of_def2 (Def2.of_def3_third
        (emptyM N) h3))
    obtain ⟨d, hdω, hd0, hEq⟩ := omegaM_ind hP (fun h => (notMem_emptyM _ h).elim)
      (fun m hm ih ham => by
        rcases mem_succOrdM.mp ham with rfl | ham'
        · exact ⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero, mem_succOrdM.mpr
          (Or.inl rfl),
            by rw [addM_succ _ mem_omegaM_zero, addM_zero]⟩
        · obtain ⟨d, hdω, hd0, hEq⟩ := ih ham'
          exact ⟨succOrdM d, mem_omegaM_succ hdω,
            mem_succOrdM.mpr (Or.inr hd0), by rw [addM_succ _ hdω, hEq]⟩)
      (num q * den p).val (num q * den p).mem hlt
    exact ⟨⟨d, hdω⟩, hd0, NatM.ext hEq⟩
  obtain ⟨d, hd0, hd_eq⟩ := hex
  set dp := den p; set dq := den q; set np := num p; set nq := num q
  have hdp : 0 < dp := den_pos p; have hdq : 0 < dq := den_pos q
  have hnp : 0 < np := num_pos p; have hnq : 0 < nq := num_pos q
  have h1 : frac np dp hnp hdp = p := frac_num_den p
  have h2 : frac nq dq hnq hdq = q := frac_num_den q
  refine ⟨frac d (dp * dq) hd0 (NatM.mul_pos' hdp hdq), ?_⟩
  rw [← h1, ← h2, add_frac, frac_eq_iff]
  calc (np * (dp * dq) + d * dp) * dq
      = (np * dq + d) * (dp * dq) := by ring
    _ = (nq * dp) * (dp * dq) := by rw [hd_eq]
    _ = dp * (dp * dq) * nq := by ring

/-- Half of `p` in `ℚ⁺_N`, satisfying `half p + half p = p` and `half p < p`. -/
noncomputable def half (p : QPosM N) : QPosM N :=
  p * (1 + 1)⁻¹

lemma half_add_half (p : QPosM N) : half p + half p = p := by
  dsimp only [half]
  rw [← right_distrib']
  have h : p + p = p * (1 + 1) := by rw [left_distrib', mul_one']
  rw [h, mul_assoc', mul_inv_cancel', mul_one']

lemma half_lt (p : QPosM N) : half p < p := by
  have h := lt_add_right (half p) (half p)
  rwa [half_add_half] at h

lemma dense {p q : QPosM N} (h : p < q) : ∃ r : QPosM N, p < r ∧ r < q := by
  refine ⟨half (p + q), ?_, ?_⟩
  · have h1 : p + p < p + q := by rw [add_comm' p p, add_comm' p q]; exact add_lt_add_right' h p
    have hlt : half (p + p) < half (p + q) := by
      dsimp only [half]; exact mul_lt_mul_right' h1 _
    have hp : half (p + p) = p := by
      dsimp only [half]
      have : p + p = p * (1 + 1) := by rw [left_distrib', mul_one']
      rw [this, mul_assoc', mul_inv_cancel', mul_one']
    rwa [hp] at hlt
  · have h1 : p + q < q + q := add_lt_add_right' h q
    have hlt : half (p + q) < half (q + q) := by
      dsimp only [half]; exact mul_lt_mul_right' h1 _
    have hq : half (q + q) = q := by
      dsimp only [half]
      have : q + q = q * (1 + 1) := by rw [left_distrib', mul_one']
      rw [this, mul_assoc', mul_inv_cancel', mul_one']
    rwa [hq] at hlt

/-- Archimedean property on `ℚ⁺_N`: for any `p, d : QPosM N`, there exists `k ∈ ω` with `p < k *
  d`. -/
lemma archimedean (p d : QPosM N) : ∃ n : NatM N, ∃ hn : 0 < n, p < frac n 1 hn (mem_succOrdM.mpr
  (Or.inl rfl)) * d := by
  let n : NatM N := num p * den d + 1
  have hn : 0 < n := by
    have h1 : (0 : NatM N) < 1 := mem_succOrdM.mpr (Or.inl rfl)
    exact lt_of_lt_of_le h1 (by
      change 1 ≤ num p * den d + 1
      rw [add_comm]
      exact NatM.le_add_right' _ _)
  refine ⟨n, hn, ?_⟩
  rw [← frac_num_den p, ← frac_num_den d, mul_frac, lt_frac_iff]
  have h1 : num p * (1 * den d) < n * 1 := by
    dsimp only [n]
    have h01 : (0 : NatM N) < 1 := mem_succOrdM.mpr (Or.inl rfl)
    have hlt := NatM.add_lt_add_left' h01 (num p * den d)
    rw [add_zero] at hlt
    simpa [mul_one, one_mul] using hlt
  have hnd : (1 : NatM N) ≤ num d := fun z hz => by
    rcases mem_succOrdM.mp hz with rfl | hz0
    · exact num_pos d
    · exact (notMem_emptyM z hz0).elim
  have hdp : (1 : NatM N) ≤ den p := fun z hz => by
    rcases mem_succOrdM.mp hz with rfl | hz0
    · exact den_pos p
    · exact (notMem_emptyM z hz0).elim
  have h2 : n * 1 ≤ n * num d := by
    rcases eq_or_lt_of_le hnd with hEq | hlt
    · rw [← hEq]
    · exact le_of_lt (NatM.mul_lt_mul_of_pos_left' hlt hn)
  have h3 : n * num d ≤ n * num d * den p := by
    rcases eq_or_lt_of_le hdp with hEq | hlt
    · rw [← hEq, mul_one]
    · have := NatM.mul_lt_mul_of_pos_left' hlt (NatM.mul_pos' hn (num_pos d))
      simpa [mul_one] using le_of_lt this
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Definability of `<` on `QPosSet N`. -/
lemma def2_qLt : Def2 N (fun p q => ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N,
    (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) := by
  have h6 : Definable N (k := 6) (fun zs =>
      zs 2 ∈ₘ omegaPosM N ∧ zs 3 ∈ₘ omegaPosM N ∧ zs 4 ∈ₘ omegaPosM N ∧ zs 5 ∈ₘ omegaPosM N ∧
      qClassM (zs 2) (zs 3) = zs 0 ∧ qClassM (zs 4) (zs 5) = zs 1 ∧
      mulM (zs 2) (zs 5) ∈ₘ mulM (zs 4) (zs 3)) := by
    have hm2 : Definable N (k := 6) (fun zs => zs 2 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 6)) (Def1.mem_const (omegaPosM N))
    have hm3 : Definable N (k := 6) (fun zs => zs 3 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 6)) (Def1.mem_const (omegaPosM N))
    have hm4 : Definable N (k := 6) (fun zs => zs 4 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 6)) (Def1.mem_const (omegaPosM N))
    have hm5 : Definable N (k := 6) (fun zs => zs 5 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![5] : Fin 1 → Fin 6)) (Def1.mem_const (omegaPosM N))
    have hq0 : Definable N (k := 6) (fun zs => qClassM (zs 2) (zs 3) = zs 0) :=
      Definable.reindex (g := (![2, 3, 0] : Fin 3 → Fin 6)) defFn2_qClassM
    have hq1 : Definable N (k := 6) (fun zs => qClassM (zs 4) (zs 5) = zs 1) :=
      Definable.reindex (g := (![4, 5, 1] : Fin 3 → Fin 6)) defFn2_qClassM
    have hlt : Definable N (k := 6) (fun zs => mulM (zs 2) (zs 5) ∈ₘ mulM (zs 4) (zs 3)) := by
      have ha : Definable N (k := 8) (fun ys => mulM (ys 2) (ys 5) = ys 6) :=
        Definable.reindex (g := (![2, 5, 6] : Fin 3 → Fin 8)) defFn2_mulM
      have hb : Definable N (k := 8) (fun ys => mulM (ys 4) (ys 3) = ys 7) :=
        Definable.reindex (g := (![4, 3, 7] : Fin 3 → Fin 8)) defFn2_mulM
      have hc : Definable N (k := 8) (fun ys => ys 6 ∈ₘ ys 7) :=
        Definable.reindex (g := (![6, 7] : Fin 2 → Fin 8)) Def2.mem
      exact (Definable.ex (Definable.ex (ha.and (hb.and hc)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨x, y, e1, e2, e3⟩
          change mulM (xs 2) (xs 5) = x at e1; change mulM (xs 4) (xs 3) = y at e2
          change x ∈ₘ y at e3; rw [← e1, ← e2] at e3; exact e3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    exact hm2.and (hm3.and (hm4.and (hm5.and (hq0.and (hq1.and hlt)))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, hq0, hq1, hlt⟩
      change qClassM a b = xs 0 at hq0; change qClassM c d = xs 1 at hq1
      change mulM a d ∈ₘ mulM c b at hlt
      have hp : xs 0 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨a, b, ha, hb, hq0.symm⟩
      have hq : xs 1 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨c, d, hc, hd, hq1.symm⟩
      refine ⟨hp, hq, ?_⟩
      rcases mem_omegaPosM.mp ha with ⟨haω, hane⟩; rcases mem_omegaPosM.mp hb with ⟨hbω, hbne⟩
      rcases mem_omegaPosM.mp hc with ⟨hcω, hcne⟩; rcases mem_omegaPosM.mp hd with ⟨hdω, hdne⟩
      have hA : (0 : NatM N) < ⟨a, haω⟩ := NatM.zero_lt_of_ne_zero fun h => hane
        (congrArg NatM.val h)
      have hB : (0 : NatM N) < ⟨b, hbω⟩ := NatM.zero_lt_of_ne_zero fun h => hbne
        (congrArg NatM.val h)
      have hC : (0 : NatM N) < ⟨c, hcω⟩ := NatM.zero_lt_of_ne_zero fun h => hcne
        (congrArg NatM.val h)
      have hD : (0 : NatM N) < ⟨d, hdω⟩ := NatM.zero_lt_of_ne_zero fun h => hdne
        (congrArg NatM.val h)
      have ep : (⟨xs 0, hp⟩ : QPosM N) = frac ⟨a, haω⟩ ⟨b, hbω⟩ hA hB := ext hq0.symm
      have eq : (⟨xs 1, hq⟩ : QPosM N) = frac ⟨c, hcω⟩ ⟨d, hdω⟩ hC hD := ext hq1.symm
      rw [ep, eq, lt_frac_iff]; exact hlt
    · rintro ⟨hp, hq, hlt⟩
      let P : QPosM N := ⟨xs 0, hp⟩; let Q : QPosM N := ⟨xs 1, hq⟩
      have hne0 : ∀ {x : NatM N}, 0 < x → x.val ≠ emptyM N := fun {x} hx h =>
        notMem_emptyM (emptyM N) (by have h' : emptyM N ∈ₘ x.val := hx; rwa [h] at h')
      refine ⟨(num P).val, (den P).val, (num Q).val, (den Q).val,
        mem_omegaPosM.mpr ⟨(num P).mem, hne0 (num_pos P)⟩,
        mem_omegaPosM.mpr ⟨(den P).mem, hne0 (den_pos P)⟩,
        mem_omegaPosM.mpr ⟨(num Q).mem, hne0 (num_pos Q)⟩,
        mem_omegaPosM.mpr ⟨(den Q).mem, hne0 (den_pos Q)⟩,
        congrArg QPosM.val (frac_num_den P), congrArg QPosM.val (frac_num_den Q), hlt⟩

/-- Helper: `qAddM p q = (p + q).val` on `QPosSet N` (definable binary relation). -/
lemma def3_qAdd : Def3 N (fun p q s =>
    ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ + ⟨q, hq⟩ : QPosM N).val = s) := by
  -- `∃ a b c d ∈ ω⁺, qClass a b = p ∧ qClass c d = q ∧ qClass (a*d + c*b) (b*d) = s`
  have h7 : Definable N (k := 7) (fun zs =>
      zs 3 ∈ₘ omegaPosM N ∧ zs 4 ∈ₘ omegaPosM N ∧ zs 5 ∈ₘ omegaPosM N ∧ zs 6 ∈ₘ omegaPosM N ∧
      qClassM (zs 3) (zs 4) = zs 0 ∧ qClassM (zs 5) (zs 6) = zs 1 ∧
      qClassM (addM (mulM (zs 3) (zs 6)) (mulM (zs 5) (zs 4))) (mulM (zs 4) (zs 6)) = zs 2) := by
    have hm3 : Definable N (k := 7) (fun zs => zs 3 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm4 : Definable N (k := 7) (fun zs => zs 4 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm5 : Definable N (k := 7) (fun zs => zs 5 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![5] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm6 : Definable N (k := 7) (fun zs => zs 6 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![6] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hq0 : Definable N (k := 7) (fun zs => qClassM (zs 3) (zs 4) = zs 0) :=
      Definable.reindex (g := (![3, 4, 0] : Fin 3 → Fin 7)) defFn2_qClassM
    have hq1 : Definable N (k := 7) (fun zs => qClassM (zs 5) (zs 6) = zs 1) :=
      Definable.reindex (g := (![5, 6, 1] : Fin 3 → Fin 7)) defFn2_qClassM
    have hqs : Definable N (k := 7) (fun zs =>
        qClassM (addM (mulM (zs 3) (zs 6)) (mulM (zs 5) (zs 4))) (mulM (zs 4) (zs 6)) = zs 2) := by
      have ha : Definable N (k := 11) (fun ys => mulM (ys 3) (ys 6) = ys 7) :=
        Definable.reindex (g := (![3, 6, 7] : Fin 3 → Fin 11)) defFn2_mulM
      have hb : Definable N (k := 11) (fun ys => mulM (ys 5) (ys 4) = ys 8) :=
        Definable.reindex (g := (![5, 4, 8] : Fin 3 → Fin 11)) defFn2_mulM
      have hc : Definable N (k := 11) (fun ys => addM (ys 7) (ys 8) = ys 9) :=
        Definable.reindex (g := (![7, 8, 9] : Fin 3 → Fin 11)) defFn2_addM
      have hd : Definable N (k := 11) (fun ys => mulM (ys 4) (ys 6) = ys 10) :=
        Definable.reindex (g := (![4, 6, 10] : Fin 3 → Fin 11)) defFn2_mulM
      have he : Definable N (k := 11) (fun ys => qClassM (ys 9) (ys 10) = ys 2) :=
        Definable.reindex (g := (![9, 10, 2] : Fin 3 → Fin 11)) defFn2_qClassM
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex
        (ha.and (hb.and (hc.and (hd.and he)))))))).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨m1, m2, su, dn, e1, e2, e3, e4, e5⟩
            change mulM (xs 3) (xs 6) = m1 at e1; change mulM (xs 5) (xs 4) = m2 at e2
            change addM m1 m2 = su at e3; change mulM (xs 4) (xs 6) = dn at e4
            change qClassM su dn = xs 2 at e5
            rw [← e1, ← e2] at e3; rw [← e3, ← e4] at e5; exact e5
          · intro h; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩
    exact hm3.and (hm4.and (hm5.and (hm6.and (hq0.and (hq1.and hqs)))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, hq0, hq1, hqs⟩
      change qClassM a b = xs 0 at hq0; change qClassM c d = xs 1 at hq1
      change qClassM (addM (mulM a d) (mulM c b)) (mulM b d) = xs 2 at hqs
      have hp : xs 0 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨a, b, ha, hb, hq0.symm⟩
      have hq : xs 1 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨c, d, hc, hd, hq1.symm⟩
      refine ⟨hp, hq, ?_⟩
      rcases mem_omegaPosM.mp ha with ⟨haω, hane⟩; rcases mem_omegaPosM.mp hb with ⟨hbω, hbne⟩
      rcases mem_omegaPosM.mp hc with ⟨hcω, hcne⟩; rcases mem_omegaPosM.mp hd with ⟨hdω, hdne⟩
      have hA : (0 : NatM N) < ⟨a, haω⟩ := NatM.zero_lt_of_ne_zero fun h => hane
        (congrArg NatM.val h)
      have hB : (0 : NatM N) < ⟨b, hbω⟩ := NatM.zero_lt_of_ne_zero fun h => hbne
        (congrArg NatM.val h)
      have hC : (0 : NatM N) < ⟨c, hcω⟩ := NatM.zero_lt_of_ne_zero fun h => hcne
        (congrArg NatM.val h)
      have hD : (0 : NatM N) < ⟨d, hdω⟩ := NatM.zero_lt_of_ne_zero fun h => hdne
        (congrArg NatM.val h)
      have ep : (⟨xs 0, hp⟩ : QPosM N) = frac ⟨a, haω⟩ ⟨b, hbω⟩ hA hB := ext hq0.symm
      have eq : (⟨xs 1, hq⟩ : QPosM N) = frac ⟨c, hcω⟩ ⟨d, hdω⟩ hC hD := ext hq1.symm
      rw [ep, eq, add_frac, frac_val]; exact hqs
    · rintro ⟨hp, hq, hEq⟩
      let P : QPosM N := ⟨xs 0, hp⟩; let Q : QPosM N := ⟨xs 1, hq⟩
      have hne0 : ∀ {x : NatM N}, 0 < x → x.val ≠ emptyM N := fun {x} hx h =>
        notMem_emptyM (emptyM N) (by have h' : emptyM N ∈ₘ x.val := hx; rwa [h] at h')
      refine ⟨(num P).val, (den P).val, (num Q).val, (den Q).val,
        mem_omegaPosM.mpr ⟨(num P).mem, hne0 (num_pos P)⟩,
        mem_omegaPosM.mpr ⟨(den P).mem, hne0 (den_pos P)⟩,
        mem_omegaPosM.mpr ⟨(num Q).mem, hne0 (num_pos Q)⟩,
        mem_omegaPosM.mpr ⟨(den Q).mem, hne0 (den_pos Q)⟩,
        congrArg QPosM.val (frac_num_den P), congrArg QPosM.val (frac_num_den Q), hEq⟩

/-- Definability of multiplication on `QPosSet N`. -/
lemma def3_qMul : Def3 N (fun p q s =>
    ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ * ⟨q, hq⟩ : QPosM N).val = s) := by
  have h7 : Definable N (k := 7) (fun zs =>
      zs 3 ∈ₘ omegaPosM N ∧ zs 4 ∈ₘ omegaPosM N ∧ zs 5 ∈ₘ omegaPosM N ∧ zs 6 ∈ₘ omegaPosM N ∧
      qClassM (zs 3) (zs 4) = zs 0 ∧ qClassM (zs 5) (zs 6) = zs 1 ∧
      qClassM (mulM (zs 3) (zs 5)) (mulM (zs 4) (zs 6)) = zs 2) := by
    have hm3 : Definable N (k := 7) (fun zs => zs 3 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm4 : Definable N (k := 7) (fun zs => zs 4 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm5 : Definable N (k := 7) (fun zs => zs 5 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![5] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hm6 : Definable N (k := 7) (fun zs => zs 6 ∈ₘ omegaPosM N) :=
      Definable.reindex (g := (![6] : Fin 1 → Fin 7)) (Def1.mem_const (omegaPosM N))
    have hq0 : Definable N (k := 7) (fun zs => qClassM (zs 3) (zs 4) = zs 0) :=
      Definable.reindex (g := (![3, 4, 0] : Fin 3 → Fin 7)) defFn2_qClassM
    have hq1 : Definable N (k := 7) (fun zs => qClassM (zs 5) (zs 6) = zs 1) :=
      Definable.reindex (g := (![5, 6, 1] : Fin 3 → Fin 7)) defFn2_qClassM
    have hqs : Definable N (k := 7) (fun zs =>
        qClassM (mulM (zs 3) (zs 5)) (mulM (zs 4) (zs 6)) = zs 2) := by
      have ha : Definable N (k := 9) (fun ys => mulM (ys 3) (ys 5) = ys 7) :=
        Definable.reindex (g := (![3, 5, 7] : Fin 3 → Fin 9)) defFn2_mulM
      have hb : Definable N (k := 9) (fun ys => mulM (ys 4) (ys 6) = ys 8) :=
        Definable.reindex (g := (![4, 6, 8] : Fin 3 → Fin 9)) defFn2_mulM
      have hc : Definable N (k := 9) (fun ys => qClassM (ys 7) (ys 8) = ys 2) :=
        Definable.reindex (g := (![7, 8, 2] : Fin 3 → Fin 9)) defFn2_qClassM
      exact (Definable.ex (Definable.ex (ha.and (hb.and hc)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨m1, m2, e1, e2, e3⟩
          change mulM (xs 3) (xs 5) = m1 at e1; change mulM (xs 4) (xs 6) = m2 at e2
          change qClassM m1 m2 = xs 2 at e3; rw [← e1, ← e2] at e3; exact e3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    exact hm3.and (hm4.and (hm5.and (hm6.and (hq0.and (hq1.and hqs)))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, hq0, hq1, hqs⟩
      change qClassM a b = xs 0 at hq0; change qClassM c d = xs 1 at hq1
      change qClassM (mulM a c) (mulM b d) = xs 2 at hqs
      have hp : xs 0 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨a, b, ha, hb, hq0.symm⟩
      have hq : xs 1 ∈ₘ QPosSet N := mem_QPosSet.mpr ⟨c, d, hc, hd, hq1.symm⟩
      refine ⟨hp, hq, ?_⟩
      rcases mem_omegaPosM.mp ha with ⟨haω, hane⟩; rcases mem_omegaPosM.mp hb with ⟨hbω, hbne⟩
      rcases mem_omegaPosM.mp hc with ⟨hcω, hcne⟩; rcases mem_omegaPosM.mp hd with ⟨hdω, hdne⟩
      have hA : (0 : NatM N) < ⟨a, haω⟩ := NatM.zero_lt_of_ne_zero fun h => hane
        (congrArg NatM.val h)
      have hB : (0 : NatM N) < ⟨b, hbω⟩ := NatM.zero_lt_of_ne_zero fun h => hbne
        (congrArg NatM.val h)
      have hC : (0 : NatM N) < ⟨c, hcω⟩ := NatM.zero_lt_of_ne_zero fun h => hcne
        (congrArg NatM.val h)
      have hD : (0 : NatM N) < ⟨d, hdω⟩ := NatM.zero_lt_of_ne_zero fun h => hdne
        (congrArg NatM.val h)
      have ep : (⟨xs 0, hp⟩ : QPosM N) = frac ⟨a, haω⟩ ⟨b, hbω⟩ hA hB := ext hq0.symm
      have eq : (⟨xs 1, hq⟩ : QPosM N) = frac ⟨c, hcω⟩ ⟨d, hdω⟩ hC hD := ext hq1.symm
      rw [ep, eq, mul_frac, frac_val]; exact hqs
    · rintro ⟨hp, hq, hEq⟩
      let P : QPosM N := ⟨xs 0, hp⟩; let Q : QPosM N := ⟨xs 1, hq⟩
      have hne0 : ∀ {x : NatM N}, 0 < x → x.val ≠ emptyM N := fun {x} hx h =>
        notMem_emptyM (emptyM N) (by have h' : emptyM N ∈ₘ x.val := hx; rwa [h] at h')
      refine ⟨(num P).val, (den P).val, (num Q).val, (den Q).val,
        mem_omegaPosM.mpr ⟨(num P).mem, hne0 (num_pos P)⟩,
        mem_omegaPosM.mpr ⟨(den P).mem, hne0 (den_pos P)⟩,
        mem_omegaPosM.mpr ⟨(num Q).mem, hne0 (num_pos Q)⟩,
        mem_omegaPosM.mpr ⟨(den Q).mem, hne0 (den_pos Q)⟩,
        congrArg QPosM.val (frac_num_den P), congrArg QPosM.val (frac_num_den Q), hEq⟩

/-- Total internal addition on `N` agreeing with `QPosM` addition on `QPosSet N`. -/
noncomputable def qAddM (p q : N) : N := by
  classical
  exact if hp : p ∈ₘ QPosSet N then if hq : q ∈ₘ QPosSet N then
    (⟨p, hp⟩ + ⟨q, hq⟩ : QPosM N).val else emptyM N else emptyM N

/-- Total internal multiplication on `N` agreeing with `QPosM` multiplication on `QPosSet N`. -/
noncomputable def qMulM (p q : N) : N := by
  classical
  exact if hp : p ∈ₘ QPosSet N then if hq : q ∈ₘ QPosSet N then
    (⟨p, hp⟩ * ⟨q, hq⟩ : QPosM N).val else emptyM N else emptyM N

lemma qAddM_eq (p q : QPosM N) : qAddM p.val q.val = (p + q).val := by
  classical
  unfold qAddM; simp only [p.mem, q.mem, ↓reduceDIte]

lemma qMulM_eq (p q : QPosM N) : qMulM p.val q.val = (p * q).val := by
  classical
  unfold qMulM; simp only [p.mem, q.mem, ↓reduceDIte]

lemma defFn2_qAddM : DefFn2 N (qAddM (N := N)) := by
  have hout : Def3 N (fun p q s => (¬ (p ∈ₘ QPosSet N) ∨ ¬ (q ∈ₘ QPosSet N)) ∧ s = emptyM N) :=
    ((Def3.of_def1_0 (Def1.mem_const (QPosSet N)).not).or
      (Def3.of_def1_1 (Def1.mem_const (QPosSet N)).not)).and
      (Def3.of_def1_2 (Def1.eq_const (emptyM N)))
  refine (def3_qAdd.or hout).iff_of_equiv fun p q s => by
    classical
    by_cases hp : p ∈ₘ QPosSet N
    · by_cases hq : q ∈ₘ QPosSet N
      · rw [(show qAddM p q = (⟨p, hp⟩ + ⟨q, hq⟩ : QPosM N).val from by unfold qAddM; simp [hp,
        hq])]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hnot, _⟩)
          · exact h
          · exact (hnot.elim (fun h => h hp) (fun h => h hq)).elim
        · intro h; exact Or.inl ⟨hp, hq, h⟩
      · rw [(show qAddM p q = emptyM N from by unfold qAddM; simp [hp, hq])]
        constructor
        · rintro (⟨_, hq', _⟩ | ⟨_, h⟩)
          · exact (hq hq').elim
          · exact h.symm
        · intro h; exact Or.inr ⟨Or.inr hq, h.symm⟩
    · rw [(show qAddM p q = emptyM N from by unfold qAddM; simp [hp])]
      constructor
      · rintro (⟨hp', _, _⟩ | ⟨_, h⟩)
        · exact (hp hp').elim
        · exact h.symm
      · intro h; exact Or.inr ⟨Or.inl hp, h.symm⟩

lemma defFn2_qMulM : DefFn2 N (qMulM (N := N)) := by
  have hout : Def3 N (fun p q s => (¬ (p ∈ₘ QPosSet N) ∨ ¬ (q ∈ₘ QPosSet N)) ∧ s = emptyM N) :=
    ((Def3.of_def1_0 (Def1.mem_const (QPosSet N)).not).or
      (Def3.of_def1_1 (Def1.mem_const (QPosSet N)).not)).and
      (Def3.of_def1_2 (Def1.eq_const (emptyM N)))
  refine (def3_qMul.or hout).iff_of_equiv fun p q s => by
    classical
    by_cases hp : p ∈ₘ QPosSet N
    · by_cases hq : q ∈ₘ QPosSet N
      · rw [(show qMulM p q = (⟨p, hp⟩ * ⟨q, hq⟩ : QPosM N).val from by unfold qMulM; simp [hp,
        hq])]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hnot, _⟩)
          · exact h
          · exact (hnot.elim (fun h => h hp) (fun h => h hq)).elim
        · intro h; exact Or.inl ⟨hp, hq, h⟩
      · rw [(show qMulM p q = emptyM N from by unfold qMulM; simp [hp, hq])]
        constructor
        · rintro (⟨_, hq', _⟩ | ⟨_, h⟩)
          · exact (hq hq').elim
          · exact h.symm
        · intro h; exact Or.inr ⟨Or.inr hq, h.symm⟩
    · rw [(show qMulM p q = emptyM N from by unfold qMulM; simp [hp])]
      constructor
      · rintro (⟨hp', _, _⟩ | ⟨_, h⟩)
        · exact (hp hp').elim
        · exact h.symm
      · intro h; exact Or.inr ⟨Or.inl hp, h.symm⟩

/-- Internal stepping lemma for any cut `A ⊆ₘ QPosSet N`: given `a₀ ∈ A`, `u ∉ A`, and step `d > 0`,
there exists `a ∈ A` with `a₀ ≤ a` and `a + d ∉ A`! -/
lemma exists_boundary_step {A : N} (_hA_sub : A ⊆ₘ QPosSet N)
    (hA_down : ∀ p q : QPosM N, q.val ∈ₘ A → p < q → p.val ∈ₘ A)
    {a₀ u d : QPosM N} (ha₀ : a₀.val ∈ₘ A) (hu : ¬ (u.val ∈ₘ A)) :
    ∃ a : QPosM N, a.val ∈ₘ A ∧ a₀ ≤ a ∧ ¬ ((a + d).val ∈ₘ A) := by
  classical
  have haddD_def : DefFn1 N (fun x => qAddM x d.val) :=
    DefFn2.fix_right defFn2_qAddM d.val
  obtain ⟨seq, _, hseq0, hseqs⟩ := omega_rec a₀.val haddD_def
  have hseq_Q : ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ k) ∈ₘ QPosSet N := by
    have hP : Def1 N (fun k => (seq ⬝ₘ k) ∈ₘ QPosSet N) :=
      (Def1.mem_const (QPosSet N)).comp_fn (DefFn2.fix_left defFn2_appM seq)
    refine omegaM_ind hP (by rw [hseq0]; exact a₀.mem) fun k hk ih => ?_
    rw [hseqs k hk, qAddM_eq ⟨seq ⬝ₘ k, ih⟩ d]; exact QPosM.mem _
  have h1pos : (0 : NatM N) < 1 := mem_succOrdM.mpr (Or.inl rfl)
  let valK : N → N := fun k =>
    if k = emptyM N then a₀.val
    else qAddM a₀.val (qMulM (qClassM k (succOrdM (emptyM N))) d.val)
  have hvalK_def : DefFn1 N valK := by
    have hf : DefFn1 N (fun k => qAddM a₀.val (qMulM (qClassM k (succOrdM (emptyM N))) d.val)) :=
      ((DefFn2.fix_right defFn2_qClassM (succOrdM (emptyM N))).comp
        (DefFn2.fix_right defFn2_qMulM d.val)).comp
        (DefFn2.fix_left defFn2_qAddM a₀.val)
    have h0 : Def2 N (fun k y => k = emptyM N ∧ y = a₀.val) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM N))).and (Def2.of_def1_right (Def1.eq_const a₀.val))
    have hne : Def2 N (fun k y => k ≠ emptyM N ∧
        qAddM a₀.val (qMulM (qClassM k (succOrdM (emptyM N))) d.val) = y) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM N)).not).and hf
    refine (h0.or hne).iff_of_equiv fun k y => by
      by_cases hk0 : k = emptyM N
      · simp [hk0, valK, eq_comm]
      · simp [hk0, valK]
  have hseq_eq : ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ k) = valK k := by
    have hP : Def1 N (fun k => (seq ⬝ₘ k) = valK k) := by
      have h2 : Def2 N (fun k y => (seq ⬝ₘ k) = y ∧ valK k = y) :=
        (DefFn2.fix_left defFn2_appM seq).and hvalK_def
      exact (Def1.ex_of_def2 h2).iff_of_equiv fun k =>
        ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨valK k, h, rfl⟩⟩
    refine omegaM_ind hP (by rw [hseq0]; simp [valK]) fun k hk ih => ?_
    rw [hseqs k hk, ih]
    have hsk_ω : succOrdM k ∈ₘ omegaM N := mem_omegaM_succ hk
    have hsk_ne0 : succOrdM k ≠ emptyM N := fun h => notMem_emptyM k (h ▸ mem_succOrdM.mpr
      (Or.inl rfl))
    have hsk_gt : (0 : NatM N) < ⟨succOrdM k, hsk_ω⟩ :=
      NatM.zero_lt_of_ne_zero fun h => hsk_ne0 (congrArg NatM.val h)
    have hqsk : qClassM (succOrdM k) (succOrdM (emptyM N)) = (frac ⟨succOrdM k, hsk_ω⟩ 1 hsk_gt
      h1pos).val := rfl
    by_cases hk0 : k = emptyM N
    · subst hk0
      dsimp only [valK]; simp only [↓reduceIte, hsk_ne0, hqsk]
      rw [qMulM_eq, qAddM_eq, qAddM_eq]
      congr 1
      have h11 : frac ⟨succOrdM (emptyM N), hsk_ω⟩ 1 hsk_gt h1pos = (1 : QPosM N) := rfl
      rw [h11, mul_comm', mul_one']
    · have hk_gt : (0 : NatM N) < ⟨k, hk⟩ :=
        NatM.zero_lt_of_ne_zero fun h => hk0 (congrArg NatM.val h)
      have hqk : qClassM k (succOrdM (emptyM N)) = (frac ⟨k, hk⟩ 1 hk_gt h1pos).val := rfl
      dsimp only [valK]; simp only [hk0, hsk_ne0, ↓reduceIte, hqk, hqsk]
      rw [qMulM_eq, qAddM_eq, qAddM_eq, qMulM_eq, qAddM_eq]
      congr 1
      rw [add_assoc']; congr 1
      have hsk_eq : (⟨succOrdM k, hsk_ω⟩ : NatM N) = ⟨k, hk⟩ + 1 := by
        apply NatM.ext; change succOrdM k = addM k (succOrdM (emptyM N))
        rw [addM_succ k mem_omegaM_zero, addM_zero]
      have hadd_f : frac ⟨succOrdM k, hsk_ω⟩ 1 hsk_gt h1pos = frac ⟨k, hk⟩ 1 hk_gt h1pos + 1 := by
        rw [show (1 : QPosM N) = frac 1 1 h1pos h1pos from rfl, add_frac]
        rw [frac_eq_iff]; simp only [mul_one, one_mul, hsk_eq]
      rw [hadd_f, right_distrib', mul_comm' 1 d, mul_one']
  obtain ⟨n, hn_pos, hn_gt⟩ := archimedean u d
  have hn_ne0 : n.val ≠ emptyM N := fun h =>
    notMem_emptyM (emptyM N) (by have h' : emptyM N ∈ₘ n.val := hn_pos; rwa [h] at h')
  have hn_notA : ¬ ((seq ⬝ₘ n.val) ∈ₘ A) := by
    intro hmem
    have hqeq : (⟨seq ⬝ₘ n.val, hseq_Q n.val n.mem⟩ : QPosM N) =
        a₀ + frac n 1 hn_pos h1pos * d := by
      apply ext; dsimp only; rw [hseq_eq n.val n.mem]; dsimp only [valK]; simp only [hn_ne0,
        ↓reduceIte]
      change qAddM a₀.val (qMulM (frac n 1 hn_pos h1pos).val d.val) = _
      rw [qMulM_eq, qAddM_eq]
    have hu_lt : u < ⟨seq ⬝ₘ n.val, hseq_Q n.val n.mem⟩ := by
      rw [hqeq]
      exact lt_trans hn_gt (by rw [add_comm']; exact lt_add_right _ _)
    exact hu (hA_down u ⟨seq ⬝ₘ n.val, hseq_Q n.val n.mem⟩ hmem hu_lt)
  have hBad : Def1 N (fun k => k ∈ₘ omegaM N ∧ ¬ ((seq ⬝ₘ k) ∈ₘ A)) :=
    (Def1.mem_const (omegaM N)).and
      ((Def1.mem_const A).comp_fn (DefFn2.fix_left defFn2_appM seq)).not
  obtain ⟨k₀, _, ⟨hk₀_ω, hk₀_notA⟩, hk₀_min⟩ :=
    ord_least hBad ⟨n.val, isOrdinalM_mem omegaM_isOrdinal n.mem, n.mem, hn_notA⟩
  have hk₀_ne0 : k₀ ≠ emptyM N := fun h0 => hk₀_notA (by rw [h0, hseq0]; exact ha₀)
  have hpred : ∀ k : N, k ∈ₘ omegaM N → k ≠ emptyM N → ∃ m : N, m ∈ₘ omegaM N ∧ k = succOrdM m := by
    have hQ : Def1 N (fun k => k ≠ emptyM N → ∃ m : N, m ∈ₘ omegaM N ∧ k = succOrdM m) :=
      (Def1.eq_const (emptyM N)).not.imp
        (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
          (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
    exact omegaM_ind hQ (fun h => (h rfl).elim) (fun m hm _ _ => ⟨m, hm, rfl⟩)
  obtain ⟨m, hm_ω, hk₀_eq⟩ := hpred k₀ hk₀_ω hk₀_ne0
  have hm_lt : m ∈ₘ k₀ := hk₀_eq ▸ mem_succOrdM.mpr (Or.inl rfl)
  have hm_inA : (seq ⬝ₘ m) ∈ₘ A := by
    by_contra hnot
    exact hk₀_min m hm_lt ⟨hm_ω, hnot⟩
  let a : QPosM N := ⟨seq ⬝ₘ m, hseq_Q m hm_ω⟩
  refine ⟨a, hm_inA, ?_, ?_⟩
  · by_cases hm0 : m = emptyM N
    · have ha_eq : a = a₀ := ext (by dsimp only [a]; rw [hm0, hseq0])
      rw [ha_eq]
    · have hm_gt : (0 : NatM N) < ⟨m, hm_ω⟩ :=
        NatM.zero_lt_of_ne_zero fun h => hm0 (congrArg NatM.val h)
      have ha_eq : a = a₀ + frac ⟨m, hm_ω⟩ 1 hm_gt h1pos * d := by
        apply ext; dsimp only [a]; rw [hseq_eq m hm_ω]; dsimp only [valK]; simp only [hm0,
          ↓reduceIte]
        change qAddM a₀.val (qMulM (frac ⟨m, hm_ω⟩ 1 hm_gt h1pos).val d.val) = _
        rw [qMulM_eq, qAddM_eq]
      rw [ha_eq]; exact le_of_lt (lt_add_right _ _)
  · have had : (a + d).val = (seq ⬝ₘ k₀) := by
      rw [hk₀_eq, hseqs m hm_ω, qAddM_eq a d]
    rw [had]; exact hk₀_notA

end QPosM

end QPos

/-! ### 3. Positive Dedekind Cuts `RPosSet N` -/

section RPos

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- A positive Dedekind cut in `QPosSet N`: nonempty, proper, downward closed, with no greatest
  element. -/
def IsRPosCut (A : N) : Prop :=
  A ⊆ₘ QPosSet N ∧
  (∃ a : N, a ∈ₘ A) ∧
  (∃ u : N, u ∈ₘ QPosSet N ∧ ¬ (u ∈ₘ A)) ∧
  (∀ p q : N, q ∈ₘ A → (∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N,
      (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) → p ∈ₘ A) ∧
  (∀ p : N, p ∈ₘ A → ∃ q : N, q ∈ₘ A ∧
      ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩)

lemma def1_isRPosCut : Def1 N (IsRPosCut (N := N)) := by
  have hsub : Def1 N (fun A => A ⊆ₘ QPosSet N) := Def1.of_def2_right (QPosSet N) def2_subM
  have hne : Def1 N (fun A => ∃ a : N, a ∈ₘ A) := Def1.ex_of_def2 Def2.mem.swap
  have hprop : Def1 N (fun A => ∃ u : N, u ∈ₘ QPosSet N ∧ ¬ (u ∈ₘ A)) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (QPosSet N))).and Def2.mem.swap.not)
  have hdown : Def1 N (fun A => ∀ p q : N, q ∈ₘ A →
      (∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) → p ∈ₘ A) := by
    have h3 : Def3 N (fun A p q => q ∈ₘ A →
        (∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) → p ∈ₘ A) :=
      (Def3.of_def2_02 Def2.mem.swap).imp
        ((Def3.of_def2_12 QPosM.def2_qLt).imp (Def3.of_def2_01 Def2.mem.swap))
    exact Def1.all_of_def2 (Def2.all_of_def3 h3)
  have hnomax : Def1 N (fun A => ∀ p : N, p ∈ₘ A → ∃ q : N, q ∈ₘ A ∧
      ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) := by
    have h3 : Def3 N (fun A p q => q ∈ₘ A ∧
        ∃ hp : p ∈ₘ QPosSet N, ∃ hq : q ∈ₘ QPosSet N, (⟨p, hp⟩ : QPosM N) < ⟨q, hq⟩) :=
      (Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 QPosM.def2_qLt)
    exact Def1.all_of_def2 ((Def2.mem.swap).imp (Def2.ex_of_def3 h3))
  exact hsub.and (hne.and (hprop.and (hdown.and hnomax)))

/-- The internal set of positive Dedekind cuts `ℝ⁺_N ⊆ 𝒫(ℚ⁺_N)`. -/
noncomputable def RPosSet (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  sepM (powersetM (QPosSet N)) def1_isRPosCut

lemma mem_RPosSet {A : N} : A ∈ₘ RPosSet N ↔ IsRPosCut A := by
  rw [RPosSet, mem_sepM, mem_powersetM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Lean subtype of positive Dedekind cuts inside `N`. -/
structure RPosM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] where
  /-- The internal Dedekind cut representing the positive real number. -/
  val : N
  mem : val ∈ₘ RPosSet N

namespace RPosM

lemma ext {A B : RPosM N} (h : A.val = B.val) : A = B := by
  cases A; cases B; congr

lemma isCut (A : RPosM N) : IsRPosCut A.val := mem_RPosSet.mp A.mem

lemma sub_Q (A : RPosM N) : A.val ⊆ₘ QPosSet N := A.isCut.1

lemma nonempty (A : RPosM N) : ∃ a : QPosM N, a.val ∈ₘ A.val := by
  rcases A.isCut.2.1 with ⟨a, ha⟩
  exact ⟨⟨a, A.sub_Q a ha⟩, ha⟩

lemma proper (A : RPosM N) : ∃ u : QPosM N, ¬ (u.val ∈ₘ A.val) := by
  rcases A.isCut.2.2.1 with ⟨u, huQ, huA⟩
  exact ⟨⟨u, huQ⟩, huA⟩

lemma down (A : RPosM N) {p q : QPosM N} (hq : q.val ∈ₘ A.val) (hpq : p < q) : p.val ∈ₘ A.val :=
  A.isCut.2.2.2.1 p.val q.val hq ⟨p.mem, q.mem, hpq⟩

lemma no_max (A : RPosM N) {p : QPosM N} (hp : p.val ∈ₘ A.val) :
    ∃ q : QPosM N, q.val ∈ₘ A.val ∧ p < q := by
  rcases A.isCut.2.2.2.2 p.val hp with ⟨q, hqA, _, hqQ, hlt⟩
  exact ⟨⟨q, hqQ⟩, hqA, hlt⟩

lemma lt_of_mem_notMem (A : RPosM N) {p u : QPosM N} (hp : p.val ∈ₘ A.val) (hu : ¬
  (u.val ∈ₘ A.val)) :
    p < u := by
  by_contra hle
  rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
  · exact hu (A.down hp hlt)
  · exact hu hp

/-- Internal addition of positive cuts: `A + B = { p + q | p ∈ A, q ∈ B }`. -/
noncomputable def addCutM (A B : N) : N :=
  sepM (QPosSet N) (Def1.ex_of_def2 (Def2.ex_of_def3
    ((Def3.of_def1_1 (Def1.mem_const A)).and
      ((Def3.of_def1_2 (Def1.mem_const B)).and
        (show Def3 N (fun x a b => QPosM.qAddM a b = x) from
          (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) QPosM.defFn2_qAddM).iff_of_equiv
            fun _ => by simp)))))

lemma mem_addCutM {A B x : N} :
    x ∈ₘ addCutM A B ↔ x ∈ₘ QPosSet N ∧ ∃ a : N, a ∈ₘ A ∧ ∃ b : N, b ∈ₘ B ∧ QPosM.qAddM a b = x :=
      by
  rw [addCutM, mem_sepM]
  constructor
  · rintro ⟨hx, a, b, ha, hb, heq⟩; exact ⟨hx, a, ha, b, hb, heq⟩
  · rintro ⟨hx, a, ha, b, hb, heq⟩; exact ⟨hx, a, b, ha, hb, heq⟩

lemma addCutM_isCut {A B : RPosM N} : IsRPosCut (addCutM A.val B.val) := by
  have hsub : addCutM A.val B.val ⊆ₘ QPosSet N := fun _ h => (mem_addCutM.mp h).1
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rcases A.nonempty with ⟨a, ha⟩; rcases B.nonempty with ⟨b, hb⟩
    exact ⟨(a + b).val, mem_addCutM.mpr ⟨(a + b).mem, a.val, ha, b.val, hb, QPosM.qAddM_eq a b⟩⟩
  · rcases A.proper with ⟨u, hu⟩; rcases B.proper with ⟨v, hv⟩
    refine ⟨(u + v).val, (u + v).mem, fun hmem => ?_⟩
    rcases (mem_addCutM.mp hmem).2 with ⟨a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    have hlt1 : (⟨a, haQ⟩ : QPosM N) < u := A.lt_of_mem_notMem ha hu
    have hlt2 : (⟨b, hbQ⟩ : QPosM N) < v := B.lt_of_mem_notMem hb hv
    have hsum_lt : (⟨a, haQ⟩ : QPosM N) + ⟨b, hbQ⟩ < u + v :=
      lt_trans (QPosM.add_lt_add_right' hlt1 _)
        (by rw [QPosM.add_comm' u, QPosM.add_comm' u]; exact QPosM.add_lt_add_right' hlt2 u)
    have heq' : (⟨a, haQ⟩ : QPosM N) + ⟨b, hbQ⟩ = u + v :=
      QPosM.ext ((QPosM.qAddM_eq _ _).symm.trans heq)
    exact lt_irrefl _ (heq' ▸ hsum_lt)
  · intro p q hq ⟨hpQ, hqQ, hpq⟩
    rcases (mem_addCutM.mp hq).2 with ⟨a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    let P : QPosM N := ⟨p, hpQ⟩; let Q : QPosM N := ⟨q, hqQ⟩
    let aQ : QPosM N := ⟨a, haQ⟩; let bQ : QPosM N := ⟨b, hbQ⟩
    have hQeq : aQ + bQ = Q := QPosM.ext ((QPosM.qAddM_eq _ _).symm.trans heq)
    -- Scale `a' = a * (P / Q) < a`, `b' = b * (P / Q) < b`, so `a' + b' = P`!
    let r : QPosM N := P * Q⁻¹
    have hr_lt1 : r < 1 := by
      have h1 := QPosM.mul_lt_mul_right' hpq Q⁻¹
      rwa [QPosM.mul_inv_cancel'] at h1
    have ha'_lt : aQ * r < aQ := by
      have h1 := QPosM.mul_lt_mul_right' hr_lt1 aQ
      rw [QPosM.mul_comm' r aQ, QPosM.mul_comm' 1 aQ, QPosM.mul_one'] at h1; exact h1
    have hb'_lt : bQ * r < bQ := by
      have h1 := QPosM.mul_lt_mul_right' hr_lt1 bQ
      rw [QPosM.mul_comm' r bQ, QPosM.mul_comm' 1 bQ, QPosM.mul_one'] at h1; exact h1
    have hsum : aQ * r + bQ * r = P := by
      rw [← QPosM.right_distrib', hQeq]
      dsimp only [r]
      rw [QPosM.mul_comm' P Q⁻¹, ← QPosM.mul_assoc', QPosM.mul_inv_cancel', QPosM.mul_comm' 1 P,
        QPosM.mul_one']
    exact mem_addCutM.mpr ⟨hpQ, (aQ * r).val, A.down ha ha'_lt, (bQ * r).val, B.down hb hb'_lt,
      (QPosM.qAddM_eq _ _).trans (congrArg QPosM.val hsum)⟩
  · intro p hp
    rcases mem_addCutM.mp hp with ⟨hpQ, a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    rcases A.no_max (p := ⟨a, haQ⟩) ha with ⟨a', ha', ha_lt⟩
    let bQ : QPosM N := ⟨b, hbQ⟩
    have hlt : (⟨p, hpQ⟩ : QPosM N) < a' + bQ := by
      have hpeq : (⟨p, hpQ⟩ : QPosM N) = ⟨a, haQ⟩ + bQ := QPosM.ext (heq.symm.trans
        (QPosM.qAddM_eq ⟨a, haQ⟩ bQ))
      rw [hpeq]; exact QPosM.add_lt_add_right' ha_lt bQ
    exact ⟨(a' + bQ).val, mem_addCutM.mpr ⟨(a' + bQ).mem, a'.val, ha', b, hb, QPosM.qAddM_eq a' bQ⟩,
      hpQ, (a' + bQ).mem, hlt⟩

/-- Internal multiplication of positive cuts: `A * B = { p * q | p ∈ A, q ∈ B }`. -/
noncomputable def mulCutM (A B : N) : N :=
  sepM (QPosSet N) (Def1.ex_of_def2 (Def2.ex_of_def3
    ((Def3.of_def1_1 (Def1.mem_const A)).and
      ((Def3.of_def1_2 (Def1.mem_const B)).and
        (show Def3 N (fun x a b => QPosM.qMulM a b = x) from
          (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) QPosM.defFn2_qMulM).iff_of_equiv
            fun _ => by simp)))))

lemma mem_mulCutM {A B x : N} :
    x ∈ₘ mulCutM A B ↔ x ∈ₘ QPosSet N ∧ ∃ a : N, a ∈ₘ A ∧ ∃ b : N, b ∈ₘ B ∧ QPosM.qMulM a b = x :=
      by
  rw [mulCutM, mem_sepM]
  constructor
  · rintro ⟨hx, a, b, ha, hb, heq⟩; exact ⟨hx, a, ha, b, hb, heq⟩
  · rintro ⟨hx, a, ha, b, hb, heq⟩; exact ⟨hx, a, b, ha, hb, heq⟩

lemma mulCutM_isCut {A B : RPosM N} : IsRPosCut (mulCutM A.val B.val) := by
  have hsub : mulCutM A.val B.val ⊆ₘ QPosSet N := fun _ h => (mem_mulCutM.mp h).1
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rcases A.nonempty with ⟨a, ha⟩; rcases B.nonempty with ⟨b, hb⟩
    exact ⟨(a * b).val, mem_mulCutM.mpr ⟨(a * b).mem, a.val, ha, b.val, hb, QPosM.qMulM_eq a b⟩⟩
  · rcases A.proper with ⟨u, hu⟩; rcases B.proper with ⟨v, hv⟩
    refine ⟨(u * v).val, (u * v).mem, fun hmem => ?_⟩
    rcases (mem_mulCutM.mp hmem).2 with ⟨a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    have hlt1 : (⟨a, haQ⟩ : QPosM N) < u := A.lt_of_mem_notMem ha hu
    have hlt2 : (⟨b, hbQ⟩ : QPosM N) < v := B.lt_of_mem_notMem hb hv
    have hprod_lt : (⟨a, haQ⟩ : QPosM N) * ⟨b, hbQ⟩ < u * v :=
      lt_trans (QPosM.mul_lt_mul_right' hlt1 _)
        (by rw [QPosM.mul_comm' u, QPosM.mul_comm' u]; exact QPosM.mul_lt_mul_right' hlt2 u)
    have heq' : (⟨a, haQ⟩ : QPosM N) * ⟨b, hbQ⟩ = u * v :=
      QPosM.ext ((QPosM.qMulM_eq _ _).symm.trans heq)
    exact lt_irrefl _ (heq' ▸ hprod_lt)
  · intro p q hq ⟨hpQ, hqQ, hpq⟩
    rcases (mem_mulCutM.mp hq).2 with ⟨a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    let P : QPosM N := ⟨p, hpQ⟩; let Q : QPosM N := ⟨q, hqQ⟩
    let aQ : QPosM N := ⟨a, haQ⟩; let bQ : QPosM N := ⟨b, hbQ⟩
    have hQeq : aQ * bQ = Q := QPosM.ext ((QPosM.qMulM_eq _ _).symm.trans heq)
    let a' : QPosM N := P * bQ⁻¹
    have ha'_lt : a' < aQ := by
      have h1 : P * bQ⁻¹ < Q * bQ⁻¹ := QPosM.mul_lt_mul_right' hpq bQ⁻¹
      rw [← hQeq, QPosM.mul_assoc', QPosM.mul_inv_cancel', QPosM.mul_one'] at h1
      exact h1
    have hprod : a' * bQ = P := by
      dsimp only [a']
      rw [QPosM.mul_assoc', QPosM.mul_comm' bQ⁻¹ bQ, QPosM.mul_inv_cancel', QPosM.mul_one']
    exact mem_mulCutM.mpr ⟨hpQ, a'.val, A.down ha ha'_lt, b, hb,
      (QPosM.qMulM_eq _ _).trans (congrArg QPosM.val hprod)⟩
  · intro p hp
    rcases mem_mulCutM.mp hp with ⟨hpQ, a, ha, b, hb, heq⟩
    have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
    have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hb
    rcases A.no_max (p := ⟨a, haQ⟩) ha with ⟨a', ha', ha_lt⟩
    let bQ : QPosM N := ⟨b, hbQ⟩
    have hlt : (⟨p, hpQ⟩ : QPosM N) < a' * bQ := by
      have hpeq : (⟨p, hpQ⟩ : QPosM N) = ⟨a, haQ⟩ * bQ := QPosM.ext (heq.symm.trans
        (QPosM.qMulM_eq ⟨a, haQ⟩ bQ))
      rw [hpeq]; exact QPosM.mul_lt_mul_right' ha_lt bQ
    exact ⟨(a' * bQ).val, mem_mulCutM.mpr ⟨(a' * bQ).mem, a'.val, ha', b, hb, QPosM.qMulM_eq a' bQ⟩,
      hpQ, (a' * bQ).mem, hlt⟩

/-- The unit positive cut `1 = { q ∈ ℚ⁺ | q < 1 }`. -/
noncomputable def oneCutM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  sepM (QPosSet N) (Def1.of_def2_right (1 : QPosM N).val QPosM.def2_qLt)

lemma mem_oneCutM {x : N} :
    x ∈ₘ oneCutM N ↔ ∃ hx : x ∈ₘ QPosSet N, (⟨x, hx⟩ : QPosM N) < 1 := by
  rw [oneCutM, mem_sepM]
  constructor
  · rintro ⟨hx, _, _, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨hx, hx, (1 : QPosM N).mem, hlt⟩

lemma oneCutM_isCut : IsRPosCut (oneCutM N) := by
  refine ⟨fun _ h => (mem_oneCutM.mp h).1, ?_, ?_, ?_, ?_⟩
  · exact ⟨(QPosM.half (1 : QPosM N)).val, mem_oneCutM.mpr ⟨QPosM.mem _, QPosM.half_lt 1⟩⟩
  · exact ⟨(1 : QPosM N).val, (1 : QPosM N).mem, fun h => lt_irrefl _ (mem_oneCutM.mp h).2⟩
  · intro p q hq ⟨hpQ, _, hpq⟩
    exact mem_oneCutM.mpr ⟨hpQ, lt_trans hpq (mem_oneCutM.mp hq).2⟩
  · intro p hp
    rcases mem_oneCutM.mp hp with ⟨hpQ, hlt⟩
    rcases QPosM.dense hlt with ⟨r, hpr, hr1⟩
    exact ⟨r.val, mem_oneCutM.mpr ⟨r.mem, hr1⟩, hpQ, r.mem, hpr⟩

noncomputable instance : Add (RPosM N) := ⟨fun A B => ⟨addCutM A.val B.val, mem_RPosSet.mpr
  addCutM_isCut⟩⟩
noncomputable instance : Mul (RPosM N) := ⟨fun A B => ⟨mulCutM A.val B.val, mem_RPosSet.mpr
  mulCutM_isCut⟩⟩
noncomputable instance : One (RPosM N) := ⟨⟨oneCutM N, mem_RPosSet.mpr oneCutM_isCut⟩⟩
instance : LE (RPosM N) := ⟨fun A B => A.val ⊆ₘ B.val⟩
instance : LT (RPosM N) := ⟨fun A B => A.val ⊆ₘ B.val ∧ A.val ≠ B.val⟩

lemma mem_add {A B : RPosM N} {x : QPosM N} :
    x.val ∈ₘ (A + B).val ↔ ∃ a b : QPosM N, a.val ∈ₘ A.val ∧ b.val ∈ₘ B.val ∧ a + b = x := by
  change x.val ∈ₘ addCutM A.val B.val ↔ _
  rw [mem_addCutM]
  constructor
  · rintro ⟨_, a, ha, b, hb, heq⟩
    exact ⟨⟨a, A.sub_Q a ha⟩, ⟨b, B.sub_Q b hb⟩, ha, hb, QPosM.ext ((QPosM.qAddM_eq _
      _).symm.trans heq)⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a + b).mem, a.val, ha, b.val, hb, QPosM.qAddM_eq a b⟩

lemma mem_mul {A B : RPosM N} {x : QPosM N} :
    x.val ∈ₘ (A * B).val ↔ ∃ a b : QPosM N, a.val ∈ₘ A.val ∧ b.val ∈ₘ B.val ∧ a * b = x := by
  change x.val ∈ₘ mulCutM A.val B.val ↔ _
  rw [mem_mulCutM]
  constructor
  · rintro ⟨_, a, ha, b, hb, heq⟩
    exact ⟨⟨a, A.sub_Q a ha⟩, ⟨b, B.sub_Q b hb⟩, ha, hb, QPosM.ext ((QPosM.qMulM_eq _
      _).symm.trans heq)⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a * b).mem, a.val, ha, b.val, hb, QPosM.qMulM_eq a b⟩

lemma mem_one {x : QPosM N} : x.val ∈ₘ (1 : RPosM N).val ↔ x < 1 := by
  change x.val ∈ₘ oneCutM N ↔ _
  rw [mem_oneCutM]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.mem, h⟩⟩

lemma add_comm' (A B : RPosM N) : A + B = B + A := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A + B).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A + B).val from hx) with ⟨a, b, ha, hb,
      heq⟩
    exact mem_add.mpr ⟨b, a, hb, ha, (QPosM.add_comm' b a).trans heq⟩
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (B + A).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (B + A).val from hx) with ⟨b, a, hb, ha,
      heq⟩
    exact mem_add.mpr ⟨a, b, ha, hb, (QPosM.add_comm' a b).trans heq⟩

lemma add_assoc' (A B C : RPosM N) : (A + B) + C = A + (B + C) := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := ((A + B) + C).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ ((A + B) + C).val from hx) with ⟨ab, c,
      hab, hc, h1⟩
    rcases mem_add.mp hab with ⟨a, b, ha, hb, rfl⟩
    exact mem_add.mpr ⟨a, b + c, ha, mem_add.mpr ⟨b, c, hb, hc, rfl⟩, (QPosM.add_assoc' a b
      c).symm.trans h1⟩
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A + (B + C)).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A + (B + C)).val from hx) with ⟨a, bc,
      ha, hbc, h1⟩
    rcases mem_add.mp hbc with ⟨b, c, hb, hc, rfl⟩
    exact mem_add.mpr ⟨a + b, c, mem_add.mpr ⟨a, b, ha, hb, rfl⟩, hc, (QPosM.add_assoc' a b
      c).trans h1⟩

lemma mul_comm' (A B : RPosM N) : A * B = B * A := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * B).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * B).val from hx) with ⟨a, b, ha, hb,
      heq⟩
    exact mem_mul.mpr ⟨b, a, hb, ha, (QPosM.mul_comm' b a).trans heq⟩
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (B * A).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (B * A).val from hx) with ⟨b, a, hb, ha,
      heq⟩
    exact mem_mul.mpr ⟨a, b, ha, hb, (QPosM.mul_comm' a b).trans heq⟩

lemma mul_assoc' (A B C : RPosM N) : (A * B) * C = A * (B * C) := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := ((A * B) * C).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ ((A * B) * C).val from hx) with ⟨ab, c,
      hab, hc, h1⟩
    rcases mem_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
    exact mem_mul.mpr ⟨a, b * c, ha, mem_mul.mpr ⟨b, c, hb, hc, rfl⟩, (QPosM.mul_assoc' a b
      c).symm.trans h1⟩
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * (B * C)).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * (B * C)).val from hx) with ⟨a, bc,
      ha, hbc, h1⟩
    rcases mem_mul.mp hbc with ⟨b, c, hb, hc, rfl⟩
    exact mem_mul.mpr ⟨a * b, c, mem_mul.mpr ⟨a, b, ha, hb, rfl⟩, hc, (QPosM.mul_assoc' a b
      c).trans h1⟩

lemma mul_one' (A : RPosM N) : A * 1 = A := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * 1).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * 1).val from hx) with ⟨a, q, ha, hq1,
      heq⟩
    have hq_lt : q < 1 := mem_one.mp hq1
    have hlt : a * q < a := by
      have h1 := QPosM.mul_lt_mul_right' hq_lt a
      rw [QPosM.mul_comm' q a, QPosM.mul_comm' 1 a, QPosM.mul_one'] at h1; exact h1
    have hval : (a * q).val = x := congrArg QPosM.val heq
    exact hval ▸ A.down ha hlt
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := A.sub_Q x hx
    let X : QPosM N := ⟨x, hxQ⟩
    rcases A.no_max (p := X) hx with ⟨a, ha, hxa⟩
    let q : QPosM N := X * a⁻¹
    have hq1 : q < 1 := by
      have h1 := QPosM.mul_lt_mul_right' hxa a⁻¹
      rwa [QPosM.mul_inv_cancel'] at h1
    have hprod : a * q = X := by
      dsimp only [q]
      rw [QPosM.mul_comm' X a⁻¹, ← QPosM.mul_assoc', QPosM.mul_inv_cancel', QPosM.mul_comm' 1 X,
        QPosM.mul_one']
    exact mem_mul.mpr ⟨a, q, ha, mem_one.mpr hq1, hprod⟩

lemma left_distrib' (A B C : RPosM N) : A * (B + C) = A * B + A * C := by
  apply ext; apply extM; intro x
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * (B + C)).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * (B + C)).val from hx) with ⟨a, bc,
      ha, hbc, h1⟩
    rcases mem_add.mp hbc with ⟨b, c, hb, hc, rfl⟩
    exact mem_add.mpr ⟨a * b, a * c, mem_mul.mpr ⟨a, b, ha, hb, rfl⟩,
      mem_mul.mpr ⟨a, c, ha, hc, rfl⟩, (QPosM.left_distrib' a b c).symm.trans h1⟩
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * B + A * C).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * B + A * C).val from hx) with ⟨ab, ac,
      hab, hac, h1⟩
    rcases mem_mul.mp hab with ⟨a₁, b, ha₁, hb, rfl⟩
    rcases mem_mul.mp hac with ⟨a₂, c, ha₂, hc, rfl⟩
    rcases le_total a₁ a₂ with hle | hle
    · have hsum_le : a₁ * b + a₂ * c ≤ a₂ * (b + c) := by
        rw [QPosM.left_distrib']
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact le_of_lt (QPosM.add_lt_add_right' (QPosM.mul_lt_mul_right' hlt b) _)
        · exact le_refl _
      rcases lt_or_eq_of_le hsum_le with hlt | heq
      · exact (A * (B + C)).down (mem_mul.mpr ⟨a₂, b + c, ha₂, mem_add.mpr ⟨b, c, hb, hc, rfl⟩,
        rfl⟩)
          (h1 ▸ hlt)
      · have hval : (a₂ * (b + c)).val = x := congrArg QPosM.val (heq.symm.trans h1)
        exact hval ▸ mem_mul.mpr ⟨a₂, b + c, ha₂, mem_add.mpr ⟨b, c, hb, hc, rfl⟩, rfl⟩
    · have hsum_le : a₁ * b + a₂ * c ≤ a₁ * (b + c) := by
        rw [QPosM.left_distrib']
        rcases lt_or_eq_of_le hle with hlt | rfl
        · rw [QPosM.add_comm' (a₁ * b), QPosM.add_comm' (a₁ * b)]
          exact le_of_lt (QPosM.add_lt_add_right' (QPosM.mul_lt_mul_right' hlt c) _)
        · exact le_refl _
      rcases lt_or_eq_of_le hsum_le with hlt | heq
      · exact (A * (B + C)).down (mem_mul.mpr ⟨a₁, b + c, ha₁, mem_add.mpr ⟨b, c, hb, hc, rfl⟩,
        rfl⟩)
          (h1 ▸ hlt)
      · have hval : (a₁ * (b + c)).val = x := congrArg QPosM.val (heq.symm.trans h1)
        exact hval ▸ mem_mul.mpr ⟨a₁, b + c, ha₁, mem_add.mpr ⟨b, c, hb, hc, rfl⟩, rfl⟩

lemma le_total' (A B : RPosM N) : A ≤ B ∨ B ≤ A := by
  by_contra h
  push Not at h
  have h1 : ∃ a : N, a ∈ₘ A.val ∧ ¬ (a ∈ₘ B.val) := by
    by_contra hall; push Not at hall; exact h.1 hall
  have h2 : ∃ b : N, b ∈ₘ B.val ∧ ¬ (b ∈ₘ A.val) := by
    by_contra hall; push Not at hall; exact h.2 hall
  rcases h1 with ⟨a, haA, haB⟩
  rcases h2 with ⟨b, hbB, hbA⟩
  have haQ : a ∈ₘ QPosSet N := A.sub_Q a haA
  have hbQ : b ∈ₘ QPosSet N := B.sub_Q b hbB
  have hlt1 : (⟨a, haQ⟩ : QPosM N) < ⟨b, hbQ⟩ := A.lt_of_mem_notMem haA hbA
  have hlt2 : (⟨b, hbQ⟩ : QPosM N) < ⟨a, haQ⟩ := B.lt_of_mem_notMem hbB haB
  exact lt_asymm hlt1 hlt2

lemma lt_iff_exists (A B : RPosM N) :
    A < B ↔ ∃ b : QPosM N, b.val ∈ₘ B.val ∧ ¬ (b.val ∈ₘ A.val) := by
  constructor
  · rintro ⟨hsub, hne⟩
    by_contra hall; push Not at hall
    apply hne; apply extM; intro x
    exact ⟨fun hx => hsub x hx, fun hx => hall ⟨x, B.sub_Q x hx⟩ hx⟩
  · rintro ⟨b, hbB, hbA⟩
    refine ⟨?_, fun heq => hbA (heq ▸ hbB)⟩
    rcases le_total' A B with hle | hle
    · exact hle
    · exact (hbA (hle b.val hbB)).elim

lemma le_antisymm' {A B : RPosM N} (h1 : A ≤ B) (h2 : B ≤ A) : A = B :=
  ext (extM fun x => ⟨fun hx => h1 x hx, fun hx => h2 x hx⟩)

lemma le_trans' {A B C : RPosM N} (h1 : A ≤ B) (h2 : B ≤ C) : A ≤ C :=
  fun x hx => h2 x (h1 x hx)

lemma lt_add_right' (A B : RPosM N) : A < A + B := by
  rcases B.nonempty with ⟨b, hb⟩
  rcases A.nonempty with ⟨a₀, ha₀⟩
  rcases A.proper with ⟨u, hu⟩
  obtain ⟨a, haA, _, had_notA⟩ := QPosM.exists_boundary_step A.sub_Q
    (fun p q hq hpq => A.down hq hpq) ha₀ hu (d := b)
  exact (lt_iff_exists A (A + B)).mpr ⟨a + b, mem_add.mpr ⟨a, b, haA, hb, rfl⟩, had_notA⟩

lemma add_le_add_right' {A B : RPosM N} (h : A ≤ B) (C : RPosM N) : A + C ≤ B + C := by
  intro x hx
  have hxQ : x ∈ₘ QPosSet N := (A + C).sub_Q x hx
  rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A + C).val from hx) with ⟨a, c, ha, hc, heq⟩
  exact (mem_add (x := ⟨x, hxQ⟩)).mpr ⟨a, c, h a.val ha, hc, heq⟩

lemma mul_le_mul_right' {A B : RPosM N} (h : A ≤ B) (C : RPosM N) : A * C ≤ B * C := by
  intro x hx
  have hxQ : x ∈ₘ QPosSet N := (A * C).sub_Q x hx
  rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * C).val from hx) with ⟨a, c, ha, hc, heq⟩
  exact (mem_mul (x := ⟨x, hxQ⟩)).mpr ⟨a, c, h a.val ha, hc, heq⟩

/-- Subtraction on positive cuts: if `A < B`, there exists `D : RPosM N` with `A + D = B`. -/
lemma exists_add_of_lt {A B : RPosM N} (hAB : A < B) : ∃ D : RPosM N, A + D = B := by
  -- Define `D = { d ∈ QPosSet N | ∃ b ∈ B, ∀ a ∈ A, a + d < b }`.
  have hD_def : Def1 N (fun d => ∃ b : N, b ∈ₘ B.val ∧ ∀ a : N, a ∈ₘ A.val →
      ∃ hp : QPosM.qAddM a d ∈ₘ QPosSet N, ∃ hq : b ∈ₘ QPosSet N,
        (⟨QPosM.qAddM a d, hp⟩ : QPosM N) < ⟨b, hq⟩) := by
    have hlt_add : Def3 N (fun d b a =>
        ∃ hp : QPosM.qAddM a d ∈ₘ QPosSet N, ∃ hq : b ∈ₘ QPosSet N,
          (⟨QPosM.qAddM a d, hp⟩ : QPosM N) < ⟨b, hq⟩) := by
      have h4 : Definable N (k := 4) (fun zs =>
          QPosM.qAddM (zs 2) (zs 0) = zs 3 ∧
          (∃ hp : zs 3 ∈ₘ QPosSet N, ∃ hq : zs 1 ∈ₘ QPosSet N, (⟨zs 3, hp⟩ : QPosM N) < ⟨zs 1,
            hq⟩)) :=
        (Definable.reindex (g := (![2, 0, 3] : Fin 3 → Fin 4)) QPosM.defFn2_qAddM).and
          (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) QPosM.def2_qLt)
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨s, hs, hlt⟩; change QPosM.qAddM (xs 2) (xs 0) = s at hs; subst hs; exact hlt
        · intro hlt; exact ⟨QPosM.qAddM (xs 2) (xs 0), rfl, hlt⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const B.val)).and
      (Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const A.val)).imp hlt_add)))
  let Dval : N := sepM (QPosSet N) hD_def
  have hmemD : ∀ d : QPosM N, d.val ∈ₘ Dval ↔ ∃ b : QPosM N, b.val ∈ₘ B.val ∧ ∀ a : QPosM N,
    a.val ∈ₘ A.val → a + d < b := by
    intro d; rw [mem_sepM]; constructor
    · rintro ⟨_, b, hb, hall⟩
      refine ⟨⟨b, B.sub_Q b hb⟩, hb, fun a ha => ?_⟩
      rcases hall a.val ha with ⟨hp, _, hlt⟩
      have heq : (⟨QPosM.qAddM a.val d.val, hp⟩ : QPosM N) = a + d := QPosM.ext (QPosM.qAddM_eq a d)
      rwa [heq] at hlt
    · rintro ⟨b, hb, hall⟩
      refine ⟨d.mem, b.val, hb, fun a ha => ?_⟩
      have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
      have hlt := hall ⟨a, haQ⟩ ha
      have heq : QPosM.qAddM a d.val = (⟨a, haQ⟩ + d : QPosM N).val := QPosM.qAddM_eq ⟨a, haQ⟩ d
      refine ⟨heq ▸ QPosM.mem _, b.mem, ?_⟩
      have hcast : (⟨QPosM.qAddM a d.val, heq ▸ QPosM.mem _⟩ : QPosM N) = ⟨a, haQ⟩ + d :=
        QPosM.ext heq
      rwa [hcast]
  have hD_cut : IsRPosCut Dval := by
    have hsub : Dval ⊆ₘ QPosSet N := fun _ h => (mem_sepM hD_def).mp h |>.1
    refine ⟨hsub, ?_, ?_, ?_, ?_⟩
    · rcases (lt_iff_exists A B).mp hAB with ⟨b₀, hb₀B, hb₀A⟩
      rcases B.no_max hb₀B with ⟨b₁, hb₁B, hb₀₁⟩
      rcases QPosM.exists_add_of_lt hb₀₁ with ⟨d₀, hd₀⟩
      refine ⟨d₀.val, (hmemD d₀).mpr ⟨b₁, hb₁B, fun a ha => ?_⟩⟩
      have hab : a < b₀ := A.lt_of_mem_notMem ha hb₀A
      rw [← hd₀]; exact QPosM.add_lt_add_right' hab d₀
    · rcases B.proper with ⟨u, huB⟩
      refine ⟨u.val, u.mem, fun h => ?_⟩
      rcases (hmemD u).mp h with ⟨b, hbB, hall⟩
      rcases A.nonempty with ⟨a, ha⟩
      have hbu : b < u := B.lt_of_mem_notMem hbB huB
      have hub : u < b := lt_trans (by rw [QPosM.add_comm']; exact QPosM.lt_add_right u a)
        (hall a ha)
      exact lt_asymm hbu hub
    · intro p q hq ⟨hpQ, hqQ, hpq⟩
      rcases (hmemD ⟨q, hqQ⟩).mp hq with ⟨b, hbB, hall⟩
      refine (hmemD ⟨p, hpQ⟩).mpr ⟨b, hbB, fun a ha => lt_trans ?_ (hall a ha)⟩
      rw [QPosM.add_comm' a, QPosM.add_comm' a]
      exact QPosM.add_lt_add_right' hpq a
    · intro p hp
      have hpQ : p ∈ₘ QPosSet N := hsub p hp
      let P : QPosM N := ⟨p, hpQ⟩
      rcases (hmemD P).mp hp with ⟨b, hbB, hall⟩
      rcases B.no_max hbB with ⟨b', hb'B, hbb'⟩
      rcases QPosM.exists_add_of_lt hbb' with ⟨ε, hε⟩
      refine ⟨(P + ε).val, (hmemD (P + ε)).mpr ⟨b', hb'B, fun a ha => ?_⟩, hpQ, (P + ε).mem,
        QPosM.lt_add_right P ε⟩
      rw [← QPosM.add_assoc', ← hε]; exact QPosM.add_lt_add_right' (hall a ha) ε
  let D : RPosM N := ⟨Dval, mem_RPosSet.mpr hD_cut⟩
  refine ⟨D, ext (extM fun x => ?_)⟩
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A + D).sub_Q x hx
    rcases mem_add.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A + D).val from hx) with ⟨a, d, ha, hd,
      hsum⟩
    rcases (hmemD d).mp hd with ⟨b, hbB, hall⟩
    exact B.down hbB (hsum ▸ hall a ha)
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := B.sub_Q x hx
    let X : QPosM N := ⟨x, hxQ⟩
    by_cases hxA : x ∈ₘ A.val
    · rcases (lt_iff_exists A B).mp hAB with ⟨b₀, hb₀B, hb₀A⟩
      rcases B.no_max hb₀B with ⟨b₁, hb₁B, hb₀₁⟩
      rcases QPosM.exists_add_of_lt hb₀₁ with ⟨η, hη⟩
      by_cases hlt : QPosM.half η < X
      · rcases QPosM.exists_add_of_lt hlt with ⟨a, ha_eq⟩
        have ha_lt_X : a < X := by rw [← ha_eq, QPosM.add_comm']; exact QPosM.lt_add_right a _
        have haA : a.val ∈ₘ A.val := A.down hxA ha_lt_X
        have hdD : (QPosM.half η).val ∈ₘ Dval := (hmemD _).mpr ⟨b₁, hb₁B, fun a' ha' => by
          have h1 : a' < b₀ := A.lt_of_mem_notMem ha' hb₀A
          have h2 : a' + QPosM.half η < b₀ + QPosM.half η := QPosM.add_lt_add_right' h1 _
          have h3 : b₀ + QPosM.half η < b₀ + η := by
            rw [QPosM.add_comm' b₀, QPosM.add_comm' b₀]; exact QPosM.add_lt_add_right'
              (QPosM.half_lt η) b₀
          exact lt_trans h2 (hη ▸ h3)⟩
        exact mem_add.mpr ⟨a, QPosM.half η, haA, hdD, (QPosM.add_comm' a _).trans ha_eq⟩
      · have hXle : X ≤ QPosM.half η := not_lt.mp hlt
        have haA : (QPosM.half X).val ∈ₘ A.val := A.down hxA (QPosM.half_lt X)
        have hXltη : QPosM.half X < η := lt_trans (QPosM.half_lt X) (lt_of_le_of_lt hXle
          (QPosM.half_lt η))
        have hdD : (QPosM.half X).val ∈ₘ Dval := (hmemD _).mpr ⟨b₁, hb₁B, fun a' ha' => by
          have h1 : a' < b₀ := A.lt_of_mem_notMem ha' hb₀A
          have h2 : a' + QPosM.half X < b₀ + QPosM.half X := QPosM.add_lt_add_right' h1 _
          have h3 : b₀ + QPosM.half X < b₀ + η := by
            rw [QPosM.add_comm' b₀, QPosM.add_comm' b₀]; exact QPosM.add_lt_add_right' hXltη b₀
          exact lt_trans h2 (hη ▸ h3)⟩
        exact mem_add.mpr ⟨QPosM.half X, QPosM.half X, haA, hdD, QPosM.half_add_half X⟩
    · rcases B.no_max (p := X) hx with ⟨y, hyB, hXy⟩
      rcases QPosM.exists_add_of_lt hXy with ⟨η, hη⟩
      rcases A.nonempty with ⟨a₀, ha₀⟩
      obtain ⟨a, haA, _, had_notA⟩ := QPosM.exists_boundary_step A.sub_Q
        (fun p q hq hpq => A.down hq hpq) ha₀ (u := X) hxA (d := QPosM.half η)
      have ha_lt_X : a < X := A.lt_of_mem_notMem haA hxA
      rcases QPosM.exists_add_of_lt ha_lt_X with ⟨d, had⟩
      have hdD : d.val ∈ₘ Dval := (hmemD d).mpr ⟨y, hyB, fun a' ha' => by
        have h1 : a' < a + QPosM.half η := A.lt_of_mem_notMem ha' had_notA
        have h2 : a' + d < (a + QPosM.half η) + d := QPosM.add_lt_add_right' h1 d
        have h3 : (a + QPosM.half η) + d = X + QPosM.half η := by
          rw [QPosM.add_assoc', QPosM.add_comm' (QPosM.half η) d, ← QPosM.add_assoc', had]
        have h4 : X + QPosM.half η < X + η := by
          rw [QPosM.add_comm' X, QPosM.add_comm' X]; exact QPosM.add_lt_add_right' (QPosM.half_lt
            η) X
        exact lt_trans (h3 ▸ h2) (hη ▸ h4)⟩
      exact mem_add.mpr ⟨a, d, haA, hdD, had⟩

lemma add_right_cancel' {A B C : RPosM N} (h : A + C = B + C) : A = B := by
  rcases le_total' A B with hAB | hBA
  · by_cases heq : A = B
    · exact heq
    · rcases exists_add_of_lt ⟨hAB, fun hv => heq (ext hv)⟩ with ⟨D, rfl⟩
      have hlt : A + C < (A + C) + D := lt_add_right' (A + C) D
      have heq' : (A + C) + D = A + C := by
        rw [add_assoc', add_comm' C D, ← add_assoc', h]
      exact (hlt.2 (congrArg RPosM.val heq'.symm)).elim
  · by_cases heq : B = A
    · exact heq.symm
    · rcases exists_add_of_lt ⟨hBA, fun hv => heq (ext hv)⟩ with ⟨D, rfl⟩
      have hlt : B + C < (B + C) + D := lt_add_right' (B + C) D
      have heq' : (B + C) + D = B + C := by
        rw [add_assoc', add_comm' C D, ← add_assoc', h.symm]
      exact (hlt.2 (congrArg RPosM.val heq'.symm)).elim

/-- Multiplicative inverse on positive cuts: `∀ A : RPosM N, ∃ B : RPosM N, A * B = 1`. -/
lemma exists_mul_inv (A : RPosM N) : ∃ B : RPosM N, A * B = 1 := by
  -- Define `B = { r ∈ QPosSet N | ∃ s ∈ QPosSet N, r < s ∧ ∀ a ∈ A, a * s < 1 }`.
  have hB_def : Def1 N (fun r => ∃ s : N, s ∈ₘ QPosSet N ∧
      (∃ hr : r ∈ₘ QPosSet N, ∃ hs : s ∈ₘ QPosSet N, (⟨r, hr⟩ : QPosM N) < ⟨s, hs⟩) ∧
      ∀ a : N, a ∈ₘ A.val → ∃ hp : QPosM.qMulM a s ∈ₘ QPosSet N, ∃ h1 : (1 : QPosM N).val ∈ₘ
        QPosSet N,
        (⟨QPosM.qMulM a s, hp⟩ : QPosM N) < ⟨(1 : QPosM N).val, h1⟩) := by
    have hlt_mul : Def3 N (fun r s a =>
        ∃ hp : QPosM.qMulM a s ∈ₘ QPosSet N, ∃ h1 : (1 : QPosM N).val ∈ₘ QPosSet N,
          (⟨QPosM.qMulM a s, hp⟩ : QPosM N) < ⟨(1 : QPosM N).val, h1⟩) := by
      have h4 : Definable N (k := 4) (fun zs =>
          QPosM.qMulM (zs 2) (zs 1) = zs 3 ∧
          (∃ hp : zs 3 ∈ₘ QPosSet N, ∃ h1 : (1 : QPosM N).val ∈ₘ QPosSet N,
            (⟨zs 3, hp⟩ : QPosM N) < ⟨(1 : QPosM N).val, h1⟩)) :=
        (Definable.reindex (g := (![2, 1, 3] : Fin 3 → Fin 4)) QPosM.defFn2_qMulM).and
          (Definable.reindex (g := (![3] : Fin 1 → Fin 4))
            (Def1.of_def2_right (1 : QPosM N).val QPosM.def2_qLt))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨p, hp, hlt⟩; change QPosM.qMulM (xs 2) (xs 1) = p at hp; subst hp; exact hlt
        · intro hlt; exact ⟨QPosM.qMulM (xs 2) (xs 1), rfl, hlt⟩
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (QPosSet N))).and
      (QPosM.def2_qLt.and (Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const A.val)).imp hlt_mul))))
  let Bval : N := sepM (QPosSet N) hB_def
  have hmemB : ∀ r : QPosM N, r.val ∈ₘ Bval ↔ ∃ s : QPosM N, r < s ∧ ∀ a : QPosM N, a.val ∈ₘ A.val
    → a * s < 1 := by
    intro r; rw [mem_sepM]; constructor
    · rintro ⟨_, s, hsQ, ⟨_, _, hrs⟩, hall⟩
      refine ⟨⟨s, hsQ⟩, hrs, fun a ha => ?_⟩
      rcases hall a.val ha with ⟨hp, _, hlt⟩
      have heq : (⟨QPosM.qMulM a.val s, hp⟩ : QPosM N) = a * ⟨s, hsQ⟩ := QPosM.ext (QPosM.qMulM_eq
        a ⟨s, hsQ⟩)
      rwa [heq] at hlt
    · rintro ⟨s, hrs, hall⟩
      refine ⟨r.mem, s.val, s.mem, ⟨r.mem, s.mem, hrs⟩, fun a ha => ?_⟩
      have haQ : a ∈ₘ QPosSet N := A.sub_Q a ha
      have hlt := hall ⟨a, haQ⟩ ha
      have heq : QPosM.qMulM a s.val = (⟨a, haQ⟩ * s : QPosM N).val := QPosM.qMulM_eq ⟨a, haQ⟩ s
      refine ⟨heq ▸ QPosM.mem _, (1 : QPosM N).mem, ?_⟩
      have hcast : (⟨QPosM.qMulM a s.val, heq ▸ QPosM.mem _⟩ : QPosM N) = ⟨a, haQ⟩ * s :=
        QPosM.ext heq
      rwa [hcast]
  have hB_cut : IsRPosCut Bval := by
    have hsub : Bval ⊆ₘ QPosSet N := fun _ h => (mem_sepM hB_def).mp h |>.1
    refine ⟨hsub, ?_, ?_, ?_, ?_⟩
    · rcases A.proper with ⟨u, huA⟩
      refine ⟨(QPosM.half u⁻¹).val, (hmemB _).mpr ⟨u⁻¹, QPosM.half_lt u⁻¹, fun a ha => ?_⟩⟩
      have hau : a < u := A.lt_of_mem_notMem ha huA
      have h1 := QPosM.mul_lt_mul_right' hau u⁻¹
      rwa [QPosM.mul_inv_cancel'] at h1
    · rcases A.nonempty with ⟨a₀, ha₀⟩
      refine ⟨a₀⁻¹.val, a₀⁻¹.mem, fun h => ?_⟩
      rcases (hmemB a₀⁻¹).mp h with ⟨s, hlt, hall⟩
      have h1 := hall a₀ ha₀
      have h2 : (1 : QPosM N) < a₀ * s := by
        have h3 := QPosM.mul_lt_mul_right' hlt a₀
        rw [QPosM.mul_comm' a₀⁻¹ a₀, QPosM.mul_inv_cancel', QPosM.mul_comm' s a₀] at h3; exact h3
      exact lt_asymm h1 h2
    · intro p q hq ⟨hpQ, hqQ, hpq⟩
      rcases (hmemB ⟨q, hqQ⟩).mp hq with ⟨s, hqs, hall⟩
      exact (hmemB ⟨p, hpQ⟩).mpr ⟨s, lt_trans hpq hqs, hall⟩
    · intro p hp
      have hpQ : p ∈ₘ QPosSet N := hsub p hp
      let P : QPosM N := ⟨p, hpQ⟩
      rcases (hmemB P).mp hp with ⟨s, hPs, hall⟩
      rcases QPosM.dense hPs with ⟨r, hPr, hrs⟩
      exact ⟨r.val, (hmemB r).mpr ⟨s, hrs, hall⟩, hpQ, r.mem, hPr⟩
  let B : RPosM N := ⟨Bval, mem_RPosSet.mpr hB_cut⟩
  refine ⟨B, ext (extM fun x => ?_)⟩
  constructor
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (A * B).sub_Q x hx
    rcases mem_mul.mp (show (⟨x, hxQ⟩ : QPosM N).val ∈ₘ (A * B).val from hx) with ⟨a, r, ha, hr,
      hprod⟩
    rcases (hmemB r).mp hr with ⟨s, hrs, hall⟩
    have har_lt : a * r < a * s := by
      rw [QPosM.mul_comm' a r, QPosM.mul_comm' a s]; exact QPosM.mul_lt_mul_right' hrs a
    exact mem_one.mpr (hprod ▸ lt_trans har_lt (hall a ha))
  · intro hx
    have hxQ : x ∈ₘ QPosSet N := (1 : RPosM N).sub_Q x hx
    let q : QPosM N := ⟨x, hxQ⟩
    have hq1 : q < 1 := mem_one.mp (show q.val ∈ₘ (1 : RPosM N).val from hx)
    have h1_lt_qi : (1 : QPosM N) < q⁻¹ := by
      have h1 := QPosM.mul_lt_mul_right' hq1 q⁻¹
      rwa [QPosM.mul_inv_cancel', QPosM.mul_comm' 1 q⁻¹, QPosM.mul_one'] at h1
    rcases QPosM.exists_add_of_lt h1_lt_qi with ⟨δ, hδ⟩
    rcases A.nonempty with ⟨a₀, ha₀⟩
    rcases A.proper with ⟨u, hu⟩
    let ε : QPosM N := QPosM.half (a₀ * δ)
    obtain ⟨a, haA, ha₀a, hae_notA⟩ := QPosM.exists_boundary_step A.sub_Q
      (fun p q hq hpq => A.down hq hpq) ha₀ hu (d := ε)
    have hlt_aqi : a + ε < a * q⁻¹ := by
      have h1 : ε < a₀ * δ := QPosM.half_lt (a₀ * δ)
      have h2 : a₀ * δ ≤ a * δ := by
        rcases lt_or_eq_of_le ha₀a with hlt | rfl
        · exact le_of_lt (QPosM.mul_lt_mul_right' hlt δ)
        · exact le_refl _
      have h3 : a + ε < a + a * δ := by
        rw [QPosM.add_comm' a ε, QPosM.add_comm' a (a * δ)]
        exact QPosM.add_lt_add_right' (lt_of_lt_of_le h1 h2) a
      have h4 : a + a * δ = a * q⁻¹ := by
        rw [← hδ, QPosM.left_distrib', QPosM.mul_one']
      exact h4 ▸ h3
    rcases QPosM.dense hlt_aqi with ⟨c, hbc, hcaq⟩
    have hc_notA : ¬ (c.val ∈ₘ A.val) := fun hcA => hae_notA (A.down hcA hbc)
    let r : QPosM N := q * a⁻¹
    let s : QPosM N := c⁻¹
    have hrs : r < s := by
      have h1 := QPosM.mul_lt_mul_right' hcaq (a⁻¹ * c⁻¹)
      have hL : c * (a⁻¹ * c⁻¹) = a⁻¹ := by
        rw [QPosM.mul_comm' a⁻¹ c⁻¹, ← QPosM.mul_assoc', QPosM.mul_inv_cancel', QPosM.mul_comm' 1
          a⁻¹, QPosM.mul_one']
      have hR : a * q⁻¹ * (a⁻¹ * c⁻¹) = q⁻¹ * c⁻¹ := by
        rw [QPosM.mul_comm' a q⁻¹, QPosM.mul_assoc', ← QPosM.mul_assoc' a a⁻¹ c⁻¹,
          QPosM.mul_inv_cancel', QPosM.mul_comm' 1 c⁻¹, QPosM.mul_one']
      rw [hL, hR] at h1
      have h2 := QPosM.mul_lt_mul_right' h1 q
      rw [QPosM.mul_comm' a⁻¹ q, QPosM.mul_assoc' q⁻¹ c⁻¹ q, QPosM.mul_comm' c⁻¹ q,
        ← QPosM.mul_assoc' q⁻¹ q c⁻¹, QPosM.mul_comm' q⁻¹ q, QPosM.mul_inv_cancel',
        QPosM.mul_comm' 1 c⁻¹, QPosM.mul_one'] at h2
      exact h2
    have hrB : r.val ∈ₘ Bval := (hmemB r).mpr ⟨s, hrs, fun a' ha' => by
      have ha'c : a' < c := A.lt_of_mem_notMem ha' hc_notA
      have h1 := QPosM.mul_lt_mul_right' ha'c c⁻¹
      rwa [QPosM.mul_inv_cancel'] at h1⟩
    have hprod : a * r = q := by
      dsimp only [r]
      rw [QPosM.mul_comm' q a⁻¹, ← QPosM.mul_assoc', QPosM.mul_inv_cancel', QPosM.mul_comm' 1 q,
        QPosM.mul_one']
    exact mem_mul.mpr ⟨a, r, haA, hrB, hprod⟩

/-- Dedekind completeness on `RPosM N`: `sUnionM S` is the least upper bound of any nonempty
bounded-above internal subset `S ⊆ₘ RPosSet N`. -/
lemma sup_isCut {S : N} (hS_sub : S ⊆ₘ RPosSet N) (hSne : ∃ A : N, A ∈ₘ S)
    {U : RPosM N} (hUbdd : ∀ A : N, A ∈ₘ S → A ⊆ₘ U.val) :
    IsRPosCut (sUnionM S) := by
  have hsubU : sUnionM S ⊆ₘ U.val := fun x hx => by
    rcases mem_sUnionM.mp hx with ⟨A, hAS, hxA⟩
    exact hUbdd A hAS x hxA
  refine ⟨fun x hx => U.sub_Q x (hsubU x hx), ?_, ?_, ?_, ?_⟩
  · rcases hSne with ⟨A, hAS⟩
    rcases (⟨A, hS_sub A hAS⟩ : RPosM N).nonempty with ⟨a, ha⟩
    exact ⟨a.val, mem_sUnionM.mpr ⟨A, hAS, ha⟩⟩
  · rcases U.proper with ⟨u, huU⟩
    exact ⟨u.val, u.mem, fun hu => huU (hsubU u.val hu)⟩
  · intro p q hq ⟨hpQ, hqQ, hpq⟩
    rcases mem_sUnionM.mp hq with ⟨A, hAS, hqA⟩
    exact mem_sUnionM.mpr ⟨A, hAS, (⟨A, hS_sub A hAS⟩ : RPosM N).down hqA hpq⟩
  · intro p hp
    rcases mem_sUnionM.mp hp with ⟨A, hAS, hpA⟩
    have hpQ : p ∈ₘ QPosSet N := U.sub_Q p (hsubU p hp)
    rcases (⟨A, hS_sub A hAS⟩ : RPosM N).no_max (p := ⟨p, hpQ⟩) hpA with ⟨q, hqA, hpq⟩
    exact ⟨q.val, mem_sUnionM.mpr ⟨A, hAS, hqA⟩, hpQ, q.mem, hpq⟩

lemma defFn2_addCutM : DefFn2 N (addCutM (N := N)) := by
  have h1 : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ zs 3 ∈ₘ QPosSet N ∧ ∃ a : N, a ∈ₘ zs 0 ∧ ∃ b : N, b ∈ₘ zs 1 ∧ QPosM.qAddM a b
        = zs 3) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have hQ : Definable N (k := 4) (fun zs => zs 3 ∈ₘ QPosSet N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (QPosSet N))
    have h6 : Definable N (k := 6) (fun ys =>
        ys 4 ∈ₘ ys 0 ∧ ys 5 ∈ₘ ys 1 ∧ QPosM.qAddM (ys 4) (ys 5) = ys 3) :=
      (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 6)) Def2.mem).and
        ((Definable.reindex (g := (![5, 1] : Fin 2 → Fin 6)) Def2.mem).and
          (Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) QPosM.defFn2_qAddM))
    have hR : Definable N (k := 4) (fun zs => ∃ a : N, a ∈ₘ zs 0 ∧ ∃ b : N, b ∈ₘ zs 1 ∧
      QPosM.qAddM a b = zs 3) :=
      (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, ha, hb, heq⟩; exact ⟨a, ha, b, hb, heq⟩
        · rintro ⟨a, ha, b, hb, heq⟩; exact ⟨a, b, ha, hb, heq⟩
    exact hL.iff (hQ.and hR)
  exact (Definable.all h1).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro x; rw [mem_addCutM]; exact (h x).symm
    · intro h x; change x ∈ₘ xs 2 ↔ x ∈ₘ QPosSet N ∧ ∃ a, a ∈ₘ xs 0 ∧ ∃ b, b ∈ₘ xs 1 ∧
      QPosM.qAddM a b = x
      rw [← h, mem_addCutM]

lemma defFn2_mulCutM : DefFn2 N (mulCutM (N := N)) := by
  have h1 : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ zs 3 ∈ₘ QPosSet N ∧ ∃ a : N, a ∈ₘ zs 0 ∧ ∃ b : N, b ∈ₘ zs 1 ∧ QPosM.qMulM a b
        = zs 3) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have hQ : Definable N (k := 4) (fun zs => zs 3 ∈ₘ QPosSet N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (QPosSet N))
    have h6 : Definable N (k := 6) (fun ys =>
        ys 4 ∈ₘ ys 0 ∧ ys 5 ∈ₘ ys 1 ∧ QPosM.qMulM (ys 4) (ys 5) = ys 3) :=
      (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 6)) Def2.mem).and
        ((Definable.reindex (g := (![5, 1] : Fin 2 → Fin 6)) Def2.mem).and
          (Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) QPosM.defFn2_qMulM))
    have hR : Definable N (k := 4) (fun zs => ∃ a : N, a ∈ₘ zs 0 ∧ ∃ b : N, b ∈ₘ zs 1 ∧
      QPosM.qMulM a b = zs 3) :=
      (Definable.ex (Definable.ex h6)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, ha, hb, heq⟩; exact ⟨a, ha, b, hb, heq⟩
        · rintro ⟨a, ha, b, hb, heq⟩; exact ⟨a, b, ha, hb, heq⟩
    exact hL.iff (hQ.and hR)
  exact (Definable.all h1).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro x; rw [mem_mulCutM]; exact (h x).symm
    · intro h x; change x ∈ₘ xs 2 ↔ x ∈ₘ QPosSet N ∧ ∃ a, a ∈ₘ xs 0 ∧ ∃ b, b ∈ₘ xs 1 ∧
      QPosM.qMulM a b = x
      rw [← h, mem_mulCutM]

instance : Std.Associative (α := RPosM N) (· + ·) := ⟨add_assoc'⟩
instance : Std.Commutative (α := RPosM N) (· + ·) := ⟨add_comm'⟩
instance : Std.Associative (α := RPosM N) (· * ·) := ⟨mul_assoc'⟩
instance : Std.Commutative (α := RPosM N) (· * ·) := ⟨mul_comm'⟩

lemma right_distrib' (A B C : RPosM N) : (A + B) * C = A * C + B * C := by
  rw [mul_comm', left_distrib', mul_comm' C A, mul_comm' C B]

lemma add_le_cancel_right {A B C : RPosM N} (h : A + C ≤ B + C) : A ≤ B := by
  rcases le_total' A B with hle | hge
  · exact hle
  · by_cases heq : A = B
    · rw [heq]; exact subM_refl _
    · rcases exists_add_of_lt ⟨hge, fun hv => heq (ext hv.symm)⟩ with ⟨D, rfl⟩
      have hlt : B + C < (B + C) + D := lt_add_right' (B + C) D
      have hsub : (B + C) + D ≤ B + C := by
        have heq1 : (B + C) + D = (B + D) + C := by ac_rfl
        rwa [heq1]
      exact (hlt.2 (congrArg RPosM.val (le_antisymm' hlt.1 hsub))).elim

end RPosM

end RPos

/-! ### 4. Grothendieck Difference Field `RSet N` and `realFieldM N : CompleteOrderedFieldM N` -/

section RealField

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Equivalence class `[(A, B)]` in `(RPosSet N ×ₘ RPosSet N) / ~` where `(A, B) ~ (C, D) ↔ A + D
  = C + B`. -/
noncomputable def rClassM (A B : N) : N :=
  sepM (RPosSet N ×ₘ RPosSet N) (Def1.ex_of_def2 (Def2.ex_of_def3
    ((show Def3 N (fun p C D => opairM C D = p) from
        (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM).iff_of_equiv
          fun _ => by simp).and
      (show Def3 N (fun _ C D => RPosM.addCutM A D = RPosM.addCutM C B) from
        (Definable.ex ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4))
            (DefFn2.fix_left RPosM.defFn2_addCutM A)).and
          (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4))
            (DefFn2.fix_right RPosM.defFn2_addCutM B)))).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨s, h1, h2⟩; exact h1.trans h2.symm
          · intro h; exact ⟨RPosM.addCutM A (xs 2), rfl, h.symm⟩))))

lemma mem_rClassM {A B p : N} :
    p ∈ₘ rClassM A B ↔
      ∃ C D : N, C ∈ₘ RPosSet N ∧ D ∈ₘ RPosSet N ∧ p = opairM C D ∧
        RPosM.addCutM A D = RPosM.addCutM C B := by
  rw [rClassM, mem_sepM]
  constructor
  · rintro ⟨hp, C, D, hEq, hadd⟩
    rcases mem_prodM.mp hp with ⟨C', hC', D', hD', hp'⟩
    rcases opairM_inj (hp'.symm.trans hEq.symm) with ⟨rfl, rfl⟩
    exact ⟨C', D', hC', hD', hp', hadd⟩
  · rintro ⟨C, D, hC, hD, rfl, hadd⟩
    exact ⟨opairM_mem_prodM.mpr ⟨hC, hD⟩, C, D, rfl, hadd⟩

lemma defFn2_rClassM : DefFn2 N (rClassM (N := N)) := by
  have h1 : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ ∃ C D : N, C ∈ₘ RPosSet N ∧ D ∈ₘ RPosSet N ∧ zs 3 = opairM C D ∧
        RPosM.addCutM (zs 0) D = RPosM.addCutM C (zs 1)) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have h7 : Definable N (k := 7) (fun ys =>
        ys 4 ∈ₘ RPosSet N ∧ ys 5 ∈ₘ RPosSet N ∧ opairM (ys 4) (ys 5) = ys 3 ∧
        RPosM.addCutM (ys 0) (ys 5) = ys 6 ∧ RPosM.addCutM (ys 4) (ys 1) = ys 6) :=
      (Definable.reindex (g := (![4] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))).and
        ((Definable.reindex (g := (![5] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))).and
          ((Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 7)) defFn2_opairM).and
            ((Definable.reindex (g := (![0, 5, 6] : Fin 3 → Fin 7)) RPosM.defFn2_addCutM).and
              (Definable.reindex (g := (![4, 1, 6] : Fin 3 → Fin 7)) RPosM.defFn2_addCutM))))
    have hR : Definable N (k := 4) (fun zs =>
        ∃ C D : N, C ∈ₘ RPosSet N ∧ D ∈ₘ RPosSet N ∧ zs 3 = opairM C D ∧
          RPosM.addCutM (zs 0) D = RPosM.addCutM C (zs 1)) :=
      (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨C, D, s, hC, hD, hop, h1, h2⟩
          exact ⟨C, D, hC, hD, hop.symm, h1.trans h2.symm⟩
        · rintro ⟨C, D, hC, hD, hop, hadd⟩
          exact ⟨C, D, RPosM.addCutM (xs 0) D, hC, hD, hop.symm, rfl, hadd.symm⟩
    exact hL.iff hR
  exact (Definable.all h1).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro p; rw [mem_rClassM]; exact (h p).symm
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ C D, C ∈ₘ RPosSet N ∧ D ∈ₘ RPosSet N ∧ p = opairM C D ∧
        RPosM.addCutM (xs 0) D = RPosM.addCutM C (xs 1)
      rw [← h, mem_rClassM]

lemma defFn1_rClassPair : DefFn1 N (fun p => rClassM (fstM p) (sndM p)) := by
  have h3 : Definable N (k := 4) (fun zs =>
      fstM (zs 0) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ rClassM (zs 2) (zs 3) = zs 1) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_fstM).and
      ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_sndM).and
        (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_rClassM))
  exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨a, b, ha, hb, hr⟩
      change fstM (xs 0) = a at ha; change sndM (xs 0) = b at hb; change rClassM a b = xs 1 at hr
      rw [← ha, ← hb] at hr; exact hr
    · intro h; exact ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩

/-- The internal set of Dedekind reals `ℝ_N = (ℝ⁺_N × ℝ⁺_N) / ~`. -/
noncomputable def RSet (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  imageM (RPosSet N ×ₘ RPosSet N) defFn1_rClassPair

lemma mem_RSet {x : N} :
    x ∈ₘ RSet N ↔ ∃ A B : RPosM N, x = rClassM A.val B.val := by
  rw [RSet, mem_imageM]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_prodM.mp hp with ⟨A, hA, B, hB, rfl⟩
    exact ⟨⟨A, hA⟩, ⟨B, hB⟩, by rw [fstM_opairM, sndM_opairM]⟩
  · rintro ⟨A, B, rfl⟩
    exact ⟨opairM A.val B.val, opairM_mem_prodM.mpr ⟨A.mem, B.mem⟩, by rw [fstM_opairM,
      sndM_opairM]⟩

lemma rClassM_mem_RSet (A B : RPosM N) : rClassM A.val B.val ∈ₘ RSet N :=
  mem_RSet.mpr ⟨A, B, rfl⟩

lemma rClassM_eq_iff {A B C D : RPosM N} :
    rClassM A.val B.val = rClassM C.val D.val ↔ A + D = C + B := by
  constructor
  · intro heq
    have hmem : opairM A.val B.val ∈ₘ rClassM A.val B.val :=
      mem_rClassM.mpr ⟨A.val, B.val, A.mem, B.mem, rfl, rfl⟩
    rw [heq] at hmem
    rcases mem_rClassM.mp hmem with ⟨A', B', _, _, hop, hadd⟩
    rcases opairM_inj hop with ⟨h1, h2⟩
    rw [← h1, ← h2] at hadd
    exact RPosM.ext hadd.symm
  · intro hadd
    apply extM; intro p; rw [mem_rClassM, mem_rClassM]
    constructor
    · rintro ⟨E, F, hE, hF, rfl, h1⟩
      refine ⟨E, F, hE, hF, rfl, ?_⟩
      let Em : RPosM N := ⟨E, hE⟩; let Fm : RPosM N := ⟨F, hF⟩
      have h1' : A + Fm = Em + B := RPosM.ext h1
      have hstep : (C + Fm) + (A + B) = (Em + D) + (A + B) :=
        calc (C + Fm) + (A + B) = (C + B) + (A + Fm) := by ac_rfl
          _ = (A + D) + (Em + B) := by rw [← hadd, h1']
          _ = (Em + D) + (A + B) := by ac_rfl
      exact congrArg RPosM.val (RPosM.add_right_cancel' hstep)
    · rintro ⟨E, F, hE, hF, rfl, h1⟩
      refine ⟨E, F, hE, hF, rfl, ?_⟩
      let Em : RPosM N := ⟨E, hE⟩; let Fm : RPosM N := ⟨F, hF⟩
      have h1' : C + Fm = Em + D := RPosM.ext h1
      have hstep : (A + Fm) + (C + D) = (Em + B) + (C + D) :=
        calc (A + Fm) + (C + D) = (A + D) + (C + Fm) := by ac_rfl
          _ = (C + B) + (Em + D) := by rw [hadd, h1']
          _ = (Em + B) + (C + D) := by ac_rfl
      exact congrArg RPosM.val (RPosM.add_right_cancel' hstep)

lemma def1_rAddOp : Def1 N (fun p => ∃ a b c d : N,
    a ∈ₘ RPosSet N ∧ b ∈ₘ RPosSet N ∧ c ∈ₘ RPosSet N ∧ d ∈ₘ RPosSet N ∧
    p = opairM (opairM (rClassM a b) (rClassM c d)) (rClassM (RPosM.addCutM a c) (RPosM.addCutM b
      d))) := by
  have h8 : Definable N (k := 8) (fun zs =>
      zs 1 ∈ₘ RPosSet N ∧ zs 2 ∈ₘ RPosSet N ∧ zs 3 ∈ₘ RPosSet N ∧ zs 4 ∈ₘ RPosSet N ∧
      rClassM (zs 1) (zs 2) = zs 5 ∧ rClassM (zs 3) (zs 4) = zs 6 ∧
      opairM (opairM (zs 5) (zs 6)) (zs 7) = zs 0 ∧
      rClassM (RPosM.addCutM (zs 1) (zs 3)) (RPosM.addCutM (zs 2) (zs 4)) = zs 7) := by
    have c1 : Definable N (k := 8) (fun zs => zs 1 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![1] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c2 : Definable N (k := 8) (fun zs => zs 2 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c3 : Definable N (k := 8) (fun zs => zs 3 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c4 : Definable N (k := 8) (fun zs => zs 4 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c5 : Definable N (k := 8) (fun zs => rClassM (zs 1) (zs 2) = zs 5) :=
      Definable.reindex (g := (![1, 2, 5] : Fin 3 → Fin 8)) defFn2_rClassM
    have c6 : Definable N (k := 8) (fun zs => rClassM (zs 3) (zs 4) = zs 6) :=
      Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 8)) defFn2_rClassM
    have c7 : Definable N (k := 8) (fun zs => opairM (opairM (zs 5) (zs 6)) (zs 7) = zs 0) :=
      (Definable.ex ((Definable.reindex (g := (![5, 6, 8] : Fin 3 → Fin 9)) defFn2_opairM).and
        (Definable.reindex (g := (![8, 7, 0] : Fin 3 → Fin 9)) defFn2_opairM))).iff_of_equiv
          fun xs => by
        constructor
        · rintro ⟨q, h1, h2⟩; change opairM (xs 5) (xs 6) = q at h1; subst h1; exact h2
        · intro h; exact ⟨opairM (xs 5) (xs 6), rfl, h⟩
    have c8 : Definable N (k := 8) (fun zs =>
        rClassM (RPosM.addCutM (zs 1) (zs 3)) (RPosM.addCutM (zs 2) (zs 4)) = zs 7) :=
      (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![1, 3, 8] : Fin 3 → Fin 10)) RPosM.defFn2_addCutM).and
          ((Definable.reindex (g := (![2, 4, 9] : Fin 3 → Fin 10)) RPosM.defFn2_addCutM).and
            (Definable.reindex (g := (![8, 9, 7] : Fin 3 → Fin 10))
              defFn2_rClassM))))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨s1, s2, h1, h2, h3⟩
          change RPosM.addCutM (xs 1) (xs 3) = s1 at h1; change RPosM.addCutM (xs 2) (xs 4) =
            s2 at h2
          subst h1; subst h2; exact h3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    (Definable.ex h8)))))))
    |>.iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, d, x, y, z, ha, hb, hc, hd, hx, hy, hop, hz⟩
        exact ⟨a, b, c, d, ha, hb, hc, hd, by rw [← hx, ← hy, ← hz] at hop; exact hop.symm⟩
      · rintro ⟨a, b, c, d, ha, hb, hc, hd, hop⟩
        exact ⟨a, b, c, d, rClassM a b, rClassM c d, rClassM (RPosM.addCutM a c) (RPosM.addCutM b
          d),
          ha, hb, hc, hd, rfl, rfl, hop.symm, rfl⟩

/-- Internal addition operation `rAddOpM : RSet N × RSet N → RSet N`. -/
noncomputable def rAddOpM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  sepM ((RSet N ×ₘ RSet N) ×ₘ RSet N) def1_rAddOp

lemma mem_rAddOpM {p : N} :
    p ∈ₘ rAddOpM N ↔
      ∃ A B C D : RPosM N,
        p = opairM (opairM (rClassM A.val B.val) (rClassM C.val D.val))
          (rClassM (A + C).val (B + D).val) := by
  rw [rAddOpM, mem_sepM]
  constructor
  · rintro ⟨_, a, b, c, d, ha, hb, hc, hd, hop⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hop⟩
  · rintro ⟨A, B, C, D, rfl⟩
    refine ⟨opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨rClassM_mem_RSet A B, rClassM_mem_RSet C D⟩,
      rClassM_mem_RSet (A + C) (B + D)⟩, A.val, B.val, C.val, D.val, A.mem, B.mem, C.mem, D.mem,
        rfl⟩

lemma rAddOpM_isFunc : IsFuncM (rAddOpM N) (RSet N ×ₘ RSet N) (RSet N) := by
  refine ⟨fun p hp => by
    rcases mem_rAddOpM.mp hp with ⟨A, B, C, D, rfl⟩
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨rClassM_mem_RSet A B, rClassM_mem_RSet C D⟩,
      rClassM_mem_RSet (A + C) (B + D)⟩, fun q hq => ?_⟩
  rcases mem_prodM.mp hq with ⟨x, hx, y, hy, rfl⟩
  rcases mem_RSet.mp hx with ⟨A, B, rfl⟩
  rcases mem_RSet.mp hy with ⟨C, D, rfl⟩
  refine ⟨rClassM (A + C).val (B + D).val, rClassM_mem_RSet _ _,
    mem_rAddOpM.mpr ⟨A, B, C, D, rfl⟩, fun z hz => ?_⟩
  rcases mem_rAddOpM.mp hz with ⟨A', B', C', D', hop⟩
  have h1 := opairM_inj hop
  have h2 := opairM_inj h1.1
  have hA : A + B' = A' + B := rClassM_eq_iff.mp h2.1
  have hC : C + D' = C' + D := rClassM_eq_iff.mp h2.2
  rw [h1.2, rClassM_eq_iff]
  calc (A' + C') + (B + D) = (A' + B) + (C' + D) := by ac_rfl
    _ = (A + B') + (C + D') := by rw [← hA, ← hC]
    _ = (A + C) + (B' + D') := by ac_rfl

lemma rAddOpM_app (A B C D : RPosM N) :
    (rAddOpM N ⬝ₘ opairM (rClassM A.val B.val) (rClassM C.val D.val)) =
      rClassM (A + C).val (B + D).val :=
  appM_eq_of_mem rAddOpM_isFunc (mem_rAddOpM.mpr ⟨A, B, C, D, rfl⟩)

lemma def1_rMulOp : Def1 N (fun p => ∃ a b c d : N,
    a ∈ₘ RPosSet N ∧ b ∈ₘ RPosSet N ∧ c ∈ₘ RPosSet N ∧ d ∈ₘ RPosSet N ∧
    p = opairM (opairM (rClassM a b) (rClassM c d))
      (rClassM (RPosM.addCutM (RPosM.mulCutM a c) (RPosM.mulCutM b d))
        (RPosM.addCutM (RPosM.mulCutM a d) (RPosM.mulCutM b c)))) := by
  have h8 : Definable N (k := 8) (fun zs =>
      zs 1 ∈ₘ RPosSet N ∧ zs 2 ∈ₘ RPosSet N ∧ zs 3 ∈ₘ RPosSet N ∧ zs 4 ∈ₘ RPosSet N ∧
      rClassM (zs 1) (zs 2) = zs 5 ∧ rClassM (zs 3) (zs 4) = zs 6 ∧
      opairM (opairM (zs 5) (zs 6)) (zs 7) = zs 0 ∧
      rClassM (RPosM.addCutM (RPosM.mulCutM (zs 1) (zs 3)) (RPosM.mulCutM (zs 2) (zs 4)))
        (RPosM.addCutM (RPosM.mulCutM (zs 1) (zs 4)) (RPosM.mulCutM (zs 2) (zs 3))) = zs 7) := by
    have c1 : Definable N (k := 8) (fun zs => zs 1 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![1] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c2 : Definable N (k := 8) (fun zs => zs 2 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c3 : Definable N (k := 8) (fun zs => zs 3 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c4 : Definable N (k := 8) (fun zs => zs 4 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 8)) (Def1.mem_const (RPosSet N))
    have c5 : Definable N (k := 8) (fun zs => rClassM (zs 1) (zs 2) = zs 5) :=
      Definable.reindex (g := (![1, 2, 5] : Fin 3 → Fin 8)) defFn2_rClassM
    have c6 : Definable N (k := 8) (fun zs => rClassM (zs 3) (zs 4) = zs 6) :=
      Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 8)) defFn2_rClassM
    have c7 : Definable N (k := 8) (fun zs => opairM (opairM (zs 5) (zs 6)) (zs 7) = zs 0) :=
      (Definable.ex ((Definable.reindex (g := (![5, 6, 8] : Fin 3 → Fin 9)) defFn2_opairM).and
        (Definable.reindex (g := (![8, 7, 0] : Fin 3 → Fin 9)) defFn2_opairM))).iff_of_equiv
          fun xs => by
        constructor
        · rintro ⟨q, h1, h2⟩; change opairM (xs 5) (xs 6) = q at h1; subst h1; exact h2
        · intro h; exact ⟨opairM (xs 5) (xs 6), rfl, h⟩
    have c8 : Definable N (k := 8) (fun zs =>
        rClassM (RPosM.addCutM (RPosM.mulCutM (zs 1) (zs 3)) (RPosM.mulCutM (zs 2) (zs 4)))
          (RPosM.addCutM (RPosM.mulCutM (zs 1) (zs 4)) (RPosM.mulCutM (zs 2) (zs 3))) = zs 7) := by
      have h14 : Definable N (k := 14) (fun ys =>
          RPosM.mulCutM (ys 1) (ys 3) = ys 8 ∧ RPosM.mulCutM (ys 2) (ys 4) = ys 9 ∧
          RPosM.mulCutM (ys 1) (ys 4) = ys 10 ∧ RPosM.mulCutM (ys 2) (ys 3) = ys 11 ∧
          RPosM.addCutM (ys 8) (ys 9) = ys 12 ∧ RPosM.addCutM (ys 10) (ys 11) = ys 13 ∧
          rClassM (ys 12) (ys 13) = ys 7) :=
        (Definable.reindex (g := (![1, 3, 8] : Fin 3 → Fin 14)) RPosM.defFn2_mulCutM).and
          ((Definable.reindex (g := (![2, 4, 9] : Fin 3 → Fin 14)) RPosM.defFn2_mulCutM).and
            ((Definable.reindex (g := (![1, 4, 10] : Fin 3 → Fin 14)) RPosM.defFn2_mulCutM).and
              ((Definable.reindex (g := (![2, 3, 11] : Fin 3 → Fin 14)) RPosM.defFn2_mulCutM).and
                ((Definable.reindex (g := (![8, 9, 12] : Fin 3 → Fin 14)) RPosM.defFn2_addCutM).and
                  ((Definable.reindex (g := (![10, 11, 13] : Fin 3 →
                    Fin 14)) RPosM.defFn2_addCutM).and
                    (Definable.reindex (g := (![12, 13, 7] : Fin 3 → Fin 14)) defFn2_rClassM))))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
        h14))))))
        |>.iff_of_equiv fun xs => by
          constructor
          · rintro ⟨m1, m2, m3, m4, s1, s2, e1, e2, e3, e4, e5, e6, e7⟩
            change RPosM.mulCutM (xs 1) (xs 3) = m1 at e1
            change RPosM.mulCutM (xs 2) (xs 4) = m2 at e2
            change RPosM.mulCutM (xs 1) (xs 4) = m3 at e3
            change RPosM.mulCutM (xs 2) (xs 3) = m4 at e4
            change RPosM.addCutM m1 m2 = s1 at e5; change RPosM.addCutM m3 m4 = s2 at e6
            subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; exact e7
          · intro h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩
    exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    (Definable.ex h8)))))))
    |>.iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, d, x, y, z, ha, hb, hc, hd, hx, hy, hop, hz⟩
        exact ⟨a, b, c, d, ha, hb, hc, hd, by rw [← hx, ← hy, ← hz] at hop; exact hop.symm⟩
      · rintro ⟨a, b, c, d, ha, hb, hc, hd, hop⟩
        exact ⟨a, b, c, d, rClassM a b, rClassM c d,
          rClassM (RPosM.addCutM (RPosM.mulCutM a c) (RPosM.mulCutM b d))
            (RPosM.addCutM (RPosM.mulCutM a d) (RPosM.mulCutM b c)),
          ha, hb, hc, hd, rfl, rfl, hop.symm, rfl⟩

/-- Internal multiplication operation `rMulOpM : RSet N × RSet N → RSet N`:
`[(A, B)] * [(C, D)] = [(A*C + B*D, A*D + B*C)]`. -/
noncomputable def rMulOpM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  sepM ((RSet N ×ₘ RSet N) ×ₘ RSet N) def1_rMulOp

lemma mem_rMulOpM {p : N} :
    p ∈ₘ rMulOpM N ↔
      ∃ A B C D : RPosM N,
        p = opairM (opairM (rClassM A.val B.val) (rClassM C.val D.val))
          (rClassM (A * C + B * D).val (A * D + B * C).val) := by
  rw [rMulOpM, mem_sepM]
  constructor
  · rintro ⟨_, a, b, c, d, ha, hb, hc, hd, hop⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hop⟩
  · rintro ⟨A, B, C, D, rfl⟩
    refine ⟨opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨rClassM_mem_RSet A B, rClassM_mem_RSet C D⟩,
      rClassM_mem_RSet _ _⟩, A.val, B.val, C.val, D.val, A.mem, B.mem, C.mem, D.mem, rfl⟩

lemma rMulOpM_isFunc : IsFuncM (rMulOpM N) (RSet N ×ₘ RSet N) (RSet N) := by
  refine ⟨fun p hp => by
    rcases mem_rMulOpM.mp hp with ⟨A, B, C, D, rfl⟩
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨rClassM_mem_RSet A B, rClassM_mem_RSet C D⟩,
      rClassM_mem_RSet _ _⟩, fun q hq => ?_⟩
  rcases mem_prodM.mp hq with ⟨x, hx, y, hy, rfl⟩
  rcases mem_RSet.mp hx with ⟨A, B, rfl⟩
  rcases mem_RSet.mp hy with ⟨C, D, rfl⟩
  refine ⟨rClassM (A * C + B * D).val (A * D + B * C).val, rClassM_mem_RSet _ _,
    mem_rMulOpM.mpr ⟨A, B, C, D, rfl⟩, fun z hz => ?_⟩
  rcases mem_rMulOpM.mp hz with ⟨A', B', C', D', hop⟩
  have h1 := opairM_inj hop
  have h2 := opairM_inj h1.1
  have hA : A + B' = A' + B := rClassM_eq_iff.mp h2.1
  have hC : C + D' = C' + D := rClassM_eq_iff.mp h2.2
  rw [h1.2, rClassM_eq_iff]
  -- First replace `(A', B')` by `(A, B)`, then `(C', D')` by `(C, D)` via `rClassM_eq_iff`.
  have hstep1 : (A' * C' + B' * D') + (A * D' + B * C') = (A * C' + B * D') + (A' * D'
    + B' * C') := by
    calc (A' * C' + B' * D') + (A * D' + B * C') = (A' + B) * C' + (A + B') * D' := by
          rw [RPosM.right_distrib', RPosM.right_distrib']; ac_rfl
      _ = (A + B') * C' + (A' + B) * D' := by rw [← hA]
      _ = (A * C' + B * D') + (A' * D' + B' * C') := by
          rw [RPosM.right_distrib', RPosM.right_distrib']; ac_rfl
  have hstep2 : (A * C' + B * D') + (A * D + B * C) = (A * C + B * D) + (A * D' + B * C') := by
    calc (A * C' + B * D') + (A * D + B * C) = A * (C' + D) + B * (C + D') := by
          rw [RPosM.left_distrib', RPosM.left_distrib']; ac_rfl
      _ = A * (C + D') + B * (C' + D) := by rw [hC]
      _ = (A * C + B * D) + (A * D' + B * C') := by
          rw [RPosM.left_distrib', RPosM.left_distrib']; ac_rfl
  have hboth : ((A' * C' + B' * D') + (A * D + B * C)) + (A * C' + B * D' + (A * D' + B * C')) =
      ((A * C + B * D) + (A' * D' + B' * C')) + (A * C' + B * D' + (A * D' + B * C')) :=
    calc ((A' * C' + B' * D') + (A * D + B * C)) + (A * C' + B * D' + (A * D' + B * C'))
        = ((A' * C' + B' * D') + (A * D' + B * C')) + ((A * C' + B * D') + (A * D + B * C)) :=
          by ac_rfl
      _ = ((A * C' + B * D') + (A' * D' + B' * C')) + ((A * C + B * D) + (A * D' + B * C')) := by
          rw [hstep1, hstep2]
      _ = ((A * C + B * D) + (A' * D' + B' * C')) + (A * C' + B * D' + (A * D' + B * C')) :=
        by ac_rfl
  exact RPosM.add_right_cancel' hboth

lemma rMulOpM_app (A B C D : RPosM N) :
    (rMulOpM N ⬝ₘ opairM (rClassM A.val B.val) (rClassM C.val D.val)) =
      rClassM (A * C + B * D).val (A * D + B * C).val :=
  appM_eq_of_mem rMulOpM_isFunc (mem_rMulOpM.mpr ⟨A, B, C, D, rfl⟩)

lemma def1_rLeRel : Def1 N (fun p => ∃ a b c d : N,
    a ∈ₘ RPosSet N ∧ b ∈ₘ RPosSet N ∧ c ∈ₘ RPosSet N ∧ d ∈ₘ RPosSet N ∧
    p = opairM (rClassM a b) (rClassM c d) ∧
    RPosM.addCutM a d ⊆ₘ RPosM.addCutM c b) := by
  have h7 : Definable N (k := 7) (fun zs =>
      zs 1 ∈ₘ RPosSet N ∧ zs 2 ∈ₘ RPosSet N ∧ zs 3 ∈ₘ RPosSet N ∧ zs 4 ∈ₘ RPosSet N ∧
      rClassM (zs 1) (zs 2) = zs 5 ∧ rClassM (zs 3) (zs 4) = zs 6 ∧
      opairM (zs 5) (zs 6) = zs 0 ∧
      RPosM.addCutM (zs 1) (zs 4) ⊆ₘ RPosM.addCutM (zs 3) (zs 2)) := by
    have c1 : Definable N (k := 7) (fun zs => zs 1 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![1] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))
    have c2 : Definable N (k := 7) (fun zs => zs 2 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))
    have c3 : Definable N (k := 7) (fun zs => zs 3 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))
    have c4 : Definable N (k := 7) (fun zs => zs 4 ∈ₘ RPosSet N) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 7)) (Def1.mem_const (RPosSet N))
    have c5 : Definable N (k := 7) (fun zs => rClassM (zs 1) (zs 2) = zs 5) :=
      Definable.reindex (g := (![1, 2, 5] : Fin 3 → Fin 7)) defFn2_rClassM
    have c6 : Definable N (k := 7) (fun zs => rClassM (zs 3) (zs 4) = zs 6) :=
      Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 7)) defFn2_rClassM
    have c7 : Definable N (k := 7) (fun zs => opairM (zs 5) (zs 6) = zs 0) :=
      Definable.reindex (g := (![5, 6, 0] : Fin 3 → Fin 7)) defFn2_opairM
    have c8 : Definable N (k := 7) (fun zs =>
        RPosM.addCutM (zs 1) (zs 4) ⊆ₘ RPosM.addCutM (zs 3) (zs 2)) :=
      (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![1, 4, 7] : Fin 3 → Fin 9)) RPosM.defFn2_addCutM).and
          ((Definable.reindex (g := (![3, 2, 8] : Fin 3 → Fin 9)) RPosM.defFn2_addCutM).and
            (Definable.reindex (g := (![7, 8] : Fin 2 → Fin 9)) def2_subM))))).iff_of_equiv
              fun xs => by
        constructor
        · rintro ⟨s1, s2, h1, h2, h3⟩
          change RPosM.addCutM (xs 1) (xs 4) = s1 at h1; change RPosM.addCutM (xs 3) (xs 2) =
            s2 at h2
          subst h1; subst h2; exact h3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex h7))))))
    |>.iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, d, x, y, ha, hb, hc, hd, hx, hy, hop, hsub⟩
        exact ⟨a, b, c, d, ha, hb, hc, hd, by rw [← hx, ← hy] at hop; exact hop.symm, hsub⟩
      · rintro ⟨a, b, c, d, ha, hb, hc, hd, hop, hsub⟩
        exact ⟨a, b, c, d, rClassM a b, rClassM c d, ha, hb, hc, hd, rfl, rfl, hop.symm, hsub⟩

/-- Internal order relation `rLeRelM ⊆ RSet N × RSet N`: `[(A, B)] ≤ [(C, D)] ↔ A + D ⊆ C + B`. -/
noncomputable def rLeRelM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] : N :=
  sepM (RSet N ×ₘ RSet N) def1_rLeRel

lemma mem_rLeRelM_iff {A B C D : RPosM N} :
    opairM (rClassM A.val B.val) (rClassM C.val D.val) ∈ₘ rLeRelM N ↔ A + D ≤ C + B := by
  rw [rLeRelM, mem_sepM]
  constructor
  · rintro ⟨_, a, b, c, d, ha, hb, hc, hd, hop, hsub⟩
    have h1 := opairM_inj hop
    let A' : RPosM N := ⟨a, ha⟩; let B' : RPosM N := ⟨b, hb⟩
    let C' : RPosM N := ⟨c, hc⟩; let D' : RPosM N := ⟨d, hd⟩
    have hA : A + B' = A' + B := rClassM_eq_iff.mp h1.1
    have hC : C + D' = C' + D := rClassM_eq_iff.mp h1.2
    have hle' : A' + D' ≤ C' + B' := hsub
    have hstep : (A + D) + (A' + C' + B' + D') ≤ (C + B) + (A' + C' + B' + D') := by
      have hL : (A + D) + (A' + C' + B' + D') = (A + B') + (C' + D) + (A' + D') := by ac_rfl
      have hR : (C + B) + (A' + C' + B' + D') = (A' + B) + (C + D') + (C' + B') := by ac_rfl
      rw [hL, hR, hA, hC]
      have hle1 : (A' + D') + ((A' + B) + (C' + D)) ≤ (C' + B') + ((A' + B) + (C' + D)) :=
        RPosM.add_le_add_right' hle' _
      have heqL : (A' + B) + (C' + D) + (A' + D') = (A' + D') + ((A' + B) + (C' + D)) := by ac_rfl
      have heqR : (A' + B) + (C' + D) + (C' + B') = (C' + B') + ((A' + B) + (C' + D)) := by ac_rfl
      rw [heqL, heqR]; exact hle1
    exact RPosM.add_le_cancel_right hstep
  · intro hle
    exact ⟨opairM_mem_prodM.mpr ⟨rClassM_mem_RSet A B, rClassM_mem_RSet C D⟩,
      A.val, B.val, C.val, D.val, A.mem, B.mem, C.mem, D.mem, rfl, hle⟩

/-- Every nonempty, bounded-above set of internal reals has an internal least upper bound. -/
lemma rLeRelM_complete (S : N) (hSR : S ⊆ₘ RSet N) (hS : ∃ x, x ∈ₘ S)
    (hBdd : ∃ u, u ∈ₘ RSet N ∧ ∀ x, x ∈ₘ S → opairM x u ∈ₘ rLeRelM N) :
    ∃ s, s ∈ₘ RSet N ∧ (∀ x, x ∈ₘ S → opairM x s ∈ₘ rLeRelM N) ∧
      ∀ u, u ∈ₘ RSet N → (∀ x, x ∈ₘ S → opairM x u ∈ₘ rLeRelM N) →
        opairM s u ∈ₘ rLeRelM N := by
  rcases hS with ⟨x₀, hx₀S⟩
  rcases hBdd with ⟨u, huR, huBdd⟩
  rcases mem_RSet.mp (hSR x₀ hx₀S) with ⟨A₀, B₀, rfl⟩
  rcases mem_RSet.mp huR with ⟨U₁, U₂, rfl⟩
  -- Collect shifted positive cuts `T = { C ∈ RPosSet N | ∃ A B ∈ RPosSet N, [(A, B)] ∈ S ∧ A +
  -- B₀ = C + B }`.
  have hT_def : Def1 N (fun C => ∃ A B : N, A ∈ₘ RPosSet N ∧ B ∈ₘ RPosSet N ∧
      rClassM A B ∈ₘ S ∧ RPosM.addCutM A B₀.val = RPosM.addCutM C B) := by
    have h5 : Definable N (k := 5) (fun zs =>
        zs 1 ∈ₘ RPosSet N ∧ zs 2 ∈ₘ RPosSet N ∧
        rClassM (zs 1) (zs 2) = zs 3 ∧ zs 3 ∈ₘ S ∧
        RPosM.addCutM (zs 1) B₀.val = zs 4 ∧ RPosM.addCutM (zs 0) (zs 2) = zs 4) :=
      (Definable.reindex (g := (![1] : Fin 1 → Fin 5)) (Def1.mem_const (RPosSet N))).and
        ((Definable.reindex (g := (![2] : Fin 1 → Fin 5)) (Def1.mem_const (RPosSet N))).and
          ((Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) defFn2_rClassM).and
            ((Definable.reindex (g := (![3] : Fin 1 → Fin 5)) (Def1.mem_const S)).and
              ((Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5))
                  (DefFn2.fix_right RPosM.defFn2_addCutM B₀.val)).and
                (Definable.reindex (g := (![0, 2, 4] : Fin 3 → Fin 5)) RPosM.defFn2_addCutM)))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h5)))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨A, B, x, s, hA, hB, hx, hxS, h1, h2⟩
        exact ⟨A, B, hA, hB, hx ▸ hxS, h1.trans h2.symm⟩
      · rintro ⟨A, B, hA, hB, hS, heq⟩
        exact ⟨A, B, rClassM A B, RPosM.addCutM A B₀.val, hA, hB, rfl, hS, rfl, heq.symm⟩
  let T : N := sepM (RPosSet N) hT_def
  have hT_sub : T ⊆ₘ RPosSet N := fun _ h => (mem_sepM hT_def).mp h |>.1
  have hT_ne : ∃ C : N, C ∈ₘ T :=
    ⟨A₀.val, (mem_sepM hT_def).mpr ⟨A₀.mem, A₀.val, B₀.val, A₀.mem, B₀.mem, hx₀S, rfl⟩⟩
  have hT_bdd : ∀ C : N, C ∈ₘ T → C ⊆ₘ (U₁ + B₀).val := by
    intro C hCT
    rcases (mem_sepM hT_def).mp hCT with ⟨hCR, A, B, hAR, hBR, hABS, hEq⟩
    let Cm : RPosM N := ⟨C, hCR⟩; let Am : RPosM N := ⟨A, hAR⟩; let Bm : RPosM N := ⟨B, hBR⟩
    have hAB_le_U : Am + U₂ ≤ U₁ + Bm := mem_rLeRelM_iff.mp (huBdd _ hABS)
    have hEq' : Am + B₀ = Cm + Bm := RPosM.ext hEq
    have hstep : (Cm + U₂) + Bm ≤ (U₁ + B₀) + Bm := by
      have h1 := RPosM.add_le_add_right' hAB_le_U B₀
      have hL : (Cm + U₂) + Bm = (Am + U₂) + B₀ :=
        calc (Cm + U₂) + Bm = (Cm + Bm) + U₂ := by ac_rfl
          _ = (Am + B₀) + U₂ := by rw [← hEq']
          _ = (Am + U₂) + B₀ := by ac_rfl
      have hR : (U₁ + Bm) + B₀ = (U₁ + B₀) + Bm := by ac_rfl
      rw [hL, ← hR]; exact h1
    have hCU : Cm + U₂ ≤ U₁ + B₀ := RPosM.add_le_cancel_right hstep
    exact RPosM.le_trans' (RPosM.lt_add_right' Cm U₂).1 hCU
  let M : RPosM N := ⟨sUnionM T, mem_RPosSet.mpr (RPosM.sup_isCut hT_sub hT_ne hT_bdd)⟩
  refine ⟨rClassM M.val B₀.val, rClassM_mem_RSet M B₀, ?_, ?_⟩
  · intro x hxS
    rcases mem_RSet.mp (hSR x hxS) with ⟨A, B, rfl⟩
    rcases RPosM.le_total' (A + B₀) (A₀ + B) with hle | hge
    · -- `[(A, B)] ≤ [(A₀, B₀)] ≤ [(M, B₀)]` since `A₀ ∈ T`
      have hA₀M : A₀ ≤ M := fun q hq =>
        mem_sUnionM.mpr ⟨A₀.val, (mem_sepM hT_def).mpr ⟨A₀.mem, A₀.val, B₀.val, A₀.mem, B₀.mem,
          hx₀S, rfl⟩, hq⟩
      exact mem_rLeRelM_iff.mpr (RPosM.le_trans' hle (RPosM.add_le_add_right' hA₀M B))
    · -- `B < B + A₀ ≤ A + B₀`, so `C = (A + B₀) - B ∈ T`, hence `C ≤ M`
      have hB_lt : B < A + B₀ :=
        ⟨RPosM.le_trans' (by rw [RPosM.add_comm' A₀ B]; exact (RPosM.lt_add_right' B A₀).1) hge,
         fun hv => (RPosM.lt_add_right' B A₀).2 (congrArg RPosM.val
           (RPosM.le_antisymm' (RPosM.lt_add_right' B A₀).1
             (by rw [RPosM.add_comm' B A₀]; rw [← RPosM.ext hv] at hge; exact hge)))⟩
      rcases RPosM.exists_add_of_lt hB_lt with ⟨C, hC⟩
      have hCT : C.val ∈ₘ T :=
        (mem_sepM hT_def).mpr ⟨C.mem, A.val, B.val, A.mem, B.mem, hxS,
          congrArg RPosM.val (hC.symm.trans (RPosM.add_comm' B C))⟩
      have hCM : C ≤ M := fun q hq => mem_sUnionM.mpr ⟨C.val, hCT, hq⟩
      exact mem_rLeRelM_iff.mpr (by
        rw [← hC, RPosM.add_comm' B C]; exact RPosM.add_le_add_right' hCM B)
  · intro v hvR hvBdd
    rcases mem_RSet.mp hvR with ⟨V₁, V₂, rfl⟩
    -- Since `[(A₀, B₀)] ≤ [(V₁, V₂)]`, `A₀ + V₂ ≤ V₁ + B₀`, so `V₂ < V₁ + B₀`; let `W + V₂ = V₁
    -- + B₀`.
    have h0V : A₀ + V₂ ≤ V₁ + B₀ := mem_rLeRelM_iff.mp (hvBdd _ hx₀S)
    have hV₂_lt : V₂ < V₁ + B₀ :=
      ⟨RPosM.le_trans' (by rw [RPosM.add_comm' A₀ V₂]; exact (RPosM.lt_add_right' V₂ A₀).1) h0V,
       fun hv => (RPosM.lt_add_right' V₂ A₀).2 (congrArg RPosM.val
         (RPosM.le_antisymm' (RPosM.lt_add_right' V₂ A₀).1
           (by rw [RPosM.add_comm' V₂ A₀]; rw [← RPosM.ext hv] at h0V; exact h0V)))⟩
    rcases RPosM.exists_add_of_lt hV₂_lt with ⟨W, hW⟩
    have hMW : M ≤ W := fun q hq => by
      rcases mem_sUnionM.mp hq with ⟨C, hCT, hqC⟩
      rcases (mem_sepM hT_def).mp hCT with ⟨hCR, A, B, hAR, hBR, hABS, hEq⟩
      let Cm : RPosM N := ⟨C, hCR⟩; let Am : RPosM N := ⟨A, hAR⟩; let Bm : RPosM N := ⟨B, hBR⟩
      have hAB_le_V : Am + V₂ ≤ V₁ + Bm := mem_rLeRelM_iff.mp (hvBdd _ hABS)
      have hEq' : Am + B₀ = Cm + Bm := RPosM.ext hEq
      have hstep : (Cm + V₂) + Bm ≤ (V₁ + B₀) + Bm := by
        have h1 := RPosM.add_le_add_right' hAB_le_V B₀
        have hL : (Cm + V₂) + Bm = (Am + V₂) + B₀ :=
          calc (Cm + V₂) + Bm = (Cm + Bm) + V₂ := by ac_rfl
            _ = (Am + B₀) + V₂ := by rw [← hEq']
            _ = (Am + V₂) + B₀ := by ac_rfl
        have hR : (V₁ + Bm) + B₀ = (V₁ + B₀) + Bm := by ac_rfl
        rw [hL, ← hR]; exact h1
      have hCW : Cm ≤ W := RPosM.add_le_cancel_right (C := V₂) (by
        rw [RPosM.add_comm' W V₂, hW]; exact RPosM.add_le_cancel_right hstep)
      exact hCW q hqC
    exact mem_rLeRelM_iff.mpr (by
      rw [← hW, RPosM.add_comm' V₂ W]; exact RPosM.add_le_add_right' hMW V₂)
/-- **Existence of an Internal Complete Ordered Field inside any `N ⊨ ZFC`**:
the Landau–Dedekind real field `realFieldM N : CompleteOrderedFieldM N`. -/
noncomputable def realFieldM (N : Type*) [ZFCLanguage.Structure N] [N ⊨ ZFC] :
  CompleteOrderedFieldM N
  where
  R := RSet N
  add := rAddOpM N
  mul := rMulOpM N
  le := rLeRelM N
  zero := rClassM (1 : RPosM N).val (1 : RPosM N).val
  one := rClassM ((1 : RPosM N) + 1).val (1 : RPosM N).val
  add_fn := rAddOpM_isFunc
  mul_fn := rMulOpM_isFunc
  le_sub := fun _ h => (mem_sepM def1_rLeRel).mp h |>.1
  zero_mem := rClassM_mem_RSet 1 1
  one_mem := rClassM_mem_RSet (1 + 1) 1
  zero_ne_one := fun h => by
    have heq : (1 : RPosM N) + 1 = (1 + 1) + 1 := rClassM_eq_iff.mp h
    have hlt := RPosM.lt_add_right' ((1 : RPosM N) + 1) 1
    exact hlt.2 (congrArg RPosM.val heq)
  add_assoc := fun a ha b hb c hc => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases mem_RSet.mp hc with ⟨C₁, C₂, rfl⟩
    rw [rAddOpM_app, rAddOpM_app, rAddOpM_app, rAddOpM_app, rClassM_eq_iff]; ac_rfl
  add_comm := fun a ha b hb => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rw [rAddOpM_app, rAddOpM_app, rClassM_eq_iff]; ac_rfl
  mul_assoc := fun a ha b hb c hc => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases mem_RSet.mp hc with ⟨C₁, C₂, rfl⟩
    rw [rMulOpM_app, rMulOpM_app, rMulOpM_app, rMulOpM_app, rClassM_eq_iff]
    simp only [RPosM.left_distrib', RPosM.right_distrib']; ac_rfl
  mul_comm := fun a ha b hb => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rw [rMulOpM_app, rMulOpM_app, rClassM_eq_iff]; ac_rfl
  left_distrib := fun a ha b hb c hc => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases mem_RSet.mp hc with ⟨C₁, C₂, rfl⟩
    rw [rAddOpM_app, rMulOpM_app, rMulOpM_app, rMulOpM_app, rAddOpM_app, rClassM_eq_iff]
    simp only [RPosM.left_distrib']; ac_rfl
  add_zero := fun a ha => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rw [rAddOpM_app, rClassM_eq_iff]; ac_rfl
  mul_one := fun a ha => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rw [rMulOpM_app, rClassM_eq_iff]
    simp only [RPosM.left_distrib', RPosM.mul_one']; ac_rfl
  exists_neg := fun a ha => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    refine ⟨rClassM A₂.val A₁.val, rClassM_mem_RSet A₂ A₁, ?_⟩
    rw [rAddOpM_app, rClassM_eq_iff]; ac_rfl
  exists_inv := fun a ha hne => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    have hA_ne : A₁ ≠ A₂ := fun h => hne (rClassM_eq_iff.mpr (by rw [h]; ac_rfl))
    rcases RPosM.le_total' A₁ A₂ with hle | hge
    · rcases RPosM.exists_add_of_lt ⟨hle, fun hv => hA_ne (RPosM.ext hv)⟩ with ⟨D, hD⟩
      rcases RPosM.exists_mul_inv D with ⟨E, hE⟩
      refine ⟨rClassM (1 : RPosM N).val (1 + E).val, rClassM_mem_RSet _ _, ?_⟩
      rw [rMulOpM_app, rClassM_eq_iff, ← hD]
      simp only [RPosM.left_distrib', RPosM.right_distrib', RPosM.mul_one', hE]; ac_rfl
    · rcases RPosM.exists_add_of_lt ⟨hge, fun hv => hA_ne (RPosM.ext hv.symm)⟩ with ⟨D, hD⟩
      rcases RPosM.exists_mul_inv D with ⟨E, hE⟩
      refine ⟨rClassM (1 + E).val (1 : RPosM N).val, rClassM_mem_RSet _ _, ?_⟩
      rw [rMulOpM_app, rClassM_eq_iff, ← hD]
      simp only [RPosM.left_distrib', RPosM.right_distrib', RPosM.mul_one', hE]; ac_rfl
  le_refl := fun a ha => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    exact mem_rLeRelM_iff.mpr (subM_refl _)
  le_antisymm := fun a ha b hb h1 h2 => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    have hle1 : A₁ + B₂ ≤ B₁ + A₂ := mem_rLeRelM_iff.mp h1
    have hle2 : B₁ + A₂ ≤ A₁ + B₂ := mem_rLeRelM_iff.mp h2
    exact rClassM_eq_iff.mpr (RPosM.le_antisymm' hle1 hle2)
  le_trans := fun a ha b hb c hc h1 h2 => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases mem_RSet.mp hc with ⟨C₁, C₂, rfl⟩
    have hle1 : A₁ + B₂ ≤ B₁ + A₂ := mem_rLeRelM_iff.mp h1
    have hle2 : B₁ + C₂ ≤ C₁ + B₂ := mem_rLeRelM_iff.mp h2
    refine mem_rLeRelM_iff.mpr (RPosM.add_le_cancel_right (C := B₁ + B₂) ?_)
    have hs1 : (A₁ + B₂) + (B₁ + C₂) ≤ (B₁ + A₂) + (B₁ + C₂) := RPosM.add_le_add_right' hle1 _
    have hs2 : (B₁ + C₂) + (B₁ + A₂) ≤ (C₁ + B₂) + (B₁ + A₂) := RPosM.add_le_add_right' hle2 _
    have hL : (A₁ + C₂) + (B₁ + B₂) = (A₁ + B₂) + (B₁ + C₂) := by ac_rfl
    have hM : (B₁ + A₂) + (B₁ + C₂) = (B₁ + C₂) + (B₁ + A₂) := by ac_rfl
    have hR : (C₁ + B₂) + (B₁ + A₂) = (C₁ + A₂) + (B₁ + B₂) := by ac_rfl
    rw [hL]; exact RPosM.le_trans' hs1 (hM ▸ hR ▸ hs2)
  le_total := fun a ha b hb => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases RPosM.le_total' (A₁ + B₂) (B₁ + A₂) with h | h
    · exact Or.inl (mem_rLeRelM_iff.mpr h)
    · exact Or.inr (mem_rLeRelM_iff.mpr h)
  add_le_add_right := fun a ha b hb c hc hab => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rcases mem_RSet.mp hc with ⟨C₁, C₂, rfl⟩
    rw [rAddOpM_app, rAddOpM_app, mem_rLeRelM_iff]
    have hle : A₁ + B₂ ≤ B₁ + A₂ := mem_rLeRelM_iff.mp hab
    have h1 := RPosM.add_le_add_right' hle (C₁ + C₂)
    have hL : (A₁ + C₁) + (B₂ + C₂) = (A₁ + B₂) + (C₁ + C₂) := by ac_rfl
    have hR : (B₁ + C₁) + (A₂ + C₂) = (B₁ + A₂) + (C₁ + C₂) := by ac_rfl
    rw [hL, hR]; exact h1
  mul_nonneg := fun a ha b hb ha0 hb0 => by
    rcases mem_RSet.mp ha with ⟨A₁, A₂, rfl⟩
    rcases mem_RSet.mp hb with ⟨B₁, B₂, rfl⟩
    rw [rMulOpM_app, mem_rLeRelM_iff]
    have hA : A₂ ≤ A₁ := RPosM.add_le_cancel_right (C := (1 : RPosM N))
      (by have h := mem_rLeRelM_iff.mp ha0; simpa only [RPosM.add_comm' 1] using h)
    have hB : B₂ ≤ B₁ := RPosM.add_le_cancel_right (C := (1 : RPosM N))
      (by have h := mem_rLeRelM_iff.mp hb0; simpa only [RPosM.add_comm' 1] using h)
    suffices h : A₁ * B₂ + A₂ * B₁ ≤ A₁ * B₁ + A₂ * B₂ by
      have h1 := RPosM.add_le_add_right' h (1 : RPosM N)
      have hL : (1 : RPosM N) + (A₁ * B₂ + A₂ * B₁) = (A₁ * B₂ + A₂ * B₁) + 1 := by ac_rfl
      have hR : (A₁ * B₁ + A₂ * B₂) + 1 = (A₁ * B₁ + A₂ * B₂) + 1 := rfl
      rw [hL]; exact h1
    by_cases hAe : A₁ = A₂
    · rw [hAe, RPosM.add_comm' (A₂ * B₂)]; exact subM_refl _
    · rcases RPosM.exists_add_of_lt ⟨hA, fun hv => hAe (RPosM.ext hv.symm)⟩ with ⟨D, rfl⟩
      have h1 := RPosM.mul_le_mul_right' hB D
      have h2 := RPosM.add_le_add_right' h1 (A₂ * B₁ + A₂ * B₂)
      have hL : (A₂ + D) * B₂ + A₂ * B₁ = B₂ * D + (A₂ * B₁ + A₂ * B₂) := by
        rw [RPosM.right_distrib']; ac_rfl
      have hR : (A₂ + D) * B₁ + A₂ * B₂ = B₁ * D + (A₂ * B₁ + A₂ * B₂) := by
        rw [RPosM.right_distrib']; ac_rfl
      rw [hL, hR]; exact h2
  complete := rLeRelM_complete

end RealField

end Internal
end Erdos1127
