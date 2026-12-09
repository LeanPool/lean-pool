/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.RealModel

/-!
# Internal Linear Algebra, Euclidean Subfields, and Gram–Schmidt Inside `N ⊨ ZFC`

Working inside an arbitrary model `N ⊨ ZFC` with an internal Dedekind-complete ordered field
`F : CompleteOrderedFieldM N` and a positive internal natural number `dim ∈ₘ omegaM N`:

1. **Internal Vector Space `funsM dim F.R`**:
   definable vector operations (`vZeroM`, `vAddM`, `vSubM`, `vScaleM`, `eVecM`), finite sums `sumM`,
   inner product `dotM`, squared distance `sqDistM` (with exact bridge to `SqDistEqM`),
   Pythagoras, Cauchy–Schwarz, triangle inequality, and finite linear combinations `linCombM`.
2. **Internal Euclidean Subfields `IsEuclidSubfieldM F K`**:
   countable closure `euclidClosureM F S`, `quad_root_memM`, and `exists_quad_indep_tupleM`.
3. **Internal Gram–Schmidt Orthonormalization**:
   `orthonormal_le_dim`, `exists_max_orthonormalM`, and `exists_orthonormal_decompM`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section KunenAlgebra

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-! ### 1. Definable Function Builder and Internal Finite Sums `sumM` -/

/-- Function extensionality for internal functions `f, g : A → B`. -/
lemma funcM_ext {f g A B : N} (hf : IsFuncM f A B) (hg : IsFuncM g A B)
    (heq : ∀ a : N, a ∈ₘ A → (f ⬝ₘ a) = (g ⬝ₘ a)) : f = g := by
  apply extM; intro p
  constructor
  · intro hp
    rcases mem_prodM.mp (hf.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (f ⬝ₘ a) = b := appM_eq_of_mem hf hp
    rw [← hb, heq a ha]; exact opairM_appM_mem hg ha
  · intro hp
    rcases mem_prodM.mp (hg.1 p hp) with ⟨a, ha, b, _, rfl⟩
    have hb : (g ⬝ₘ a) = b := appM_eq_of_mem hg hp
    rw [← hb, ← heq a ha]; exact opairM_appM_mem hf ha

/-- Build an internal function `k → B` from a definable rule `f : N → N`. -/
noncomputable def mkFuncM (k : N) {f : N → N} (hf : DefFn1 N f) : N :=
  imageM k (show DefFn1 N (fun i => opairM i (f i)) from
    (Definable.ex ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) hf).and
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_opairM))).iff_of_equiv
        fun xs => by
      constructor
      · rintro ⟨y, hy, hop⟩; change f (xs 0) = y at hy; rw [← hy] at hop; exact hop
      · intro h; exact ⟨f (xs 0), rfl, h⟩)

lemma mkFuncM_isFunc {k B : N} {f : N → N} (hf : DefFn1 N f) (hmem : ∀ i : N, i ∈ₘ k → f i ∈ₘ B) :
    IsFuncM (mkFuncM k hf) k B := by
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rcases (mem_imageM _).mp hp with ⟨i, hi, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hmem i hi⟩
  · refine ⟨f i, hmem i hi, (mem_imageM _).mpr ⟨i, hi, rfl⟩, fun y hy => ?_⟩
    rcases (mem_imageM _).mp hy with ⟨j, _, hop⟩
    rcases opairM_inj hop with ⟨rfl, h2⟩
    exact h2.symm

lemma mkFuncM_app {k B : N} {f : N → N} (hf : DefFn1 N f) (hmem : ∀ i : N, i ∈ₘ k → f i ∈ₘ B)
    {i : N} (hi : i ∈ₘ k) : (mkFuncM k hf ⬝ₘ i) = f i :=
  appM_eq_of_mem (mkFuncM_isFunc hf hmem) ((mem_imageM _).mpr ⟨i, hi, rfl⟩)

/-- Step function for partial sums `⟨i, acc⟩ ↦ ⟨succ i, acc + f(i)⟩` (if `i ∈ dom f`, else `acc`).
-/
noncomputable def sumStepM (F : CompleteOrderedFieldM N) (f st : N) : N := by
  classical
  exact opairM (succOrdM (fstM st))
    (if fstM st ∈ₘ domM f then (F.add ⬝ₘ opairM (sndM st) (f ⬝ₘ fstM st)) else sndM st)

lemma defFn1_sumStepM (F : CompleteOrderedFieldM N) (f : N) : DefFn1 N (sumStepM F f) := by
  have hin : Def2 N (fun st out =>
      fstM st ∈ₘ domM f ∧
      out = opairM (succOrdM (fstM st)) (F.add ⬝ₘ opairM (sndM st) (f ⬝ₘ fstM st))) := by
    have h6 : Definable N (k := 6) (fun zs =>
        fstM (zs 0) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ zs 2 ∈ₘ domM f ∧
        (f ⬝ₘ zs 2) = zs 4 ∧ (F.add ⬝ₘ opairM (zs 3) (zs 4)) = zs 5 ∧
        opairM (succOrdM (zs 2)) (zs 5) = zs 1) := by
      have c1 : Definable N (k := 6) (fun zs => fstM (zs 0) = zs 2) :=
        Definable.reindex (g := (![0, 2] : Fin 2 → Fin 6)) defFn1_fstM
      have c2 : Definable N (k := 6) (fun zs => sndM (zs 0) = zs 3) :=
        Definable.reindex (g := (![0, 3] : Fin 2 → Fin 6)) defFn1_sndM
      have c3 : Definable N (k := 6) (fun zs => zs 2 ∈ₘ domM f) :=
        Definable.reindex (g := (![2] : Fin 1 → Fin 6)) (Def1.mem_const (domM f))
      have c4 : Definable N (k := 6) (fun zs => (f ⬝ₘ zs 2) = zs 4) :=
        Definable.reindex (g := (![2, 4] : Fin 2 → Fin 6)) (DefFn2.fix_left defFn2_appM f)
      have c5 : Definable N (k := 6) (fun zs => (F.add ⬝ₘ opairM (zs 3) (zs 4)) = zs 5) :=
        Definable.reindex (g := (![3, 4, 5] : Fin 3 → Fin 6)) (ElemM.defFn2_addF F)
      have c6 : Definable N (k := 6) (fun zs => opairM (succOrdM (zs 2)) (zs 5) = zs 1) :=
        (Definable.ex ((Definable.reindex (g := (![2, 6] : Fin 2 → Fin 7)) defFn1_succOrdM).and
          (Definable.reindex (g := (![6, 5, 1] : Fin 3 → Fin 7)) defFn2_opairM))).iff_of_equiv
            fun xs => by
          constructor
          · rintro ⟨s, hs, hop⟩; change succOrdM (xs 2) = s at hs; subst hs; exact hop
          · intro h; exact ⟨succOrdM (xs 2), rfl, h⟩
      exact c1.and (c2.and (c3.and (c4.and (c5.and c6))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨i, a, v, s, hi, ha, hdom, hv, hs, hop⟩
        change fstM (xs 0) = i at hi; change sndM (xs 0) = a at ha
        change (f ⬝ₘ i) = v at hv; change (F.add ⬝ₘ opairM a v) = s at hs
        change opairM (succOrdM i) s = xs 1 at hop
        subst hi; subst ha; subst hv; subst hs; exact ⟨hdom, hop.symm⟩
      · rintro ⟨hdom, hop⟩
        exact ⟨fstM (xs 0), sndM (xs 0), f ⬝ₘ fstM (xs 0),
          F.add ⬝ₘ opairM (sndM (xs 0)) (f ⬝ₘ fstM (xs 0)), rfl, rfl, hdom, rfl, rfl, hop.symm⟩
  have hout : Def2 N (fun st out =>
      ¬ (fstM st ∈ₘ domM f) ∧ out = opairM (succOrdM (fstM st)) (sndM st)) := by
    have h4 : Definable N (k := 4) (fun zs =>
        fstM (zs 0) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ ¬ (zs 2 ∈ₘ domM f) ∧
        opairM (succOrdM (zs 2)) (zs 3) = zs 1) := by
      have c1 : Definable N (k := 4) (fun zs => fstM (zs 0) = zs 2) :=
        Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_fstM
      have c2 : Definable N (k := 4) (fun zs => sndM (zs 0) = zs 3) :=
        Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_sndM
      have c3 : Definable N (k := 4) (fun zs => ¬ (zs 2 ∈ₘ domM f)) :=
        Definable.reindex (g := (![2] : Fin 1 → Fin 4)) (Def1.mem_const (domM f)).not
      have c4 : Definable N (k := 4) (fun zs => opairM (succOrdM (zs 2)) (zs 3) = zs 1) :=
        (Definable.ex ((Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) defFn1_succOrdM).and
          (Definable.reindex (g := (![4, 3, 1] : Fin 3 → Fin 5)) defFn2_opairM))).iff_of_equiv
            fun xs => by
          constructor
          · rintro ⟨s, hs, hop⟩; change succOrdM (xs 2) = s at hs; subst hs; exact hop
          · intro h; exact ⟨succOrdM (xs 2), rfl, h⟩
      exact c1.and (c2.and (c3.and c4))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨i, a, hi, ha, hnot, hop⟩
        change fstM (xs 0) = i at hi; change sndM (xs 0) = a at ha
        change opairM (succOrdM i) a = xs 1 at hop
        subst hi; subst ha; exact ⟨hnot, hop.symm⟩
      · rintro ⟨hnot, hop⟩
        exact ⟨fstM (xs 0), sndM (xs 0), rfl, rfl, hnot, hop.symm⟩
  exact (hin.or hout).iff_of_equiv fun st out => by
    classical
    by_cases hdom : fstM st ∈ₘ domM f
    · simp [sumStepM, hdom, eq_comm]
    · simp [sumStepM, hdom, eq_comm]

/-- The internal recursion of partial sums of a finite vector. -/
noncomputable def sumSeqM (F : CompleteOrderedFieldM N) (f : N) : N :=
  Classical.choose (omega_rec (opairM (emptyM N) F.zero) (defFn1_sumStepM F f))

lemma sumSeqM_spec (F : CompleteOrderedFieldM N) (f : N) :
    IsFuncM (sumSeqM F f) (omegaM N) (ranM (sumSeqM F f)) ∧
    (sumSeqM F f ⬝ₘ emptyM N) = opairM (emptyM N) F.zero ∧
    ∀ k : N, k ∈ₘ omegaM N → (sumSeqM F f ⬝ₘ succOrdM k) = sumStepM F f (sumSeqM F f ⬝ₘ k) :=
  Classical.choose_spec (omega_rec (opairM (emptyM N) F.zero) (defFn1_sumStepM F f))

/-- Internal finite sum `∑_{i < k} f(i)` inside `F.R`. -/
noncomputable def sumM (F : CompleteOrderedFieldM N) (k f : N) : N :=
  sndM (sumSeqM F f ⬝ₘ k)

lemma sumSeqM_fst (F : CompleteOrderedFieldM N) (f : N) {k : N} (hk : k ∈ₘ omegaM N) :
    fstM (sumSeqM F f ⬝ₘ k) = k := by
  have hP : Def1 N (fun k => fstM (sumSeqM F f ⬝ₘ k) = k) := by
    have h1 : DefFn1 N (fun k => fstM (sumSeqM F f ⬝ₘ k)) :=
      (DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_fstM
    exact (Def1.ex_of_def2 (h1.and Def2.eq)).iff_of_equiv fun k =>
      ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨k, h, rfl⟩⟩
  refine omegaM_ind hP ?_ (fun m hm ih => ?_) k hk
  · rw [(sumSeqM_spec F f).2.1, fstM_opairM]
  · rw [(sumSeqM_spec F f).2.2 m hm]; unfold sumStepM; rw [fstM_opairM, ih]

lemma sumM_zero (F : CompleteOrderedFieldM N) (f : N) : sumM F (emptyM N) f = F.zero := by
  unfold sumM; rw [(sumSeqM_spec F f).2.1, sndM_opairM]

lemma sumM_succ_of_mem (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hdom : k ∈ₘ domM f) :
    sumM F (succOrdM k) f = (F.add ⬝ₘ opairM (sumM F k f) (f ⬝ₘ k)) := by
  classical
  unfold sumM
  rw [(sumSeqM_spec F f).2.2 k hk]; unfold sumStepM
  rw [sndM_opairM, sumSeqM_fst F f hk]; simp [hdom]

lemma sumM_mem (F : CompleteOrderedFieldM N) {m f : N} (_hm : m ∈ₘ omegaM N)
    (hf : IsFuncM f m F.R) : ∀ k : N, k ⊆ₘ m → k ∈ₘ omegaM N → sumM F k f ∈ₘ F.R := by
  have hP : Def1 N (fun k => k ⊆ₘ m → sumM F k f ∈ₘ F.R) :=
    (Def1.of_def2_right m def2_subM).imp
      ((Def1.mem_const F.R).comp_fn
        ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM))
  intro k hkm hk
  refine omegaM_ind hP (fun _ => by rw [sumM_zero]; exact F.zero_mem) (fun i hi ih hsi => ?_) k hk
    hkm
  have hi_m : i ∈ₘ m := hsi i (mem_succOrdM.mpr (Or.inl rfl))
  have hisub : i ⊆ₘ m := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
  have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hi_m
  rw [sumM_succ_of_mem F hi hdom]
  exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨ih hisub, appM_mem hf hi_m⟩)

lemma sumM_mem_self (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) : sumM F k f ∈ₘ F.R :=
  sumM_mem F hk hf k (subM_refl k) hk

/-- Characterization of `sumM F k f = s` via a partial-sum function `g : succOrdM k → F.R`. -/
def IsSumSeqM (F : CompleteOrderedFieldM N) (k f g : N) : Prop :=
  IsFuncM g (succOrdM k) F.R ∧
  (g ⬝ₘ emptyM N) = F.zero ∧
  ∀ i : N, i ∈ₘ k → (g ⬝ₘ succOrdM i) = (F.add ⬝ₘ opairM (g ⬝ₘ i) (f ⬝ₘ i))

lemma isSumSeqM_unique (F : CompleteOrderedFieldM N) {k f g : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (hg : IsSumSeqM F k f g) :
    ∀ j : N, j ∈ₘ succOrdM k → (g ⬝ₘ j) = sumM F j f := by
  have hP : Def1 N (fun j => j ∈ₘ succOrdM k → (g ⬝ₘ j) = sumM F j f) :=
    (Def1.mem_const (succOrdM k)).imp
      ((Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM g).and
        ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM))).iff_of_equiv fun j =>
        ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨sumM F j f, h, rfl⟩⟩)
  intro j hj
  have hjω : j ∈ₘ omegaM N := omegaM_isOrdinal.1 (succOrdM k) (mem_omegaM_succ hk) j hj
  refine omegaM_ind hP (fun _ => by rw [hg.2.1, sumM_zero]) (fun i hi ih hsi => ?_) j hjω hj
  have hik : i ∈ₘ k := by
    have hkord : IsOrdinalM k := isOrdinalM_mem omegaM_isOrdinal hk
    rcases mem_succOrdM.mp hsi with heq | hlt
    · exact heq ▸ mem_succOrdM.mpr (Or.inl rfl)
    · exact hkord.1 _ hlt i (mem_succOrdM.mpr (Or.inl rfl))
  have his : i ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hik)
  have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
  rw [hg.2.2 i hik, sumM_succ_of_mem F hi hdom, ih his]

lemma isSumSeqM_exists (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) :
    ∃ g : N, IsSumSeqM F k f g ∧ (g ⬝ₘ k) = sumM F k f := by
  have hg_def : DefFn1 N (fun j => sumM F j f) :=
    (DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM
  have hmem : ∀ j : N, j ∈ₘ succOrdM k → sumM F j f ∈ₘ F.R := fun j hj => by
    have hjω : j ∈ₘ omegaM N := omegaM_isOrdinal.1 (succOrdM k) (mem_omegaM_succ hk) j hj
    have hjk : j ⊆ₘ k := by
      rcases mem_succOrdM.mp hj with rfl | hlt
      · exact subM_refl j
      · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 j hlt
    exact sumM_mem F hk hf j hjk hjω
  let g := mkFuncM (succOrdM k) hg_def
  refine ⟨g, ⟨mkFuncM_isFunc hg_def hmem, ?_, ?_⟩, mkFuncM_app hg_def hmem (mem_succOrdM.mpr
    (Or.inl rfl))⟩
  · have h0 : emptyM N ∈ₘ succOrdM k := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero)
          (isOrdinalM_mem omegaM_isOrdinal hk) with h | h | h
      · exact mem_succOrdM.mpr (Or.inr h)
      · exact mem_succOrdM.mpr (Or.inl h)
      · exact (notMem_emptyM _ h).elim
    rw [mkFuncM_app hg_def hmem h0, sumM_zero]
  · intro i hi
    have hiω : i ∈ₘ omegaM N := omegaM_isOrdinal.1 k hk i hi
    have his : i ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inr hi)
    have hsis : succOrdM i ∈ₘ succOrdM k := by
      have hkord : IsOrdinalM k := isOrdinalM_mem omegaM_isOrdinal hk
      have hsi_ord : IsOrdinalM (succOrdM i) := isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ
        hiω)
      rcases ord_trichotomy hsi_ord hkord with hlt | heq | hgt
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
      · rcases mem_succOrdM.mp hgt with rfl | hki
        · exact (mem_irreflM k hi).elim
        · exact (mem_irreflM k (hkord.1 i hi k hki)).elim
    have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hi
    rw [mkFuncM_app hg_def hmem hsis, mkFuncM_app hg_def hmem his, sumM_succ_of_mem F hiω hdom]

/-- Definability of `sumM F k f = s` for valid inputs `k ∈ ω`, `f : k → F.R`. -/
lemma def3_sumM_on (F : CompleteOrderedFieldM N) :
    Def3 N (fun k f s => k ∈ₘ omegaM N ∧ IsFuncM f k F.R ∧ sumM F k f = s) := by
  -- Use `∃ g, IsSumSeqM F k f g ∧ (g ⬝ₘ k) = s`!
  have hisSum : Definable N (k := 4) (fun zs =>
      IsFuncM (zs 3) (succOrdM (zs 0)) F.R ∧
      (zs 3 ⬝ₘ emptyM N) = F.zero ∧
      (∀ i : N, i ∈ₘ zs 0 → (zs 3 ⬝ₘ succOrdM i) = (F.add ⬝ₘ opairM (zs 3 ⬝ₘ i) (zs 1 ⬝ₘ i))) ∧
      (zs 3 ⬝ₘ zs 0) = zs 2) := by
    have c1 : Definable N (k := 4) (fun zs => IsFuncM (zs 3) (succOrdM (zs 0)) F.R) :=
      (Definable.ex ((Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5)) defFn1_succOrdM).and
        (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5))
          (Def2.of_def3_third F.R (def3_isFuncM (M := N)))))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨sk, hsk, hfn⟩; change succOrdM (xs 0) = sk at hsk; subst hsk; exact hfn
        · intro h; exact ⟨succOrdM (xs 0), rfl, h⟩
    have c2 : Definable N (k := 4) (fun zs => (zs 3 ⬝ₘ emptyM N) = F.zero) :=
      Definable.reindex (g := (![3] : Fin 1 → Fin 4))
        ((Def1.eq_const F.zero).comp_fn (DefFn2.fix_right defFn2_appM (emptyM N)))
    have c3 : Definable N (k := 4) (fun zs =>
        ∀ i : N, i ∈ₘ zs 0 → (zs 3 ⬝ₘ succOrdM i) = (F.add ⬝ₘ opairM (zs 3 ⬝ₘ i) (zs 1 ⬝ₘ i))) := by
      have hbody : Definable N (k := 5) (fun ys =>
          ys 4 ∈ₘ ys 0 → (ys 3 ⬝ₘ succOrdM (ys 4)) = (F.add ⬝ₘ opairM (ys 3 ⬝ₘ ys 4)
            (ys 1 ⬝ₘ ys 4))) := by
        have hmem : Definable N (k := 5) (fun ys => ys 4 ∈ₘ ys 0) :=
          Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem
        have heq : Definable N (k := 5) (fun ys =>
            (ys 3 ⬝ₘ succOrdM (ys 4)) = (F.add ⬝ₘ opairM (ys 3 ⬝ₘ ys 4) (ys 1 ⬝ₘ ys 4))) := by
          have h9 : Definable N (k := 9) (fun ws =>
              succOrdM (ws 4) = ws 5 ∧ (ws 3 ⬝ₘ ws 4) = ws 6 ∧ (ws 1 ⬝ₘ ws 4) = ws 7 ∧
              (F.add ⬝ₘ opairM (ws 6) (ws 7)) = ws 8 ∧ (ws 3 ⬝ₘ ws 5) = ws 8) :=
            (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 9)) defFn1_succOrdM).and
              ((Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 9)) defFn2_appM).and
                ((Definable.reindex (g := (![1, 4, 7] : Fin 3 → Fin 9)) defFn2_appM).and
                  ((Definable.reindex (g := (![6, 7, 8] : Fin 3 → Fin 9)) (ElemM.defFn2_addF F)).and
                    (Definable.reindex (g := (![3, 5, 8] : Fin 3 → Fin 9)) defFn2_appM))))
          exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h9)))).iff_of_equiv
            fun xs => by
            constructor
            · rintro ⟨si, gi, fi, ad, h1, h2, h3, h4, h5⟩
              change succOrdM (xs 4) = si at h1; change (xs 3 ⬝ₘ xs 4) = gi at h2
              change (xs 1 ⬝ₘ xs 4) = fi at h3; change (F.add ⬝ₘ opairM gi fi) = ad at h4
              change (xs 3 ⬝ₘ si) = ad at h5
              subst h1; subst h2; subst h3; rw [← h4] at h5; exact h5
            · intro h; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩
        exact hmem.imp heq
      exact (Definable.all hbody).iff_of_equiv fun _ => Iff.rfl
    have c4 : Definable N (k := 4) (fun zs => (zs 3 ⬝ₘ zs 0) = zs 2) :=
      Definable.reindex (g := (![3, 0, 2] : Fin 3 → Fin 4)) defFn2_appM
    exact c1.and (c2.and (c3.and c4))
  have hbase : Definable N (k := 3) (fun xs => xs 0 ∈ₘ omegaM N ∧ IsFuncM (xs 1) (xs 0) F.R) :=
    (Definable.reindex (g := (![0] : Fin 1 → Fin 3)) (Def1.mem_const (omegaM N))).and
      (Definable.reindex (g := (![1, 0] : Fin 2 → Fin 3)) (Def2.of_def3_third F.R (def3_isFuncM
        (M := N))))
  exact (hbase.and (Definable.ex hisSum)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨⟨hk, hf⟩, g, h1, h2, h3, h4⟩
      refine ⟨hk, hf, ?_⟩
      have huniq := isSumSeqM_unique F hk hf ⟨h1, h2, h3⟩ (xs 0) (mem_succOrdM.mpr (Or.inl rfl))
      exact huniq.symm.trans h4
    · rintro ⟨hk, hf, hs⟩
      obtain ⟨g, hg, hgk⟩ := isSumSeqM_exists F hk hf
      exact ⟨⟨hk, hf⟩, g, hg.1, hg.2.1, hg.2.2, hgk.trans hs⟩

/-- Helper: `sumM` as an `ElemM F` value when `k ∈ ω` and `f : k → F.R`. -/
noncomputable def sumElem (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) : ElemM F :=
  ⟨sumM F k f, sumM_mem_self F hk hf⟩

lemma sumM_congr (F : CompleteOrderedFieldM N) {k f₁ f₂ : N} (hk : k ∈ₘ omegaM N)
    (hf₁ : IsFuncM f₁ k F.R) (hf₂ : IsFuncM f₂ k F.R)
    (heq : ∀ i : N, i ∈ₘ k → (f₁ ⬝ₘ i) = (f₂ ⬝ₘ i)) :
    sumM F k f₁ = sumM F k f₂ := by
  obtain ⟨g, hg, hgk⟩ := isSumSeqM_exists F hk hf₁
  have hg₂ : IsSumSeqM F k f₂ g :=
    ⟨hg.1, hg.2.1, fun i hi => by rw [hg.2.2 i hi, heq i hi]⟩
  exact hgk.symm.trans (isSumSeqM_unique F hk hf₂ hg₂ k (mem_succOrdM.mpr (Or.inl rfl)))

/-- Pointwise sum identity for `sumM`: `∑ (f₁ + f₂) = ∑ f₁ + ∑ f₂`. -/
lemma sumM_add (F : CompleteOrderedFieldM N) {k f₁ f₂ f₃ : N} (hk : k ∈ₘ omegaM N)
    (hf₁ : IsFuncM f₁ k F.R) (hf₂ : IsFuncM f₂ k F.R) (hf₃ : IsFuncM f₃ k F.R)
    (hadd : ∀ i : N, i ∈ₘ k → (f₃ ⬝ₘ i) = (F.add ⬝ₘ opairM (f₁ ⬝ₘ i) (f₂ ⬝ₘ i))) :
    sumElem F hk hf₃ = sumElem F hk hf₁ + sumElem F hk hf₂ := by
  have hP : Def1 N (fun j => j ⊆ₘ k →
      sumM F j f₃ = (F.add ⬝ₘ opairM (sumM F j f₁) (sumM F j f₂))) := by
    have h4 : Definable N (k := 4) (fun zs =>
        sumM F (zs 0) f₁ = zs 1 ∧ sumM F (zs 0) f₂ = zs 2 ∧ sumM F (zs 0) f₃ = zs 3 ∧
        (F.add ⬝ₘ opairM (zs 1) (zs 2)) = zs 3) := by
      have c1 : Definable N (k := 4) (fun zs => sumM F (zs 0) f₁ = zs 1) :=
        Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f₁)).comp defFn1_sndM)
      have c2 : Definable N (k := 4) (fun zs => sumM F (zs 0) f₂ = zs 2) :=
        Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f₂)).comp defFn1_sndM)
      have c3 : Definable N (k := 4) (fun zs => sumM F (zs 0) f₃ = zs 3) :=
        Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f₃)).comp defFn1_sndM)
      have c4 : Definable N (k := 4) (fun zs => (F.add ⬝ₘ opairM (zs 1) (zs 2)) = zs 3) :=
        Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) (ElemM.defFn2_addF F)
      exact c1.and (c2.and (c3.and c4))
    have heq : Def1 N (fun j => sumM F j f₃ = (F.add ⬝ₘ opairM (sumM F j f₁) (sumM F j f₂))) :=
      (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, c, ha, hb, hc, hadd⟩
          change sumM F (xs 0) f₁ = a at ha; change sumM F (xs 0) f₂ = b at hb
          change sumM F (xs 0) f₃ = c at hc; change (F.add ⬝ₘ opairM a b) = c at hadd
          subst ha; subst hb; subst hc; exact hadd.symm
        · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
    exact (Def1.of_def2_right k def2_subM).imp heq
  apply ElemM.ext
  refine omegaM_ind hP (fun _ => ?_) (fun i hi ih hsi => ?_) k hk (subM_refl k)
  · rw [sumM_zero, sumM_zero, sumM_zero]
    exact (congrArg ElemM.val (show (0 : ElemM F) + 0 = 0 by ring)).symm
  · have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    have hd1 : i ∈ₘ domM f₁ := by rw [domM_eq_of_isFuncM hf₁]; exact hik
    have hd2 : i ∈ₘ domM f₂ := by rw [domM_eq_of_isFuncM hf₂]; exact hik
    have hd3 : i ∈ₘ domM f₃ := by rw [domM_eq_of_isFuncM hf₃]; exact hik
    rw [sumM_succ_of_mem F hi hd3, sumM_succ_of_mem F hi hd1, sumM_succ_of_mem F hi hd2,
      ih hisub, hadd i hik]
    let s₁ : ElemM F := ⟨sumM F i f₁, sumM_mem F hk hf₁ i hisub hi⟩
    let s₂ : ElemM F := ⟨sumM F i f₂, sumM_mem F hk hf₂ i hisub hi⟩
    let a₁ : ElemM F := ⟨f₁ ⬝ₘ i, appM_mem hf₁ hik⟩
    let a₂ : ElemM F := ⟨f₂ ⬝ₘ i, appM_mem hf₂ hik⟩
    exact congrArg ElemM.val (show (s₁ + s₂) + (a₁ + a₂) = (s₁ + a₁) + (s₂ + a₂) by ring)

/-- Scalar multiplication identity for `sumM`: `∑ (c * f) = c * ∑ f`. -/
lemma sumM_scale (F : CompleteOrderedFieldM N) (c : ElemM F) {k f₁ f₂ : N} (hk : k ∈ₘ omegaM N)
    (hf₁ : IsFuncM f₁ k F.R) (hf₂ : IsFuncM f₂ k F.R)
    (hmul : ∀ i : N, i ∈ₘ k → (f₂ ⬝ₘ i) = (F.mul ⬝ₘ opairM c.val (f₁ ⬝ₘ i))) :
    sumElem F hk hf₂ = c * sumElem F hk hf₁ := by
  have hP : Def1 N (fun j => j ⊆ₘ k → sumM F j f₂ = (F.mul ⬝ₘ opairM c.val (sumM F j f₁))) := by
    have h3 : Definable N (k := 3) (fun zs =>
        sumM F (zs 0) f₁ = zs 1 ∧ sumM F (zs 0) f₂ = zs 2 ∧ (F.mul ⬝ₘ opairM c.val (zs 1)) =
          zs 2) :=
      (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 3))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f₁)).comp defFn1_sndM)).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3))
            ((DefFn2.fix_left defFn2_appM (sumSeqM F f₂)).comp defFn1_sndM)).and
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3))
            (DefFn2.fix_left (ElemM.defFn2_mulF F) c.val)))
    have heq : Def1 N (fun j => sumM F j f₂ = (F.mul ⬝ₘ opairM c.val (sumM F j f₁))) :=
      (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, ha, hb, hm⟩
          change sumM F (xs 0) f₁ = a at ha; change sumM F (xs 0) f₂ = b at hb
          change (F.mul ⬝ₘ opairM c.val a) = b at hm
          subst ha; subst hb; exact hm.symm
        · intro h; exact ⟨_, _, rfl, rfl, h.symm⟩
    exact (Def1.of_def2_right k def2_subM).imp heq
  apply ElemM.ext
  refine omegaM_ind hP (fun _ => ?_) (fun i hi ih hsi => ?_) k hk (subM_refl k)
  · rw [sumM_zero, sumM_zero]
    exact (congrArg ElemM.val (show c * 0 = 0 by ring)).symm
  · have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    have hd1 : i ∈ₘ domM f₁ := by rw [domM_eq_of_isFuncM hf₁]; exact hik
    have hd2 : i ∈ₘ domM f₂ := by rw [domM_eq_of_isFuncM hf₂]; exact hik
    rw [sumM_succ_of_mem F hi hd2, sumM_succ_of_mem F hi hd1, ih hisub, hmul i hik]
    let s₁ : ElemM F := ⟨sumM F i f₁, sumM_mem F hk hf₁ i hisub hi⟩
    let a₁ : ElemM F := ⟨f₁ ⬝ₘ i, appM_mem hf₁ hik⟩
    exact congrArg ElemM.val (show c * s₁ + c * a₁ = c * (s₁ + a₁) by ring)

/-- Nonnegativity of `sumM` for nonnegative summands on any prefix `j ⊆ k`. -/
lemma sumM_nonneg_sub (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (hnn : ∀ i : N, i ∈ₘ k → opairM F.zero (f ⬝ₘ i) ∈ₘ F.le) :
    ∀ j : N, j ⊆ₘ k → j ∈ₘ omegaM N → opairM F.zero (sumM F j f) ∈ₘ F.le := by
  have hP : Def1 N (fun j => j ⊆ₘ k → opairM F.zero (sumM F j f) ∈ₘ F.le) :=
    (Def1.of_def2_right k def2_subM).imp
      ((Def1.of_def2_left F.zero (ElemM.def2_leF F)).comp_fn
        ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM))
  intro j hjk hj
  refine omegaM_ind hP (fun _ => by rw [sumM_zero]; exact F.le_refl F.zero F.zero_mem)
    (fun i hi ih hsi => ?_) j hj hjk
  have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
  have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
  have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
  rw [sumM_succ_of_mem F hi hdom]
  let s : ElemM F := ⟨sumM F i f, sumM_mem F hk hf i hisub hi⟩
  let a : ElemM F := ⟨f ⬝ₘ i, appM_mem hf hik⟩
  have hs0 : (0 : ElemM F) ≤ s := ih hisub
  have ha0 : (0 : ElemM F) ≤ a := hnn i hik
  exact (ElemM.le_iff_val 0 (s + a)).mp (add_nonneg hs0 ha0)

/-- Nonnegativity of `sumM` for nonnegative summands. -/
lemma sumM_nonneg (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (hnn : ∀ i : N, i ∈ₘ k → opairM F.zero (f ⬝ₘ i) ∈ₘ F.le) :
    (0 : ElemM F) ≤ sumElem F hk hf :=
  sumM_nonneg_sub F hk hf hnn k (subM_refl k) hk

/-- A sum of nonnegative terms equals `0` iff every term equals `0`. -/
lemma sumM_eq_zero_iff (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (hnn : ∀ i : N, i ∈ₘ k → opairM F.zero (f ⬝ₘ i) ∈ₘ F.le) :
    sumM F k f = F.zero ↔ ∀ i : N, i ∈ₘ k → (f ⬝ₘ i) = F.zero := by
  have hP : Def1 N (fun j => j ⊆ₘ k → (sumM F j f = F.zero ↔ ∀ i : N, i ∈ₘ j → (f ⬝ₘ i) =
    F.zero)) := by
    have hL : Def1 N (fun j => sumM F j f = F.zero) :=
      (Def1.eq_const F.zero).comp_fn ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM)
    have hR : Def1 N (fun j => ∀ i : N, i ∈ₘ j → (f ⬝ₘ i) = F.zero) :=
      Def1.all_of_def2 ((Def2.mem.swap).imp
        (Def2.of_def1_right ((Def1.eq_const F.zero).comp_fn (DefFn2.fix_left defFn2_appM f))))
    exact (Def1.of_def2_right k def2_subM).imp (hL.iff hR)
  refine omegaM_ind hP (fun _ => by rw [sumM_zero]; exact ⟨fun _ i hi => (notMem_emptyM i
    hi).elim, fun _ => rfl⟩)
    (fun i hi ih hsi => ?_) k hk (subM_refl k)
  have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
  have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
  have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
  rw [sumM_succ_of_mem F hi hdom]
  let s : ElemM F := ⟨sumM F i f, sumM_mem F hk hf i hisub hi⟩
  let a : ElemM F := ⟨f ⬝ₘ i, appM_mem hf hik⟩
  have hs0 : (0 : ElemM F) ≤ s := sumM_nonneg_sub F hk hf hnn i hisub hi
  have ha0 : (0 : ElemM F) ≤ a := hnn i hik
  constructor
  · intro hsum z hz
    have h0 : s + a = 0 := ElemM.ext hsum
    have hs_eq : s = 0 := le_antisymm (by linarith) hs0
    have ha_eq : a = 0 := by linarith
    rcases mem_succOrdM.mp hz with rfl | hzi
    · exact congrArg ElemM.val ha_eq
    · exact (ih hisub).mp (congrArg ElemM.val hs_eq) z hzi
  · intro hall
    have hs_eq : sumM F i f = F.zero := (ih hisub).mpr fun z hz => hall z (mem_succOrdM.mpr
      (Or.inr hz))
    have ha_eq : (f ⬝ₘ i) = F.zero := hall i (mem_succOrdM.mpr (Or.inl rfl))
    rw [hs_eq, ha_eq]
    exact congrArg ElemM.val (show (0 : ElemM F) + 0 = 0 by ring)

/-- Single nonzero term identity: if `f(i) = 0` for all `i ∈ k` with `i ≠ t`, then `∑ f = f(t)`. -/
lemma sumM_single (F : CompleteOrderedFieldM N) {k f t : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (ht : t ∈ₘ k) (hzero : ∀ i : N, i ∈ₘ k → i ≠ t → (f ⬝ₘ i) = F.zero) :
    sumM F k f = (f ⬝ₘ t) := by
  have hP : Def1 N (fun j => j ⊆ₘ k →
      (t ∈ₘ j → sumM F j f = (f ⬝ₘ t)) ∧ (¬ (t ∈ₘ j) → sumM F j f = F.zero)) := by
    have h1 : Def1 N (fun j => t ∈ₘ j → sumM F j f = (f ⬝ₘ t)) :=
      (Def1.const_mem t).imp
        ((Def1.eq_const (f ⬝ₘ t)).comp_fn ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp
          defFn1_sndM))
    have h2 : Def1 N (fun j => ¬ (t ∈ₘ j) → sumM F j f = F.zero) :=
      (Def1.const_mem t).not.imp
        ((Def1.eq_const F.zero).comp_fn ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp
          defFn1_sndM))
    exact (Def1.of_def2_right k def2_subM).imp (h1.and h2)
  have hall := omegaM_ind hP
    (fun _ => ⟨fun h => (notMem_emptyM t h).elim, fun _ => sumM_zero F f⟩)
    (fun i hi ih hsi => by
      have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
      have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
      have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
      rw [sumM_succ_of_mem F hi hdom]
      constructor
      · intro ht_si
        rcases mem_succOrdM.mp ht_si with hti_eq | hti
        · have hnot : ¬ (t ∈ₘ i) := hti_eq ▸ mem_irreflM i
          rw [(ih hisub).2 hnot, hti_eq]
          exact congrArg ElemM.val (show (0 : ElemM F) + ⟨f ⬝ₘ i, appM_mem hf hik⟩ = ⟨f ⬝ₘ i,
            appM_mem hf hik⟩ by ring)
        · have hne : i ≠ t := fun heq => mem_irreflM t (heq ▸ hti)
          rw [(ih hisub).1 hti, hzero i hik hne]
          exact congrArg ElemM.val (show ⟨f ⬝ₘ t, appM_mem hf ht⟩ + (0 : ElemM F) = ⟨f ⬝ₘ t,
            appM_mem hf ht⟩ by ring)
      · intro hnot
        have hnot_i : ¬ (t ∈ₘ i) := fun h => hnot (mem_succOrdM.mpr (Or.inr h))
        have hne : i ≠ t := fun h => hnot (mem_succOrdM.mpr (Or.inl h.symm))
        rw [(ih hisub).2 hnot_i, hzero i hik hne]
        exact congrArg ElemM.val (show (0 : ElemM F) + 0 = 0 by ring))
    k hk (subM_refl k)
  exact hall.1 ht

/-! ### 2. Vector Operations, Inner Product `dotM`, Squared Distance `sqDistM`, and `linCombM` -/

/-- Zero vector in `funsM dim F.R`. -/
noncomputable def vZeroM (F : CompleteOrderedFieldM N) (dim : N) : N :=
  mkFuncM dim (f := fun _ => F.zero)
    ((Def2.of_def1_right (Def1.eq_const F.zero)).iff_of_equiv fun _ _ => eq_comm)

lemma vZeroM_isFunc (F : CompleteOrderedFieldM N) (dim : N) : IsFuncM (vZeroM F dim) dim F.R :=
  mkFuncM_isFunc _ fun _ _ => F.zero_mem

lemma vZeroM_mem (F : CompleteOrderedFieldM N) (dim : N) : vZeroM F dim ∈ₘ funsM dim F.R :=
  mem_funsM.mpr (vZeroM_isFunc F dim)

lemma vZeroM_app (F : CompleteOrderedFieldM N) {dim i : N} (hi : i ∈ₘ dim) :
    (vZeroM F dim ⬝ₘ i) = F.zero :=
  mkFuncM_app _ (fun _ _ => F.zero_mem) hi

/-- Standard basis vector `e_t ∈ funsM dim F.R`: `1` at coordinate `t`, `0` elsewhere. -/
noncomputable def eVecM (F : CompleteOrderedFieldM N) (dim t : N) : N :=
  mkFuncM dim (f := fun i => by classical exact if i = t then F.one else F.zero) (by
    have h1 : Def2 N (fun i y => i = t ∧ y = F.one) :=
      (Def2.of_def1_left (Def1.eq_const t)).and (Def2.of_def1_right (Def1.eq_const F.one))
    have h2 : Def2 N (fun i y => i ≠ t ∧ y = F.zero) :=
      (Def2.of_def1_left (Def1.eq_const t).not).and (Def2.of_def1_right (Def1.eq_const F.zero))
    exact (h1.or h2).iff_of_equiv fun i y => by
      classical by_cases h : i = t <;> simp [h, eq_comm])

lemma eVecM_isFunc (F : CompleteOrderedFieldM N) (dim t : N) : IsFuncM (eVecM F dim t) dim F.R :=
  mkFuncM_isFunc _ fun i _ => by classical by_cases h : i = t <;> simp [h, F.one_mem, F.zero_mem]

lemma eVecM_mem (F : CompleteOrderedFieldM N) (dim t : N) : eVecM F dim t ∈ₘ funsM dim F.R :=
  mem_funsM.mpr (eVecM_isFunc F dim t)

lemma eVecM_app_eq (F : CompleteOrderedFieldM N) {dim t : N} (ht : t ∈ₘ dim) :
    (eVecM F dim t ⬝ₘ t) = F.one := by
  classical
  have h := mkFuncM_app (k := dim) (B := F.R) (f := fun i => if i = t then F.one else F.zero)
    (by
      have h1 : Def2 N (fun i y => i = t ∧ y = F.one) :=
        (Def2.of_def1_left (Def1.eq_const t)).and (Def2.of_def1_right (Def1.eq_const F.one))
      have h2 : Def2 N (fun i y => i ≠ t ∧ y = F.zero) :=
        (Def2.of_def1_left (Def1.eq_const t).not).and (Def2.of_def1_right (Def1.eq_const F.zero))
      exact (h1.or h2).iff_of_equiv fun i y => by by_cases h : i = t <;> simp [h, eq_comm])
    (fun i _ => by by_cases h : i = t <;> simp [h, F.one_mem, F.zero_mem]) ht
  simpa [eVecM] using h

lemma eVecM_app_ne (F : CompleteOrderedFieldM N) {dim t i : N} (hi : i ∈ₘ dim) (hne : i ≠ t) :
    (eVecM F dim t ⬝ₘ i) = F.zero := by
  classical
  have h := mkFuncM_app (k := dim) (B := F.R) (f := fun j => if j = t then F.one else F.zero)
    (by
      have h1 : Def2 N (fun j y => j = t ∧ y = F.one) :=
        (Def2.of_def1_left (Def1.eq_const t)).and (Def2.of_def1_right (Def1.eq_const F.one))
      have h2 : Def2 N (fun j y => j ≠ t ∧ y = F.zero) :=
        (Def2.of_def1_left (Def1.eq_const t).not).and (Def2.of_def1_right (Def1.eq_const F.zero))
      exact (h1.or h2).iff_of_equiv fun j y => by by_cases h : j = t <;> simp [h, eq_comm])
    (fun j _ => by by_cases h : j = t <;> simp [h, F.one_mem, F.zero_mem]) hi
  simpa [eVecM, hne] using h

/-- Pointwise vector addition `x + y` on `funsM dim F.R`. -/
noncomputable def vAddM (F : CompleteOrderedFieldM N) (dim x y : N) : N :=
  mkFuncM dim (f := fun i => F.add ⬝ₘ opairM (x ⬝ₘ i) (y ⬝ₘ i)) (by
    have h4 : Definable N (k := 4) (fun zs =>
        (x ⬝ₘ zs 0) = zs 2 ∧ (y ⬝ₘ zs 0) = zs 3 ∧ (F.add ⬝ₘ opairM (zs 2) (zs 3)) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM x)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM y)).and
          (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) (ElemM.defFn2_addF F)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, ha, hb, h⟩; change (x ⬝ₘ xs 0) = a at ha; change (y ⬝ₘ xs 0) = b at hb
        subst ha; subst hb; exact h
      · intro h; exact ⟨_, _, rfl, rfl, h⟩)

lemma vAddM_isFunc (F : CompleteOrderedFieldM N) {dim x y : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : IsFuncM (vAddM F dim x y) dim F.R :=
  mkFuncM_isFunc _ fun _ hi => appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hx hi,
    appM_mem hy hi⟩)

lemma vAddM_app (F : CompleteOrderedFieldM N) {dim x y i : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hi : i ∈ₘ dim) :
    (vAddM F dim x y ⬝ₘ i) = (F.add ⬝ₘ opairM (x ⬝ₘ i) (y ⬝ₘ i)) :=
  mkFuncM_app _ (fun _ hj => appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hx hj,
    appM_mem hy hj⟩)) hi

/-- Scalar-vector multiplication `c • x` on `funsM dim F.R`. -/
noncomputable def vScaleM (F : CompleteOrderedFieldM N) (dim c x : N) : N :=
  mkFuncM dim (f := fun i => F.mul ⬝ₘ opairM c (x ⬝ₘ i))
    ((DefFn2.fix_left defFn2_appM x).comp (DefFn2.fix_left (ElemM.defFn2_mulF F) c))

lemma vScaleM_isFunc (F : CompleteOrderedFieldM N) {dim c x : N}
    (hc : c ∈ₘ F.R) (hx : IsFuncM x dim F.R) : IsFuncM (vScaleM F dim c x) dim F.R :=
  mkFuncM_isFunc _ fun _ hi => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨hc, appM_mem hx hi⟩)

lemma vScaleM_app (F : CompleteOrderedFieldM N) {dim c x i : N}
    (hc : c ∈ₘ F.R) (hx : IsFuncM x dim F.R) (hi : i ∈ₘ dim) :
    (vScaleM F dim c x ⬝ₘ i) = (F.mul ⬝ₘ opairM c (x ⬝ₘ i)) :=
  mkFuncM_app _ (fun _ hj => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨hc, appM_mem hx hj⟩)) hi

/-- Vector subtraction `x - y = x + (-1) • y` on `funsM dim F.R`. -/
noncomputable def vSubM (F : CompleteOrderedFieldM N) (dim x y : N) : N :=
  vAddM F dim x (vScaleM F dim (-(1 : ElemM F)).val y)

lemma vSubM_isFunc (F : CompleteOrderedFieldM N) {dim x y : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : IsFuncM (vSubM F dim x y) dim F.R :=
  vAddM_isFunc F hx (vScaleM_isFunc F (-(1 : ElemM F)).mem hy)

lemma vSubM_app (F : CompleteOrderedFieldM N) {dim x y i : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hi : i ∈ₘ dim) :
    (⟨vSubM F dim x y ⬝ₘ i, appM_mem (vSubM_isFunc F hx hy) hi⟩ : ElemM F) =
      ⟨x ⬝ₘ i, appM_mem hx hi⟩ - ⟨y ⬝ₘ i, appM_mem hy hi⟩ := by
  apply ElemM.ext
  dsimp only [vSubM]
  rw [vAddM_app F hx (vScaleM_isFunc F (-(1 : ElemM F)).mem hy) hi,
      vScaleM_app F (-(1 : ElemM F)).mem hy hi]
  exact congrArg ElemM.val (show (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F) + (-(1 : ElemM F)) *
    ⟨y ⬝ₘ i, appM_mem hy hi⟩ =
    ⟨x ⬝ₘ i, appM_mem hx hi⟩ - ⟨y ⬝ₘ i, appM_mem hy hi⟩ by ring)

/-- Coordinatewise product function `i ↦ x(i) * y(i)` on `dim`. -/
noncomputable def vProdFnM (F : CompleteOrderedFieldM N) (dim x y : N) : N :=
  mkFuncM dim (f := fun i => F.mul ⬝ₘ opairM (x ⬝ₘ i) (y ⬝ₘ i)) (by
    have h4 : Definable N (k := 4) (fun zs =>
        (x ⬝ₘ zs 0) = zs 2 ∧ (y ⬝ₘ zs 0) = zs 3 ∧ (F.mul ⬝ₘ opairM (zs 2) (zs 3)) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM x)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM y)).and
          (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) (ElemM.defFn2_mulF F)))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, ha, hb, h⟩; change (x ⬝ₘ xs 0) = a at ha; change (y ⬝ₘ xs 0) = b at hb
        subst ha; subst hb; exact h
      · intro h; exact ⟨_, _, rfl, rfl, h⟩)

lemma vProdFnM_isFunc (F : CompleteOrderedFieldM N) {dim x y : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : IsFuncM (vProdFnM F dim x y) dim F.R :=
  mkFuncM_isFunc _ fun _ hi => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hx hi,
    appM_mem hy hi⟩)

lemma vProdFnM_app (F : CompleteOrderedFieldM N) {dim x y i : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hi : i ∈ₘ dim) :
    (vProdFnM F dim x y ⬝ₘ i) = (F.mul ⬝ₘ opairM (x ⬝ₘ i) (y ⬝ₘ i)) :=
  mkFuncM_app _ (fun _ hj => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hx hj,
    appM_mem hy hj⟩)) hi

/-- Internal Euclidean inner product `dotM F dim x y = ∑_{i<dim} x(i) * y(i)` in `F.R`. -/
noncomputable def dotM (F : CompleteOrderedFieldM N) (dim x y : N) : N :=
  sumM F dim (vProdFnM F dim x y)

lemma dotM_mem (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : dotM F dim x y ∈ₘ F.R :=
  sumM_mem_self F hdim (vProdFnM_isFunc F hx hy)

/-- The inner product of two internal vectors, as an element of the field. -/
noncomputable def dotElem (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N)
    (x y : N) (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : ElemM F :=
  ⟨dotM F dim x y, dotM_mem F hdim hx hy⟩

/-- Internal squared Euclidean distance `sqDistM F dim x y = dotM (x - y) (x - y)`. -/
noncomputable def sqDistM (F : CompleteOrderedFieldM N) (dim x y : N) : N :=
  dotM F dim (vSubM F dim x y) (vSubM F dim x y)

lemma sqDistM_mem (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : sqDistM F dim x y ∈ₘ F.R :=
  dotM_mem F hdim (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy)

/-- The squared distance of two internal vectors, as an element of the field. -/
noncomputable def sqDistElem (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N)
    (x y : N) (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : ElemM F :=
  ⟨sqDistM F dim x y, sqDistM_mem F hdim hx hy⟩

/-- Exact bridge between `sqDistM` and `SqDistEqM` from `Internal/Reals.lean`! -/
lemma sqDistSeq_of_sqDistM (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    ∃ s : N, IsSqDistSeqM F dim x y s ∧ (s ⬝ₘ dim) = sqDistM F dim x y := by
  let f := vProdFnM F dim (vSubM F dim x y) (vSubM F dim x y)
  have hf : IsFuncM f dim F.R := vProdFnM_isFunc F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy)
  obtain ⟨g, hg, hgk⟩ := isSumSeqM_exists F hdim hf
  refine ⟨g, ⟨hg.1, hg.2.1, fun i hi => ?_⟩, hgk⟩
  refine ⟨vSubM F dim x y ⬝ₘ i, appM_mem (vSubM_isFunc F hx hy) hi, ?_, ?_⟩
  · have hsub := vSubM_app F hx hy hi
    have hadd : (⟨y ⬝ₘ i, appM_mem hy hi⟩ : ElemM F) + ⟨vSubM F dim x y ⬝ₘ i, appM_mem
      (vSubM_isFunc F hx hy) hi⟩ =
        ⟨x ⬝ₘ i, appM_mem hx hi⟩ := by rw [hsub]; ring
    exact congrArg ElemM.val hadd
  · rw [hg.2.2 i hi, vProdFnM_app F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy) hi]

lemma sqDistSeq_val_eq (F : CompleteOrderedFieldM N) {dim x y s : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hs : IsSqDistSeqM F dim x y s) :
    (s ⬝ₘ dim) = sqDistM F dim x y := by
  let f := vProdFnM F dim (vSubM F dim x y) (vSubM F dim x y)
  have hf : IsFuncM f dim F.R := vProdFnM_isFunc F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy)
  have hsum : IsSumSeqM F dim f s := by
    refine ⟨hs.1, hs.2.1, fun i hi => ?_⟩
    rcases hs.2.2 i hi with ⟨d, hdR, hadd, hstep⟩
    have hd_eq : (⟨d, hdR⟩ : ElemM F) = ⟨x ⬝ₘ i, appM_mem hx hi⟩ - ⟨y ⬝ₘ i, appM_mem hy hi⟩ := by
      have h1 : (⟨y ⬝ₘ i, appM_mem hy hi⟩ : ElemM F) + ⟨d, hdR⟩ = ⟨x ⬝ₘ i, appM_mem hx hi⟩ :=
        ElemM.ext hadd
      linear_combination h1
    have hdv : d = (vSubM F dim x y ⬝ₘ i) :=
      congrArg ElemM.val (hd_eq.trans (vSubM_app F hx hy hi).symm)
    rw [hstep, vProdFnM_app F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy) hi, ← hdv]
  exact isSumSeqM_unique F hdim hf hsum dim (mem_succOrdM.mpr (Or.inl rfl))

theorem sqDistEqM_iff_sqDistM (F : CompleteOrderedFieldM N) {dim x y u v : N} (hdim :
  dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R)
    (hu : IsFuncM u dim F.R) (hv : IsFuncM v dim F.R) :
    SqDistEqM F dim x y u v ↔ sqDistM F dim x y = sqDistM F dim u v := by
  constructor
  · rintro ⟨s₁, s₂, r, _, hs₁, hs₂, h1, h2⟩
    rw [← sqDistSeq_val_eq F hdim hx hy hs₁, ← sqDistSeq_val_eq F hdim hu hv hs₂, h1, h2]
  · intro heq
    obtain ⟨s₁, hs₁, h1⟩ := sqDistSeq_of_sqDistM F hdim hx hy
    obtain ⟨s₂, hs₂, h2⟩ := sqDistSeq_of_sqDistM F hdim hu hv
    exact ⟨s₁, s₂, sqDistM F dim x y, sqDistM_mem F hdim hx hy, hs₁, hs₂, h1, h2.trans heq.symm⟩

/-- Inner product identities (`dotElem`). -/
lemma dotElem_comm (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    dotElem F hdim x y hx hy = dotElem F hdim y x hy hx := by
  apply ElemM.ext
  exact sumM_congr F hdim (vProdFnM_isFunc F hx hy) (vProdFnM_isFunc F hy hx) fun i hi => by
    rw [vProdFnM_app F hx hy hi, vProdFnM_app F hy hx hi]
    exact F.mul_comm _ (appM_mem hx hi) _ (appM_mem hy hi)

lemma dotElem_add_left (F : CompleteOrderedFieldM N) {dim x y z : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hz : IsFuncM z dim F.R) :
    dotElem F hdim (vAddM F dim x y) z (vAddM_isFunc F hx hy) hz =
      dotElem F hdim x z hx hz + dotElem F hdim y z hy hz := by
  exact sumM_add F hdim (vProdFnM_isFunc F hx hz) (vProdFnM_isFunc F hy hz)
    (vProdFnM_isFunc F (vAddM_isFunc F hx hy) hz) fun i hi => by
    rw [vProdFnM_app F (vAddM_isFunc F hx hy) hz hi, vAddM_app F hx hy hi,
      vProdFnM_app F hx hz hi, vProdFnM_app F hy hz hi]
    let xi : ElemM F := ⟨x ⬝ₘ i, appM_mem hx hi⟩
    let yi : ElemM F := ⟨y ⬝ₘ i, appM_mem hy hi⟩
    let zi : ElemM F := ⟨z ⬝ₘ i, appM_mem hz hi⟩
    exact congrArg ElemM.val (show (xi + yi) * zi = xi * zi + yi * zi by ring)

lemma dotElem_scale_left (F : CompleteOrderedFieldM N) (c : ElemM F) {dim x y : N}
    (hdim : dim ∈ₘ omegaM N) (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    dotElem F hdim (vScaleM F dim c.val x) y (vScaleM_isFunc F c.mem hx) hy =
      c * dotElem F hdim x y hx hy := by
  exact sumM_scale F c hdim (vProdFnM_isFunc F hx hy)
    (vProdFnM_isFunc F (vScaleM_isFunc F c.mem hx) hy) fun i hi => by
    rw [vProdFnM_app F (vScaleM_isFunc F c.mem hx) hy hi, vScaleM_app F c.mem hx hi,
      vProdFnM_app F hx hy hi]
    let xi : ElemM F := ⟨x ⬝ₘ i, appM_mem hx hi⟩
    let yi : ElemM F := ⟨y ⬝ₘ i, appM_mem hy hi⟩
    exact congrArg ElemM.val (show (c * xi) * yi = c * (xi * yi) by ring)

lemma dotElem_sub_left (F : CompleteOrderedFieldM N) {dim x y z : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hz : IsFuncM z dim F.R) :
    dotElem F hdim (vSubM F dim x y) z (vSubM_isFunc F hx hy) hz =
      dotElem F hdim x z hx hz - dotElem F hdim y z hy hz := by
  dsimp only [vSubM]
  rw [dotElem_add_left F hdim hx (vScaleM_isFunc F (-(1 : ElemM F)).mem hy) hz,
      dotElem_scale_left F (-(1 : ElemM F)) hdim hy hz]
  ring

lemma dotElem_self_nonneg (F : CompleteOrderedFieldM N) {dim x : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) : (0 : ElemM F) ≤ dotElem F hdim x x hx hx :=
  sumM_nonneg F hdim (vProdFnM_isFunc F hx hx) fun i hi => by
    rw [vProdFnM_app F hx hx hi]
    exact mul_self_nonneg (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F)

lemma dotElem_self_eq_zero_iff (F : CompleteOrderedFieldM N) {dim x : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) :
    dotElem F hdim x x hx hx = 0 ↔ x = vZeroM F dim := by
  have h1 : dotM F dim x x = F.zero ↔ ∀ i : N, i ∈ₘ dim → (vProdFnM F dim x x ⬝ₘ i) = F.zero :=
    sumM_eq_zero_iff F hdim (vProdFnM_isFunc F hx hx) fun i hi => by
      rw [vProdFnM_app F hx hx hi]
      exact mul_self_nonneg (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F)
  constructor
  · intro h0
    have hall := h1.mp (congrArg ElemM.val h0)
    refine funcM_ext hx (vZeroM_isFunc F dim) fun i hi => ?_
    have hi0 := hall i hi
    rw [vProdFnM_app F hx hx hi] at hi0
    have hmul0 : (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F) * ⟨x ⬝ₘ i, appM_mem hx hi⟩ = 0 :=
      ElemM.ext hi0
    have hxi0 : (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F) = 0 := mul_self_eq_zero.mp hmul0
    rw [vZeroM_app F hi]; exact congrArg ElemM.val hxi0
  · intro hxeq
    apply ElemM.ext
    refine h1.mpr fun i hi => ?_
    rw [vProdFnM_app F hx hx hi, hxeq, vZeroM_app F hi]
    exact congrArg ElemM.val (show (0 : ElemM F) * 0 = 0 by ring)

lemma dotElem_eVec (F : CompleteOrderedFieldM N) {dim x t : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (ht : t ∈ₘ dim) :
    dotElem F hdim x (eVecM F dim t) hx (eVecM_isFunc F dim t) = ⟨x ⬝ₘ t, appM_mem hx ht⟩ := by
  apply ElemM.ext
  have hsing := sumM_single F hdim (vProdFnM_isFunc F hx (eVecM_isFunc F dim t)) ht fun i hi hne
    => by
    rw [vProdFnM_app F hx (eVecM_isFunc F dim t) hi, eVecM_app_ne F hi hne]
    exact congrArg ElemM.val (show (⟨x ⬝ₘ i, appM_mem hx hi⟩ : ElemM F) * 0 = 0 by ring)
  change sumM F dim (vProdFnM F dim x (eVecM F dim t)) = (x ⬝ₘ t)
  rw [hsing, vProdFnM_app F hx (eVecM_isFunc F dim t) ht, eVecM_app_eq F ht]
  exact congrArg ElemM.val (show (⟨x ⬝ₘ t, appM_mem hx ht⟩ : ElemM F) * 1 = ⟨x ⬝ₘ t,
    appM_mem hx ht⟩ by ring)

lemma sqDistElem_nonneg (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) : (0 : ElemM F) ≤ sqDistElem F hdim x y hx
      hy :=
  dotElem_self_nonneg F hdim (vSubM_isFunc F hx hy)

lemma sqDistElem_eq_zero_iff (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    sqDistElem F hdim x y hx hy = 0 ↔ x = y := by
  have heq : sqDistElem F hdim x y hx hy =
      dotElem F hdim (vSubM F dim x y) (vSubM F dim x y) (vSubM_isFunc F hx hy) (vSubM_isFunc F hx
        hy) := rfl
  rw [heq, dotElem_self_eq_zero_iff]
  constructor
  · intro h0
    refine funcM_ext hx hy fun i hi => ?_
    have hsub := vSubM_app F hx hy hi
    have hz : (⟨vSubM F dim x y ⬝ₘ i, appM_mem (vSubM_isFunc F hx hy) hi⟩ : ElemM F) = 0 :=
      ElemM.ext (by change (vSubM F dim x y ⬝ₘ i) = F.zero; rw [h0, vZeroM_app F hi])
    exact congrArg ElemM.val (sub_eq_zero.mp (hsub.symm.trans hz))
  · rintro rfl
    refine funcM_ext (vSubM_isFunc F hx hx) (vZeroM_isFunc F dim) fun i hi => ?_
    rw [vZeroM_app F hi]
    have hsub := vSubM_app F hx hx hi
    rw [sub_self] at hsub
    exact congrArg ElemM.val hsub

lemma sqDistElem_comm (F : CompleteOrderedFieldM N) {dim x y : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    sqDistElem F hdim x y hx hy = sqDistElem F hdim y x hy hx := by
  apply ElemM.ext
  exact sumM_congr F hdim (vProdFnM_isFunc F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy))
    (vProdFnM_isFunc F (vSubM_isFunc F hy hx) (vSubM_isFunc F hy hx)) fun i hi => by
    rw [vProdFnM_app F (vSubM_isFunc F hx hy) (vSubM_isFunc F hx hy) hi,
        vProdFnM_app F (vSubM_isFunc F hy hx) (vSubM_isFunc F hy hx) hi]
    have h1 := vSubM_app F hx hy hi
    have h2 := vSubM_app F hy hx hi
    have hsq : (⟨vSubM F dim x y ⬝ₘ i, appM_mem (vSubM_isFunc F hx hy) hi⟩ : ElemM F) *
        ⟨vSubM F dim x y ⬝ₘ i, appM_mem (vSubM_isFunc F hx hy) hi⟩ =
      ⟨vSubM F dim y x ⬝ₘ i, appM_mem (vSubM_isFunc F hy hx) hi⟩ *
        ⟨vSubM F dim y x ⬝ₘ i, appM_mem (vSubM_isFunc F hy hx) hi⟩ := by
      rw [h1, h2]; ring
    exact congrArg ElemM.val hsq

/-- Cauchy–Schwarz inequality in `funsM dim F.R`. -/
lemma cauchy_schwarzM (F : CompleteOrderedFieldM N) {dim u v : N} (hdim : dim ∈ₘ omegaM N)
    (hu : IsFuncM u dim F.R) (hv : IsFuncM v dim F.R) :
    dotElem F hdim u v hu hv * dotElem F hdim u v hu hv ≤
      dotElem F hdim u u hu hu * dotElem F hdim v v hv hv := by
  set a := dotElem F hdim u u hu hu
  set b := dotElem F hdim u v hu hv
  set c := dotElem F hdim v v hv hv
  by_cases hc0 : c = 0
  · have hv0 : v = vZeroM F dim := (dotElem_self_eq_zero_iff F hdim hv).mp hc0
    have hb0 : b = 0 := by
      dsimp only [b]
      have h0 : vScaleM F dim (0 : ElemM F).val u = vZeroM F dim :=
        funcM_ext (vScaleM_isFunc F F.zero_mem hu) (vZeroM_isFunc F dim) fun i hi => by
          rw [vScaleM_app F (0 : ElemM F).mem hu hi, vZeroM_app F hi]
          exact congrArg ElemM.val (show (0 : ElemM F) * ⟨u ⬝ₘ i, appM_mem hu hi⟩ = 0 by ring)
      have h1 : dotElem F hdim v u hv hu = 0 := by
        have hv_eq : v = vScaleM F dim (0 : ElemM F).val u := hv0.trans h0.symm
        calc dotElem F hdim v u hv hu
            = dotElem F hdim (vScaleM F dim (0 : ElemM F).val u) u (vScaleM_isFunc F F.zero_mem
              hu) hu := by
                apply ElemM.ext; simp only [dotElem, hv_eq]
          _ = 0 * dotElem F hdim u u hu hu := dotElem_scale_left F 0 hdim hu hu
          _ = 0 := by ring
      rw [dotElem_comm]; exact h1
    rw [hb0, hc0]; simp
  · have hc_pos : (0 : ElemM F) < c :=
      lt_of_le_of_ne (dotElem_self_nonneg F hdim hv) (Ne.symm hc0)
    -- `0 ≤ dot (c•u - b•v) (c•u - b•v) = c * (a * c - b * b)`!
    let w := vSubM F dim (vScaleM F dim c.val u) (vScaleM F dim b.val v)
    have hcu := vScaleM_isFunc F c.mem hu
    have hbv := vScaleM_isFunc F b.mem hv
    have hw := vSubM_isFunc F hcu hbv
    have hnn : (0 : ElemM F) ≤ dotElem F hdim w w hw hw := dotElem_self_nonneg F hdim hw
    have hexp : dotElem F hdim w w hw hw = c * (a * c - b * b) := by
      dsimp only [w]
      rw [dotElem_sub_left F hdim hcu hbv hw, dotElem_comm F hdim hcu hw, dotElem_comm F hdim hbv
        hw,
          dotElem_sub_left F hdim hcu hbv hcu, dotElem_sub_left F hdim hcu hbv hbv,
          dotElem_scale_left F c hdim hu hcu, dotElem_scale_left F b hdim hv hcu,
          dotElem_scale_left F c hdim hu hbv, dotElem_scale_left F b hdim hv hbv,
          dotElem_comm F hdim hu hcu, dotElem_comm F hdim hv hcu,
          dotElem_comm F hdim hu hbv, dotElem_comm F hdim hv hbv,
          dotElem_scale_left F c hdim hu hu, dotElem_scale_left F c hdim hu hv,
          dotElem_scale_left F b hdim hv hu, dotElem_scale_left F b hdim hv hv]
      have hba : dotElem F hdim v u hv hu = b := dotElem_comm F hdim hv hu
      rw [hba]; dsimp only [a, b, c]; ring
    rw [hexp] at hnn
    have hsub : (0 : ElemM F) ≤ a * c - b * b := nonneg_of_mul_nonneg_right hnn hc_pos
    linarith

/-- Triangle inequality for Euclidean distance `sqrtM (sqDistElem x z) ≤ sqrtM (sqDistElem x y)
  + sqrtM (sqDistElem y z)`. -/
lemma triangle_ineqM (F : CompleteOrderedFieldM N) {dim x y z : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hz : IsFuncM z dim F.R) :
    ElemM.sqrtM (sqDistElem F hdim x z hx hz) ≤
      ElemM.sqrtM (sqDistElem F hdim x y hx hy) + ElemM.sqrtM (sqDistElem F hdim y z hy hz) := by
  let u := vSubM F dim x y; have hu := vSubM_isFunc F hx hy
  let v := vSubM F dim y z; have hv := vSubM_isFunc F hy hz
  have huv_eq : vSubM F dim x z = vAddM F dim u v :=
    funcM_ext (vSubM_isFunc F hx hz) (vAddM_isFunc F hu hv) fun i hi => by
      rw [vAddM_app F hu hv hi]
      have h1 := vSubM_app F hx hz hi
      have h2 := vSubM_app F hx hy hi
      have h3 := vSubM_app F hy hz hi
      have h4 : (⟨vSubM F dim x z ⬝ₘ i, appM_mem (vSubM_isFunc F hx hz) hi⟩ : ElemM F) =
          ⟨u ⬝ₘ i, appM_mem hu hi⟩ + ⟨v ⬝ₘ i, appM_mem hv hi⟩ := by
        rw [h1, h2, h3]; ring
      exact congrArg ElemM.val h4
  have hsq_xz : sqDistElem F hdim x z hx hz =
      dotElem F hdim u u hu hu + 2 * dotElem F hdim u v hu hv + dotElem F hdim v v hv hv := by
    have h1 : sqDistElem F hdim x z hx hz = dotElem F hdim (vAddM F dim u v) (vAddM F dim u v)
        (vAddM_isFunc F hu hv) (vAddM_isFunc F hu hv) := by
      apply ElemM.ext; dsimp only [sqDistElem, sqDistM, dotElem, dotM]; rw [huv_eq]
    rw [h1, dotElem_add_left F hdim hu hv (vAddM_isFunc F hu hv),
        dotElem_comm F hdim hu (vAddM_isFunc F hu hv), dotElem_comm F hdim hv (vAddM_isFunc F hu
          hv),
        dotElem_add_left F hdim hu hv hu, dotElem_add_left F hdim hu hv hv,
        dotElem_comm F hdim hv hu]
    ring
  set A := ElemM.sqrtM (sqDistElem F hdim x y hx hy)
  set B := ElemM.sqrtM (sqDistElem F hdim y z hy hz)
  set C := ElemM.sqrtM (sqDistElem F hdim x z hx hz)
  have hA : 0 ≤ A := ElemM.sqrtM_nonneg _
  have hB : 0 ≤ B := ElemM.sqrtM_nonneg _
  have hC : 0 ≤ C := ElemM.sqrtM_nonneg _
  have hA2 : A * A = dotElem F hdim u u hu hu := ElemM.mul_self_sqrtM (sqDistElem_nonneg F hdim hx
    hy)
  have hB2 : B * B = dotElem F hdim v v hv hv := ElemM.mul_self_sqrtM (sqDistElem_nonneg F hdim hy
    hz)
  have hC2 : C * C = sqDistElem F hdim x z hx hz := ElemM.mul_self_sqrtM (sqDistElem_nonneg F hdim
    hx hz)
  have hcs := cauchy_schwarzM F hdim hu hv
  have hdot_le : dotElem F hdim u v hu hv ≤ A * B := by
    by_contra hlt; push Not at hlt
    have hAB_nn : 0 ≤ A * B := mul_nonneg hA hB
    have hsq_lt : (A * B) * (A * B) < dotElem F hdim u v hu hv * dotElem F hdim u v hu hv :=
      mul_self_lt_mul_self hAB_nn hlt
    have hAB2 : (A * B) * (A * B) = dotElem F hdim u u hu hu * dotElem F hdim v v hv hv := by
      rw [← hA2, ← hB2]; ring
    linarith
  have hC2_le : C * C ≤ (A + B) * (A + B) := by
    rw [hC2, hsq_xz, ← hA2, ← hB2]; nlinarith
  by_contra hgt; push Not at hgt
  have hlt2 : (A + B) * (A + B) < C * C := mul_self_lt_mul_self (add_nonneg hA hB) hgt
  linarith

/-- Definability of `vAddM F dim` as a 2-argument function on `N`. -/
lemma defFn2_vAddM (F : CompleteOrderedFieldM N) (dim : N) : DefFn2 N (vAddM F dim) := by
  have hmem : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.add ⬝ₘ opairM (zs 0 ⬝ₘ i)
        (zs 1 ⬝ₘ i))) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have h8 : Definable N (k := 8) (fun ys =>
        ys 4 ∈ₘ dim ∧ (ys 0 ⬝ₘ ys 4) = ys 5 ∧ (ys 1 ⬝ₘ ys 4) = ys 6 ∧
        (F.add ⬝ₘ opairM (ys 5) (ys 6)) = ys 7 ∧ opairM (ys 4) (ys 7) = ys 3) :=
      (Definable.reindex (g := (![4] : Fin 1 → Fin 8)) (Def1.mem_const dim)).and
        ((Definable.reindex (g := (![0, 4, 5] : Fin 3 → Fin 8)) defFn2_appM).and
          ((Definable.reindex (g := (![1, 4, 6] : Fin 3 → Fin 8)) defFn2_appM).and
            ((Definable.reindex (g := (![5, 6, 7] : Fin 3 → Fin 8)) (ElemM.defFn2_addF F)).and
              (Definable.reindex (g := (![4, 7, 3] : Fin 3 → Fin 8)) defFn2_opairM))))
    have hR : Definable N (k := 4) (fun zs =>
        ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.add ⬝ₘ opairM (zs 0 ⬝ₘ i) (zs 1 ⬝ₘ i))) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨i, a, b, s, hi, ha, hb, hs, hop⟩
          change (xs 0 ⬝ₘ i) = a at ha; change (xs 1 ⬝ₘ i) = b at hb
          change (F.add ⬝ₘ opairM a b) = s at hs; change opairM i s = xs 3 at hop
          subst ha; subst hb; subst hs; exact ⟨i, hi, hop.symm⟩
        · rintro ⟨i, hi, hop⟩; exact ⟨i, _, _, _, hi, rfl, rfl, rfl, hop.symm⟩
    exact hL.iff hR
  exact (Definable.all hmem).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro p; unfold vAddM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => (h p).mpr ⟨i, hi, he.symm⟩, fun hp => by
        rcases (h p).mp hp with ⟨i, hi, he⟩; exact ⟨i, hi, he.symm⟩⟩
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ i, i ∈ₘ dim ∧ p = opairM i (F.add ⬝ₘ opairM (xs 0 ⬝ₘ i) (xs 1 ⬝ₘ i))
      rw [← h]; unfold vAddM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

/-- Definability of `vScaleM F dim` as a 2-argument function on `N`. -/
lemma defFn2_vScaleM (F : CompleteOrderedFieldM N) (dim : N) : DefFn2 N (vScaleM F dim) := by
  have hmem : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.mul ⬝ₘ opairM (zs 0) (zs 1 ⬝ₘ i))) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have h7 : Definable N (k := 7) (fun ys =>
        ys 4 ∈ₘ dim ∧ (ys 1 ⬝ₘ ys 4) = ys 5 ∧
        (F.mul ⬝ₘ opairM (ys 0) (ys 5)) = ys 6 ∧ opairM (ys 4) (ys 6) = ys 3) :=
      (Definable.reindex (g := (![4] : Fin 1 → Fin 7)) (Def1.mem_const dim)).and
        ((Definable.reindex (g := (![1, 4, 5] : Fin 3 → Fin 7)) defFn2_appM).and
          ((Definable.reindex (g := (![0, 5, 6] : Fin 3 → Fin 7)) (ElemM.defFn2_mulF F)).and
            (Definable.reindex (g := (![4, 6, 3] : Fin 3 → Fin 7)) defFn2_opairM)))
    have hR : Definable N (k := 4) (fun zs =>
        ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.mul ⬝ₘ opairM (zs 0) (zs 1 ⬝ₘ i))) :=
      (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨i, b, s, hi, hb, hs, hop⟩
          change (xs 1 ⬝ₘ i) = b at hb; change (F.mul ⬝ₘ opairM (xs 0) b) = s at hs
          change opairM i s = xs 3 at hop
          subst hb; subst hs; exact ⟨i, hi, hop.symm⟩
        · rintro ⟨i, hi, hop⟩; exact ⟨i, _, _, hi, rfl, rfl, hop.symm⟩
    exact hL.iff hR
  exact (Definable.all hmem).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro p; unfold vScaleM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => (h p).mpr ⟨i, hi, he.symm⟩, fun hp => by
        rcases (h p).mp hp with ⟨i, hi, he⟩; exact ⟨i, hi, he.symm⟩⟩
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ i, i ∈ₘ dim ∧ p = opairM i (F.mul ⬝ₘ opairM (xs 0) (xs 1 ⬝ₘ i))
      rw [← h]; unfold vScaleM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

lemma defFn2_vSubM (F : CompleteOrderedFieldM N) (dim : N) : DefFn2 N (vSubM F dim) := by
  have h4 : Definable N (k := 4) (fun zs =>
      vScaleM F dim (-(1 : ElemM F)).val (zs 1) = zs 3 ∧ vAddM F dim (zs 0) (zs 3) = zs 2) :=
    (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4))
        (DefFn2.fix_left (defFn2_vScaleM F dim) (-(1 : ElemM F)).val)).and
      (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) (defFn2_vAddM F dim))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨s, h1, h2⟩; change vScaleM F dim (-(1 : ElemM F)).val (xs 1) = s at h1
      subst h1; exact h2
    · intro h; exact ⟨_, rfl, h⟩

lemma defFn2_vProdFnM (F : CompleteOrderedFieldM N) (dim : N) : DefFn2 N (vProdFnM F dim) := by
  have hmem : Definable N (k := 4) (fun zs =>
      zs 3 ∈ₘ zs 2 ↔ ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.mul ⬝ₘ opairM (zs 0 ⬝ₘ i)
        (zs 1 ⬝ₘ i))) := by
    have hL : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 2) :=
      Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem
    have h8 : Definable N (k := 8) (fun ys =>
        ys 4 ∈ₘ dim ∧ (ys 0 ⬝ₘ ys 4) = ys 5 ∧ (ys 1 ⬝ₘ ys 4) = ys 6 ∧
        (F.mul ⬝ₘ opairM (ys 5) (ys 6)) = ys 7 ∧ opairM (ys 4) (ys 7) = ys 3) :=
      (Definable.reindex (g := (![4] : Fin 1 → Fin 8)) (Def1.mem_const dim)).and
        ((Definable.reindex (g := (![0, 4, 5] : Fin 3 → Fin 8)) defFn2_appM).and
          ((Definable.reindex (g := (![1, 4, 6] : Fin 3 → Fin 8)) defFn2_appM).and
            ((Definable.reindex (g := (![5, 6, 7] : Fin 3 → Fin 8)) (ElemM.defFn2_mulF F)).and
              (Definable.reindex (g := (![4, 7, 3] : Fin 3 → Fin 8)) defFn2_opairM))))
    have hR : Definable N (k := 4) (fun zs =>
        ∃ i : N, i ∈ₘ dim ∧ zs 3 = opairM i (F.mul ⬝ₘ opairM (zs 0 ⬝ₘ i) (zs 1 ⬝ₘ i))) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex h8)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨i, a, b, s, hi, ha, hb, hs, hop⟩
          change (xs 0 ⬝ₘ i) = a at ha; change (xs 1 ⬝ₘ i) = b at hb
          change (F.mul ⬝ₘ opairM a b) = s at hs; change opairM i s = xs 3 at hop
          subst ha; subst hb; subst hs; exact ⟨i, hi, hop.symm⟩
        · rintro ⟨i, hi, hop⟩; exact ⟨i, _, _, _, hi, rfl, rfl, rfl, hop.symm⟩
    exact hL.iff hR
  exact (Definable.all hmem).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro p; unfold vProdFnM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => (h p).mpr ⟨i, hi, he.symm⟩, fun hp => by
        rcases (h p).mp hp with ⟨i, hi, he⟩; exact ⟨i, hi, he.symm⟩⟩
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ i, i ∈ₘ dim ∧ p = opairM i (F.mul ⬝ₘ opairM (xs 0 ⬝ₘ i) (xs 1 ⬝ₘ i))
      rw [← h]; unfold vProdFnM mkFuncM; rw [mem_imageM]
      exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

lemma def3_dotM_on (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def3 N (fun x y s => x ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ dotM F dim x y = s) := by
  have hsum_dim : Def2 N (fun f s => dim ∈ₘ omegaM N ∧ IsFuncM f dim F.R ∧ sumM F dim f = s) :=
    Def2.of_def3_third dim
      (show Def3 N (fun f s k => k ∈ₘ omegaM N ∧ IsFuncM f k F.R ∧ sumM F k f = s) from
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) (def3_sumM_on F)).iff_of_equiv
          fun _ => by simp)
  have h4 : Definable N (k := 4) (fun zs =>
      zs 0 ∈ₘ funsM dim F.R ∧ zs 1 ∈ₘ funsM dim F.R ∧
      vProdFnM F dim (zs 0) (zs 1) = zs 3 ∧
      (dim ∈ₘ omegaM N ∧ IsFuncM (zs 3) dim F.R ∧ sumM F dim (zs 3) = zs 2)) :=
    (Definable.reindex (g := (![0] : Fin 1 → Fin 4)) (Def1.mem_const (funsM dim F.R))).and
      ((Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const (funsM dim F.R))).and
        ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) (defFn2_vProdFnM F dim)).and
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hsum_dim)))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨p, hx, hy, hp, _, _, hs⟩; change vProdFnM F dim (xs 0) (xs 1) = p at hp; subst hp;
      exact ⟨hx, hy, hs⟩
    · rintro ⟨hx, hy, hs⟩
      exact ⟨vProdFnM F dim (xs 0) (xs 1), hx, hy, rfl, hdim, vProdFnM_isFunc F (mem_funsM.mp hx)
        (mem_funsM.mp hy), hs⟩

/-- Step function for finite vector linear combinations `⟨j, acc⟩ ↦ ⟨succ j, acc + c(j) • v(j)⟩`. -/
noncomputable def linCombStepM (F : CompleteOrderedFieldM N) (dim c v st : N) : N :=
  opairM (succOrdM (fstM st)) (vAddM F dim (sndM st) (vScaleM F dim (c ⬝ₘ fstM st) (v ⬝ₘ fstM st)))

lemma defFn1_linCombStepM (F : CompleteOrderedFieldM N) (dim c v : N) :
    DefFn1 N (linCombStepM F dim c v) := by
  have h8 : Definable N (k := 8) (fun zs =>
      fstM (zs 0) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ (c ⬝ₘ zs 2) = zs 4 ∧ (v ⬝ₘ zs 2) = zs 5 ∧
      vScaleM F dim (zs 4) (zs 5) = zs 6 ∧ vAddM F dim (zs 3) (zs 6) = zs 7 ∧
      opairM (succOrdM (zs 2)) (zs 7) = zs 1) := by
    have c1 : Definable N (k := 8) (fun zs => fstM (zs 0) = zs 2) :=
      Definable.reindex (g := (![0, 2] : Fin 2 → Fin 8)) defFn1_fstM
    have c2 : Definable N (k := 8) (fun zs => sndM (zs 0) = zs 3) :=
      Definable.reindex (g := (![0, 3] : Fin 2 → Fin 8)) defFn1_sndM
    have c3 : Definable N (k := 8) (fun zs => (c ⬝ₘ zs 2) = zs 4) :=
      Definable.reindex (g := (![2, 4] : Fin 2 → Fin 8)) (DefFn2.fix_left defFn2_appM c)
    have c4 : Definable N (k := 8) (fun zs => (v ⬝ₘ zs 2) = zs 5) :=
      Definable.reindex (g := (![2, 5] : Fin 2 → Fin 8)) (DefFn2.fix_left defFn2_appM v)
    have c5 : Definable N (k := 8) (fun zs => vScaleM F dim (zs 4) (zs 5) = zs 6) :=
      Definable.reindex (g := (![4, 5, 6] : Fin 3 → Fin 8)) (defFn2_vScaleM F dim)
    have c6 : Definable N (k := 8) (fun zs => vAddM F dim (zs 3) (zs 6) = zs 7) :=
      Definable.reindex (g := (![3, 6, 7] : Fin 3 → Fin 8)) (defFn2_vAddM F dim)
    have c7 : Definable N (k := 8) (fun zs => opairM (succOrdM (zs 2)) (zs 7) = zs 1) :=
      (Definable.ex ((Definable.reindex (g := (![2, 8] : Fin 2 → Fin 9)) defFn1_succOrdM).and
        (Definable.reindex (g := (![8, 7, 1] : Fin 3 → Fin 9)) defFn2_opairM))).iff_of_equiv
          fun xs => by
        constructor
        · rintro ⟨s, hs, hop⟩; change succOrdM (xs 2) = s at hs; subst hs; exact hop
        · intro h; exact ⟨succOrdM (xs 2), rfl, h⟩
    exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7)))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    h8)))))).iff_of_equiv
    fun xs => by
      constructor
      · rintro ⟨j, a, cj, vj, sc, ad, h1, h2, h3, h4, h5, h6, h7⟩
        change fstM (xs 0) = j at h1; change sndM (xs 0) = a at h2
        change (c ⬝ₘ j) = cj at h3; change (v ⬝ₘ j) = vj at h4
        change vScaleM F dim cj vj = sc at h5; change vAddM F dim a sc = ad at h6
        change opairM (succOrdM j) ad = xs 1 at h7
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; exact h7
      · intro h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

/-- The internal sequence of partial linear combinations of the basis vectors. -/
noncomputable def linCombSeqM (F : CompleteOrderedFieldM N) (dim c v : N) : N :=
  Classical.choose (omega_rec (opairM (emptyM N) (vZeroM F dim)) (defFn1_linCombStepM F dim c v))

lemma linCombSeqM_spec (F : CompleteOrderedFieldM N) (dim c v : N) :
    IsFuncM (linCombSeqM F dim c v) (omegaM N) (ranM (linCombSeqM F dim c v)) ∧
    (linCombSeqM F dim c v ⬝ₘ emptyM N) = opairM (emptyM N) (vZeroM F dim) ∧
    ∀ k : N, k ∈ₘ omegaM N → (linCombSeqM F dim c v ⬝ₘ succOrdM k) =
      linCombStepM F dim c v (linCombSeqM F dim c v ⬝ₘ k) :=
  Classical.choose_spec (omega_rec (opairM (emptyM N) (vZeroM F dim)) (defFn1_linCombStepM F dim c
    v))

/-- Finite linear combination `∑_{j < k} c(j) • v(j)` in `funsM dim F.R`. -/
noncomputable def linCombM (F : CompleteOrderedFieldM N) (dim k c v : N) : N :=
  sndM (linCombSeqM F dim c v ⬝ₘ k)

lemma linCombSeqM_fst (F : CompleteOrderedFieldM N) (dim c v : N) {k : N} (hk : k ∈ₘ omegaM N) :
    fstM (linCombSeqM F dim c v ⬝ₘ k) = k := by
  have hP : Def1 N (fun k => fstM (linCombSeqM F dim c v ⬝ₘ k) = k) :=
    (Def1.ex_of_def2 (((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c v)).comp defFn1_fstM).and
      Def2.eq))
      |>.iff_of_equiv fun k => ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨k, h, rfl⟩⟩
  refine omegaM_ind hP (by rw [(linCombSeqM_spec F dim c v).2.1, fstM_opairM])
    (fun m hm ih => by rw [(linCombSeqM_spec F dim c v).2.2 m hm]; unfold linCombStepM; rw
      [fstM_opairM, ih]) k hk

lemma linCombM_zero (F : CompleteOrderedFieldM N) (dim c v : N) :
    linCombM F dim (emptyM N) c v = vZeroM F dim := by
  unfold linCombM; rw [(linCombSeqM_spec F dim c v).2.1, sndM_opairM]

lemma linCombM_succ (F : CompleteOrderedFieldM N) (dim c v : N) {k : N} (hk : k ∈ₘ omegaM N) :
    linCombM F dim (succOrdM k) c v = vAddM F dim (linCombM F dim k c v) (vScaleM F dim (c ⬝ₘ k)
      (v ⬝ₘ k)) := by
  unfold linCombM; rw [(linCombSeqM_spec F dim c v).2.2 k hk]; unfold linCombStepM
  rw [sndM_opairM, linCombSeqM_fst F dim c v hk]

lemma linCombM_isFunc (F : CompleteOrderedFieldM N) {dim m c v : N}
    (_hm : m ∈ₘ omegaM N) (hc : IsFuncM c m F.R) (hv : IsFuncM v m (funsM dim F.R)) :
    ∀ k : N, k ⊆ₘ m → k ∈ₘ omegaM N → IsFuncM (linCombM F dim k c v) dim F.R := by
  have hP : Def1 N (fun k => k ⊆ₘ m → linCombM F dim k c v ∈ₘ funsM dim F.R) :=
    (Def1.of_def2_right m def2_subM).imp
      ((Def1.mem_const (funsM dim F.R)).comp_fn
        ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c v)).comp defFn1_sndM))
  intro k hkm hk
  refine mem_funsM.mp (omegaM_ind hP (fun _ => by rw [linCombM_zero]; exact vZeroM_mem F dim)
    (fun i hi ih hsi => ?_) k hk hkm)
  have him : i ∈ₘ m := hsi i (mem_succOrdM.mpr (Or.inl rfl))
  have hisub : i ⊆ₘ m := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
  rw [linCombM_succ F dim c v hi]
  exact mem_funsM.mpr (vAddM_isFunc F (mem_funsM.mp (ih hisub))
    (vScaleM_isFunc F (appM_mem hc him) (mem_funsM.mp (appM_mem hv him))))

lemma linCombM_isFunc_self (F : CompleteOrderedFieldM N) {dim k c v : N}
    (hk : k ∈ₘ omegaM N) (hc : IsFuncM c k F.R) (hv : IsFuncM v k (funsM dim F.R)) :
    IsFuncM (linCombM F dim k c v) dim F.R :=
  linCombM_isFunc F hk hc hv k (subM_refl k) hk

/-- Inner product of a linear combination with a vector `w`: `⟨∑ c_j v_j, w⟩ = ∑ c_j ⟨v_j, w⟩`. -/
lemma dotElem_linComb_left (F : CompleteOrderedFieldM N) {dim k c v w f : N}
    (hdim : dim ∈ₘ omegaM N) (hk : k ∈ₘ omegaM N)
    (hc : IsFuncM c k F.R) (hv : IsFuncM v k (funsM dim F.R)) (hw : IsFuncM w dim F.R)
    (hf : IsFuncM f k F.R)
    (hf_eq : ∀ j : N, j ∈ₘ k → (f ⬝ₘ j) = (F.mul ⬝ₘ opairM (c ⬝ₘ j) (dotM F dim (v ⬝ₘ j) w))) :
    dotElem F hdim (linCombM F dim k c v) w (linCombM_isFunc_self F hk hc hv) hw =
      sumElem F hk hf := by
  have hdot_w : Def2 N (fun x s => x ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧ dotM F dim x w = s) :=
    Def2.of_def3_third w
      (show Def3 N (fun x s y => x ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ dotM F dim x y = s) from
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_dotM_on F hdim)).iff_of_equiv
          fun _ => by simp)
  have h4 : Definable N (k := 3) (fun zs =>
      linCombM F dim (zs 0) c v = zs 1 ∧ sumM F (zs 0) f = zs 2 ∧
      (zs 1 ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧ dotM F dim (zs 1) w = zs 2)) :=
    (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 3))
        ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c v)).comp defFn1_sndM)).and
      ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM)).and
        (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) hdot_w))
  have hgood : Def1 N (fun j => linCombM F dim j c v ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧
      dotM F dim (linCombM F dim j c v) w = sumM F j f) :=
    (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨lc, sm, h1, h2, h3⟩; change linCombM F dim (xs 0) c v = lc at h1
        change sumM F (xs 0) f = sm at h2; subst h1; subst h2; exact h3
      · intro h; exact ⟨_, _, rfl, rfl, h⟩
  have hP : Def1 N (fun j => j ⊆ₘ k → linCombM F dim j c v ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧
      dotM F dim (linCombM F dim j c v) w = sumM F j f) :=
    (Def1.of_def2_right k def2_subM).imp hgood
  have hres := omegaM_ind hP (fun _ => by
    refine ⟨by rw [linCombM_zero]; exact vZeroM_mem F dim, mem_funsM.mpr hw, ?_⟩
    rw [linCombM_zero, sumM_zero]
    have h0 : vZeroM F dim = vScaleM F dim (0 : ElemM F).val w :=
      funcM_ext (vZeroM_isFunc F dim) (vScaleM_isFunc F F.zero_mem hw) fun i hi => by
        rw [vZeroM_app F hi, vScaleM_app F (0 : ElemM F).mem hw hi]
        exact (congrArg ElemM.val (show (0 : ElemM F) * ⟨w ⬝ₘ i, appM_mem hw hi⟩ = 0 by ring)).symm
    have hd0 : dotElem F hdim (vZeroM F dim) w (vZeroM_isFunc F dim) hw = 0 := by
      calc dotElem F hdim (vZeroM F dim) w (vZeroM_isFunc F dim) hw
          = dotElem F hdim (vScaleM F dim (0 : ElemM F).val w) w (vScaleM_isFunc F F.zero_mem hw)
            hw := by
              apply ElemM.ext; dsimp only [dotElem]; rw [← h0]
        _ = 0 * dotElem F hdim w w hw hw := dotElem_scale_left F 0 hdim hw hw
        _ = 0 := by ring
    exact congrArg ElemM.val hd0)
    (fun i hi ih hsi => by
      have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
      have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
      have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
      have hlc_i : IsFuncM (linCombM F dim i c v) dim F.R := linCombM_isFunc F hk hc hv i hisub hi
      have hci : (c ⬝ₘ i) ∈ₘ F.R := appM_mem hc hik
      have hvi : IsFuncM (v ⬝ₘ i) dim F.R := mem_funsM.mp (appM_mem hv hik)
      have hlc_si : IsFuncM (linCombM F dim (succOrdM i) c v) dim F.R := by
        rw [linCombM_succ F dim c v hi]; exact vAddM_isFunc F hlc_i (vScaleM_isFunc F hci hvi)
      refine ⟨mem_funsM.mpr hlc_si, mem_funsM.mpr hw, ?_⟩
      rw [linCombM_succ F dim c v hi, sumM_succ_of_mem F hi hdom]
      have hadd := dotElem_add_left F hdim hlc_i (vScaleM_isFunc F hci hvi) hw
      have hsc := dotElem_scale_left F ⟨c ⬝ₘ i, hci⟩ hdim hvi hw
      have h1 : dotM F dim (vAddM F dim (linCombM F dim i c v) (vScaleM F dim (c ⬝ₘ i)
        (v ⬝ₘ i))) w =
          (F.add ⬝ₘ opairM (dotM F dim (linCombM F dim i c v) w)
            (F.mul ⬝ₘ opairM (c ⬝ₘ i) (dotM F dim (v ⬝ₘ i) w))) := by
        have := congrArg ElemM.val (hadd.trans (by rw [hsc]))
        exact this
      rw [h1, (ih hisub).2.2, hf_eq i hik]) k hk (subM_refl k)
  exact ElemM.ext hres.2.2

/-- Coordinate value of `linCombM`: `linCombM F dim k c v` is `∈ funsM dim K` whenever `c : k → K`
and `v : k → funsM dim K` for a subset `K ⊆ F.R` closed under `0, +, *`. -/
lemma linCombM_mem_sub (F : CompleteOrderedFieldM N) {dim K k c v : N}
    (hk : k ∈ₘ omegaM N) (hKR : K ⊆ₘ F.R)
    (h0 : F.zero ∈ₘ K)
    (hadd : ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.add ⬝ₘ opairM a b) ∈ₘ K)
    (hmul : ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.mul ⬝ₘ opairM a b) ∈ₘ K)
    (hc : IsFuncM c k K) (hv : IsFuncM v k (funsM dim K)) :
    IsFuncM (linCombM F dim k c v) dim K := by
  have hP : Def1 N (fun j => j ⊆ₘ k → linCombM F dim j c v ∈ₘ funsM dim K) :=
    (Def1.of_def2_right k def2_subM).imp
      ((Def1.mem_const (funsM dim K)).comp_fn
        ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c v)).comp defFn1_sndM))
  refine mem_funsM.mp (omegaM_ind hP (fun _ => ?_) (fun i hi ih hsi => ?_) k hk (subM_refl k))
  · rw [linCombM_zero]; exact mem_funsM.mpr (mkFuncM_isFunc _ fun _ _ => h0)
  · have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    have hlc_i : IsFuncM (linCombM F dim i c v) dim K := mem_funsM.mp (ih hisub)
    have hlc_iR : IsFuncM (linCombM F dim i c v) dim F.R :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hlc_i.1 p hp) with ⟨t, ht, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ht, hKR y hy⟩,
       fun t ht => by rcases hlc_i.2 t ht with ⟨y, hy, h1, h2⟩; exact ⟨y, hKR y hy, h1, h2⟩⟩
    have hci : (c ⬝ₘ i) ∈ₘ K := appM_mem hc hik
    have hvi : IsFuncM (v ⬝ₘ i) dim K := mem_funsM.mp (appM_mem hv hik)
    have hviR : IsFuncM (v ⬝ₘ i) dim F.R :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hvi.1 p hp) with ⟨t, ht, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨ht, hKR y hy⟩,
       fun t ht => by rcases hvi.2 t ht with ⟨y, hy, h1, h2⟩; exact ⟨y, hKR y hy, h1, h2⟩⟩
    rw [linCombM_succ F dim c v hi]
    refine mem_funsM.mpr (mkFuncM_isFunc _ fun t ht => ?_)
    rw [vScaleM_app F (hKR _ hci) hviR ht]
    exact hadd _ _ (appM_mem hlc_i ht) (hmul _ _ hci (appM_mem hvi ht))

/-! ### 3. Internal Euclidean Subfields and Quadratic Independence -/

/-- `IsEuclidSubfieldM F K`: `K ⊆ₘ F.R` is a subfield closed under nonnegative square roots. -/
def IsEuclidSubfieldM (F : CompleteOrderedFieldM N) (K : N) : Prop :=
  K ⊆ₘ F.R ∧
  F.zero ∈ₘ K ∧ F.one ∈ₘ K ∧
  (∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.add ⬝ₘ opairM a b) ∈ₘ K) ∧
  (∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.mul ⬝ₘ opairM a b) ∈ₘ K) ∧
  (∀ a : N, a ∈ₘ K → ∃ b : N, b ∈ₘ K ∧ (F.add ⬝ₘ opairM a b) = F.zero) ∧
  (∀ a : N, a ∈ₘ K → a ≠ F.zero → ∃ b : N, b ∈ₘ K ∧ (F.mul ⬝ₘ opairM a b) = F.one) ∧
  (∀ a : N, a ∈ₘ K → opairM F.zero a ∈ₘ F.le → ∃ s : N, s ∈ₘ K ∧ (F.mul ⬝ₘ opairM s s) = a)

lemma def1_isEuclidSubfieldM (F : CompleteOrderedFieldM N) : Def1 N (IsEuclidSubfieldM F) := by
  have c1 : Def1 N (fun K => K ⊆ₘ F.R) := Def1.of_def2_right F.R def2_subM
  have c2 : Def1 N (fun K => F.zero ∈ₘ K) := Def1.const_mem F.zero
  have c3 : Def1 N (fun K => F.one ∈ₘ K) := Def1.const_mem F.one
  have c4 : Def1 N (fun K => ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.add ⬝ₘ opairM a b) ∈ₘ K) := by
    have h4 : Definable N (k := 4) (fun zs => (F.add ⬝ₘ opairM (zs 1) (zs 2)) = zs 3 ∧
      zs 3 ∈ₘ zs 0) :=
      (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) (ElemM.defFn2_addF F)).and
        (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)
    have h3 : Def3 N (fun K a b => a ∈ₘ K → b ∈ₘ K → (F.add ⬝ₘ opairM a b) ∈ₘ K) :=
      (Def3.of_def2_01 Def2.mem.swap).imp ((Def3.of_def2_02 Def2.mem.swap).imp
        ((Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨s, h1, h2⟩ => by
            change (F.add ⬝ₘ opairM (xs 1) (xs 2)) = s at h1
            rwa [h1],
           fun h => ⟨_, rfl, h⟩⟩))
    exact Def1.all_of_def2 (Def2.all_of_def3 h3)
  have c5 : Def1 N (fun K => ∀ a b : N, a ∈ₘ K → b ∈ₘ K → (F.mul ⬝ₘ opairM a b) ∈ₘ K) := by
    have h4 : Definable N (k := 4) (fun zs => (F.mul ⬝ₘ opairM (zs 1) (zs 2)) = zs 3 ∧
      zs 3 ∈ₘ zs 0) :=
      (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) (ElemM.defFn2_mulF F)).and
        (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)
    have h3 : Def3 N (fun K a b => a ∈ₘ K → b ∈ₘ K → (F.mul ⬝ₘ opairM a b) ∈ₘ K) :=
      (Def3.of_def2_01 Def2.mem.swap).imp ((Def3.of_def2_02 Def2.mem.swap).imp
        ((Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨s, h1, h2⟩ => by
            change (F.mul ⬝ₘ opairM (xs 1) (xs 2)) = s at h1
            rwa [h1],
           fun h => ⟨_, rfl, h⟩⟩))
    exact Def1.all_of_def2 (Def2.all_of_def3 h3)
  have c6 : Def1 N (fun K => ∀ a : N, a ∈ₘ K → ∃ b : N, b ∈ₘ K ∧ (F.add ⬝ₘ opairM a b) =
    F.zero) := by
    have h3 : Def3 N (fun K a b => b ∈ₘ K ∧ (F.add ⬝ₘ opairM a b) = F.zero) :=
      (Def3.of_def2_02 Def2.mem.swap).and
        (Def3.of_def2_12 (Def2.of_def3_third F.zero (ElemM.defFn2_addF F)))
    exact Def1.all_of_def2 (Def2.mem.swap.imp (Def2.ex_of_def3 h3))
  have c7 : Def1 N (fun K => ∀ a : N, a ∈ₘ K → a ≠ F.zero → ∃ b : N, b ∈ₘ K ∧ (F.mul ⬝ₘ opairM a
    b) = F.one) := by
    have h3 : Def3 N (fun K a b => b ∈ₘ K ∧ (F.mul ⬝ₘ opairM a b) = F.one) :=
      (Def3.of_def2_02 Def2.mem.swap).and
        (Def3.of_def2_12 (Def2.of_def3_third F.one (ElemM.defFn2_mulF F)))
    exact Def1.all_of_def2 (Def2.mem.swap.imp
      ((Def2.of_def1_right (Def1.eq_const F.zero).not).imp (Def2.ex_of_def3 h3)))
  have c8 : Def1 N (fun K => ∀ a : N, a ∈ₘ K → opairM F.zero a ∈ₘ F.le →
      ∃ s : N, s ∈ₘ K ∧ (F.mul ⬝ₘ opairM s s) = a) := by
    have hmul_sq : Def2 N (fun s a => (F.mul ⬝ₘ opairM s s) = a) :=
      (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (ElemM.defFn2_mulF F)).iff_of_equiv
        fun _ => by simp
    have h3 : Def3 N (fun K a s => s ∈ₘ K ∧ (F.mul ⬝ₘ opairM s s) = a) :=
      (Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 hmul_sq.swap)
    exact Def1.all_of_def2 (Def2.mem.swap.imp
      ((Def2.of_def1_right (Def1.of_def2_left F.zero (ElemM.def2_leF F))).imp (Def2.ex_of_def3 h3)))
  exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8))))))

lemma IsEuclidSubfieldM.neg_mem {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM F K)
    {a : ElemM F} (ha : a.val ∈ₘ K) : (-a).val ∈ₘ K := by
  rcases hK.2.2.2.2.2.1 a.val ha with ⟨b, hb, hab⟩
  have hb' : (⟨b, hK.1 b hb⟩ : ElemM F) = -a := by
    have h0 : a + ⟨b, hK.1 b hb⟩ = 0 := ElemM.ext hab
    linear_combination h0
  rw [← congrArg ElemM.val hb']; exact hb

lemma IsEuclidSubfieldM.sub_mem {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM F K)
    {a b : ElemM F} (ha : a.val ∈ₘ K) (hb : b.val ∈ₘ K) : (a - b).val ∈ₘ K := by
  rw [sub_eq_add_neg]; exact hK.2.2.2.1 _ _ ha (hK.neg_mem hb)

lemma IsEuclidSubfieldM.inv_mem {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM F K)
    {a : ElemM F} (ha : a.val ∈ₘ K) (hne : a ≠ 0) : a⁻¹.val ∈ₘ K := by
  rcases hK.2.2.2.2.2.2.1 a.val ha (fun h => hne (ElemM.ext h)) with ⟨b, hb, hab⟩
  have hb' : (⟨b, hK.1 b hb⟩ : ElemM F) = a⁻¹ := by
    have h1 : a * ⟨b, hK.1 b hb⟩ = 1 := ElemM.ext hab
    have := congrArg (fun x => a⁻¹ * x) h1
    simpa [← mul_assoc, inv_mul_cancel₀ hne] using this
  rw [← congrArg ElemM.val hb']; exact hb

lemma IsEuclidSubfieldM.div_mem {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM F K)
    {a b : ElemM F} (ha : a.val ∈ₘ K) (hb : b.val ∈ₘ K) (hne : b ≠ 0) : (a / b).val ∈ₘ K := by
  rw [div_eq_mul_inv]; exact hK.2.2.2.2.1 _ _ ha (hK.inv_mem hb hne)

lemma IsEuclidSubfieldM.sqrtM_mem {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM F K)
    {a : ElemM F} (ha : a.val ∈ₘ K) (hnn : 0 ≤ a) : (ElemM.sqrtM a).val ∈ₘ K := by
  rcases hK.2.2.2.2.2.2.2 a.val ha hnn with ⟨s, hs, hsq⟩
  let S : ElemM F := ⟨s, hK.1 s hs⟩
  have hsq' : S * S = a := ElemM.ext hsq
  rcases le_total (0 : ElemM F) S with hpos | hneg
  · rw [ElemM.sqrtM_unique hpos hsq']; exact hs
  · have hns : 0 ≤ -S := neg_nonneg.mpr hneg
    have hnsq : (-S) * (-S) = a := by rw [neg_mul_neg]; exact hsq'
    rw [ElemM.sqrtM_unique hns hnsq]; exact hK.neg_mem hs

/-- Every Euclidean subfield contains `ratSetM F`. -/
lemma IsEuclidSubfieldM.ratSetM_sub {F : CompleteOrderedFieldM N} {K : N} (hK : IsEuclidSubfieldM
  F K) :
    ratSetM F ⊆ₘ K := by
  have hnat : ∀ {k : N}, (hk : k ∈ₘ omegaM N) → (natToF F hk).val ∈ₘ K := by
    have hP : Def1 N (fun k => (natEmbedFunc F ⬝ₘ k) ∈ₘ K) :=
      (Def1.mem_const K).comp_fn (DefFn2.fix_left defFn2_appM (natEmbedFunc F))
    intro k hk
    exact omegaM_ind hP
      (by rw [(natEmbedFunc_spec F).2.1]; exact hK.2.1)
      (fun m hm ih => by
        rw [(natEmbedFunc_spec F).2.2 m hm]; exact hK.2.2.2.1 _ _ ih hK.2.2.1) k hk
  intro x hx
  rcases mem_ratSetM.mp hx with ⟨hxR, a, b, c, ha, hb, hc, hcne, hEq⟩
  have haK : (natToF F ha).val ∈ₘ K := hnat ha
  have hbK : (natToF F hb).val ∈ₘ K := hnat hb
  have hcK : (natToF F hc).val ∈ₘ K := hnat hc
  have hcne0 : natToF F hc ≠ 0 := ne_of_gt (natToF_pos_of_ne_zero F hc hcne)
  have hmem := hK.div_mem (hK.sub_mem haK hbK) hcK hcne0
  have hval : ((natToF F ha - natToF F hb) / natToF F hc).val = x := (congrArg ElemM.val hEq).symm
  rwa [hval] at hmem

/-- Every root in `ElemM F` of a nonzero linear or quadratic equation over a Euclidean subfield `K`
already belongs to `K`. -/
lemma IsEuclidSubfieldM.quad_root_mem {F : CompleteOrderedFieldM N} {K : N}
    (hK : IsEuclidSubfieldM F K) {a b c x : ElemM F}
    (ha : a.val ∈ₘ K) (hb : b.val ∈ₘ K) (hc : c.val ∈ₘ K)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h0 : a * (x * x) + b * x + c = 0) : x.val ∈ₘ K := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add] at h0
    by_cases hb0 : b = 0
    · subst hb0
      simp only [zero_mul, zero_add] at h0
      rcases hne with h | h | h
      · exact (h rfl).elim
      · exact (h rfl).elim
      · exact (h h0).elim
    · have hx : x = (-c) / b := by
        field_simp [hb0]; linear_combination h0
      rw [hx]; exact hK.div_mem (hK.neg_mem hc) hb hb0
  · have h2K : ((2 : ElemM F)).val ∈ₘ K := by
      rw [show (2 : ElemM F) = 1 + 1 by ring]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
    have h4K : ((4 : ElemM F)).val ∈ₘ K := by
      rw [show (4 : ElemM F) = 2 * 2 by ring]; exact hK.2.2.2.2.1 _ _ h2K h2K
    have hdisc_eq : (2 * a * x + b) * (2 * a * x + b) = b * b - 4 * a * c := by
      linear_combination 4 * a * h0
    have hdisc_nn : (0 : ElemM F) ≤ b * b - 4 * a * c := by rw [← hdisc_eq]; exact mul_self_nonneg _
    have hdiscK : (b * b - 4 * a * c).val ∈ₘ K :=
      hK.sub_mem (hK.2.2.2.2.1 _ _ hb hb) (hK.2.2.2.2.1 _ _ (hK.2.2.2.2.1 _ _ h4K ha) hc)
    set s := ElemM.sqrtM (b * b - 4 * a * c)
    have hsK : s.val ∈ₘ K := hK.sqrtM_mem hdiscK hdisc_nn
    have hsq : (2 * a * x + b) * (2 * a * x + b) = s * s := by
      rw [hdisc_eq, ElemM.mul_self_sqrtM hdisc_nn]
    have hpm : 2 * a * x + b = s ∨ 2 * a * x + b = -s := by
      have hfac : (2 * a * x + b - s) * (2 * a * x + b + s) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h2)
    have h2ne : (2 : ElemM F) ≠ 0 := ne_of_gt (by linarith [zero_lt_one (α := ElemM F)])
    have h2a_ne : 2 * a ≠ 0 := mul_ne_zero h2ne ha0
    have h2aK : (2 * a).val ∈ₘ K := hK.2.2.2.2.1 _ _ h2K ha
    rcases hpm with hp | hm
    · have hx : x = (s - b) / (2 * a) := by field_simp [h2a_ne]; linear_combination hp
      rw [hx]; exact hK.div_mem (hK.sub_mem hsK hb) h2aK h2a_ne
    · have hx : x = ((-s) - b) / (2 * a) := by field_simp [h2a_ne]; linear_combination hm
      rw [hx]; exact hK.div_mem (hK.sub_mem (hK.neg_mem hsK) hb) h2aK h2a_ne

/-- The predicate adjoining the Euclidean field operations to a set is internally definable. -/
lemma def1_euclidStepM (F : CompleteOrderedFieldM N) (A : N) :
    Def1 N (fun x =>
      (x ∈ₘ A ∨ x = F.zero ∨ x = F.one) ∨
       (∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.add ⬝ₘ opairM a b) = x) ∨
       (∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.mul ⬝ₘ opairM a b) = x) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.add ⬝ₘ opairM a x) = F.zero) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM a x) = F.one) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM x x) = a)) := by
  have h1 : Def1 N (fun x => x ∈ₘ A ∨ x = F.zero ∨ x = F.one) :=
    (Def1.mem_const A).or ((Def1.eq_const F.zero).or (Def1.eq_const F.one))
  have hadd : Def1 N (fun x => ∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.add ⬝ₘ opairM a b) = x) :=
    Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def1_1 (Def1.mem_const A)).and
        ((Def3.of_def1_2 (Def1.mem_const A)).and
          (show Def3 N (fun x a b => (F.add ⬝ₘ opairM a b) = x) from
            (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) (ElemM.defFn2_addF
              F)).iff_of_equiv
              fun _ => by simp))))
  have hmul : Def1 N (fun x => ∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.mul ⬝ₘ opairM a b) = x) :=
    Def1.ex_of_def2 (Def2.ex_of_def3
      ((Def3.of_def1_1 (Def1.mem_const A)).and
        ((Def3.of_def1_2 (Def1.mem_const A)).and
          (show Def3 N (fun x a b => (F.mul ⬝ₘ opairM a b) = x) from
            (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) (ElemM.defFn2_mulF
              F)).iff_of_equiv
              fun _ => by simp))))
  have hneg : Def1 N (fun x => ∃ a : N, a ∈ₘ A ∧ (F.add ⬝ₘ opairM a x) = F.zero) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
      (Def2.of_def3_third F.zero (ElemM.defFn2_addF F)).swap)
  have hinv : Def1 N (fun x => ∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM a x) = F.one) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
      (Def2.of_def3_third F.one (ElemM.defFn2_mulF F)).swap)
  have hsqrt : Def1 N (fun x => ∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM x x) = a) := by
    have hsq : Def2 N (fun x a => (F.mul ⬝ₘ opairM x x) = a) :=
      (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (ElemM.defFn2_mulF F)).iff_of_equiv
        fun _ => by simp
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and hsq)
  exact h1.or (hadd.or (hmul.or (hneg.or (hinv.or hsqrt))))

/-- One-step Euclidean closure `euclidStepM F A ⊆ F.R`: adds `0, 1`, sums, products, negations,
inverses, and square roots of elements of `A`. -/
noncomputable def euclidStepM (F : CompleteOrderedFieldM N) (A : N) : N :=
  sepM F.R (def1_euclidStepM F A)

lemma mem_euclidStepM {F : CompleteOrderedFieldM N} {A x : N} :
    x ∈ₘ euclidStepM F A ↔ x ∈ₘ F.R ∧
      ((x ∈ₘ A ∨ x = F.zero ∨ x = F.one) ∨
       (∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.add ⬝ₘ opairM a b) = x) ∨
       (∃ a b : N, a ∈ₘ A ∧ b ∈ₘ A ∧ (F.mul ⬝ₘ opairM a b) = x) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.add ⬝ₘ opairM a x) = F.zero) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM a x) = F.one) ∨
       (∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM x x) = a)) := by
  unfold euclidStepM; rw [mem_sepM]

lemma defFn1_euclidStepM (F : CompleteOrderedFieldM N) : DefFn1 N (euclidStepM F) := by
  have hmem : Definable N (k := 3) (fun zs =>
      zs 2 ∈ₘ zs 1 ↔ zs 2 ∈ₘ F.R ∧
        ((zs 2 ∈ₘ zs 0 ∨ zs 2 = F.zero ∨ zs 2 = F.one) ∨
         (∃ a b : N, a ∈ₘ zs 0 ∧ b ∈ₘ zs 0 ∧ (F.add ⬝ₘ opairM a b) = zs 2) ∨
         (∃ a b : N, a ∈ₘ zs 0 ∧ b ∈ₘ zs 0 ∧ (F.mul ⬝ₘ opairM a b) = zs 2) ∨
         (∃ a : N, a ∈ₘ zs 0 ∧ (F.add ⬝ₘ opairM a (zs 2)) = F.zero) ∨
         (∃ a : N, a ∈ₘ zs 0 ∧ (F.mul ⬝ₘ opairM a (zs 2)) = F.one) ∨
         (∃ a : N, a ∈ₘ zs 0 ∧ (F.mul ⬝ₘ opairM (zs 2) (zs 2)) = a))) := by
    have hL : Definable N (k := 3) (fun zs => zs 2 ∈ₘ zs 1) :=
      Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) Def2.mem
    have hR0 : Definable N (k := 3) (fun zs => zs 2 ∈ₘ F.R) :=
      Definable.reindex (g := (![2] : Fin 1 → Fin 3)) (Def1.mem_const F.R)
    have h1 : Definable N (k := 3) (fun zs => zs 2 ∈ₘ zs 0 ∨ zs 2 = F.zero ∨ zs 2 = F.one) :=
      (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 3)) Def2.mem).or
        ((Definable.reindex (g := (![2] : Fin 1 → Fin 3)) (Def1.eq_const F.zero)).or
          (Definable.reindex (g := (![2] : Fin 1 → Fin 3)) (Def1.eq_const F.one)))
    have hadd : Definable N (k := 3) (fun zs => ∃ a b : N, a ∈ₘ zs 0 ∧ b ∈ₘ zs 0 ∧
      (F.add ⬝ₘ opairM a b) = zs 2) :=
      (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 5)) Def2.mem).and
          ((Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem).and
            (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) (ElemM.defFn2_addF
              F)))))).iff_of_equiv fun _ => Iff.rfl
    have hmul : Definable N (k := 3) (fun zs => ∃ a b : N, a ∈ₘ zs 0 ∧ b ∈ₘ zs 0 ∧
      (F.mul ⬝ₘ opairM a b) = zs 2) :=
      (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 5)) Def2.mem).and
          ((Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem).and
            (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) (ElemM.defFn2_mulF
              F)))))).iff_of_equiv fun _ => Iff.rfl
    have hneg : Definable N (k := 3) (fun zs => ∃ a : N, a ∈ₘ zs 0 ∧ (F.add ⬝ₘ opairM a (zs 2)) =
      F.zero) :=
      (Definable.ex ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem).and
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4))
          (Def2.of_def3_third F.zero (ElemM.defFn2_addF F))))).iff_of_equiv fun _ => Iff.rfl
    have hinv : Definable N (k := 3) (fun zs => ∃ a : N, a ∈ₘ zs 0 ∧ (F.mul ⬝ₘ opairM a (zs 2)) =
      F.one) :=
      (Definable.ex ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem).and
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4))
          (Def2.of_def3_third F.one (ElemM.defFn2_mulF F))))).iff_of_equiv fun _ => Iff.rfl
    have hsqrt : Definable N (k := 3) (fun zs => ∃ a : N, a ∈ₘ zs 0 ∧ (F.mul ⬝ₘ opairM (zs 2)
      (zs 2)) = a) :=
      (Definable.ex ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem).and
        (Definable.reindex (g := (![2, 2, 3] : Fin 3 → Fin 4)) (ElemM.defFn2_mulF
          F)))).iff_of_equiv fun _ => Iff.rfl
    exact hL.iff (hR0.and (h1.or (hadd.or (hmul.or (hneg.or (hinv.or hsqrt))))))
  exact (Definable.all hmem).iff_of_equiv fun xs => by
    constructor
    · intro h; apply extM; intro x; rw [mem_euclidStepM]; exact (h x).symm
    · intro h x
      change x ∈ₘ xs 1 ↔ x ∈ₘ F.R ∧ ((x ∈ₘ xs 0 ∨ x = F.zero ∨ x = F.one) ∨
        (∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 0 ∧ (F.add ⬝ₘ opairM a b) = x) ∨
        (∃ a b, a ∈ₘ xs 0 ∧ b ∈ₘ xs 0 ∧ (F.mul ⬝ₘ opairM a b) = x) ∨
        (∃ a, a ∈ₘ xs 0 ∧ (F.add ⬝ₘ opairM a x) = F.zero) ∨
        (∃ a, a ∈ₘ xs 0 ∧ (F.mul ⬝ₘ opairM a x) = F.one) ∨
        (∃ a, a ∈ₘ xs 0 ∧ (F.mul ⬝ₘ opairM x x) = a))
      rw [← h, mem_euclidStepM]

lemma omega_isInfCardinal : IsInfCardinalM (omegaM N) := ⟨omegaM_isCardinal, subM_refl _⟩

lemma cardLeM_pair_omega (a b : N) : CardLeM (pairM a b) (omegaM N) := by
  classical
  have h01 : emptyM N ≠ succOrdM (emptyM N) := fun h => by
    have hmem : emptyM N ∈ₘ succOrdM (emptyM N) := mem_succOrdM.mpr (Or.inl rfl)
    rw [← h] at hmem; exact notMem_emptyM _ hmem
  by_cases hab : a = b
  · subst hab
    refine ⟨singM (opairM a (emptyM N)), ⟨fun p hp => by
      rw [mem_singM] at hp; subst hp
      exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inl rfl), mem_omegaM_zero⟩,
      fun x hx => by
        rcases mem_pairM.mp hx with rfl | rfl <;>
        exact ⟨emptyM N, mem_omegaM_zero, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp
          hy)).2⟩⟩,
      fun x hx y hy _ => by rcases mem_pairM.mp hx with rfl | rfl <;> rcases mem_pairM.mp hy with
        rfl | rfl <;> rfl⟩
  · let f := pairM (opairM a (emptyM N)) (opairM b (succOrdM (emptyM N)))
    have hf : IsFuncM f (pairM a b) (omegaM N) := by
      refine ⟨fun p hp => ?_, fun x hx => ?_⟩
      · rcases mem_pairM.mp hp with rfl | rfl
        · exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inl rfl), mem_omegaM_zero⟩
        · exact opairM_mem_prodM.mpr ⟨mem_pairM.mpr (Or.inr rfl), mem_omegaM_succ mem_omegaM_zero⟩
      · rcases mem_pairM.mp hx with rfl | rfl
        · refine ⟨emptyM N, mem_omegaM_zero, mem_pairM.mpr (Or.inl rfl), fun y hy => ?_⟩
          rcases mem_pairM.mp hy with h | h
          · exact (opairM_inj h).2
          · exact (hab (opairM_inj h).1).elim
        · refine ⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero, mem_pairM.mpr
          (Or.inr rfl), fun y hy => ?_⟩
          rcases mem_pairM.mp hy with h | h
          · exact (hab (opairM_inj h).1.symm).elim
          · exact (opairM_inj h).2
    refine ⟨f, hf, fun x hx y hy heq => ?_⟩
    have hfa : (f ⬝ₘ a) = emptyM N := appM_eq_of_mem hf (mem_pairM.mpr (Or.inl rfl))
    have hfb : (f ⬝ₘ b) = succOrdM (emptyM N) := appM_eq_of_mem hf (mem_pairM.mpr (Or.inr rfl))
    rcases mem_pairM.mp hx with rfl | rfl <;> rcases mem_pairM.mp hy with rfl | rfl
    · rfl
    · rw [hfa, hfb] at heq; exact (h01 heq).elim
    · rw [hfa, hfb] at heq; exact (h01 heq.symm).elim
    · rfl

lemma cardLeM_euclidStepM (F : CompleteOrderedFieldM N) {A : N} (hAR : A ⊆ₘ F.R)
    (hAcnt : CardLeM A (omegaM N)) : CardLeM (euclidStepM F A) (omegaM N) := by
  let B₀ := A ∪ₘ pairM F.zero F.one
  have hB₀ : CardLeM B₀ (omegaM N) :=
    cardLeM_union omega_isInfCardinal hAcnt (cardLeM_pair_omega F.zero F.one)
  let S_add := imageM (A ×ₘ A) (show DefFn1 N (fun p => F.add ⬝ₘ p) from DefFn2.fix_left
    defFn2_appM F.add)
  let S_mul := imageM (A ×ₘ A) (show DefFn1 N (fun p => F.mul ⬝ₘ p) from DefFn2.fix_left
    defFn2_appM F.mul)
  have hAA : CardLeM (A ×ₘ A) (omegaM N) := cardLeM_prod omega_isInfCardinal hAcnt hAcnt
  have hSadd : CardLeM S_add (omegaM N) := cardLeM_trans (cardLeM_imageM _ _) hAA
  have hSmul : CardLeM S_mul (omegaM N) := cardLeM_trans (cardLeM_imageM _ _) hAA
  -- Define `S_neg, S_inv, S_sqp, S_sqm` via `sepM F.R` and inject each directly into `A`!
  let hnegP : Def1 N (fun x => ∃ a : N, a ∈ₘ A ∧ (F.add ⬝ₘ opairM a x) = F.zero) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
      (Def2.of_def3_third F.zero (ElemM.defFn2_addF F)).swap)
  let S_neg := sepM F.R hnegP
  have hSneg : CardLeM S_neg (omegaM N) := by
    have hg_def : Def1 N (fun p => ∃ x a : N, opairM x a = p ∧ (F.add ⬝ₘ opairM a x) = F.zero) := by
      have h2 : Def2 N (fun x a => (F.add ⬝ₘ opairM a x) = F.zero) :=
        (Def2.of_def3_third F.zero (ElemM.defFn2_addF F)).swap
      exact (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM).and
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) h2)))).iff_of_equiv fun _ => Iff.rfl
    let g := sepM (S_neg ×ₘ A) hg_def
    have hg_inj : IsInjM g S_neg A := by
      refine ⟨⟨fun p hp => (mem_sepM _).mp hp |>.1, fun x hx => ?_⟩, fun x hx y hy hEq => ?_⟩
      · rcases (mem_sepM hnegP).mp hx with ⟨hxR, a, ha, h0⟩
        refine ⟨a, ha, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hx, ha⟩, x, a, rfl, h0⟩,
          fun b hb => ?_⟩
        rcases ((mem_sepM _).mp hb).2 with ⟨x', b', hop, h0'⟩
        rcases opairM_inj hop with ⟨rfl, rfl⟩
        have hbR : b' ∈ₘ F.R := hAR b' (opairM_mem_prodM.mp ((mem_sepM _).mp hb).1).2
        have h1 : (⟨a, hAR a ha⟩ : ElemM F) + ⟨x', hxR⟩ = 0 := ElemM.ext h0
        have h2 : (⟨b', hbR⟩ : ElemM F) + ⟨x', hxR⟩ = 0 := ElemM.ext h0'
        exact congrArg ElemM.val (show (⟨b', hbR⟩ : ElemM F) = ⟨a, hAR a ha⟩ by
          linear_combination h2 - h1)
      · have hg_fn : IsFuncM g S_neg A := ⟨fun p hp => (mem_sepM _).mp hp |>.1, fun u hu => by
          rcases (mem_sepM hnegP).mp hu with ⟨huR, a, ha, h0⟩
          refine ⟨a, ha, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hu, ha⟩, u, a, rfl, h0⟩,
            fun b hb => ?_⟩
          rcases ((mem_sepM _).mp hb).2 with ⟨u', b', hop, h0'⟩
          rcases opairM_inj hop with ⟨rfl, rfl⟩
          have hbR : b' ∈ₘ F.R := hAR b' (opairM_mem_prodM.mp ((mem_sepM _).mp hb).1).2
          have h1 : (⟨a, hAR a ha⟩ : ElemM F) + ⟨u', huR⟩ = 0 := ElemM.ext h0
          have h2 : (⟨b', hbR⟩ : ElemM F) + ⟨u', huR⟩ = 0 := ElemM.ext h0'
          exact congrArg ElemM.val (show (⟨b', hbR⟩ : ElemM F) = ⟨a, hAR a ha⟩ by
            linear_combination h2 - h1)⟩
        have h1 := ((mem_sepM _).mp (opairM_appM_mem hg_fn hx)).2
        have h2 := ((mem_sepM _).mp (hEq ▸ opairM_appM_mem hg_fn hy)).2
        rcases h1 with ⟨x', a₁, hop1, e1⟩; rcases opairM_inj hop1 with ⟨rfl, ha₁⟩
        rcases h2 with ⟨y', a₂, hop2, e2⟩; rcases opairM_inj hop2 with ⟨rfl, ha₂⟩
        have hxR : x' ∈ₘ F.R := ((mem_sepM hnegP).mp hx).1
        have hyR : y' ∈ₘ F.R := ((mem_sepM hnegP).mp hy).1
        have haR : (g ⬝ₘ x') ∈ₘ F.R := hAR _ (appM_mem hg_fn hx)
        rw [ha₁] at e1; rw [ha₂] at e2
        have eq1 : (⟨g ⬝ₘ x', haR⟩ : ElemM F) + ⟨x', hxR⟩ = 0 := ElemM.ext e1
        have eq2 : (⟨g ⬝ₘ x', haR⟩ : ElemM F) + ⟨y', hyR⟩ = 0 := ElemM.ext e2
        exact congrArg ElemM.val (show (⟨x', hxR⟩ : ElemM F) = ⟨y', hyR⟩ by linear_combination eq1
          - eq2)
    exact cardLeM_trans ⟨g, hg_inj⟩ hAcnt
  let hinvP : Def1 N (fun x => ∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM a x) = F.one) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
      (Def2.of_def3_third F.one (ElemM.defFn2_mulF F)).swap)
  let S_inv := sepM F.R hinvP
  have hSinv : CardLeM S_inv (omegaM N) := by
    have hg_def : Def1 N (fun p => ∃ x a : N, opairM x a = p ∧ (F.mul ⬝ₘ opairM a x) = F.one) := by
      have h2 : Def2 N (fun x a => (F.mul ⬝ₘ opairM a x) = F.one) :=
        (Def2.of_def3_third F.one (ElemM.defFn2_mulF F)).swap
      exact (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM).and
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) h2)))).iff_of_equiv fun _ => Iff.rfl
    let g := sepM (S_inv ×ₘ A) hg_def
    have hg_fn : IsFuncM g S_inv A := by
      refine ⟨fun p hp => (mem_sepM _).mp hp |>.1, fun x hx => ?_⟩
      rcases (mem_sepM hinvP).mp hx with ⟨hxR, a, ha, h1⟩
      refine ⟨a, ha, (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr ⟨hx, ha⟩, x, a, rfl, h1⟩,
        fun b hb => ?_⟩
      rcases ((mem_sepM _).mp hb).2 with ⟨x', b', hop, h1'⟩
      rcases opairM_inj hop with ⟨rfl, rfl⟩
      have hbR : b' ∈ₘ F.R := hAR b' (opairM_mem_prodM.mp ((mem_sepM _).mp hb).1).2
      have e1 : (⟨a, hAR a ha⟩ : ElemM F) * ⟨x', hxR⟩ = 1 := ElemM.ext h1
      have e2 : (⟨b', hbR⟩ : ElemM F) * ⟨x', hxR⟩ = 1 := ElemM.ext h1'
      have hxne : (⟨x', hxR⟩ : ElemM F) ≠ 0 := fun h => by
        rw [h, mul_zero] at e1
        exact zero_ne_one e1
      exact congrArg ElemM.val (mul_right_cancel₀ hxne (e2.trans e1.symm))
    have hg_inj : IsInjM g S_inv A := by
      refine ⟨hg_fn, fun x hx y hy hEq => ?_⟩
      have h1 := ((mem_sepM _).mp (opairM_appM_mem hg_fn hx)).2
      have h2 := ((mem_sepM _).mp (hEq ▸ opairM_appM_mem hg_fn hy)).2
      rcases h1 with ⟨x', a₁, hop1, e1⟩; rcases opairM_inj hop1 with ⟨rfl, ha₁⟩
      rcases h2 with ⟨y', a₂, hop2, e2⟩; rcases opairM_inj hop2 with ⟨rfl, ha₂⟩
      have hxR : x' ∈ₘ F.R := ((mem_sepM hinvP).mp hx).1
      have hyR : y' ∈ₘ F.R := ((mem_sepM hinvP).mp hy).1
      have haR : (g ⬝ₘ x') ∈ₘ F.R := hAR _ (appM_mem hg_fn hx)
      rw [ha₁] at e1; rw [ha₂] at e2
      have eq1 : (⟨g ⬝ₘ x', haR⟩ : ElemM F) * ⟨x', hxR⟩ = 1 := ElemM.ext e1
      have eq2 : (⟨g ⬝ₘ x', haR⟩ : ElemM F) * ⟨y', hyR⟩ = 1 := ElemM.ext e2
      have hane : (⟨g ⬝ₘ x', haR⟩ : ElemM F) ≠ 0 := fun h => by
        rw [h, zero_mul] at eq1
        exact zero_ne_one eq1
      exact congrArg ElemM.val (mul_left_cancel₀ hane (eq1.trans eq2.symm))
    exact cardLeM_trans ⟨g, hg_inj⟩ hAcnt
  -- Square roots: split into `x ≥ 0` and `x ≤ 0`; each injects into `A` via `x ↦ x * x`!
  let hsqP : Def1 N (fun x => opairM F.zero x ∈ₘ F.le ∧ ∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM x x) =
    a) :=
    (Def1.of_def2_left F.zero (ElemM.def2_leF F)).and
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
        ((Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (ElemM.defFn2_mulF
          F)).iff_of_equiv fun _ => by simp)))
  let hsqN : Def1 N (fun x => opairM x F.zero ∈ₘ F.le ∧ ∃ a : N, a ∈ₘ A ∧ (F.mul ⬝ₘ opairM x x) =
    a) :=
    (Def1.of_def2_right F.zero (ElemM.def2_leF F)).and
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const A)).and
        ((Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (ElemM.defFn2_mulF
          F)).iff_of_equiv fun _ => by simp)))
  let S_sqp := sepM F.R hsqP
  let S_sqm := sepM F.R hsqN
  have hsqFn_def : DefFn1 N (fun x => F.mul ⬝ₘ opairM x x) :=
    (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (ElemM.defFn2_mulF F)).iff_of_equiv
      fun _ => by simp
  have hSsqp : CardLeM S_sqp (omegaM N) := by
    let g := mkFuncM S_sqp hsqFn_def
    have hmaps : ∀ x : N, x ∈ₘ S_sqp → (F.mul ⬝ₘ opairM x x) ∈ₘ A := fun x hx => by
      rcases ((mem_sepM hsqP).mp hx).2.2 with ⟨a, ha, rfl⟩
      exact ha
    have hg_fn : IsFuncM g S_sqp A := mkFuncM_isFunc hsqFn_def hmaps
    have hg_inj : IsInjM g S_sqp A := by
      refine ⟨hg_fn, fun x hx y hy hEq => ?_⟩
      have hxR : x ∈ₘ F.R := ((mem_sepM hsqP).mp hx).1
      have hyR : y ∈ₘ F.R := ((mem_sepM hsqP).mp hy).1
      have hx0 : (0 : ElemM F) ≤ ⟨x, hxR⟩ := ((mem_sepM hsqP).mp hx).2.1
      have hy0 : (0 : ElemM F) ≤ ⟨y, hyR⟩ := ((mem_sepM hsqP).mp hy).2.1
      rw [mkFuncM_app hsqFn_def hmaps hx, mkFuncM_app hsqFn_def hmaps hy] at hEq
      have hsq : (⟨x, hxR⟩ : ElemM F) * ⟨x, hxR⟩ = ⟨y, hyR⟩ * ⟨y, hyR⟩ := ElemM.ext hEq
      have hfac : ((⟨x, hxR⟩ : ElemM F) - ⟨y, hyR⟩) * (⟨x, hxR⟩ + ⟨y, hyR⟩) = 0 :=
        by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact congrArg ElemM.val (sub_eq_zero.mp h1)
      · exact congrArg ElemM.val (show (⟨x, hxR⟩ : ElemM F) = ⟨y, hyR⟩ by linarith)
    exact cardLeM_trans ⟨g, hg_inj⟩ hAcnt
  have hSsqm : CardLeM S_sqm (omegaM N) := by
    let g := mkFuncM S_sqm hsqFn_def
    have hmaps : ∀ x : N, x ∈ₘ S_sqm → (F.mul ⬝ₘ opairM x x) ∈ₘ A := fun x hx => by
      rcases ((mem_sepM hsqN).mp hx).2.2 with ⟨a, ha, rfl⟩
      exact ha
    have hg_fn : IsFuncM g S_sqm A := mkFuncM_isFunc hsqFn_def hmaps
    have hg_inj : IsInjM g S_sqm A := by
      refine ⟨hg_fn, fun x hx y hy hEq => ?_⟩
      have hxR : x ∈ₘ F.R := ((mem_sepM hsqN).mp hx).1
      have hyR : y ∈ₘ F.R := ((mem_sepM hsqN).mp hy).1
      have hx0 : (⟨x, hxR⟩ : ElemM F) ≤ 0 := ((mem_sepM hsqN).mp hx).2.1
      have hy0 : (⟨y, hyR⟩ : ElemM F) ≤ 0 := ((mem_sepM hsqN).mp hy).2.1
      rw [mkFuncM_app hsqFn_def hmaps hx, mkFuncM_app hsqFn_def hmaps hy] at hEq
      have hsq : (⟨x, hxR⟩ : ElemM F) * ⟨x, hxR⟩ = ⟨y, hyR⟩ * ⟨y, hyR⟩ := ElemM.ext hEq
      have hfac : ((⟨x, hxR⟩ : ElemM F) - ⟨y, hyR⟩) * (⟨x, hxR⟩ + ⟨y, hyR⟩) = 0 :=
        by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact congrArg ElemM.val (sub_eq_zero.mp h1)
      · exact congrArg ElemM.val (show (⟨x, hxR⟩ : ElemM F) = ⟨y, hyR⟩ by linarith)
    exact cardLeM_trans ⟨g, hg_inj⟩ hAcnt
  have hsub : euclidStepM F A ⊆ₘ ((((B₀ ∪ₘ S_add) ∪ₘ S_mul) ∪ₘ S_neg) ∪ₘ S_inv) ∪ₘ
    (S_sqp ∪ₘ S_sqm) := by
    intro x hx
    rcases mem_euclidStepM.mp hx with ⟨hxR, h1 | h2 | h3 | h4 | h5 | h6⟩
    · apply mem_unionM.mpr; left; apply mem_unionM.mpr; left; apply mem_unionM.mpr; left
      apply mem_unionM.mpr; left; apply mem_unionM.mpr; left
      rcases h1 with h | rfl | rfl
      · exact mem_unionM.mpr (Or.inl h)
      · exact mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inl rfl)))
      · exact mem_unionM.mpr (Or.inr (mem_pairM.mpr (Or.inr rfl)))
    · rcases h2 with ⟨a, b, ha, hb, rfl⟩
      apply mem_unionM.mpr; left; apply mem_unionM.mpr; left; apply mem_unionM.mpr; left
      apply mem_unionM.mpr; left; apply mem_unionM.mpr; right
      exact (mem_imageM _).mpr ⟨opairM a b, opairM_mem_prodM.mpr ⟨ha, hb⟩, rfl⟩
    · rcases h3 with ⟨a, b, ha, hb, rfl⟩
      apply mem_unionM.mpr; left; apply mem_unionM.mpr; left; apply mem_unionM.mpr; left
      apply mem_unionM.mpr; right
      exact (mem_imageM _).mpr ⟨opairM a b, opairM_mem_prodM.mpr ⟨ha, hb⟩, rfl⟩
    · apply mem_unionM.mpr; left; apply mem_unionM.mpr; left; apply mem_unionM.mpr; right
      exact (mem_sepM hnegP).mpr ⟨hxR, h4⟩
    · apply mem_unionM.mpr; left; apply mem_unionM.mpr; right
      exact (mem_sepM hinvP).mpr ⟨hxR, h5⟩
    · apply mem_unionM.mpr; right
      rcases F.le_total F.zero F.zero_mem x hxR with hpos | hneg
      · exact mem_unionM.mpr (Or.inl ((mem_sepM hsqP).mpr ⟨hxR, hpos, h6⟩))
      · exact mem_unionM.mpr (Or.inr ((mem_sepM hsqN).mpr ⟨hxR, hneg, h6⟩))
  exact cardLeM_trans (cardLeM_of_subM hsub)
    (cardLeM_union omega_isInfCardinal
      (cardLeM_union omega_isInfCardinal
        (cardLeM_union omega_isInfCardinal
          (cardLeM_union omega_isInfCardinal
            (cardLeM_union omega_isInfCardinal hB₀ hSadd) hSmul) hSneg) hSinv)
      (cardLeM_union omega_isInfCardinal hSsqp hSsqm))

/-- The smallest Euclidean subfield `euclidClosureM F S` containing `S ⊆ₘ F.R`. -/
noncomputable def euclidClosureSeqM (F : CompleteOrderedFieldM N) (S : N) : N :=
  Classical.choose (omega_rec S (defFn1_euclidStepM F))

lemma euclidClosureSeqM_spec (F : CompleteOrderedFieldM N) (S : N) :
    IsFuncM (euclidClosureSeqM F S) (omegaM N) (ranM (euclidClosureSeqM F S)) ∧
    (euclidClosureSeqM F S ⬝ₘ emptyM N) = S ∧
    ∀ k : N, k ∈ₘ omegaM N → (euclidClosureSeqM F S ⬝ₘ succOrdM k) = euclidStepM F
      (euclidClosureSeqM F S ⬝ₘ k) :=
  Classical.choose_spec (omega_rec S (defFn1_euclidStepM F))

/-- The internal Euclidean subfield generated by the given set. -/
noncomputable def euclidClosureM (F : CompleteOrderedFieldM N) (S : N) : N :=
  sUnionM (ranM (euclidClosureSeqM F S))

lemma euclidClosureSeqM_sub_R (F : CompleteOrderedFieldM N) {S : N} (hSR : S ⊆ₘ F.R) :
    ∀ k : N, k ∈ₘ omegaM N → (euclidClosureSeqM F S ⬝ₘ k) ⊆ₘ F.R := by
  have hP : Def1 N (fun k => (euclidClosureSeqM F S ⬝ₘ k) ⊆ₘ F.R) :=
    (Def1.of_def2_right F.R def2_subM).comp_fn (DefFn2.fix_left defFn2_appM (euclidClosureSeqM F S))
  refine omegaM_ind hP (by rw [(euclidClosureSeqM_spec F S).2.1]; exact hSR) fun k hk _ => by
    rw [(euclidClosureSeqM_spec F S).2.2 k hk]; exact fun _ h => (mem_euclidStepM.mp h).1

lemma euclidClosureSeqM_mono (F : CompleteOrderedFieldM N) {S : N} (hSR : S ⊆ₘ F.R) :
    ∀ k m : N, k ∈ₘ omegaM N → m ∈ₘ omegaM N → k ⊆ₘ m →
      (euclidClosureSeqM F S ⬝ₘ k) ⊆ₘ (euclidClosureSeqM F S ⬝ₘ m) := by
  intro k _ hk hm hkm
  have hP : Def1 N (fun m => k ⊆ₘ m → (euclidClosureSeqM F S ⬝ₘ k) ⊆ₘ (euclidClosureSeqM F S ⬝ₘ
    m)) :=
    (Def1.of_def2_left k def2_subM).imp
      ((Def1.of_def2_left (euclidClosureSeqM F S ⬝ₘ k) def2_subM).comp_fn
        (DefFn2.fix_left defFn2_appM (euclidClosureSeqM F S)))
  refine omegaM_ind hP (fun h0 => by
    have hk0 : k = emptyM N := extM fun z => ⟨fun hz => h0 z hz, fun hz => (notMem_emptyM z
      hz).elim⟩
    rw [hk0]; exact subM_refl _) (fun m hm ih hkm' => ?_) _ hm hkm
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk) (isOrdinalM_mem omegaM_isOrdinal
    (mem_omegaM_succ hm)) with hlt | heq | hgt
  · have hkm_sub : k ⊆ₘ m := by
      rcases mem_succOrdM.mp hlt with rfl | hkm0
      · exact subM_refl k
      · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 k hkm0
    intro x hx
    rw [(euclidClosureSeqM_spec F S).2.2 m hm, mem_euclidStepM]
    exact ⟨euclidClosureSeqM_sub_R F hSR m hm x (ih hkm_sub x hx), Or.inl (Or.inl (ih hkm_sub x
      hx))⟩
  · rw [heq]; exact subM_refl _
  · exact (mem_irreflM _ (hkm' _ hgt)).elim

lemma sub_euclidClosureM (F : CompleteOrderedFieldM N) (S : N) : S ⊆ₘ euclidClosureM F S :=
  fun x hx => by
  have hmem : opairM (emptyM N) S ∈ₘ euclidClosureSeqM F S := by
    have h0 := opairM_appM_mem (euclidClosureSeqM_spec F S).1 mem_omegaM_zero
    rwa [(euclidClosureSeqM_spec F S).2.1] at h0
  exact mem_sUnionM.mpr ⟨S, mem_ranM.mpr ⟨emptyM N, hmem⟩, hx⟩

lemma euclidClosureM_isEuclidSubfield (F : CompleteOrderedFieldM N) {S : N} (hSR : S ⊆ₘ F.R) :
    IsEuclidSubfieldM F (euclidClosureM F S) := by
  have hspec := euclidClosureSeqM_spec F S
  have hmem_iff : ∀ x : N, x ∈ₘ euclidClosureM F S ↔ ∃ k : N, k ∈ₘ omegaM N ∧ x ∈ₘ
    (euclidClosureSeqM F S ⬝ₘ k) := by
    intro x; rw [euclidClosureM, mem_sUnionM]; constructor
    · rintro ⟨B, hB, hxB⟩; rcases mem_ranM.mp hB with ⟨k, hk⟩
      have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (hspec.1.1 _ hk)).1
      exact ⟨k, hkω, (appM_eq_of_mem hspec.1 hk).symm ▸ hxB⟩
    · rintro ⟨k, hkω, hxk⟩
      exact ⟨euclidClosureSeqM F S ⬝ₘ k, mem_ranM.mpr ⟨k, opairM_appM_mem hspec.1 hkω⟩, hxk⟩
  have hKR : euclidClosureM F S ⊆ₘ F.R := fun x hx => by
    rcases (hmem_iff x).mp hx with ⟨k, hk, hxk⟩
    exact euclidClosureSeqM_sub_R F hSR k hk x hxk
  refine ⟨hKR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hmem_iff F.zero).mpr ⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero, ?_⟩
    rw [hspec.2.2 (emptyM N) mem_omegaM_zero, mem_euclidStepM]
    exact ⟨F.zero_mem, Or.inl (Or.inr (Or.inl rfl))⟩
  · refine (hmem_iff F.one).mpr ⟨succOrdM (emptyM N), mem_omegaM_succ mem_omegaM_zero, ?_⟩
    rw [hspec.2.2 (emptyM N) mem_omegaM_zero, mem_euclidStepM]
    exact ⟨F.one_mem, Or.inl (Or.inr (Or.inr rfl))⟩
  · intro a b ha hb
    rcases (hmem_iff a).mp ha with ⟨k₁, hk₁, ha₁⟩
    rcases (hmem_iff b).mp hb with ⟨k₂, hk₂, hb₂⟩
    have hm : ∃ m : N, m ∈ₘ omegaM N ∧ k₁ ⊆ₘ m ∧ k₂ ⊆ₘ m := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk₁) (isOrdinalM_mem omegaM_isOrdinal
        hk₂) with h | rfl | h
      · exact ⟨k₂, hk₂, (isOrdinalM_mem omegaM_isOrdinal hk₂).1 k₁ h, subM_refl k₂⟩
      · exact ⟨k₁, hk₁, subM_refl k₁, subM_refl k₁⟩
      · exact ⟨k₁, hk₁, subM_refl k₁, (isOrdinalM_mem omegaM_isOrdinal hk₁).1 k₂ h⟩
    rcases hm with ⟨m, hmω, h1, h2⟩
    refine (hmem_iff _).mpr ⟨succOrdM m, mem_omegaM_succ hmω, ?_⟩
    rw [hspec.2.2 m hmω, mem_euclidStepM]
    exact ⟨appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨hKR a ha, hKR b hb⟩),
      Or.inr (Or.inl ⟨a, b, euclidClosureSeqM_mono F hSR k₁ m hk₁ hmω h1 a ha₁,
        euclidClosureSeqM_mono F hSR k₂ m hk₂ hmω h2 b hb₂, rfl⟩)⟩
  · intro a b ha hb
    rcases (hmem_iff a).mp ha with ⟨k₁, hk₁, ha₁⟩
    rcases (hmem_iff b).mp hb with ⟨k₂, hk₂, hb₂⟩
    have hm : ∃ m : N, m ∈ₘ omegaM N ∧ k₁ ⊆ₘ m ∧ k₂ ⊆ₘ m := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hk₁) (isOrdinalM_mem omegaM_isOrdinal
        hk₂) with h | rfl | h
      · exact ⟨k₂, hk₂, (isOrdinalM_mem omegaM_isOrdinal hk₂).1 k₁ h, subM_refl k₂⟩
      · exact ⟨k₁, hk₁, subM_refl k₁, subM_refl k₁⟩
      · exact ⟨k₁, hk₁, subM_refl k₁, (isOrdinalM_mem omegaM_isOrdinal hk₁).1 k₂ h⟩
    rcases hm with ⟨m, hmω, h1, h2⟩
    refine (hmem_iff _).mpr ⟨succOrdM m, mem_omegaM_succ hmω, ?_⟩
    rw [hspec.2.2 m hmω, mem_euclidStepM]
    exact ⟨appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨hKR a ha, hKR b hb⟩),
      Or.inr (Or.inr (Or.inl ⟨a, b, euclidClosureSeqM_mono F hSR k₁ m hk₁ hmω h1 a ha₁,
        euclidClosureSeqM_mono F hSR k₂ m hk₂ hmω h2 b hb₂, rfl⟩))⟩
  · intro a ha
    rcases (hmem_iff a).mp ha with ⟨k, hk, hak⟩
    rcases F.exists_neg a (hKR a ha) with ⟨b, hbR, hab⟩
    refine ⟨b, (hmem_iff b).mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩, hab⟩
    rw [hspec.2.2 k hk, mem_euclidStepM]
    exact ⟨hbR, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hak, hab⟩)))⟩
  · intro a ha hne
    rcases (hmem_iff a).mp ha with ⟨k, hk, hak⟩
    rcases F.exists_inv a (hKR a ha) hne with ⟨b, hbR, hab⟩
    refine ⟨b, (hmem_iff b).mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩, hab⟩
    rw [hspec.2.2 k hk, mem_euclidStepM]
    exact ⟨hbR, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hak, hab⟩))))⟩
  · intro a ha hnn
    rcases (hmem_iff a).mp ha with ⟨k, hk, hak⟩
    let s := ElemM.sqrtM ⟨a, hKR a ha⟩
    have hsq : (F.mul ⬝ₘ opairM s.val s.val) = a := congrArg ElemM.val (ElemM.mul_self_sqrtM hnn)
    refine ⟨s.val, (hmem_iff s.val).mpr ⟨succOrdM k, mem_omegaM_succ hk, ?_⟩, hsq⟩
    rw [hspec.2.2 k hk, mem_euclidStepM]
    exact ⟨s.mem, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hak, hsq⟩))))⟩

lemma cardLeM_euclidClosureM (F : CompleteOrderedFieldM N) {S : N} (hSR : S ⊆ₘ F.R)
    (hScnt : CardLeM S (omegaM N)) : CardLeM (euclidClosureM F S) (omegaM N) := by
  have hspec := euclidClosureSeqM_spec F S
  have hstage : ∀ k : N, k ∈ₘ omegaM N → CardLeM (euclidClosureSeqM F S ⬝ₘ k) (omegaM N) := by
    have hP : Def1 N (fun k => CardLeM (euclidClosureSeqM F S ⬝ₘ k) (omegaM N)) :=
      (Def1.of_def2_right (omegaM N) def2_cardLeM).comp_fn
        (DefFn2.fix_left defFn2_appM (euclidClosureSeqM F S))
    refine omegaM_ind hP (by rw [hspec.2.1]; exact hScnt) fun k hk ih => by
      rw [hspec.2.2 k hk]
      exact cardLeM_euclidStepM F (euclidClosureSeqM_sub_R F hSR k hk) ih
  have hran : CardLeM (ranM (euclidClosureSeqM F S)) (omegaM N) :=
    cardLeM_of_surj hspec.1 fun B hB => by
      rcases mem_ranM.mp hB with ⟨k, hk⟩
      exact ⟨k, (opairM_mem_prodM.mp (hspec.1.1 _ hk)).1, appM_eq_of_mem hspec.1 hk⟩
  refine cardLeM_sUnion omega_isInfCardinal hran fun B hB => ?_
  rcases mem_ranM.mp hB with ⟨k, hk⟩
  have hkω : k ∈ₘ omegaM N := (opairM_mem_prodM.mp (hspec.1.1 _ hk)).1
  exact (appM_eq_of_mem hspec.1 hk) ▸ hstage k hkω

/-- Every nonempty subset `S ⊆ k` of `k ∈ ω` has a maximum element `m ∈ S` (`∀ i ∈ S, i ⊆ m`). -/
lemma exists_max_of_sub_omegaM {k S : N} (hk : k ∈ₘ omegaM N) (hSk : S ⊆ₘ k)
    (hne : ∃ x : N, x ∈ₘ S) : ∃ m : N, m ∈ₘ S ∧ ∀ i : N, i ∈ₘ S → i ⊆ₘ m := by
  have hP : Def1 N (fun n => ∀ T : N, T ⊆ₘ n → (∃ x : N, x ∈ₘ T) → ∃ m : N, m ∈ₘ T ∧ ∀ i : N,
    i ∈ₘ T → i ⊆ₘ m) := by
    have h4 : Definable N (k := 3) (fun zs =>
        zs 2 ∈ₘ zs 1 ∧ ∀ i : N, i ∈ₘ zs 1 → i ⊆ₘ zs 2) :=
      (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) Def2.mem).and
        ((Definable.all ((Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) Def2.mem).imp
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) def2_subM))).iff_of_equiv
            fun _ => Iff.rfl)
    have h2 : Def2 N (fun n T => T ⊆ₘ n → (∃ x : N, x ∈ₘ T) → ∃ m : N, m ∈ₘ T ∧ ∀ i : N, i ∈ₘ T →
      i ⊆ₘ m) :=
      def2_subM.swap.imp ((Def2.of_def1_right (Def1.ex_of_def2 Def2.mem.swap)).imp
        ((Definable.ex h4).iff_of_equiv fun _ => Iff.rfl))
    exact Def1.all_of_def2 h2
  refine omegaM_ind hP (fun T hT ⟨x, hx⟩ => (notMem_emptyM x (hT x hx)).elim)
    (fun n hn ih T hT hTne => ?_) k hk S hSk hne
  by_cases hnT : n ∈ₘ T
  · refine ⟨n, hnT, fun i hi => ?_⟩
    rcases mem_succOrdM.mp (hT i hi) with rfl | hin
    · exact subM_refl i
    · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 i hin
  · refine ih T (fun i hi => ?_) hTne
    rcases mem_succOrdM.mp (hT i hi) with rfl | hin
    · exact (hnT hi).elim
    · exact hin

/-- Helper: `defFn1_euclidClosureM F` — definability of `S ↦ euclidClosureM F S`. -/
lemma defFn1_euclidClosureM (F : CompleteOrderedFieldM N) : DefFn1 N (euclidClosureM F) := by
  -- Characterize `K = euclidClosureM F S` via the unique `ω`-sequence `seq` with `seq(0) = S`,
  -- `seq(k+1) = euclidStepM F (seq k)`, `K = ⋃ ran(seq)`!
  have hseq_def : Def2 N (fun S seq =>
      IsFuncM seq (omegaM N) (ranM seq) ∧ (seq ⬝ₘ emptyM N) = S ∧
      ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ succOrdM k) = euclidStepM F (seq ⬝ₘ k)) := by
    have c1 : Def2 N (fun _ seq => IsFuncM seq (omegaM N) (ranM seq)) := by
      have h3 : Def3 N (fun f B A => IsFuncM f A B) :=
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_isFuncM (M :=
          N))).iff_of_equiv fun _ => Iff.rfl
      exact Def2.of_def1_right ((Def1.ex_of_def2 (defFn1_ranM.and (Def2.of_def3_third
        (omegaM N) h3))).iff_of_equiv
        fun f => ⟨fun ⟨r, hr, hf⟩ => hr ▸ hf, fun hf => ⟨ranM f, rfl, hf⟩⟩)
    have c2 : Def2 N (fun S seq => (seq ⬝ₘ emptyM N) = S) :=
      ((Definable.reindex (g := (![1, 0] : Fin 2 → Fin 2))
        (DefFn2.fix_right defFn2_appM (emptyM N))).iff_of_equiv fun _ => by simp)
    have c3 : Def2 N (fun _ seq => ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ succOrdM k) = euclidStepM F
      (seq ⬝ₘ k)) := by
      have h5 : Definable N (k := 5) (fun zs =>
          succOrdM (zs 1) = zs 2 ∧ (zs 0 ⬝ₘ zs 1) = zs 3 ∧ euclidStepM F (zs 3) = zs 4 ∧
            (zs 0 ⬝ₘ zs 2) = zs 4) :=
        (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 5)) defFn1_succOrdM).and
          ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 5)) defFn2_appM).and
            ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (defFn1_euclidStepM F)).and
              (Definable.reindex (g := (![0, 2, 4] : Fin 3 → Fin 5)) defFn2_appM)))
      have heq : Def2 N (fun seq k => (seq ⬝ₘ succOrdM k) = euclidStepM F (seq ⬝ₘ k)) :=
        (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨sk, v, sv, h1, h2, h3, h4⟩
            change succOrdM (xs 1) = sk at h1; change (xs 0 ⬝ₘ xs 1) = v at h2
            change euclidStepM F v = sv at h3; change (xs 0 ⬝ₘ sk) = sv at h4
            subst h1; subst h2; rw [← h3] at h4; exact h4
          · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩
      exact Def2.of_def1_right (Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const
        (omegaM N))).imp heq))
    exact c1.and (c2.and c3)
  have huniq : ∀ S seq : N,
      IsFuncM seq (omegaM N) (ranM seq) → (seq ⬝ₘ emptyM N) = S →
      (∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ succOrdM k) = euclidStepM F (seq ⬝ₘ k)) →
      seq = euclidClosureSeqM F S := by
    intro S seq hfn h0 hst
    have hspec := euclidClosureSeqM_spec F S
    have hP : Def1 N (fun k => (seq ⬝ₘ k) = (euclidClosureSeqM F S ⬝ₘ k)) :=
      (Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM seq).and
        (DefFn2.fix_left defFn2_appM (euclidClosureSeqM F S)))).iff_of_equiv fun k =>
        ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩
    have hall : ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ k) = (euclidClosureSeqM F S ⬝ₘ k) :=
      omegaM_ind hP (h0.trans hspec.2.1.symm) fun k hk ih => by
        rw [hst k hk, hspec.2.2 k hk, ih]
    apply extM; intro p; constructor
    · intro hp
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨k, hk, y, _, rfl⟩
      have hy : (seq ⬝ₘ k) = y := appM_eq_of_mem hfn hp
      rw [← hy, hall k hk]; exact opairM_appM_mem hspec.1 hk
    · intro hp
      rcases mem_prodM.mp (hspec.1.1 p hp) with ⟨k, hk, y, _, rfl⟩
      have hy : (euclidClosureSeqM F S ⬝ₘ k) = y := appM_eq_of_mem hspec.1 hp
      rw [← hy, ← hall k hk]; exact opairM_appM_mem hfn hk
  have h3 : Def3 N (fun S K seq =>
      (IsFuncM seq (omegaM N) (ranM seq) ∧ (seq ⬝ₘ emptyM N) = S ∧
        ∀ k : N, k ∈ₘ omegaM N → (seq ⬝ₘ succOrdM k) = euclidStepM F (seq ⬝ₘ k)) ∧
      sUnionM (ranM seq) = K) :=
    (Def3.of_def2_02 hseq_def).and
      (Def3.of_def2_12 (defFn1_ranM.comp defFn1_sUnionM).swap)
  exact (Def2.ex_of_def3 h3).iff_of_equiv fun S K => by
    constructor
    · rintro ⟨seq, ⟨hfn, h0, hst⟩, hK⟩
      rw [huniq S seq hfn h0 hst] at hK; exact hK
    · intro hK
      exact ⟨euclidClosureSeqM F S, euclidClosureSeqM_spec F S, hK⟩

private lemma exists_tuple_outside_previous_closures (F : CompleteOrderedFieldM N)
    {K k lo hi : N} (hK : IsEuclidSubfieldM F K) (hKcnt : CardLeM K (omegaM N))
    (hk : k ∈ₘ omegaM N) (hlo : IsFuncM lo k F.R) (hhi : IsFuncM hi k F.R)
    (hlt : ∀ i : N, (hi' : i ∈ₘ k) →
      (⟨lo ⬝ₘ i, appM_mem hlo hi'⟩ : ElemM F) < ⟨hi ⬝ₘ i, appM_mem hhi hi'⟩) :
    ∃ t : N, IsFuncM t k F.R ∧ ∀ i : N, i ∈ₘ k →
      (opairM (lo ⬝ₘ i) (t ⬝ₘ i) ∈ₘ F.le ∧ (lo ⬝ₘ i) ≠ (t ⬝ₘ i)) ∧
      (opairM (t ⬝ₘ i) (hi ⬝ₘ i) ∈ₘ F.le ∧ (t ⬝ₘ i) ≠ (hi ⬝ₘ i)) ∧
      ¬ ((t ⬝ₘ i) ∈ₘ euclidClosureM F (K ∪ₘ funcImgM t i)) := by
  have hStepDef : Def2 N (fun t i =>
      (opairM (lo ⬝ₘ i) (t ⬝ₘ i) ∈ₘ F.le ∧ (lo ⬝ₘ i) ≠ (t ⬝ₘ i)) ∧
      (opairM (t ⬝ₘ i) (hi ⬝ₘ i) ∈ₘ F.le ∧ (t ⬝ₘ i) ≠ (hi ⬝ₘ i)) ∧
      ¬ ((t ⬝ₘ i) ∈ₘ euclidClosureM F (K ∪ₘ funcImgM t i))) := by
    have hlt1 : Def2 N (fun t i => opairM (lo ⬝ₘ i) (t ⬝ₘ i) ∈ₘ F.le ∧ (lo ⬝ₘ i) ≠ (t ⬝ₘ i)) := by
      have h4 : Definable N (k := 4) (fun zs =>
          (lo ⬝ₘ zs 1) = zs 2 ∧ (zs 0 ⬝ₘ zs 1) = zs 3 ∧ opairM (zs 2) (zs 3) ∈ₘ F.le ∧
            zs 2 ≠ zs 3) :=
        (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM lo)).and
          ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) defFn2_appM).and
            ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) (ElemM.def2_leF F)).and
              (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq.not)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, ha, hb, h⟩; change (lo ⬝ₘ xs 1) = a at ha; change (xs 0 ⬝ₘ xs 1) = b at hb
          subst ha; subst hb; exact h
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    have hlt2 : Def2 N (fun t i => opairM (t ⬝ₘ i) (hi ⬝ₘ i) ∈ₘ F.le ∧ (t ⬝ₘ i) ≠ (hi ⬝ₘ i)) := by
      have h4' : Definable N (k := 4) (fun zs =>
          (zs 0 ⬝ₘ zs 1) = zs 2 ∧ (hi ⬝ₘ zs 1) = zs 3 ∧ opairM (zs 2) (zs 3) ∈ₘ F.le ∧
            zs 2 ≠ zs 3) :=
        (Definable.reindex (g := (![0, 1, 2] : Fin 3 → Fin 4)) defFn2_appM).and
          ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM hi)).and
            ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) (ElemM.def2_leF F)).and
              (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq.not)))
      exact (Definable.ex (Definable.ex h4')).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨a, b, ha, hb, h⟩; change (xs 0 ⬝ₘ xs 1) = a at ha; change (hi ⬝ₘ xs 1) = b at hb
          subst ha; subst hb; exact h
        · intro h; exact ⟨_, _, rfl, rfl, h⟩
    have hnotmem : Def2 N (fun t i => ¬ ((t ⬝ₘ i) ∈ₘ euclidClosureM F (K ∪ₘ funcImgM t i))) := by
      have h6 : Definable N (k := 6) (fun zs =>
          (zs 0 ⬝ₘ zs 1) = zs 2 ∧ funcImgM (zs 0) (zs 1) = zs 3 ∧ (K ∪ₘ zs 3) = zs 4 ∧
          euclidClosureM F (zs 4) = zs 5 ∧ ¬ (zs 2 ∈ₘ zs 5)) :=
        (Definable.reindex (g := (![0, 1, 2] : Fin 3 → Fin 6)) defFn2_appM).and
          ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 6)) defFn2_funcImgM).and
            ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 6)) (DefFn2.fix_left defFn2_unionM
              K)).and
              ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) (defFn1_euclidClosureM F)).and
                (Definable.reindex (g := (![2, 5] : Fin 2 → Fin 6)) Def2.mem.not))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨ti, img, un, cl, h1, h2, h3, h4, h5⟩
          change (xs 0 ⬝ₘ xs 1) = ti at h1; change funcImgM (xs 0) (xs 1) = img at h2
          change (K ∪ₘ img) = un at h3; change euclidClosureM F un = cl at h4
          subst h1; subst h2; subst h3; subst h4; exact h5
        · intro h; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩
    exact hlt1.and (hlt2.and hnotmem)
  have hP : Def1 N (fun m => m ⊆ₘ k → ∃ t : N, IsFuncM t m F.R ∧
      ∀ i : N, i ∈ₘ m →
        (opairM (lo ⬝ₘ i) (t ⬝ₘ i) ∈ₘ F.le ∧ (lo ⬝ₘ i) ≠ (t ⬝ₘ i)) ∧
        (opairM (t ⬝ₘ i) (hi ⬝ₘ i) ∈ₘ F.le ∧ (t ⬝ₘ i) ≠ (hi ⬝ₘ i)) ∧
        ¬ ((t ⬝ₘ i) ∈ₘ euclidClosureM F (K ∪ₘ funcImgM t i))) := by
    have h2 : Def2 N (fun m t => IsFuncM t m F.R ∧
        ∀ i : N, i ∈ₘ m →
          (opairM (lo ⬝ₘ i) (t ⬝ₘ i) ∈ₘ F.le ∧ (lo ⬝ₘ i) ≠ (t ⬝ₘ i)) ∧
          (opairM (t ⬝ₘ i) (hi ⬝ₘ i) ∈ₘ F.le ∧ (t ⬝ₘ i) ≠ (hi ⬝ₘ i)) ∧
          ¬ ((t ⬝ₘ i) ∈ₘ euclidClosureM F (K ∪ₘ funcImgM t i))) :=
      (Def2.of_def3_third F.R (def3_isFuncM (M := N))).swap.and
        (Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp (Def3.of_def2_12 hStepDef)))
    exact (Def1.of_def2_right k def2_subM).imp (Def1.ex_of_def2 h2)
  exact omegaM_ind hP
    (fun _ => ⟨emptyM N, ⟨fun p hp => (notMem_emptyM p hp).elim, fun i hi => (notMem_emptyM i
      hi).elim⟩,
      fun i hi => (notMem_emptyM i hi).elim⟩)
    (fun m hm ih hsm => by
      have hmk : m ∈ₘ k := hsm m (mem_succOrdM.mpr (Or.inl rfl))
      have hmsub : m ⊆ₘ k := fun z hz => hsm z (mem_succOrdM.mpr (Or.inr hz))
      obtain ⟨t₀, ht₀, ht₀_prop⟩ := ih hmsub
      let S₀ := K ∪ₘ funcImgM t₀ m
      have hS₀_sub : S₀ ⊆ₘ F.R := fun z hz => by
        rcases mem_unionM.mp hz with h | h
        · exact hK.1 z h
        · rcases mem_funcImgM.mp h with ⟨j, hjm, rfl⟩; exact appM_mem ht₀ hjm
      have hS₀_cnt : CardLeM S₀ (omegaM N) := by
        have himg_eq : funcImgM t₀ m = imageM m (DefFn2.fix_left defFn2_appM t₀) :=
          extM fun z => by rw [mem_funcImgM, mem_imageM]
        have himg_le : CardLeM (funcImgM t₀ m) (omegaM N) := by
          rw [himg_eq]
          exact cardLeM_trans (cardLeM_imageM _ _) (cardLeM_of_subM (omegaM_isOrdinal.1 m hm))
        exact cardLeM_union omega_isInfCardinal hKcnt himg_le
      have hcl_cnt : CardLeM (euclidClosureM F S₀) (omegaM N) := cardLeM_euclidClosureM F hS₀_sub
        hS₀_cnt
      obtain ⟨x, hx_lo, hx_hi, hx_not⟩ :=
        exists_mem_openIntervalM_not_mem F (hlt m hmk) hcl_cnt
      let t₁ := insertM (opairM m x.val) t₀
      have ht₁ : IsFuncM t₁ (succOrdM m) F.R := by
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · rcases mem_insertM.mp hp with rfl | hp₀
          · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), x.mem⟩
          · rcases mem_prodM.mp (ht₀.1 p hp₀) with ⟨j, hj, y, hy, rfl⟩
            exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hj), hy⟩
        · rcases mem_succOrdM.mp hi with him_eq | him
          · rw [him_eq]
            refine ⟨x.val, x.mem, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
            rcases mem_insertM.mp hy with hop | hy₀
            · exact (opairM_inj hop).2
            · exact (mem_irreflM m (opairM_mem_prodM.mp (ht₀.1 _ hy₀)).1).elim
          · obtain ⟨y, hy, hiy, huniq⟩ := ht₀.2 i him
            refine ⟨y, hy, mem_insertM.mpr (Or.inr hiy), fun y' hy' => ?_⟩
            rcases mem_insertM.mp hy' with hop | hy'₀
            · exact (mem_irreflM m ((opairM_inj hop).1 ▸ him)).elim
            · exact huniq y' hy'₀
      have ht₁_m : (t₁ ⬝ₘ m) = x.val := appM_eq_of_mem ht₁ (mem_insertM.mpr (Or.inl rfl))
      have ht₁_old : ∀ j : N, j ∈ₘ m → (t₁ ⬝ₘ j) = (t₀ ⬝ₘ j) := fun j hj =>
        appM_eq_of_mem ht₁ (mem_insertM.mpr (Or.inr (opairM_appM_mem ht₀ hj)))
      refine ⟨t₁, ht₁, fun i hi => ?_⟩
      rcases mem_succOrdM.mp hi with him_eq | him
      · rw [him_eq]
        have himg_eq : funcImgM t₁ m = funcImgM t₀ m := extM fun z => by
          rw [mem_funcImgM, mem_funcImgM]
          exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, (ht₁_old j hj).symm.trans he⟩,
                 fun ⟨j, hj, he⟩ => ⟨j, hj, (ht₁_old j hj).trans he⟩⟩
        rw [ht₁_m, himg_eq]
        exact ⟨⟨le_of_lt hx_lo, fun h => ne_of_lt hx_lo (ElemM.ext h)⟩,
               ⟨le_of_lt hx_hi, fun h => ne_of_lt hx_hi (ElemM.ext h)⟩, hx_not⟩
      · have himg_eq : funcImgM t₁ i = funcImgM t₀ i := extM fun z => by
          rw [mem_funcImgM, mem_funcImgM]
          have hsub_m : i ⊆ₘ m := (isOrdinalM_mem omegaM_isOrdinal hm).1 i him
          exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj, (ht₁_old j (hsub_m j hj)).symm.trans he⟩,
                 fun ⟨j, hj, he⟩ => ⟨j, hj, (ht₁_old j (hsub_m j hj)).trans he⟩⟩
        rw [ht₁_old i him, himg_eq]
        exact ht₀_prop i him) k hk (subM_refl k)

/-- **Diagonal-Quadratic Independent Tuple in an Open Box**:
Given a countable Euclidean subfield `K`, `k ∈ ω`, and `lo, hi : k → F.R` with `lo(i) < hi(i)`,
there exists `t : k → F.R` with `lo(i) < t(i) < hi(i)` such that for any `a, c₀ ∈ K` and `b : k →
  K`,
`a * (∑ t_i²) + ∑ b_i t_i + c₀ = 0 → (k ≠ 0 → a = 0) ∧ (∀ i ∈ k, b_i = 0) ∧ c₀ = 0`! -/
theorem exists_quad_indep_tupleM (F : CompleteOrderedFieldM N) {K k lo hi : N}
    (hK : IsEuclidSubfieldM F K) (hKcnt : CardLeM K (omegaM N))
    (hk : k ∈ₘ omegaM N) (hlo : IsFuncM lo k F.R) (hhi : IsFuncM hi k F.R)
    (hlt : ∀ i : N, (hi' : i ∈ₘ k) → (⟨lo ⬝ₘ i, appM_mem hlo hi'⟩ : ElemM F) < ⟨hi ⬝ₘ i,
      appM_mem hhi hi'⟩) :
    ∃ t : N, ∃ ht : IsFuncM t k F.R,
      (∀ i : N, (hi' : i ∈ₘ k) →
        (⟨lo ⬝ₘ i, appM_mem hlo hi'⟩ : ElemM F) < ⟨t ⬝ₘ i, appM_mem ht hi'⟩ ∧
        (⟨t ⬝ₘ i, appM_mem ht hi'⟩ : ElemM F) < ⟨hi ⬝ₘ i, appM_mem hhi hi'⟩) ∧
      ∀ (a c₀ : ElemM F) (b : N), a.val ∈ₘ K → c₀.val ∈ₘ K → IsFuncM b k K →
        ∀ (hbR : IsFuncM b k F.R),
        a * dotElem F hk t t ht ht + dotElem F hk b t hbR ht + c₀ = 0 →
        (k ≠ emptyM N → a = 0) ∧ (∀ i : N, i ∈ₘ k → (b ⬝ₘ i) = F.zero) ∧ c₀ = 0 := by
  obtain ⟨t, ht, ht_prop⟩ := exists_tuple_outside_previous_closures F hK hKcnt hk hlo hhi hlt
  -- Step 2: Deduce diagonal-quadratic independence using the maximum index of `{i ∈ k | a ≠ 0 ∨
  -- b(i) ≠ 0}`!
  refine ⟨t, ht, fun i hi => ?_, fun a c₀ b haK hc₀K hbK hbR hEq => ?_⟩
  · rcases ht_prop i hi with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩
    exact ⟨lt_of_le_of_ne h1 (fun h => h2 (congrArg ElemM.val h)),
           lt_of_le_of_ne h3 (fun h => h4 (congrArg ElemM.val h))⟩
  · -- First show `∀ i ∈ k, a = 0 ∧ b(i) = 0`.
    have hall : ∀ i : N, i ∈ₘ k → a = 0 ∧ (b ⬝ₘ i) = F.zero := by
      by_contra hnot
      push Not at hnot
      let S := sepM k (Def1.of_def2_left a.val Def2.eq.not |>.iff_of_equiv (fun _ => Iff.rfl) |>.or
        ((Def1.eq_const F.zero).not.comp_fn (DefFn2.fix_left defFn2_appM b)))
      have hS_def : Def1 N (fun i => a.val ≠ F.zero ∨ (b ⬝ₘ i) ≠ F.zero) :=
        ((Def1.eq_const F.zero).not.comp_fn (Def2.of_def1_right (Def1.eq_const a.val)
          |>.iff_of_equiv fun _ _ => eq_comm)).or
          ((Def1.eq_const F.zero).not.comp_fn (DefFn2.fix_left defFn2_appM b))
      let S' := sepM k hS_def
      have hS'sub : S' ⊆ₘ k := fun _ h => (mem_sepM hS_def).mp h |>.1
      have hS'ne : ∃ i : N, i ∈ₘ S' := by
        rcases hnot with ⟨i, hik, hi_bad⟩
        refine ⟨i, (mem_sepM hS_def).mpr ⟨hik, ?_⟩⟩
        by_cases ha0 : a.val = F.zero
        · exact Or.inr (hi_bad (ElemM.ext ha0))
        · exact Or.inl ha0
      obtain ⟨i₀, hi₀S, hi₀max⟩ := exists_max_of_sub_omegaM hk hS'sub hS'ne
      rcases (mem_sepM hS_def).mp hi₀S with ⟨hi₀k, hi₀_bad⟩
      have hi₀ω : i₀ ∈ₘ omegaM N := omegaM_isOrdinal.1 k hk i₀ hi₀k
      let Ki₀ := euclidClosureM F (K ∪ₘ funcImgM t i₀)
      have hS_subR : K ∪ₘ funcImgM t i₀ ⊆ₘ F.R := fun z hz => by
        rcases mem_unionM.mp hz with h | h
        · exact hK.1 z h
        · rcases mem_funcImgM.mp h with ⟨j, hji₀, rfl⟩
          exact appM_mem ht ((isOrdinalM_mem omegaM_isOrdinal hk).1 i₀ hi₀k j hji₀)
      have hKi₀ : IsEuclidSubfieldM F Ki₀ := euclidClosureM_isEuclidSubfield F hS_subR
      have hK_sub_Ki₀ : K ⊆ₘ Ki₀ := fun z hz => sub_euclidClosureM F _ z (mem_unionM.mpr
        (Or.inl hz))
      have ht_in_Ki₀ : ∀ j : N, j ∈ₘ i₀ → (t ⬝ₘ j) ∈ₘ Ki₀ := fun j hj =>
        sub_euclidClosureM F _ _ (mem_unionM.mpr (Or.inr (mem_funcImgM.mpr ⟨j, hj, rfl⟩)))
      -- Show `sumM F j (vProdFnM F k t t) ∈ Ki₀` and `sumM F j (vProdFnM F k b t) ∈ Ki₀` for `j ⊆
      -- i₀`!
      have hsum_in_Ki₀ : ∀ {f : N}, IsFuncM f k F.R → (∀ j : N, j ∈ₘ i₀ → (f ⬝ₘ j) ∈ₘ Ki₀) →
          sumM F i₀ f ∈ₘ Ki₀ := by
        intro f hf hfin
        have hQ : Def1 N (fun j => j ⊆ₘ i₀ → sumM F j f ∈ₘ Ki₀) :=
          (Def1.of_def2_right i₀ def2_subM).imp
            ((Def1.mem_const Ki₀).comp_fn ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp
              defFn1_sndM))
        refine omegaM_ind hQ (fun _ => by rw [sumM_zero]; exact hKi₀.2.1) (fun j hj ih hsj => ?_)
          i₀ hi₀ω (subM_refl i₀)
        have hji₀ : j ∈ₘ i₀ := hsj j (mem_succOrdM.mpr (Or.inl rfl))
        have hjsub : j ⊆ₘ i₀ := fun z hz => hsj z (mem_succOrdM.mpr (Or.inr hz))
        have hjk : j ∈ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 i₀ hi₀k j hji₀
        have hdom : j ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hjk
        rw [sumM_succ_of_mem F hj hdom]
        exact hKi₀.2.2.2.1 _ _ (ih hjsub) (hfin j hji₀)
      -- Moreover, for every `j ∈ k` with `i₀ ∈ j`, `a = 0` AND `b(j) = 0`!
      have htail0 : ∀ j : N, j ∈ₘ k → i₀ ∈ₘ j → a.val = F.zero ∧ (b ⬝ₘ j) = F.zero := by
        intro j hjk hi₀j
        by_contra hbad
        have hjS : j ∈ₘ S' := (mem_sepM hS_def).mpr ⟨hjk, by
          by_cases ha0 : a.val = F.zero
          · exact Or.inr fun hb0 => hbad ⟨ha0, hb0⟩
          · exact Or.inl ha0⟩
        exact mem_irreflM i₀ (hi₀max j hjS i₀ hi₀j)
      -- Show `a * sumM k (t²) + sumM k (b*t) = a * sumM (succ i₀) (t²) + sumM (succ i₀) (b*t)`!
      let ft := vProdFnM F k t t; have hft := vProdFnM_isFunc F ht ht
      let fb := vProdFnM F k b t; have hfb := vProdFnM_isFunc F hbR ht
      have hsi₀_sub : succOrdM i₀ ⊆ₘ k := fun z hz => by
        rcases mem_succOrdM.mp hz with rfl | hzi₀
        · exact hi₀k
        · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 i₀ hi₀k z hzi₀
      have htail_eq : ∀ j : N, j ∈ₘ omegaM N → succOrdM i₀ ⊆ₘ j → j ⊆ₘ k →
          (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F j ft)) (sumM F j fb)) =
          (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F (succOrdM i₀) ft)) (sumM F (succOrdM i₀)
            fb)) := by
        let target := F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F (succOrdM i₀) ft)) (sumM F
          (succOrdM i₀) fb)
        have hQ : Def1 N (fun j => succOrdM i₀ ⊆ₘ j → j ⊆ₘ k →
            (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F j ft)) (sumM F j fb)) = target) := by
          have h4 : Definable N (k := 4) (fun zs =>
              sumM F (zs 0) ft = zs 1 ∧ sumM F (zs 0) fb = zs 2 ∧
              (F.mul ⬝ₘ opairM a.val (zs 1)) = zs 3 ∧ (F.add ⬝ₘ opairM (zs 3) (zs 2)) = target) :=
            (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4))
                ((DefFn2.fix_left defFn2_appM (sumSeqM F ft)).comp defFn1_sndM)).and
              ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4))
                  ((DefFn2.fix_left defFn2_appM (sumSeqM F fb)).comp defFn1_sndM)).and
                ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4))
                    (DefFn2.fix_left (ElemM.defFn2_mulF F) a.val)).and
                  (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4))
                    (Def2.of_def3_third target (ElemM.defFn2_addF F)))))
          have heq : Def1 N (fun j => (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F j ft))
            (sumM F j fb)) = target) :=
            (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => by
              constructor
              · rintro ⟨s1, s2, m1, h1, h2, h3, h4⟩
                change sumM F (xs 0) ft = s1 at h1; change sumM F (xs 0) fb = s2 at h2
                change (F.mul ⬝ₘ opairM a.val s1) = m1 at h3; change (F.add ⬝ₘ opairM m1 s2) =
                  target at h4
                subst h1; subst h2; subst h3; exact h4
              · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩
          exact (Def1.of_def2_left (succOrdM i₀) def2_subM).imp ((Def1.of_def2_right k
            def2_subM).imp heq)
        refine fun j hj => omegaM_ind hQ
          (fun h0 _ => (notMem_emptyM i₀ (h0 i₀ (mem_succOrdM.mpr (Or.inl rfl)))).elim)
          (fun m hm ih hsi₀_sm hsm_k => ?_) j hj
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hi₀ω))
            (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with hlt | heq | hgt
        · have hsi₀_m : succOrdM i₀ ⊆ₘ m := by
            rcases mem_succOrdM.mp hlt with heq | hlt'
            · rw [heq]; exact subM_refl m
            · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt'
          have hmk : m ∈ₘ k := hsm_k m (mem_succOrdM.mpr (Or.inl rfl))
          have hmsub : m ⊆ₘ k := fun z hz => hsm_k z (mem_succOrdM.mpr (Or.inr hz))
          have hi₀_m : i₀ ∈ₘ m := hsi₀_m i₀ (mem_succOrdM.mpr (Or.inl rfl))
          rcases htail0 m hmk hi₀_m with ⟨ha0, hbm0⟩
          have hd_ft : m ∈ₘ domM ft := by rw [domM_eq_of_isFuncM hft]; exact hmk
          have hd_fb : m ∈ₘ domM fb := by rw [domM_eq_of_isFuncM hfb]; exact hmk
          rw [sumM_succ_of_mem F hm hd_ft, sumM_succ_of_mem F hm hd_fb]
          have hfbm : (fb ⬝ₘ m) = F.zero := by
            rw [vProdFnM_app F hbR ht hmk, hbm0]
            exact congrArg ElemM.val (show (0 : ElemM F) * ⟨t ⬝ₘ m, appM_mem ht hmk⟩ = 0 by ring)
          have ha_el : a = 0 := ElemM.ext ha0
          have hstep : (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (F.add ⬝ₘ opairM (sumM F m ft)
            (ft ⬝ₘ m)))
              (F.add ⬝ₘ opairM (sumM F m fb) (fb ⬝ₘ m))) =
              (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (sumM F m ft)) (sumM F m fb)) := by
            rw [hfbm]
            let s1 : ElemM F := ⟨sumM F m ft, sumM_mem F hk hft m hmsub hm⟩
            let f1 : ElemM F := ⟨ft ⬝ₘ m, appM_mem hft hmk⟩
            let s2 : ElemM F := ⟨sumM F m fb, sumM_mem F hk hfb m hmsub hm⟩
            exact congrArg ElemM.val (show a * (s1 + f1) + (s2 + 0) = a * s1 + s2 by
              rw [ha_el]
              ring)
          exact hstep.trans (ih hsi₀_m hmsub)
        · rw [← heq]
        · exact (mem_irreflM _ (hsi₀_sm _ hgt)).elim
      have hcut := htail_eq k hk hsi₀_sub (subM_refl k)
      have hd_ft : i₀ ∈ₘ domM ft := by rw [domM_eq_of_isFuncM hft]; exact hi₀k
      have hd_fb : i₀ ∈ₘ domM fb := by rw [domM_eq_of_isFuncM hfb]; exact hi₀k
      rw [sumM_succ_of_mem F hi₀ω hd_ft, sumM_succ_of_mem F hi₀ω hd_fb] at hcut
      -- Unpack `a * t(i₀)² + b(i₀) * t(i₀) + c' = 0` over `Ki₀`!
      have hi₀_sub : i₀ ⊆ₘ k := (isOrdinalM_mem omegaM_isOrdinal hk).1 i₀ hi₀k
      let s_t : ElemM F := ⟨sumM F i₀ ft, sumM_mem F hk hft i₀ hi₀_sub hi₀ω⟩
      let s_b : ElemM F := ⟨sumM F i₀ fb, sumM_mem F hk hfb i₀ hi₀_sub hi₀ω⟩
      let x₀ : ElemM F := ⟨t ⬝ₘ i₀, appM_mem ht hi₀k⟩
      let b₀ : ElemM F := ⟨b ⬝ₘ i₀, appM_mem hbR hi₀k⟩
      have hquad : a * (x₀ * x₀) + b₀ * x₀ + (a * s_t + s_b + c₀) = 0 := by
        have hcut' : a * (s_t + x₀ * x₀) + (s_b + b₀ * x₀) = a * dotElem F hk t t ht ht
          + dotElem F hk b t hbR ht := by
          apply ElemM.ext
          change (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM a.val (F.add ⬝ₘ opairM (sumM F i₀ ft)
            (F.mul ⬝ₘ opairM (t ⬝ₘ i₀) (t ⬝ₘ i₀))))
            (F.add ⬝ₘ opairM (sumM F i₀ fb) (F.mul ⬝ₘ opairM (b ⬝ₘ i₀) (t ⬝ₘ i₀)))) = _
          rw [← vProdFnM_app F ht ht hi₀k, ← vProdFnM_app F hbR ht hi₀k]
          exact hcut.symm
        linear_combination hEq + hcut'
      have hs_t_mem : s_t.val ∈ₘ Ki₀ := hsum_in_Ki₀ hft fun j hj => by
        rw [vProdFnM_app F ht ht (hi₀_sub j hj)]
        exact hKi₀.2.2.2.2.1 _ _ (ht_in_Ki₀ j hj) (ht_in_Ki₀ j hj)
      have hs_b_mem : s_b.val ∈ₘ Ki₀ := hsum_in_Ki₀ hfb fun j hj => by
        rw [vProdFnM_app F hbR ht (hi₀_sub j hj)]
        exact hKi₀.2.2.2.2.1 _ _ (hK_sub_Ki₀ _ (appM_mem hbK (hi₀_sub j hj))) (ht_in_Ki₀ j hj)
      have hc'_mem : (a * s_t + s_b + c₀).val ∈ₘ Ki₀ :=
        hKi₀.2.2.2.1 _ _ (hKi₀.2.2.2.1 _ _ (hKi₀.2.2.2.2.1 _ _ (hK_sub_Ki₀ _ haK) hs_t_mem)
          hs_b_mem) (hK_sub_Ki₀ _ hc₀K)
      have hne_coeff : a ≠ 0 ∨ b₀ ≠ 0 ∨ a * s_t + s_b + c₀ ≠ 0 := by
        rcases hi₀_bad with h | h
        · exact Or.inl fun he => h (congrArg ElemM.val he)
        · exact Or.inr (Or.inl fun he => h (congrArg ElemM.val he))
      have hx₀_in : x₀.val ∈ₘ Ki₀ :=
        hKi₀.quad_root_mem (hK_sub_Ki₀ _ haK) (hK_sub_Ki₀ _ (appM_mem hbK hi₀k)) hc'_mem hne_coeff
          hquad
      exact (ht_prop i₀ hi₀k).2.2 hx₀_in
    refine ⟨fun hkne => ?_, fun i hi => (hall i hi).2, ?_⟩
    · have hex : ∃ i : N, i ∈ₘ k := by
        by_contra h0; push Not at h0
        exact hkne (extM fun z => ⟨fun hz => (h0 z hz).elim, fun hz => (notMem_emptyM z hz).elim⟩)
      rcases hex with ⟨i, hi⟩; exact (hall i hi).1
    · have hsum_b0 : dotElem F hk b t hbR ht = 0 := by
        apply ElemM.ext
        have hz : sumM F k (vProdFnM F k b t) = sumM F k (vZeroM F k) :=
          sumM_congr F hk (vProdFnM_isFunc F hbR ht) (vZeroM_isFunc F k) fun i hi => by
            rw [vProdFnM_app F hbR ht hi, (hall i hi).2, vZeroM_app F hi]
            exact congrArg ElemM.val (show (0 : ElemM F) * ⟨t ⬝ₘ i, appM_mem ht hi⟩ = 0 by ring)
        change sumM F k (vProdFnM F k b t) = F.zero; rw [hz]
        exact (sumM_eq_zero_iff F hk (vZeroM_isFunc F k) (fun i hi => by
          rw [vZeroM_app F hi]; exact F.le_refl _ F.zero_mem)).mpr fun i hi => vZeroM_app F hi
      have ha_term : a * dotElem F hk t t ht ht = 0 := by
        by_cases hk0 : k = emptyM N
        · have hd0 : dotElem F hk t t ht ht = 0 := by
            apply ElemM.ext; change sumM F k (vProdFnM F k t t) = F.zero; rw [hk0, sumM_zero]
          rw [hd0, mul_zero]
        · have hex : ∃ i : N, i ∈ₘ k := by
            by_contra h0; push Not at h0
            exact hk0 (extM fun z => ⟨fun hz => (h0 z hz).elim, fun hz => (notMem_emptyM z
              hz).elim⟩)
          rcases hex with ⟨i, hi⟩; rw [(hall i hi).1, zero_mul]
      linear_combination hEq - ha_term - hsum_b0

end KunenAlgebra

end Internal
end Erdos1127
