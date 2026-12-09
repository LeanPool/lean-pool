/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.KunenGramSchmidt

/-!
# Internal Rational Open Balls, `K`-Loci, Minimal Loci, and Generic Points Inside `N ⊨ ZFC`

Working over an internal complete ordered field `F : CompleteOrderedFieldM N` and positive
dimension `dim ∈ₘ omegaM N` (`dim ≠ emptyM N`):

1. **Rational Open Balls `RatBallSetM F dim`**:
   countable enumeration `exists_ballEnumM` repeating every ball infinitely often, and
   `exists_small_ratBallM` finding arbitrarily small rational balls around any point.
2. **Internal `K`-Loci `LocusSetM F dim K`**:
   concrete 4-tuples `⟨d, base, basis, radOpt⟩` representing affine subspaces (`radOpt = ∅`) and
   sub-spheres (`radOpt = {R0}`), countability, monotonicity, limit-stage reflection, and
   `exists_minLocusM` (minimal `K`-locus containing any `x ∉ K^dim`).
3. **Geometric Safety Lemmas**:
   `miracle_safetyM`, `axis_disjoint_validBallM`, `sub_locus_validBallM`,
   `exists_generic_pointM` (via stereographic projection & `exists_quad_indep_tupleM`), and
   `exists_non_isosceles_tripleM` (1D rational curve avoiding finite sets and ≤ 6 quadratic roots).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section KunenLocus

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-! ### 1. Internal Rational Open Balls `RatBallSetM F dim` -/

/-- Positive internal rationals `ratPosSetM F ⊆ ratSetM F`. -/
noncomputable def ratPosSetM (F : CompleteOrderedFieldM N) : N :=
  sepM (ratSetM F) ((Def1.of_def2_left F.zero (ElemM.def2_leF F)).and (Def1.eq_const F.zero).not)

lemma mem_ratPosSetM {F : CompleteOrderedFieldM N} {r : N} :
    r ∈ₘ ratPosSetM F ↔ r ∈ₘ ratSetM F ∧ opairM F.zero r ∈ₘ F.le ∧ r ≠ F.zero := by
  unfold ratPosSetM; rw [mem_sepM]

lemma one_mem_ratPosSetM (F : CompleteOrderedFieldM N) : F.one ∈ₘ ratPosSetM F := by
  have h1q : F.one ∈ₘ ratSetM F := by
    refine mem_ratSetM.mpr ⟨F.one_mem, succOrdM (emptyM N), emptyM N, succOrdM (emptyM N),
      mem_omegaM_succ mem_omegaM_zero, mem_omegaM_zero, mem_omegaM_succ mem_omegaM_zero,
      fun h0 => by
        have h1 : emptyM N ∈ₘ succOrdM (emptyM N) := mem_succOrdM.mpr (Or.inl rfl)
        rw [h0] at h1; exact notMem_emptyM (emptyM N) h1, ?_⟩
    have h1 : natToF F (mem_omegaM_succ mem_omegaM_zero) = 1 := by
      rw [natToF_succ F mem_omegaM_zero, natToF_zero, zero_add]
    rw [h1, natToF_zero, sub_zero, div_self one_ne_zero]; rfl
  exact mem_ratPosSetM.mpr ⟨h1q, le_of_lt (zero_lt_one (α := ElemM F)), F.zero_ne_one.symm⟩

/-- Internal set of rational open balls `⟨center, radius⟩ ∈ (ratSetM F)^dim × ratPosSetM F`. -/
noncomputable def RatBallSetM (F : CompleteOrderedFieldM N) (dim : N) : N :=
  funsM dim (ratSetM F) ×ₘ ratPosSetM F

/-- Membership `x ∈ B` (`sqDist x center < rad²`) for `x ∈ funsM dim F.R` and `B ∈ RatBallSetM F
  dim`. -/
def MemBallM (F : CompleteOrderedFieldM N) (dim x B : N) : Prop :=
  x ∈ₘ funsM dim F.R ∧ B ∈ₘ RatBallSetM F dim ∧
  opairM (sqDistM F dim x (fstM B)) (F.mul ⬝ₘ opairM (sndM B) (sndM B)) ∈ₘ F.le ∧
  sqDistM F dim x (fstM B) ≠ (F.mul ⬝ₘ opairM (sndM B) (sndM B))

lemma def3_sqDistM_on (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def3 N (fun x y s => x ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ sqDistM F dim x y = s) := by
  have h4 : Definable N (k := 4) (fun zs =>
      zs 0 ∈ₘ funsM dim F.R ∧ zs 1 ∈ₘ funsM dim F.R ∧ vSubM F dim (zs 0) (zs 1) = zs 3 ∧
      (zs 3 ∈ₘ funsM dim F.R ∧ zs 3 ∈ₘ funsM dim F.R ∧ dotM F dim (zs 3) (zs 3) = zs 2)) :=
    (Definable.reindex (g := (![0] : Fin 1 → Fin 4)) (Def1.mem_const (funsM dim F.R))).and
      ((Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const (funsM dim F.R))).and
        ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) (defFn2_vSubM F dim)).and
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4))
            (show Def2 N (fun d s => d ∈ₘ funsM dim F.R ∧ d ∈ₘ funsM dim F.R ∧ dotM F dim d d =
              s) from
              (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) (def3_dotM_on F
                hdim)).iff_of_equiv fun _ => by simp))))
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨d, hx, hy, hd, _, _, hdot⟩; change vSubM F dim (xs 0) (xs 1) = d at hd; subst hd;
      exact ⟨hx, hy, hdot⟩
    · rintro ⟨hx, hy, hs⟩
      exact ⟨vSubM F dim (xs 0) (xs 1), hx, hy, rfl,
        mem_funsM.mpr (vSubM_isFunc F (mem_funsM.mp hx) (mem_funsM.mp hy)),
        mem_funsM.mpr (vSubM_isFunc F (mem_funsM.mp hx) (mem_funsM.mp hy)), hs⟩

lemma def2_memBallM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def2 N (fun x B => MemBallM F dim x B) := by
  have h6 : Definable N (k := 6) (fun zs =>
      zs 0 ∈ₘ funsM dim F.R ∧ zs 1 ∈ₘ RatBallSetM F dim ∧
      fstM (zs 1) = zs 2 ∧ sndM (zs 1) = zs 3 ∧
      (zs 0 ∈ₘ funsM dim F.R ∧ zs 2 ∈ₘ funsM dim F.R ∧ sqDistM F dim (zs 0) (zs 2) = zs 4) ∧
      (F.mul ⬝ₘ opairM (zs 3) (zs 3)) = zs 5 ∧
      opairM (zs 4) (zs 5) ∈ₘ F.le ∧ zs 4 ≠ zs 5) :=
    (Definable.reindex (g := (![0] : Fin 1 → Fin 6)) (Def1.mem_const (funsM dim F.R))).and
      ((Definable.reindex (g := (![1] : Fin 1 → Fin 6)) (Def1.mem_const (RatBallSetM F dim))).and
        ((Definable.reindex (g := (![1, 2] : Fin 2 → Fin 6)) defFn1_fstM).and
          ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 6)) defFn1_sndM).and
            ((Definable.reindex (g := (![0, 2, 4] : Fin 3 → Fin 6)) (def3_sqDistM_on F hdim)).and
              ((Definable.reindex (g := (![3, 3, 5] : Fin 3 → Fin 6)) (ElemM.defFn2_mulF F)).and
                ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) (ElemM.def2_leF F)).and
                  (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) Def2.eq.not)))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨q, r, sd, r2, hx, hB, hq, hr, ⟨_, _, hsd⟩, hr2, hle, hne⟩
      change fstM (xs 1) = q at hq; change sndM (xs 1) = r at hr
      change sqDistM F dim (xs 0) q = sd at hsd
      change (F.mul ⬝ₘ opairM r r) = r2 at hr2
      subst hq; subst hr; subst hsd; subst hr2
      exact ⟨hx, hB, hle, hne⟩
    · rintro ⟨hx, hB, hle, hne⟩
      have hqR : fstM (xs 1) ∈ₘ funsM dim F.R := by
        rcases mem_prodM.mp hB with ⟨q, hq, r, _, heq⟩
        rw [heq, fstM_opairM]
        exact mem_funsM.mpr ⟨fun p hp => by
          rcases mem_prodM.mp ((mem_funsM.mp hq).1 p hp) with ⟨i, hi, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, ratSetM_sub F y hy⟩,
          fun i hi => by rcases (mem_funsM.mp hq).2 i hi with ⟨y, hy, h1, h2⟩; exact ⟨y,
            ratSetM_sub F y hy, h1, h2⟩⟩
      exact ⟨fstM (xs 1), sndM (xs 1), sqDistM F dim (xs 0) (fstM (xs 1)),
        F.mul ⬝ₘ opairM (sndM (xs 1)) (sndM (xs 1)), hx, hB, rfl, rfl, ⟨hx, hqR, rfl⟩, rfl, hle,
          hne⟩

/-- If `CardLeM A ω`, then for every `k ∈ ω`, `CardLeM (funsM k A) ω` (via `funsM k A ⊆ finSubM
  (k × A)`). -/
lemma cardLeM_funsM_omega {A k : N} (hA : CardLeM A (omegaM N)) (hk : k ∈ₘ omegaM N) :
    CardLeM (funsM k A) (omegaM N) := by
  have hsub : funsM k A ⊆ₘ finSubM (k ×ₘ A) := fun f hf => by
    have hfn := mem_funsM.mp hf
    refine mem_finSubM.mpr ⟨hfn.1, k, hk, ?_⟩
    -- Bijection `k ≃ f` via `i ↦ ⟨i, f ⬝ₘ i⟩`!
    let g := mkFuncM k (f := fun i => opairM i (f ⬝ₘ i)) (by
      have h3 : Definable N (k := 3) (fun zs => (f ⬝ₘ zs 0) = zs 2 ∧ opairM (zs 0) (zs 2) = zs 1) :=
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) (DefFn2.fix_left defFn2_appM f)).and
          (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_opairM)
      exact (Definable.ex h3).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨y, h1, h2⟩; change (f ⬝ₘ xs 0) = y at h1; subst h1; exact h2
        · intro h; exact ⟨f ⬝ₘ xs 0, rfl, h⟩)
    have hg_fn : IsFuncM g k f := mkFuncM_isFunc _ fun i hi => opairM_appM_mem hfn hi
    have hg_bij : IsBijM g k f := by
      refine ⟨⟨hg_fn, fun i hi j hj hEq => ?_⟩, fun p hp => ?_⟩
      · rw [mkFuncM_app' hg_fn hi, mkFuncM_app' hg_fn hj] at hEq
        exact (opairM_inj hEq).1
      · rcases mem_prodM.mp (hfn.1 p hp) with ⟨i, hi, y, _, rfl⟩
        have hy : (f ⬝ₘ i) = y := appM_eq_of_mem hfn hp
        exact ⟨i, hi, (mkFuncM_app' hg_fn hi).trans (by rw [hy])⟩
    exact cardEqM_symm ⟨g, hg_bij⟩
  have hprod : CardLeM (k ×ₘ A) (omegaM N) :=
    cardLeM_prod omega_isInfCardinal (cardLeM_of_subM (omegaM_isOrdinal.1 k hk)) hA
  exact cardLeM_trans (cardLeM_of_subM hsub) (cardLeM_finSubM omega_isInfCardinal hprod)

lemma cardLeM_ratBallSetM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    CardLeM (RatBallSetM F dim) (omegaM N) :=
  cardLeM_prod omega_isInfCardinal (cardLeM_funsM_omega (cardLeM_ratSetM F) hdim)
    (cardLeM_trans (cardLeM_of_subM (fun _ h => (mem_ratPosSetM.mp h).1)) (cardLeM_ratSetM F))

/-- Existence of a countable enumeration `U : ω → RatBallSetM F dim` repeating every rational ball
infinitely often. -/
theorem exists_ballEnumM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    ∃ U : N, IsFuncM U (omegaM N) (RatBallSetM F dim) ∧
      ∀ B : N, B ∈ₘ RatBallSetM F dim → ∀ j : N, j ∈ₘ omegaM N →
        ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B := by
  -- Pick a default ball `B₀ = ⟨vZeroM, 1⟩ ∈ RatBallSetM F dim`.
  have h0q : F.zero ∈ₘ ratSetM F := mem_ratSetM.mpr
    ⟨F.zero_mem, emptyM N, emptyM N, succOrdM (emptyM N), mem_omegaM_zero, mem_omegaM_zero,
      mem_omegaM_succ mem_omegaM_zero,
      fun h0 => by
        have h1 : emptyM N ∈ₘ succOrdM (emptyM N) := mem_succOrdM.mpr (Or.inl rfl)
        rw [h0] at h1; exact notMem_emptyM (emptyM N) h1,
      by rw [natToF_zero, sub_self, zero_div]; rfl⟩
  let B₀ := opairM (vZeroM F dim) F.one
  have hB₀ : B₀ ∈ₘ RatBallSetM F dim :=
    opairM_mem_prodM.mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _ fun _ _ => h0q), one_mem_ratPosSetM F⟩
  -- Since `|RatBallSetM| ≤ ω`, pick an injection `ι : RatBallSetM ↪ ω`, and invert it to a
  -- surjection `g : ω → RatBallSetM`!
  rcases cardLeM_ratBallSetM F hdim with ⟨ι, hι⟩
  have hU_fn_def : DefFn1 N (fun n => by
      classical exact if h : ∃ B : N, B ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B) = n
        then Classical.choose h else B₀) := by
    have h1 : Def2 N (fun n B => B ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B) = n) :=
      (Def2.of_def1_right (Def1.mem_const (RatBallSetM F dim))).and (DefFn2.fix_left defFn2_appM
        ι).swap
    have h2 : Def2 N (fun n B => (¬ ∃ B' : N, B' ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B') = n) ∧ B = B₀) :=
      (Def2.of_def1_left (Def1.ex_of_def2 h1).not).and (Def2.of_def1_right (Def1.eq_const B₀))
    refine (h1.or h2).iff_of_equiv fun n B => by
      classical
      dsimp only
      by_cases h : ∃ B' : N, B' ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B') = n
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        have hspec := Classical.choose_spec h
        constructor
        · rintro (⟨hB, heq⟩ | ⟨hnot, _⟩)
          · exact hι.2 _ hspec.1 _ hB (hspec.2.trans heq.symm)
          · exact (hnot h).elim
        · rintro rfl; exact Or.inl hspec
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        constructor
        · rintro (hB | ⟨_, heq⟩)
          · exact (h ⟨B, hB⟩).elim
          · exact heq.symm
        · intro heq; exact Or.inr ⟨h, heq.symm⟩
  let g := mkFuncM (omegaM N) hU_fn_def
  have hg_fn : IsFuncM g (omegaM N) (RatBallSetM F dim) := mkFuncM_isFunc hU_fn_def fun n _ => by
    classical by_cases h : ∃ B : N, B ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B) = n
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (Classical.choose_spec h).1
    · rw [dite_eq_right_of_eq_false (eq_false h)]; exact hB₀
  have hg_surj : ∀ B : N, B ∈ₘ RatBallSetM F dim → ∃ n : N, n ∈ₘ omegaM N ∧ (g ⬝ₘ n) = B :=
    fun B hB => by
    refine ⟨ι ⬝ₘ B, appM_mem hι.1 hB, ?_⟩
    rw [mkFuncM_app' hg_fn (appM_mem hι.1 hB)]
    classical
    have hex : ∃ B' : N, B' ∈ₘ RatBallSetM F dim ∧ (ι ⬝ₘ B') = (ι ⬝ₘ B) := ⟨B, hB, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hι.2 _ (Classical.choose_spec hex).1 B hB (Classical.choose_spec hex).2
  -- Compose with a bijection `e : ω ≃ ω × ω` and its inverse `eInv : ω × ω ≃ ω` (`hessenberg_mul`)!
  rcases hessenberg_mul (omegaM N) omega_isInfCardinal with ⟨eInv, heInv_bij⟩
  rcases cardEqM_symm ⟨eInv, heInv_bij⟩ with ⟨e, he_bij⟩
  -- Better: directly invert `eInv` via `invFuncM eInv` or just use `eInv` on `(n, t)` with `e` =
  -- inverse of `eInv`:
  -- Use `eInv`'s explicit inverse `e = { opairM y x | opairM x y ∈ eInv }`!
  have he_def : Def1 N (fun p => ∃ a b : N, opairM b a = p ∧ opairM a b ∈ₘ eInv) := by
    have h4 : Definable N (k := 4) (fun zs => opairM (zs 2) (zs 1) = zs 0 ∧ opairM (zs 1) (zs 2) =
      zs 3 ∧ zs 3 ∈ₘ eInv) :=
      (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 4)) defFn2_opairM).and
        ((Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
          (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const eInv)))
    exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, q, h1, h2, h3⟩; change opairM a b = q at h2; subst h2; exact ⟨a, b, h1, h3⟩
      · rintro ⟨a, b, h1, h3⟩; exact ⟨a, b, opairM a b, h1, rfl, h3⟩
  let e' := sepM (omegaM N ×ₘ (omegaM N ×ₘ omegaM N)) he_def
  have he'_fn : IsFuncM e' (omegaM N) (omegaM N ×ₘ omegaM N) := by
    refine ⟨fun p hp => (mem_sepM he_def).mp hp |>.1, fun k hk => ?_⟩
    rcases heInv_bij.2 k hk with ⟨ab, hab, heq⟩
    refine ⟨ab, hab, (mem_sepM he_def).mpr ⟨opairM_mem_prodM.mpr ⟨hk, hab⟩, ab, k, rfl,
      heq ▸ opairM_appM_mem heInv_bij.1.1 hab⟩,
      fun y hy => ?_⟩
    rcases ((mem_sepM he_def).mp hy).2 with ⟨a, b, hop, hmem⟩
    rcases opairM_inj hop with ⟨rfl, rfl⟩
    have ha_dom : a ∈ₘ omegaM N ×ₘ omegaM N := (opairM_mem_prodM.mp (heInv_bij.1.1.1 _ hmem)).1
    exact heInv_bij.1.2 a ha_dom ab hab ((appM_eq_of_mem heInv_bij.1.1 hmem).trans heq.symm)
  have he'_inv : ∀ ab : N, ab ∈ₘ omegaM N ×ₘ omegaM N → (e' ⬝ₘ (eInv ⬝ₘ ab)) = ab := fun ab hab =>
    appM_eq_of_mem he'_fn ((mem_sepM he_def).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem heInv_bij.1.1
      hab, hab⟩,
      ab, eInv ⬝ₘ ab, rfl, opairM_appM_mem heInv_bij.1.1 hab⟩)
  have hcomp_def : DefFn1 N (fun k => g ⬝ₘ fstM (e' ⬝ₘ k)) :=
    ((DefFn2.fix_left defFn2_appM e').comp defFn1_fstM).comp (DefFn2.fix_left defFn2_appM g)
  let U := mkFuncM (omegaM N) hcomp_def
  have hU_fn : IsFuncM U (omegaM N) (RatBallSetM F dim) := mkFuncM_isFunc hcomp_def fun k hk =>
    appM_mem hg_fn (by
      rcases mem_prodM.mp (appM_mem he'_fn hk) with ⟨a, ha, b, _, hEq⟩
      rw [hEq, fstM_opairM]; exact ha)
  refine ⟨U, hU_fn, fun B hB j hj => ?_⟩
  rcases hg_surj B hB with ⟨n, hn, hgn⟩
  have hex_t : ∃ t : N, t ∈ₘ omegaM N ∧ ¬ ((eInv ⬝ₘ opairM n t) ∈ₘ j) := by
    by_contra hall; push Not at hall
    have hf_def : DefFn1 N (fun t => eInv ⬝ₘ opairM n t) :=
      (DefFn2.fix_left defFn2_opairM n).comp (DefFn2.fix_left defFn2_appM eInv)
    let f := mkFuncM (omegaM N) hf_def
    have hf_fn : IsFuncM f (omegaM N) j := mkFuncM_isFunc hf_def fun t ht => hall t ht
    have hf_inj : IsInjM f (omegaM N) j := ⟨hf_fn, fun t₁ ht₁ t₂ ht₂ hEq => by
      rw [mkFuncM_app' hf_fn ht₁, mkFuncM_app' hf_fn ht₂] at hEq
      have h1 := heInv_bij.1.2 (opairM n t₁) (opairM_mem_prodM.mpr ⟨hn, ht₁⟩)
        (opairM n t₂) (opairM_mem_prodM.mpr ⟨hn, ht₂⟩) hEq
      exact (opairM_inj h1).2⟩
    exact not_cardLeM_of_ord_lt omegaM_isCardinal hj ⟨f, hf_inj⟩
  rcases hex_t with ⟨t, ht, hnot⟩
  let k := eInv ⬝ₘ opairM n t
  have hk : k ∈ₘ omegaM N := appM_mem heInv_bij.1.1 (opairM_mem_prodM.mpr ⟨hn, ht⟩)
  have hjk : j ⊆ₘ k := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj) (isOrdinalM_mem omegaM_isOrdinal
      hk) with hlt | heq | hgt
    · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 j hlt
    · rw [heq]; exact subM_refl k
    · exact (hnot hgt).elim
  refine ⟨k, hk, hjk, ?_⟩
  rw [mkFuncM_app' hU_fn hk, he'_inv (opairM n t) (opairM_mem_prodM.mpr ⟨hn, ht⟩), fstM_opairM, hgn]

/-- Upper bound on a finite sum of bounded terms: if `∀ i ∈ k, f(i) ≤ C`, then `∑_{i<k} f(i) ≤ k *
  C`. -/
lemma sumM_le_mul_const (F : CompleteOrderedFieldM N) {k f : N} (hk : k ∈ₘ omegaM N)
    (hf : IsFuncM f k F.R) (C : ElemM F)
    (hle : ∀ i : N, (hi : i ∈ₘ k) → (⟨f ⬝ₘ i, appM_mem hf hi⟩ : ElemM F) ≤ C) :
    sumElem F hk hf ≤ natToF F hk * C := by
  have hP : Def1 N (fun j => j ⊆ₘ k →
      opairM (sumM F j f) (F.mul ⬝ₘ opairM (natEmbedFunc F ⬝ₘ j) C.val) ∈ₘ F.le) := by
    have h4 : Definable N (k := 4) (fun zs =>
        sumM F (zs 0) f = zs 1 ∧ (natEmbedFunc F ⬝ₘ zs 0) = zs 2 ∧
        (F.mul ⬝ₘ opairM (zs 2) C.val) = zs 3 ∧ opairM (zs 1) (zs 3) ∈ₘ F.le) :=
      (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4))
          ((DefFn2.fix_left defFn2_appM (sumSeqM F f)).comp defFn1_sndM)).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM
          (natEmbedFunc F))).and
          ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) (DefFn2.fix_right
            (ElemM.defFn2_mulF F) C.val)).and
            (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) (ElemM.def2_leF F))))
    exact (Def1.of_def2_right k def2_subM).imp ((Definable.ex (Definable.ex (Definable.ex
      h4))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨s, nj, pr, h1, h2, h3, h4⟩
        change sumM F (xs 0) f = s at h1; change (natEmbedFunc F ⬝ₘ xs 0) = nj at h2
        change (F.mul ⬝ₘ opairM nj C.val) = pr at h3; subst h1; subst h2; subst h3; exact h4
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
  change opairM (sumM F k f) (F.mul ⬝ₘ opairM (natEmbedFunc F ⬝ₘ k) C.val) ∈ₘ F.le
  refine omegaM_ind hP (fun _ => ?_) (fun i hi ih hsi => ?_) k hk (subM_refl k)
  · rw [sumM_zero, (natEmbedFunc_spec F).2.1]
    have h0 : (0 : ElemM F) ≤ 0 * C := by rw [zero_mul]
    exact (ElemM.le_iff_val 0 (0 * C)).mp h0
  · have hik : i ∈ₘ k := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ k := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    have hdom : i ∈ₘ domM f := by rw [domM_eq_of_isFuncM hf]; exact hik
    rw [sumM_succ_of_mem F hi hdom, (natEmbedFunc_spec F).2.2 i hi]
    let si : ElemM F := ⟨sumM F i f, sumM_mem F hk hf i hisub hi⟩
    let fi : ElemM F := ⟨f ⬝ₘ i, appM_mem hf hik⟩
    let ni : ElemM F := natToF F hi
    have h1 : si ≤ ni * C := ih hisub
    have h2 : fi ≤ C := hle i hik
    have h3 : si + fi ≤ (ni + 1) * C := by linarith
    exact (ElemM.le_iff_val (si + fi) ((ni + 1) * C)).mp h3

/-- Every point `x ∈ funsM dim F.R` lies in an arbitrarily small rational open ball `B`
  (`sndM B < ε`). -/
theorem exists_small_ratBallM (F : CompleteOrderedFieldM N) {dim x : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) {ε : ElemM F} (hε : 0 < ε) :
    ∃ q r : N, q ∈ₘ funsM dim (ratSetM F) ∧ r ∈ₘ ratPosSetM F ∧
      MemBallM F dim x (opairM q r) ∧ opairM r ε.val ∈ₘ F.le ∧ r ≠ ε.val := by
  -- Pick rational `r ∈ (0, ε)` via `ratSetM_dense`.
  obtain ⟨rEl, hrQ, hr_pos, hr_lt⟩ := ratSetM_dense F hε
  have hr_posSet : rEl.val ∈ₘ ratPosSetM F :=
    mem_ratPosSetM.mpr ⟨hrQ, le_of_lt hr_pos, fun h0 => ne_of_gt hr_pos (ElemM.ext h0)⟩
  -- Pick `δ := r / (natToF dim + 2) > 0` so `dim * δ² < r²`.
  have hdim_nn : (0 : ElemM F) ≤ natToF F hdim := natToF_nonneg F hdim
  have hden_pos : (0 : ElemM F) < natToF F hdim + 2 := by linarith [zero_lt_one (α := ElemM F)]
  let δ : ElemM F := rEl / (natToF F hdim + 2)
  have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
  -- Fix a well-ordering `e : α ≃ ratSetM F` so we can deterministically choose `q_i ∈ (x_i - δ,
  -- x_i + δ)`.
  obtain ⟨α, hα_ord, e, he_bij⟩ := well_order_exists (ratSetM F)
  let Good : N → N → Prop := fun i β => β ∈ₘ α ∧
      opairM (F.add ⬝ₘ opairM (x ⬝ₘ i) (-δ).val) (e ⬝ₘ β) ∈ₘ F.le ∧
      (F.add ⬝ₘ opairM (x ⬝ₘ i) (-δ).val) ≠ (e ⬝ₘ β) ∧
      opairM (e ⬝ₘ β) (F.add ⬝ₘ opairM (x ⬝ₘ i) δ.val) ∈ₘ F.le ∧
      (e ⬝ₘ β) ≠ (F.add ⬝ₘ opairM (x ⬝ₘ i) δ.val)
  have hGood_def : Def2 N Good := by
    have h6 : Definable N (k := 6) (fun zs =>
        zs 1 ∈ₘ α ∧ (x ⬝ₘ zs 0) = zs 2 ∧ (e ⬝ₘ zs 1) = zs 3 ∧
        (F.add ⬝ₘ opairM (zs 2) (-δ).val) = zs 4 ∧ (F.add ⬝ₘ opairM (zs 2) δ.val) = zs 5 ∧
        opairM (zs 4) (zs 3) ∈ₘ F.le ∧ zs 4 ≠ zs 3 ∧
        opairM (zs 3) (zs 5) ∈ₘ F.le ∧ zs 3 ≠ zs 5) :=
      (Definable.reindex (g := (![1] : Fin 1 → Fin 6)) (Def1.mem_const α)).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 6)) (DefFn2.fix_left defFn2_appM x)).and
          ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 6)) (DefFn2.fix_left defFn2_appM e)).and
            ((Definable.reindex (g := (![2, 4] : Fin 2 → Fin 6)) (DefFn2.fix_right
              (ElemM.defFn2_addF F) (-δ).val)).and
              ((Definable.reindex (g := (![2, 5] : Fin 2 → Fin 6)) (DefFn2.fix_right
                (ElemM.defFn2_addF F) δ.val)).and
                ((Definable.reindex (g := (![4, 3] : Fin 2 → Fin 6)) (ElemM.def2_leF F)).and
                  ((Definable.reindex (g := (![4, 3] : Fin 2 → Fin 6)) Def2.eq.not).and
                    ((Definable.reindex (g := (![3, 5] : Fin 2 → Fin 6)) (ElemM.def2_leF F)).and
                      (Definable.reindex (g := (![3, 5] : Fin 2 → Fin 6)) Def2.eq.not))))))))
    exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨xi, eb, lo, hi, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        change (x ⬝ₘ xs 0) = xi at h2; change (e ⬝ₘ xs 1) = eb at h3
        change (F.add ⬝ₘ opairM xi (-δ).val) = lo at h4; change (F.add ⬝ₘ opairM xi δ.val) =
          hi at h5
        subst h2; subst h3; subst h4; subst h5; exact ⟨h1, h6, h7, h8, h9⟩
      · rintro ⟨h1, h6, h7, h8, h9⟩; exact ⟨_, _, _, _, h1, rfl, rfl, rfl, rfl, h6, h7, h8, h9⟩
  let Least : N → N → Prop := fun i β => Good i β ∧ ∀ γ : N, γ ∈ₘ β → ¬ Good i γ
  have hLeast_def : Def2 N Least :=
    hGood_def.and (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02
      hGood_def).not))
  have hEx : ∀ i : N, i ∈ₘ dim → ∃ β : N, IsOrdinalM β ∧ Good i β := fun i hi => by
    let xi : ElemM F := ⟨x ⬝ₘ i, appM_mem hx hi⟩
    have hlt : xi + (-δ) < xi + δ := by linarith
    obtain ⟨qEl, hqQ, hlo, hhi⟩ := ratSetM_dense F hlt
    obtain ⟨β, hβα, heβ⟩ := he_bij.2 qEl.val hqQ
    refine ⟨β, isOrdinalM_mem hα_ord hβα, hβα, ?_⟩
    have hlo' : (xi + (-δ)) ≤ qEl := le_of_lt hlo
    have hhi' : qEl ≤ (xi + δ) := le_of_lt hhi
    rw [heβ]
    exact ⟨hlo', fun h => ne_of_lt hlo (ElemM.ext h), hhi', fun h => ne_of_lt hhi (ElemM.ext h)⟩
  let βOf : N → N := fun i => by
    classical exact if h : ∃ β : N, Least i β then Classical.choose h else emptyM N
  have hβOf_def : DefFn1 N βOf := by
    have hNone : Def2 N (fun i y => (¬ ∃ β : N, Least i β) ∧ y = emptyM N) :=
      (Def2.of_def1_left (Def1.ex_of_def2 hLeast_def).not).and (Def2.of_def1_right (Def1.eq_const
        (emptyM N)))
    refine (hLeast_def.or hNone).iff_of_equiv fun i y => by
      classical
      dsimp only [βOf]
      by_cases h : ∃ β : N, Least i β
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        have hs := Classical.choose_spec h
        constructor
        · rintro (hy | ⟨hnot, _⟩)
          · rcases ord_trichotomy (isOrdinalM_mem hα_ord hs.1.1) (isOrdinalM_mem hα_ord
            hy.1.1) with hlt | heq | hgt
            · exact (hy.2 _ hlt hs.1).elim
            · exact heq
            · exact (hs.2 _ hgt hy.1).elim
          · exact (hnot h).elim
        · rintro rfl; exact Or.inl hs
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        constructor
        · rintro (hy | ⟨_, heq⟩)
          · exact (h ⟨y, hy⟩).elim
          · exact heq.symm
        · intro heq; exact Or.inr ⟨h, heq.symm⟩
  have hq_fn_def : DefFn1 N (fun i => e ⬝ₘ βOf i) :=
    hβOf_def.comp (DefFn2.fix_left defFn2_appM e)
  let q := mkFuncM dim hq_fn_def
  have hβ_spec : ∀ i : N, i ∈ₘ dim → Good i (βOf i) := fun i hi => by
    obtain ⟨β, _, hβg, hβmin⟩ := ord_least (Def1.of_def2_left i hGood_def) (hEx i hi)
    have hex : ∃ β : N, Least i β := ⟨β, hβg, hβmin⟩
    classical
    dsimp only [βOf]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (Classical.choose_spec hex).1
  have hq_fnQ : IsFuncM q dim (ratSetM F) :=
    mkFuncM_isFunc hq_fn_def fun i hi => appM_mem he_bij.1.1 (hβ_spec i hi).1
  have hq_fnR : IsFuncM q dim F.R :=
    mkFuncM_isFunc hq_fn_def fun i hi => ratSetM_sub F _ (appM_mem he_bij.1.1 (hβ_spec i hi).1)
  refine ⟨q, rEl.val, mem_funsM.mpr hq_fnQ, hr_posSet, ?_, le_of_lt hr_lt, fun h => ne_of_lt hr_lt
    (ElemM.ext h)⟩
  -- Prove `sqDist x q < r²`.
  have hdiff_fn := vSubM_isFunc F hx hq_fnR
  have hsq_fn := vProdFnM_isFunc F hdiff_fn hdiff_fn
  have hbound : sumElem F hdim hsq_fn ≤ natToF F hdim * (δ * δ) :=
    sumM_le_mul_const F hdim hsq_fn (δ * δ) fun i hi => by
      let xi : ElemM F := ⟨x ⬝ₘ i, appM_mem hx hi⟩
      let qi : ElemM F := ⟨q ⬝ₘ i, appM_mem hq_fnR hi⟩
      have hqi_eq : qi.val = (e ⬝ₘ βOf i) := mkFuncM_app' hq_fnR hi
      have hsp := hβ_spec i hi
      have hlo_le : xi + (-δ) ≤ qi := by change opairM _ qi.val ∈ₘ F.le; rw [hqi_eq]; exact hsp.2.1
      have hhi_le : qi ≤ xi + δ := by change opairM qi.val _ ∈ₘ F.le; rw [hqi_eq]; exact hsp.2.2.2.1
      have hlo : xi + (-δ) < qi := lt_of_le_of_ne hlo_le (fun h => hsp.2.2.1 (by
        rw [← hqi_eq]
        exact congrArg ElemM.val h))
      have hhi : qi < xi + δ := lt_of_le_of_ne hhi_le (fun h => hsp.2.2.2.2 (by
        rw [← hqi_eq]
        exact congrArg ElemM.val h))
      have hterm : (⟨vProdFnM F dim (vSubM F dim x q) (vSubM F dim x q) ⬝ₘ i, appM_mem hsq_fn hi⟩
        : ElemM F) =
          (xi - qi) * (xi - qi) := by
        apply ElemM.ext
        change (vProdFnM F dim (vSubM F dim x q) (vSubM F dim x q) ⬝ₘ i) = ((xi - qi) *
          (xi - qi)).val
        rw [vProdFnM_app F hdiff_fn hdiff_fn hi]
        have hsub_val : (vSubM F dim x q ⬝ₘ i) = (xi - qi).val := congrArg ElemM.val (vSubM_app F
          hx hq_fnR hi)
        rw [hsub_val]; rfl
      rw [hterm]
      have h1 : -δ < xi - qi := by linarith
      have h2 : xi - qi < δ := by linarith
      nlinarith
  have hsd_lt : sqDistElem F hdim x q hx hq_fnR < rEl * rEl := by
    have hmul : (natToF F hdim + 2) * δ = rEl := mul_div_cancel₀ rEl (ne_of_gt hden_pos)
    have hlt1 : natToF F hdim * (δ * δ) < ((natToF F hdim + 2) * δ) * ((natToF F hdim + 2) * δ) :=
      by
      have hδ2_pos : 0 < δ * δ := mul_pos hδ_pos hδ_pos
      have hcoeff : natToF F hdim < (natToF F hdim + 2) * (natToF F hdim + 2) := by nlinarith
      calc natToF F hdim * (δ * δ)
          < ((natToF F hdim + 2) * (natToF F hdim + 2)) * (δ * δ) := mul_lt_mul_of_pos_right
            hcoeff hδ2_pos
        _ = ((natToF F hdim + 2) * δ) * ((natToF F hdim + 2) * δ) := by ring
    rw [hmul] at hlt1
    exact lt_of_le_of_lt hbound hlt1
  refine ⟨mem_funsM.mpr hx, opairM_mem_prodM.mpr ⟨mem_funsM.mpr hq_fnQ, hr_posSet⟩, ?_, ?_⟩
  · rw [fstM_opairM, sndM_opairM]
    exact (ElemM.le_iff_val (sqDistElem F hdim x q hx hq_fnR) (rEl * rEl)).mp (le_of_lt hsd_lt)
  · rw [fstM_opairM, sndM_opairM]
    exact fun h => ne_of_lt hsd_lt (ElemM.ext h)

/-! ### 2. Internal `K`-Loci `LocusSetM F dim K` and Minimal Locus `exists_minLocusM` -/

/-- Membership of `x ∈ funsM dim F.R` in a locus `L = ⟨d, ⟨base, ⟨basis, radOpt⟩⟩⟩`:
`x = base + linComb d c basis` for some `c : d → F.R`, and if `R0 ∈ radOpt`, `sqDist x base =
  R0`. -/
def MemLocusM (F : CompleteOrderedFieldM N) (dim x L : N) : Prop :=
  let d := fstM L
  let base := fstM (sndM L)
  let basis := fstM (sndM (sndM L))
  let radOpt := sndM (sndM (sndM L))
  x ∈ₘ funsM dim F.R ∧
  (∃ c : N, IsFuncM c d F.R ∧ x = vAddM F dim base (linCombM F dim d c basis)) ∧
  (∀ R0 : N, R0 ∈ₘ radOpt → sqDistM F dim x base = R0)

/-- `IsLocusM F dim K L`: `L = ⟨d, ⟨base, ⟨basis, radOpt⟩⟩⟩` is a well-formed `K`-locus
(Flat if `radOpt = ∅` with `d ≥ 1`; Sphere if `radOpt = {R0}` with `R0 ∈ K`, `0 < R0`, `d ≥ 2`). -/
def IsLocusM (F : CompleteOrderedFieldM N) (dim K L : N) : Prop :=
  ∃ d base basis radOpt : N,
    L = opairM d (opairM base (opairM basis radOpt)) ∧
    d ∈ₘ succOrdM dim ∧ d ≠ emptyM N ∧
    base ∈ₘ funsM dim K ∧
    IsOrthonormalM F dim d basis ∧
    (∀ i : N, i ∈ₘ d → (basis ⬝ₘ i) ∈ₘ funsM dim K) ∧
    (radOpt = emptyM N ∨
      ∃ R0 : N, radOpt = singM R0 ∧ R0 ∈ₘ K ∧ opairM F.zero R0 ∈ₘ F.le ∧ R0 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ d)

/-- Option set `optSetM K = {∅} ∪ {{r} | r ∈ K}` (countable whenever `K` is countable!). -/
noncomputable def optSetM (K : N) : N :=
  insertM (emptyM N) (imageM K defFn1_singM)

lemma mem_optSetM {K y : N} : y ∈ₘ optSetM K ↔ y = emptyM N ∨ ∃ r : N, r ∈ₘ K ∧ y = singM r := by
  unfold optSetM
  rw [mem_insertM, mem_imageM defFn1_singM]
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩

lemma cardLeM_optSetM {K : N} (hK : CardLeM K (omegaM N)) : CardLeM (optSetM K) (omegaM N) := by
  have h1 : CardLeM (singM (emptyM N)) (omegaM N) :=
    cardLeM_trans (Y := pairM (emptyM N) (emptyM N))
      (cardLeM_of_subM fun z hz => mem_pairM.mpr (Or.inl (mem_singM.mp hz)))
      (cardLeM_pair_omega (emptyM N) (emptyM N))
  have h2 : CardLeM (imageM K defFn1_singM) (omegaM N) :=
    cardLeM_trans (cardLeM_imageM K defFn1_singM) hK
  have heq : optSetM K = singM (emptyM N) ∪ₘ imageM K defFn1_singM := extM fun z => by
    rw [mem_optSetM, mem_unionM, mem_singM, mem_imageM defFn1_singM]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩
  rw [heq]; exact cardLeM_union omega_isInfCardinal h1 h2

/-- Ambient set containing all `K`-loci: countable whenever `K` is countable. -/
noncomputable def LocusAmbientM (dim K : N) : N :=
  succOrdM dim ×ₘ (funsM dim K ×ₘ
    (sUnionM (imageM (succOrdM dim) (DefFn2.fix_right defFn2_funsM (funsM dim K))) ×ₘ optSetM K))

lemma def1_isLocusM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) (K : N) :
    Def1 N (IsLocusM F dim K) := by
  have hRad : Def2 N (fun d radOpt => radOpt = emptyM N ∨
      ∃ R0 : N, radOpt = singM R0 ∧ R0 ∈ₘ K ∧ opairM F.zero R0 ∈ₘ F.le ∧ R0 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ d) := by
    have hSph : Def2 N (fun d radOpt => ∃ R0 : N, radOpt = singM R0 ∧ R0 ∈ₘ K ∧
        opairM F.zero R0 ∈ₘ F.le ∧ R0 ≠ F.zero ∧ succOrdM (emptyM N) ∈ₘ d) :=
      (Def2.ex_of_def3
        ((Def3.of_def2_12 defFn1_singM.swap).and
          ((Def3.of_def1_2 (Def1.mem_const K)).and
            ((Def3.of_def1_2 (Def1.of_def2_left F.zero (ElemM.def2_leF F))).and
              ((Def3.of_def1_2 (Def1.eq_const F.zero).not).and
                (Def3.of_def1_0 (Def1.const_mem (succOrdM (emptyM N))))))))).iff_of_equiv
                  fun _ _ => by
        exact ⟨fun ⟨R0, h1, h2⟩ => ⟨R0, h1.symm, h2⟩, fun ⟨R0, h1, h2⟩ => ⟨R0, h1.symm, h2⟩⟩
    exact (Def2.of_def1_right (Def1.eq_const (emptyM N))).or hSph
  have hBasisK : Def2 N (fun d basis => ∀ i : N, i ∈ₘ d → (basis ⬝ₘ i) ∈ₘ funsM dim K) := by
    have h4 : Definable N (k := 4) (fun zs => (zs 1 ⬝ₘ zs 2) = zs 3 ∧ zs 3 ∈ₘ funsM dim K) :=
      (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_appM).and
        (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (funsM dim K)))
    have h3 : Def3 N (fun d basis i => i ∈ₘ d → (basis ⬝ₘ i) ∈ₘ funsM dim K) :=
      (Def3.of_def2_02 Def2.mem.swap).imp
        ((Definable.ex h4).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨y, hy, hmem⟩; change (xs 1 ⬝ₘ xs 2) = y at hy; exact hy ▸ hmem
          · intro h; exact ⟨xs 1 ⬝ₘ xs 2, rfl, h⟩)
    exact Def2.all_of_def3 h3
  have hBody : Definable N (k := 5) (fun zs =>
      -- 0=L, 1=d, 2=base, 3=basis, 4=radOpt
      (∃ p1 p2 : N, opairM (zs 3) (zs 4) = p1 ∧ opairM (zs 2) p1 = p2 ∧ opairM (zs 1) p2 = zs 0) ∧
      zs 1 ∈ₘ succOrdM dim ∧ zs 1 ≠ emptyM N ∧
      zs 2 ∈ₘ funsM dim K ∧
      IsOrthonormalM F dim (zs 1) (zs 3) ∧
      (∀ i : N, i ∈ₘ zs 1 → (zs 3 ⬝ₘ i) ∈ₘ funsM dim K) ∧
      (zs 4 = emptyM N ∨ ∃ R0 : N, zs 4 = singM R0 ∧ R0 ∈ₘ K ∧ opairM F.zero R0 ∈ₘ F.le ∧
        R0 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ zs 1)) := by
    have hPack : Definable N (k := 5) (fun zs =>
        ∃ p1 p2 : N, opairM (zs 3) (zs 4) = p1 ∧ opairM (zs 2) p1 = p2 ∧ opairM (zs 1) p2 = zs 0) :=
      Definable.ex (Definable.ex
        ((Definable.reindex (g := (![3, 4, 5] : Fin 3 → Fin 7)) defFn2_opairM).and
          ((Definable.reindex (g := (![2, 5, 6] : Fin 3 → Fin 7)) defFn2_opairM).and
            (Definable.reindex (g := (![1, 6, 0] : Fin 3 → Fin 7)) defFn2_opairM))))
    exact hPack.and
      ((Definable.reindex (g := (![1] : Fin 1 → Fin 5)) (Def1.mem_const (succOrdM dim))).and
        ((Definable.reindex (g := (![1] : Fin 1 → Fin 5)) (Def1.eq_const (emptyM N)).not).and
          ((Definable.reindex (g := (![2] : Fin 1 → Fin 5)) (Def1.mem_const (funsM dim K))).and
            ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) (def2_isOrthonormalM F hdim)).and
              ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) hBasisK).and
                (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) hRad))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex hBody)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨d, base, basis, radOpt, ⟨p1, p2, hp1, hp2, hp3⟩, hd1, hd2, hb, ho, hbk, hrad⟩
      change opairM basis radOpt = p1 at hp1; change opairM base p1 = p2 at hp2; change opairM d
        p2 = xs 0 at hp3
      subst hp1; subst hp2
      exact ⟨d, base, basis, radOpt, hp3.symm, hd1, hd2, hb, ho, hbk, hrad⟩
    · rintro ⟨d, base, basis, radOpt, hL, hd1, hd2, hb, ho, hbk, hrad⟩
      exact ⟨d, base, basis, radOpt, ⟨_, _, rfl, rfl, hL.symm⟩, hd1, hd2, hb, ho, hbk, hrad⟩

/-- Internal set `LocusSetM F dim K` of all `K`-loci. -/
noncomputable def LocusSetM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) (K :
  N) : N :=
  sepM (LocusAmbientM dim K) (def1_isLocusM F hdim K)

lemma mem_locusSetM (F : CompleteOrderedFieldM N) {dim K L : N} (hdim : dim ∈ₘ omegaM N) :
    L ∈ₘ LocusSetM F hdim K ↔ IsLocusM F dim K L := by
  unfold LocusSetM
  rw [mem_sepM]
  refine ⟨fun h => h.2, fun hL => ⟨?_, hL⟩⟩
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, _, hb, ho, hbk, hrad⟩
  refine opairM_mem_prodM.mpr ⟨hd1, opairM_mem_prodM.mpr ⟨hb, opairM_mem_prodM.mpr ⟨?_, ?_⟩⟩⟩
  · refine mem_sUnionM.mpr ⟨funsM d (funsM dim K),
      (mem_imageM (DefFn2.fix_right defFn2_funsM (funsM dim K))).mpr ⟨d, hd1, rfl⟩,
      mem_funsM.mpr ⟨fun p hp => ?_, fun i hi => ?_⟩⟩
    · rcases mem_prodM.mp (ho.1.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem ho.1 hp) ▸ hbk i hi⟩
    · rcases ho.1.2 i hi with ⟨y, _, hiy, huniq⟩
      exact ⟨y, (appM_eq_of_mem ho.1 hiy) ▸ hbk i hi, hiy, huniq⟩
  · rcases hrad with rfl | ⟨R0, rfl, hR0, _, _, _⟩
    · exact mem_optSetM.mpr (Or.inl rfl)
    · exact mem_optSetM.mpr (Or.inr ⟨R0, hR0, rfl⟩)

lemma cardLeM_locusSetM (F : CompleteOrderedFieldM N) {dim K : N} (hdim : dim ∈ₘ omegaM N)
    (hK : CardLeM K (omegaM N)) : CardLeM (LocusSetM F hdim K) (omegaM N) := by
  have hsdω : succOrdM dim ∈ₘ omegaM N := mem_omegaM_succ hdim
  have hsd_le : CardLeM (succOrdM dim) (omegaM N) :=
    cardLeM_of_subM (omegaM_isOrdinal.1 _ hsdω)
  have hKdim : CardLeM (funsM dim K) (omegaM N) := cardLeM_funsM_omega hK hdim
  have hImg : CardLeM (imageM (succOrdM dim) (DefFn2.fix_right defFn2_funsM (funsM dim K)))
    (omegaM N) :=
    cardLeM_trans (cardLeM_imageM _ _) hsd_le
  have hU : CardLeM (sUnionM (imageM (succOrdM dim) (DefFn2.fix_right defFn2_funsM
    (funsM dim K)))) (omegaM N) := by
    refine cardLeM_sUnion omega_isInfCardinal hImg fun S hS => ?_
    rcases (mem_imageM _).mp hS with ⟨d, hd, rfl⟩
    exact cardLeM_funsM_omega hKdim (omegaM_isOrdinal.1 _ hsdω d hd)
  have hAmb : CardLeM (LocusAmbientM dim K) (omegaM N) :=
    cardLeM_prod omega_isInfCardinal hsd_le
      (cardLeM_prod omega_isInfCardinal hKdim
        (cardLeM_prod omega_isInfCardinal hU (cardLeM_optSetM hK)))
  exact cardLeM_trans (cardLeM_of_subM fun _ h => ((mem_sepM _).mp h).1) hAmb

lemma isLocusM_mono (F : CompleteOrderedFieldM N) {dim K₁ K₂ L : N} (hsub : K₁ ⊆ₘ K₂)
    (hL : IsLocusM F dim K₁ L) : IsLocusM F dim K₂ L := by
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, hd2, hb, ho, hbk, hrad⟩
  have hlift : ∀ z : N, z ∈ₘ funsM dim K₁ → z ∈ₘ funsM dim K₂ := fun z hz => by
    have hfn := mem_funsM.mp hz
    exact mem_funsM.mpr ⟨fun p hp => by
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨i, hi, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, hsub y hy⟩,
      fun i hi => by rcases hfn.2 i hi with ⟨y, hy, h1, h2⟩; exact ⟨y, hsub y hy, h1, h2⟩⟩
  refine ⟨d, base, basis, radOpt, rfl, hd1, hd2, hlift base hb, ho, fun i hi => hlift _
    (hbk i hi), ?_⟩
  rcases hrad with rfl | ⟨R0, rfl, hR0, h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨R0, rfl, hsub R0 hR0, h1, h2, h3⟩

/-- Any finite subset of the union of a nonempty chain of sets lies inside a single set of the
  chain. -/
lemma finite_sub_chain_mem {C S : N} (hCne : ∃ A : N, A ∈ₘ C)
    (hChain : ∀ A B : N, A ∈ₘ C → B ∈ₘ C → A ⊆ₘ B ∨ B ⊆ₘ A)
    (hSfin : IsFiniteM S) (hSsub : S ⊆ₘ sUnionM C) : ∃ A : N, A ∈ₘ C ∧ S ⊆ₘ A := by
  rcases hSfin with ⟨k, hk, hEq⟩
  rcases cardEqM_symm hEq with ⟨f, hf_bij⟩
  let P : N → Prop := fun j => j ⊆ₘ k → ∃ A : N, A ∈ₘ C ∧ ∀ p : N, p ∈ₘ f → fstM p ∈ₘ j →
    sndM p ∈ₘ A
  have hP : Def1 N P := by
    have hFstMem : Def2 N (fun p j => fstM p ∈ₘ j) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv fun p j =>
        ⟨fun ⟨u, hu, huj⟩ => hu ▸ huj, fun h => ⟨fstM p, rfl, h⟩⟩
    have hSndMem : Def2 N (fun p A => sndM p ∈ₘ A) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv fun p A =>
        ⟨fun ⟨u, hu, huA⟩ => hu ▸ huA, fun h => ⟨sndM p, rfl, h⟩⟩
    have hIn : Def3 N (fun j A p => p ∈ₘ f → fstM p ∈ₘ j → sndM p ∈ₘ A) :=
      (Def3.of_def1_2 (Def1.mem_const f)).imp
        ((Def3.of_def2_02 hFstMem.swap).imp (Def3.of_def2_12 hSndMem.swap))
    exact (Def1.of_def2_right k def2_subM).imp
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const C)).and (Def2.all_of_def3 hIn)))
  have hres : P k := omegaM_ind hP
    (fun _ => by rcases hCne with ⟨A, hA⟩; exact ⟨A, hA, fun p _ hp0 => (notMem_emptyM _ hp0).elim⟩)
    (fun m _ ih hsm => by
      have hmk : m ∈ₘ k := hsm m (mem_succOrdM.mpr (Or.inl rfl))
      have hmsub : m ⊆ₘ k := fun z hz => hsm z (mem_succOrdM.mpr (Or.inr hz))
      rcases ih hmsub with ⟨A₁, hA₁C, hA₁⟩
      have hfmS : (f ⬝ₘ m) ∈ₘ S := appM_mem hf_bij.1.1 hmk
      rcases mem_sUnionM.mp (hSsub _ hfmS) with ⟨A₂, hA₂C, hfmA₂⟩
      rcases hChain A₁ A₂ hA₁C hA₂C with h12 | h21
      · refine ⟨A₂, hA₂C, fun p hpf hpm => ?_⟩
        rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, _, rfl⟩
        rw [fstM_opairM] at hpm; rw [sndM_opairM]
        rcases mem_succOrdM.mp hpm with rfl | him
        · exact (appM_eq_of_mem hf_bij.1.1 hpf) ▸ hfmA₂
        · exact h12 y (by have := hA₁ (opairM i y) hpf (by rw [fstM_opairM]; exact him); rwa
          [sndM_opairM] at this)
      · refine ⟨A₁, hA₁C, fun p hpf hpm => ?_⟩
        rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, _, rfl⟩
        rw [fstM_opairM] at hpm; rw [sndM_opairM]
        rcases mem_succOrdM.mp hpm with rfl | him
        · exact h21 y ((appM_eq_of_mem hf_bij.1.1 hpf) ▸ hfmA₂)
        · have := hA₁ (opairM i y) hpf (by rw [fstM_opairM]; exact him); rwa [sndM_opairM] at this)
    k hk
  rcases hres (subM_refl k) with ⟨A, hAC, hA⟩
  refine ⟨A, hAC, fun x hx => ?_⟩
  rcases hf_bij.2 x hx with ⟨i, hik, hfi⟩
  have hmem : opairM i x ∈ₘ f := hfi ▸ opairM_appM_mem hf_bij.1.1 hik
  have := hA (opairM i x) hmem (by rw [fstM_opairM]; exact hik)
  rwa [sndM_opairM] at this

/-- If `CardLeM A B` and `IsFiniteM B`, then `IsFiniteM A`. -/
lemma isFiniteM_of_cardLeM {A B : N} (hAB : CardLeM A B) (hB : IsFiniteM B) : IsFiniteM A := by
  have hBc : cardM B ∈ₘ omegaM N := isFiniteM_iff_cardM_mem_omegaM.mp hB
  have hle : cardM A ⊆ₘ cardM B := cardM_le_iff.mpr hAB
  rw [isFiniteM_iff_cardM_mem_omegaM]
  rcases (ord_sub_iff (cardM_isCardinal A).1 (cardM_isCardinal B).1).mp hle with hlt | heq
  · exact omegaM_isOrdinal.1 (cardM B) hBc (cardM A) hlt
  · rw [heq]; exact hBc

/-- Reflection of `IsLocusM` at limits: any locus over the union of a nonempty chain `C` is
already a locus over some single member `A ∈ C`. -/
lemma isLocusM_sUnion_chain (F : CompleteOrderedFieldM N) {dim C L : N} (hdim : dim ∈ₘ omegaM N)
    (hCne : ∃ A : N, A ∈ₘ C)
    (hChain : ∀ A B : N, A ∈ₘ C → B ∈ₘ C → A ⊆ₘ B ∨ B ⊆ₘ A)
    (hL : IsLocusM F dim (sUnionM C) L) : ∃ A : N, A ∈ₘ C ∧ IsLocusM F dim A L := by
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, hd2, hb, ho, hbk, hrad⟩
  have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
  have hdim_fin : IsFiniteM dim := ⟨dim, hdim, cardEqM_refl dim⟩
  have hd_fin : IsFiniteM d := ⟨d, hdω, cardEqM_refl d⟩
  -- 1. `ranM base` is finite and `⊆ sUnionM C`.
  have hbase_fin : IsFiniteM (ranM base) := by
    have hfn := mem_funsM.mp hb
    have hle : CardLeM (ranM base) dim := cardLeM_of_surj (f := base)
      ⟨fun p hp => by
          rcases mem_prodM.mp (hfn.1 p hp) with ⟨i, hi, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩,
       fun i hi => by rcases hfn.2 i hi with ⟨y, _, hiy, huniq⟩; exact ⟨y, mem_ranM.mpr ⟨i, hiy⟩,
         hiy, huniq⟩⟩
      fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact ⟨i, (opairM_mem_prodM.mp
        (hfn.1 _ hiy)).1, appM_eq_of_mem hfn hiy⟩
    exact isFiniteM_of_cardLeM hle hdim_fin
  have hbase_sub : ranM base ⊆ₘ sUnionM C := fun y hy => by
    rcases mem_ranM.mp hy with ⟨i, hiy⟩
    exact (opairM_mem_prodM.mp ((mem_funsM.mp hb).1 _ hiy)).2
  -- 2. Image of `d × dim` under `p ↦ (basis ⬝ₘ fst p) ⬝ₘ snd p` is finite and `⊆ sUnionM C`.
  have hev_def : DefFn1 N (fun p => (basis ⬝ₘ fstM p) ⬝ₘ sndM p) := by
    have h4 : Definable N (k := 4) (fun zs =>
        (basis ⬝ₘ fstM (zs 0)) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ (zs 2 ⬝ₘ zs 3) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4))
          (defFn1_fstM.comp (DefFn2.fix_left defFn2_appM basis))).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_sndM).and
          (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_appM))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨u, j, h1, h2, h3⟩; change (basis ⬝ₘ fstM (xs 0)) = u at h1
        change sndM (xs 0) = j at h2; subst h1; subst h2; exact h3
      · intro h; exact ⟨basis ⬝ₘ fstM (xs 0), sndM (xs 0), rfl, rfl, h⟩
  let S_basis := imageM (d ×ₘ dim) hev_def
  have hS_basis_fin : IsFiniteM S_basis :=
    isFiniteM_of_cardLeM (cardLeM_imageM (d ×ₘ dim) hev_def) (isFiniteM_prod hd_fin hdim_fin)
  have hS_basis_sub : S_basis ⊆ₘ sUnionM C := fun y hy => by
    rcases (mem_imageM hev_def).mp hy with ⟨p, hp, rfl⟩
    rcases mem_prodM.mp hp with ⟨i, hi, j, hj, rfl⟩
    rw [fstM_opairM, sndM_opairM]
    exact appM_mem (mem_funsM.mp (hbk i hi)) hj
  -- 3. `radOpt` is finite and `⊆ sUnionM C`.
  have hrad_fin : IsFiniteM radOpt := by
    rcases hrad with rfl | ⟨R0, rfl, _, _, _, _⟩
    · exact isFiniteM_empty
    · have hsing : singM R0 = insertM R0 (emptyM N) := extM fun z => by
        rw [mem_singM, mem_insertM]; simp [notMem_emptyM]
      rw [hsing]; exact isFiniteM_insert isFiniteM_empty
  have hrad_sub : radOpt ⊆ₘ sUnionM C := fun y hy => by
    rcases hrad with rfl | ⟨R0, rfl, hR0, _, _, _⟩
    · exact (notMem_emptyM y hy).elim
    · rw [mem_singM.mp hy]; exact hR0
  -- 4. Combine into a single finite set `S ⊆ sUnionM C` and reflect into some `A ∈ C`.
  let S := (ranM base ∪ₘ S_basis) ∪ₘ radOpt
  have hS_fin : IsFiniteM S := isFiniteM_union (isFiniteM_union hbase_fin hS_basis_fin) hrad_fin
  have hS_sub : S ⊆ₘ sUnionM C := fun y hy => by
    rcases mem_unionM.mp hy with h1 | h2
    · rcases mem_unionM.mp h1 with h1a | h1b
      · exact hbase_sub y h1a
      · exact hS_basis_sub y h1b
    · exact hrad_sub y h2
  rcases finite_sub_chain_mem hCne hChain hS_fin hS_sub with ⟨A, hAC, hSA⟩
  have hbaseA : base ∈ₘ funsM dim A := by
    have hfn := mem_funsM.mp hb
    exact mem_funsM.mpr ⟨fun p hp => by
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, hSA y (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl
        (mem_ranM.mpr ⟨i, hp⟩)))))⟩,
      fun i hi => by
        rcases hfn.2 i hi with ⟨y, _, hiy, huniq⟩
        exact ⟨y, hSA y (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inl (mem_ranM.mpr ⟨i,
          hiy⟩))))), hiy, huniq⟩⟩
  have hbasisA : ∀ i : N, i ∈ₘ d → (basis ⬝ₘ i) ∈ₘ funsM dim A := fun i hi => by
    have hfn := mem_funsM.mp (hbk i hi)
    exact mem_funsM.mpr ⟨fun p hp => by
      rcases mem_prodM.mp (hfn.1 p hp) with ⟨j, hj, y, _, rfl⟩
      have hy : y = ((basis ⬝ₘ i) ⬝ₘ j) := (appM_eq_of_mem hfn hp).symm
      have hyS : y ∈ₘ S_basis := (mem_imageM hev_def).mpr
        ⟨opairM i j, opairM_mem_prodM.mpr ⟨hi, hj⟩, by rw [fstM_opairM, sndM_opairM, ← hy]⟩
      exact opairM_mem_prodM.mpr ⟨hj, hSA y (mem_unionM.mpr (Or.inl (mem_unionM.mpr
        (Or.inr hyS))))⟩,
      fun j hj => by
        rcases hfn.2 j hj with ⟨y, _, hjy, huniq⟩
        have hy : y = ((basis ⬝ₘ i) ⬝ₘ j) := (appM_eq_of_mem hfn hjy).symm
        have hyS : y ∈ₘ S_basis := (mem_imageM hev_def).mpr
          ⟨opairM i j, opairM_mem_prodM.mpr ⟨hi, hj⟩, by rw [fstM_opairM, sndM_opairM, ← hy]⟩
        exact ⟨y, hSA y (mem_unionM.mpr (Or.inl (mem_unionM.mpr (Or.inr hyS)))), hjy, huniq⟩⟩
  refine ⟨A, hAC, d, base, basis, radOpt, rfl, hd1, hd2, hbaseA, ho, hbasisA, ?_⟩
  rcases hrad with rfl | ⟨R0, rfl, _, h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨R0, rfl, hSA R0 (mem_unionM.mpr (Or.inr (mem_singM.mpr rfl))), h1, h2, h3⟩

/-- A rational ball `B` is valid for locus `L`: `B ∈ RatBallSetM F dim`, `B ∩ L ≠ ∅`, and if `L` is
a sub-sphere of squared radius `R0`, then `4 * rad(B)² < R0` (ensuring `B` misses the axis of
  `L`). -/
def ValidBallM (F : CompleteOrderedFieldM N) (dim L B : N) : Prop :=
  B ∈ₘ RatBallSetM F dim ∧
  (∃ p : N, MemBallM F dim p B ∧ MemLocusM F dim p L) ∧
  ∀ R0 : N, R0 ∈ₘ sndM (sndM (sndM L)) →
    let r2 := F.mul ⬝ₘ opairM (sndM B) (sndM B)
    let r4 := F.add ⬝ₘ opairM (F.add ⬝ₘ opairM r2 r2) (F.add ⬝ₘ opairM r2 r2)
    opairM r4 R0 ∈ₘ F.le ∧ r4 ≠ R0

/-! ### 3. Vector Algebraic Identities, Minimal Locus `exists_minLocusM`, and Safety Lemmas -/

/-- Helper: lift `z ∈ funsM dim K` to `IsFuncM z dim F.R` when `K ⊆ F.R`. -/
lemma funsM_sub_R {F : CompleteOrderedFieldM N} {dim K z : N}
    (hKR : K ⊆ₘ F.R) (hz : z ∈ₘ funsM dim K) : IsFuncM z dim F.R := by
  have hfn := mem_funsM.mp hz
  exact ⟨fun p hp => by
    rcases mem_prodM.mp (hfn.1 p hp) with ⟨i, hi, y, hy, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hKR y hy⟩,
    fun i hi => by rcases hfn.2 i hi with ⟨y, hy, h1, h2⟩; exact ⟨y, hKR y hy, h1, h2⟩⟩

/-- Helper: `vAddM` is associative and commutative on `funsM dim F.R`. -/
lemma vAddM_comm (F : CompleteOrderedFieldM N) {dim x y : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) :
    vAddM F dim x y = vAddM F dim y x :=
  funcM_ext (vAddM_isFunc F hx hy) (vAddM_isFunc F hy hx) fun i hi => by
    rw [vAddM_app F hx hy hi, vAddM_app F hy hx hi]
    exact F.add_comm _ (appM_mem hx hi) _ (appM_mem hy hi)

lemma vAddM_assoc (F : CompleteOrderedFieldM N) {dim x y z : N}
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hz : IsFuncM z dim F.R) :
    vAddM F dim (vAddM F dim x y) z = vAddM F dim x (vAddM F dim y z) :=
  funcM_ext (vAddM_isFunc F (vAddM_isFunc F hx hy) hz) (vAddM_isFunc F hx (vAddM_isFunc F hy hz))
    fun i hi => by
    rw [vAddM_app F (vAddM_isFunc F hx hy) hz hi, vAddM_app F hx hy hi,
        vAddM_app F hx (vAddM_isFunc F hy hz) hi, vAddM_app F hy hz hi]
    exact F.add_assoc _ (appM_mem hx hi) _ (appM_mem hy hi) _ (appM_mem hz hi)

lemma vAddM_vZeroM (F : CompleteOrderedFieldM N) {dim x : N} (hx : IsFuncM x dim F.R) :
    vAddM F dim x (vZeroM F dim) = x :=
  funcM_ext (vAddM_isFunc F hx (vZeroM_isFunc F dim)) hx fun i hi => by
    rw [vAddM_app F hx (vZeroM_isFunc F dim) hi, vZeroM_app F hi]
    exact F.add_zero _ (appM_mem hx hi)

lemma vSubM_vAddM_left (F : CompleteOrderedFieldM N) {dim a b : N}
    (ha : IsFuncM a dim F.R) (hb : IsFuncM b dim F.R) :
    vSubM F dim (vAddM F dim a b) a = b :=
  funcM_ext (vSubM_isFunc F (vAddM_isFunc F ha hb) ha) hb fun i hi => by
    have h1 := congrArg ElemM.val (vSubM_app F (vAddM_isFunc F ha hb) ha hi)
    dsimp only at h1; rw [h1]
    have h2 := vAddM_app F ha hb hi
    let ai : ElemM F := ⟨a ⬝ₘ i, appM_mem ha hi⟩
    let bi : ElemM F := ⟨b ⬝ₘ i, appM_mem hb hi⟩
    have h3 : (⟨vAddM F dim a b ⬝ₘ i, appM_mem (vAddM_isFunc F ha hb) hi⟩ : ElemM F) = ai + bi :=
      ElemM.ext h2
    exact congrArg ElemM.val (show (⟨vAddM F dim a b ⬝ₘ i, appM_mem (vAddM_isFunc F ha hb) hi⟩ :
      ElemM F) - ai = bi by rw [h3]; ring)

lemma vSubM_vAddM_split (F : CompleteOrderedFieldM N) {dim a b c : N}
    (ha : IsFuncM a dim F.R) (hb : IsFuncM b dim F.R) (hc : IsFuncM c dim F.R) :
    vSubM F dim (vAddM F dim a b) c = vAddM F dim (vSubM F dim a c) b :=
  funcM_ext (vSubM_isFunc F (vAddM_isFunc F ha hb) hc) (vAddM_isFunc F (vSubM_isFunc F ha hc) hb)
    fun i hi => by
    have h1 := congrArg ElemM.val (vSubM_app F (vAddM_isFunc F ha hb) hc hi)
    dsimp only at h1; rw [h1, vAddM_app F (vSubM_isFunc F ha hc) hb hi]
    let ai : ElemM F := ⟨a ⬝ₘ i, appM_mem ha hi⟩
    let bi : ElemM F := ⟨b ⬝ₘ i, appM_mem hb hi⟩
    let ci : ElemM F := ⟨c ⬝ₘ i, appM_mem hc hi⟩
    have hab : (⟨vAddM F dim a b ⬝ₘ i, appM_mem (vAddM_isFunc F ha hb) hi⟩ : ElemM F) = ai + bi :=
      ElemM.ext (vAddM_app F ha hb hi)
    have hac : (⟨vSubM F dim a c ⬝ₘ i, appM_mem (vSubM_isFunc F ha hc) hi⟩ : ElemM F) = ai - ci :=
      vSubM_app F ha hc hi
    exact congrArg ElemM.val (show (⟨vAddM F dim a b ⬝ₘ i, appM_mem (vAddM_isFunc F ha hb) hi⟩ :
      ElemM F) - ci =
      (⟨vSubM F dim a c ⬝ₘ i, appM_mem (vSubM_isFunc F ha hc) hi⟩ : ElemM F) + bi by
        rw [hab, hac]
        ring)

/-- Linearity of `linCombM` in the coefficient vector: `linComb c v + linComb c' v = linComb (c
  + c') v`. -/
lemma linCombM_add_coeffs (F : CompleteOrderedFieldM N) {dim k c₁ c₂ v : N}
    (hk : k ∈ₘ omegaM N) (hc₁ : IsFuncM c₁ k F.R) (hc₂ : IsFuncM c₂ k F.R)
    (hv : IsFuncM v k (funsM dim F.R)) :
    vAddM F dim (linCombM F dim k c₁ v) (linCombM F dim k c₂ v) =
      linCombM F dim k (vAddM F k c₁ c₂) v := by
  have hP : Def1 N (fun j => j ⊆ₘ k →
      vAddM F dim (linCombM F dim j c₁ v) (linCombM F dim j c₂ v) =
      linCombM F dim j (vAddM F k c₁ c₂) v) := by
    have h4 : Definable N (k := 4) (fun zs =>
        linCombM F dim (zs 0) c₁ v = zs 1 ∧ linCombM F dim (zs 0) c₂ v = zs 2 ∧
        linCombM F dim (zs 0) (vAddM F k c₁ c₂) v = zs 3 ∧ vAddM F dim (zs 1) (zs 2) = zs 3) :=
      (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4))
          ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c₁ v)).comp defFn1_sndM)).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4))
            ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c₂ v)).comp defFn1_sndM)).and
          ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4))
              ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim (vAddM F k c₁ c₂) v)).comp
                defFn1_sndM)).and
            (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) (defFn2_vAddM F dim))))
    exact (Def1.of_def2_right k def2_subM).imp ((Definable.ex (Definable.ex (Definable.ex
      h4))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, c, h1, h2, h3, h4⟩
        change linCombM F dim (xs 0) c₁ v = a at h1; change linCombM F dim (xs 0) c₂ v = b at h2
        change linCombM F dim (xs 0) (vAddM F k c₁ c₂) v = c at h3
        subst h1; subst h2; subst h3; exact h4
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
  refine omegaM_ind hP (fun _ => ?_) (fun j hj ih hsj => ?_) k hk (subM_refl k)
  · rw [linCombM_zero, linCombM_zero, linCombM_zero]
    exact vAddM_vZeroM F (vZeroM_isFunc F dim)
  · have hjk : j ∈ₘ k := hsj j (mem_succOrdM.mpr (Or.inl rfl))
    have hjsub : j ⊆ₘ k := fun z hz => hsj z (mem_succOrdM.mpr (Or.inr hz))
    rw [linCombM_succ F dim c₁ v hj, linCombM_succ F dim c₂ v hj, linCombM_succ F dim
      (vAddM F k c₁ c₂) v hj, ← ih hjsub]
    have hl1 := linCombM_isFunc F hk hc₁ hv j hjsub hj
    have hl2 := linCombM_isFunc F hk hc₂ hv j hjsub hj
    have hvj := mem_funsM.mp (appM_mem hv hjk)
    have hs1 := vScaleM_isFunc F (appM_mem hc₁ hjk) hvj
    have hs2 := vScaleM_isFunc F (appM_mem hc₂ hjk) hvj
    have hsc := vScaleM_isFunc F (appM_mem (vAddM_isFunc F hc₁ hc₂) hjk) hvj
    refine funcM_ext (vAddM_isFunc F (vAddM_isFunc F hl1 hs1) (vAddM_isFunc F hl2 hs2))
      (vAddM_isFunc F (vAddM_isFunc F hl1 hl2) hsc) fun t ht => ?_
    rw [vAddM_app F (vAddM_isFunc F hl1 hs1) (vAddM_isFunc F hl2 hs2) ht,
        vAddM_app F hl1 hs1 ht, vAddM_app F hl2 hs2 ht,
        vAddM_app F (vAddM_isFunc F hl1 hl2) hsc ht, vAddM_app F hl1 hl2 ht,
        vScaleM_app F (appM_mem hc₁ hjk) hvj ht, vScaleM_app F (appM_mem hc₂ hjk) hvj ht,
        vScaleM_app F (appM_mem (vAddM_isFunc F hc₁ hc₂) hjk) hvj ht,
        vAddM_app F hc₁ hc₂ hjk]
    let a1 : ElemM F := ⟨linCombM F dim j c₁ v ⬝ₘ t, appM_mem hl1 ht⟩
    let a2 : ElemM F := ⟨linCombM F dim j c₂ v ⬝ₘ t, appM_mem hl2 ht⟩
    let r1 : ElemM F := ⟨c₁ ⬝ₘ j, appM_mem hc₁ hjk⟩
    let r2 : ElemM F := ⟨c₂ ⬝ₘ j, appM_mem hc₂ hjk⟩
    let vt : ElemM F := ⟨(v ⬝ₘ j) ⬝ₘ t, appM_mem hvj ht⟩
    exact congrArg ElemM.val (show (a1 + r1 * vt) + (a2 + r2 * vt) = (a1 + a2) + (r1 + r2) * vt by
      ring)

/-- Helper: `x - y ∈ K^dim` whenever `x, y ∈ K^dim` and `K` is a Euclidean subfield. -/
lemma vSubM_mem_funsK {F : CompleteOrderedFieldM N} {dim K x y : N}
    (hK : IsEuclidSubfieldM F K) (hx : x ∈ₘ funsM dim K) (hy : y ∈ₘ funsM dim K) :
    vSubM F dim x y ∈ₘ funsM dim K := by
  have hxR := funsM_sub_R hK.1 hx
  have hyR := funsM_sub_R hK.1 hy
  have hxyR := vSubM_isFunc F hxR hyR
  have hcoord : ∀ j : N, j ∈ₘ dim → (vSubM F dim x y ⬝ₘ j) ∈ₘ K := fun j hj => by
    have h1 := congrArg ElemM.val (vSubM_app F hxR hyR hj)
    dsimp only at h1; rw [h1]
    exact hK.sub_mem (appM_mem (mem_funsM.mp hx) hj) (appM_mem (mem_funsM.mp hy) hj)
  exact mem_funsM.mpr ⟨fun q hq => by
    rcases mem_prodM.mp (hxyR.1 q hq) with ⟨j, hj, r, _, rfl⟩
    have hr : r = (vSubM F dim x y ⬝ₘ j) := (appM_eq_of_mem hxyR hq).symm
    exact opairM_mem_prodM.mpr ⟨hj, hr ▸ hcoord j hj⟩,
    fun j hj => by
      rcases hxyR.2 j hj with ⟨r, _, hjr, huniq⟩
      have hr : r = (vSubM F dim x y ⬝ₘ j) := (appM_eq_of_mem hxyR hjr).symm
      exact ⟨r, hr ▸ hcoord j hj, hjr, huniq⟩⟩

/-- Expansion of `sqDist (a + b) c = sqDist a c + 2 ⟨a - c, b⟩ + ⟨b, b⟩`. -/
lemma sqDistElem_add_left (F : CompleteOrderedFieldM N) {dim a b c : N} (hdim : dim ∈ₘ omegaM N)
    (ha : IsFuncM a dim F.R) (hb : IsFuncM b dim F.R) (hc : IsFuncM c dim F.R) :
    sqDistElem F hdim (vAddM F dim a b) c (vAddM_isFunc F ha hb) hc =
      sqDistElem F hdim a c ha hc +
      2 * dotElem F hdim (vSubM F dim a c) b (vSubM_isFunc F ha hc) hb +
      dotElem F hdim b b hb hb := by
  have hac := vSubM_isFunc F ha hc
  have hab := vAddM_isFunc F ha hb
  have hsp := vSubM_vAddM_split F ha hb hc
  have h1 : sqDistElem F hdim (vAddM F dim a b) c hab hc =
      dotElem F hdim (vAddM F dim (vSubM F dim a c) b) (vAddM F dim (vSubM F dim a c) b)
        (vAddM_isFunc F hac hb) (vAddM_isFunc F hac hb) := by
    apply ElemM.ext; change dotM F dim (vSubM F dim (vAddM F dim a b) c) (vSubM F dim (vAddM F dim
      a b) c) = _; rw [hsp]; rfl
  have h2 := dotElem_add_left F hdim hac hb (vAddM_isFunc F hac hb)
  have h3 := dotElem_comm F hdim hac (vAddM_isFunc F hac hb)
  have h4 := dotElem_add_left F hdim hac hb hac
  have h5 := dotElem_comm F hdim hb (vAddM_isFunc F hac hb)
  have h6 := dotElem_add_left F hdim hac hb hb
  have h7 := dotElem_comm F hdim hb hac
  rw [h1, h2, h3, h4, h5, h6, h7]
  change _ = dotElem F hdim (vSubM F dim a c) (vSubM F dim a c) hac hac + _ + _
  ring

/-- Squared distance difference identity: `sqDist x c₁ - sqDist x c₂ = 2 ⟨c₂ - c₁, x⟩ + ⟨c₁, c₁⟩ -
  ⟨c₂, c₂⟩`. -/
lemma sqDistElem_sub_eq (F : CompleteOrderedFieldM N) {dim x c₁ c₂ : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hc₁ : IsFuncM c₁ dim F.R) (hc₂ : IsFuncM c₂ dim F.R) :
    sqDistElem F hdim x c₁ hx hc₁ - sqDistElem F hdim x c₂ hx hc₂ =
      2 * dotElem F hdim (vSubM F dim c₂ c₁) x (vSubM_isFunc F hc₂ hc₁) hx +
      dotElem F hdim c₁ c₁ hc₁ hc₁ - dotElem F hdim c₂ c₂ hc₂ hc₂ := by
  have hExpand : ∀ c : N, ∀ hc : IsFuncM c dim F.R,
      sqDistElem F hdim x c hx hc =
        dotElem F hdim x x hx hx - 2 * dotElem F hdim c x hc hx + dotElem F hdim c c hc hc :=
          fun c hc => by
    have hxc := vSubM_isFunc F hx hc
    change dotElem F hdim (vSubM F dim x c) (vSubM F dim x c) hxc hxc = _
    have h1 := dotElem_sub_left F hdim hx hc hxc
    have h2 := dotElem_comm F hdim hx hxc
    have h3 := dotElem_sub_left F hdim hx hc hx
    have h4 := dotElem_comm F hdim hc hxc
    have h5 := dotElem_sub_left F hdim hx hc hc
    have h6 := dotElem_comm F hdim hc hx
    rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hExpand c₁ hc₁, hExpand c₂ hc₂, dotElem_sub_left F hdim hc₂ hc₁ hx]
  ring

/-- Elementary quadratic inequality: `sqDist x y ≤ 2 * (sqDist x q + sqDist y q)`. -/
lemma sqDistElem_le_two_sum (F : CompleteOrderedFieldM N) {dim x y q : N} (hdim : dim ∈ₘ omegaM N)
    (hx : IsFuncM x dim F.R) (hy : IsFuncM y dim F.R) (hq : IsFuncM q dim F.R) :
    sqDistElem F hdim x y hx hy ≤
      2 * (sqDistElem F hdim x q hx hq + sqDistElem F hdim y q hy hq) := by
  have ha := vSubM_isFunc F hx hq
  have hb := vSubM_isFunc F hy hq
  have hxy : vSubM F dim x y = vSubM F dim (vSubM F dim x q) (vSubM F dim y q) :=
    funcM_ext (vSubM_isFunc F hx hy) (vSubM_isFunc F ha hb) fun i hi => by
      have h1 := congrArg ElemM.val (vSubM_app F hx hy hi)
      have h2 := congrArg ElemM.val (vSubM_app F ha hb hi)
      have h3 := vSubM_app F hx hq hi
      have h4 := vSubM_app F hy hq hi
      dsimp only at h1 h2; rw [h1, h2]
      exact congrArg ElemM.val (by rw [h3, h4]; ring)
  have hsum_nn : 0 ≤ dotElem F hdim (vAddM F dim (vSubM F dim x q) (vSubM F dim y q))
      (vAddM F dim (vSubM F dim x q) (vSubM F dim y q)) (vAddM_isFunc F ha hb) (vAddM_isFunc F ha
        hb) :=
    dotElem_self_nonneg F hdim (vAddM_isFunc F ha hb)
  have hsub_eq : sqDistElem F hdim x y hx hy =
      dotElem F hdim (vSubM F dim (vSubM F dim x q) (vSubM F dim y q))
        (vSubM F dim (vSubM F dim x q) (vSubM F dim y q)) (vSubM_isFunc F ha hb) (vSubM_isFunc F
          ha hb) := by
    apply ElemM.ext; change dotM F dim (vSubM F dim x y) (vSubM F dim x y) = _; rw [hxy]; rfl
  have hs1 := dotElem_sub_left F hdim ha hb (vSubM_isFunc F ha hb)
  have hs2 := dotElem_comm F hdim ha (vSubM_isFunc F ha hb)
  have hs3 := dotElem_sub_left F hdim ha hb ha
  have hs4 := dotElem_comm F hdim hb (vSubM_isFunc F ha hb)
  have hs5 := dotElem_sub_left F hdim ha hb hb
  have hs6 := dotElem_comm F hdim hb ha
  rw [hsub_eq, hs1, hs2, hs3, hs4, hs5, hs6]
  have ha1 := dotElem_add_left F hdim ha hb (vAddM_isFunc F ha hb)
  have ha2 := dotElem_comm F hdim ha (vAddM_isFunc F ha hb)
  have ha3 := dotElem_add_left F hdim ha hb ha
  have ha4 := dotElem_comm F hdim hb (vAddM_isFunc F ha hb)
  have ha5 := dotElem_add_left F hdim ha hb hb
  rw [ha1, ha2, ha3, ha4, ha5, hs6] at hsum_nn
  change _ ≤ 2 * (dotElem F hdim (vSubM F dim x q) (vSubM F dim x q) ha ha +
      dotElem F hdim (vSubM F dim y q) (vSubM F dim y q) hb hb)
  linarith

/-- Helper: inner product of two `K`-vectors lies in `K`. -/
lemma dotM_mem_K (F : CompleteOrderedFieldM N) {dim K a b : N} (hdim : dim ∈ₘ omegaM N)
    (hK : IsEuclidSubfieldM F K) (ha : a ∈ₘ funsM dim K) (hb : b ∈ₘ funsM dim K) :
    dotM F dim a b ∈ₘ K := by
  have haR := funsM_sub_R hK.1 ha; have hbR := funsM_sub_R hK.1 hb
  have hPsum : Def1 N (fun m => m ⊆ₘ dim → sumM F m (vProdFnM F dim a b) ∈ₘ K) := by
    have h2 : Def2 N (fun m s => sumM F m (vProdFnM F dim a b) = s ∧ s ∈ₘ K) :=
      ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F dim a b))).comp defFn1_sndM).and
        (Def2.of_def1_right (Def1.mem_const K))
    exact (Def1.of_def2_right dim def2_subM).imp ((Def1.ex_of_def2 h2).iff_of_equiv fun m =>
      ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩)
  exact omegaM_ind hPsum (fun _ => by rw [sumM_zero]; exact hK.2.1)
    (fun m hm ih hsm => by
      have hmd : m ∈ₘ dim := hsm m (mem_succOrdM.mpr (Or.inl rfl))
      have hmsub : m ⊆ₘ dim := fun z hz => hsm z (mem_succOrdM.mpr (Or.inr hz))
      have hdom : m ∈ₘ domM (vProdFnM F dim a b) := by
        rw [domM_eq_of_isFuncM (vProdFnM_isFunc F haR hbR)]
        exact hmd
      rw [sumM_succ_of_mem F hm hdom, vProdFnM_app F haR hbR hmd]
      exact hK.2.2.2.1 _ _ (ih hmsub) (hK.2.2.2.2.1 _ _ (appM_mem (mem_funsM.mp ha) hmd) (appM_mem
        (mem_funsM.mp hb) hmd)))
    dim hdim (subM_refl dim)

/-- Helper: `coeffVecM basis w` has coordinates in `K` when `basis` and `w` are over `K`. -/
lemma coeffVecM_mem_K (F : CompleteOrderedFieldM N) {dim K d basis w : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (ho : IsOrthonormalM F dim d basis) (hbasisK : ∀ j : N, j ∈ₘ d → (basis ⬝ₘ j) ∈ₘ funsM dim K)
    (hwK : w ∈ₘ funsM dim K) : IsFuncM (coeffVecM F hdim d basis w) d K := by
  have hwR := funsM_sub_R hK.1 hwK
  have hcR := coeffVecM_isFunc F hdim ho.1 hwR
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases mem_prodM.mp (hcR.1 p hp) with ⟨j, hj, y, _, rfl⟩
    have hy : y = dotM F dim (basis ⬝ₘ j) w := (appM_eq_of_mem hcR hp).symm.trans (coeffVecM_app F
      hdim ho.1 hwR hj)
    exact opairM_mem_prodM.mpr ⟨hj, hy ▸ dotM_mem_K F hdim hK (hbasisK j hj) hwK⟩
  · rcases hcR.2 j hj with ⟨y, _, hjy, huniq⟩
    have hy : y = dotM F dim (basis ⬝ₘ j) w := (appM_eq_of_mem hcR hjy).symm.trans (coeffVecM_app
      F hdim ho.1 hwR hj)
    exact ⟨y, hy ▸ dotM_mem_K F hdim hK (hbasisK j hj) hwK, hjy, huniq⟩

private lemma successor_mem_of_sphere_over_subfield (F : CompleteOrderedFieldM N)
    {dim K x d v c₀ tx : N} (hK : IsEuclidSubfieldM F K)
    (hdω : d ∈ₘ omegaM N) (hd_ne0 : d ≠ emptyM N)
    (hv : IsOrthonormalM F dim d v) (hvK_fn : IsFuncM v d (funsM dim K))
    (hc₀K : c₀ ∈ₘ funsM dim K) (htxR : IsFuncM tx d F.R)
    (hx_c₀ : x = vAddM F dim c₀ (linCombM F dim d tx v)) (hx_not : ¬ (x ∈ₘ funsM dim K))
    (R₀_el : ElemM F) (hR₀_K : R₀_el.val ∈ₘ K)
    (hR₀_eq : R₀_el = dotElem F hdω tx tx htxR htxR) : succOrdM (emptyM N) ∈ₘ d := by
  have hc₀R := funsM_sub_R hK.1 hc₀K
  have h0_in_d : emptyM N ∈ₘ d := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
      omegaM_isOrdinal hdω) with hlt | heq | hgt
    · exact hlt
    · exact (hd_ne0 heq.symm).elim
    · exact (notMem_emptyM d hgt).elim
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ mem_omegaM_zero))
      (isOrdinalM_mem omegaM_isOrdinal hdω) with hlt | heq | hgt
  · exact hlt
  · exfalso
    -- `d = {0}`, so `R₀ = tx(0)²` and `tx(0) = ± sqrtM R₀ ∈ K`, contradicting `x ∉ K^dim`!
    let t0 : ElemM F := ⟨tx ⬝ₘ emptyM N, appM_mem htxR h0_in_d⟩
    have hdot1 : dotElem F hdω tx tx htxR htxR = t0 * t0 := by
      apply ElemM.ext
      change sumM F d (vProdFnM F d tx tx) = F.mul ⬝ₘ opairM (tx ⬝ₘ emptyM N) (tx ⬝ₘ emptyM N)
      have hdom : emptyM N ∈ₘ domM (vProdFnM F d tx tx) := by
        rw [domM_eq_of_isFuncM (vProdFnM_isFunc F htxR htxR)]; exact h0_in_d
      have hsum1 : sumM F (succOrdM (emptyM N)) (vProdFnM F d tx tx) =
          F.mul ⬝ₘ opairM (tx ⬝ₘ emptyM N) (tx ⬝ₘ emptyM N) := by
        rw [sumM_succ_of_mem F mem_omegaM_zero hdom, sumM_zero, vProdFnM_app F htxR htxR
          h0_in_d]
        exact congrArg ElemM.val (zero_add (t0 * t0))
      rw [heq] at hsum1; exact hsum1
    have hsq_t0 : t0 * t0 = R₀_el := hdot1.symm.trans hR₀_eq.symm
    have ht0_K : t0.val ∈ₘ K :=
      hK.quad_root_mem (a := (1 : ElemM F)) (b := (0 : ElemM F)) (c := -R₀_el) (x := t0)
        hK.2.2.1 hK.2.1 (hK.neg_mem (a := R₀_el) hR₀_K) (Or.inl one_ne_zero)
        (by linear_combination hsq_t0)
    have htxK : IsFuncM tx d K := by
      refine ⟨fun p hp => ?_, fun i hi => ?_⟩
      · rcases mem_prodM.mp (htxR.1 p hp) with ⟨i, hi, y, _, rfl⟩
        have hi0 : i = emptyM N := by
          rw [← heq] at hi
          rcases mem_succOrdM.mp hi with rfl | h'
          · rfl
          · exact (notMem_emptyM i h').elim
        subst hi0
        have hy : y = t0.val := (appM_eq_of_mem htxR hp).symm
        exact opairM_mem_prodM.mpr ⟨hi, hy ▸ ht0_K⟩
      · rcases htxR.2 i hi with ⟨y, _, hiy, huniq⟩
        have hi0 : i = emptyM N := by
          rw [← heq] at hi
          rcases mem_succOrdM.mp hi with rfl | h'
          · rfl
          · exact (notMem_emptyM i h').elim
        subst hi0
        have hy : y = t0.val := (appM_eq_of_mem htxR hiy).symm
        exact ⟨y, hy ▸ ht0_K, hiy, huniq⟩
    have hlcK : IsFuncM (linCombM F dim d tx v) dim K :=
      linCombM_mem_sub F hdω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 htxK hvK_fn
    have hxK : x ∈ₘ funsM dim K := by
      rw [hx_c₀]
      have hxR' := vAddM_isFunc F hc₀R (linCombM_isFunc_self F hdω htxR hv.1)
      exact mem_funsM.mpr ⟨fun p hp => by
        rcases mem_prodM.mp (hxR'.1 p hp) with ⟨j, hj, y, _, rfl⟩
        have hy : y = (vAddM F dim c₀ (linCombM F dim d tx v) ⬝ₘ j) := (appM_eq_of_mem hxR'
          hp).symm
        rw [hy, vAddM_app F hc₀R (linCombM_isFunc_self F hdω htxR hv.1) hj]
        exact opairM_mem_prodM.mpr ⟨hj, hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hc₀K) hj)
          (appM_mem hlcK hj)⟩,
        fun j hj => by
          rcases hxR'.2 j hj with ⟨y, _, hjy, huniq⟩
          have hy : y = (vAddM F dim c₀ (linCombM F dim d tx v) ⬝ₘ j) := (appM_eq_of_mem hxR'
            hjy).symm
          have hyK : y ∈ₘ K := by
            rw [hy, vAddM_app F hc₀R (linCombM_isFunc_self F hdω htxR hv.1) hj]
            exact hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hc₀K) hj) (appM_mem hlcK hj)
          exact ⟨y, hyK, hjy, huniq⟩⟩
    exact hx_not hxK
  · rcases mem_succOrdM.mp hgt with h0 | h0
    · exact (hd_ne0 h0).elim
    · exact (notMem_emptyM d h0).elim

/-- **Existence of Minimal `K`-Locus (`exists_minLocusM`)**:
For any Euclidean subfield `K` and `x ∈ F.R^dim \ K^dim`, there exists a `K`-locus `L`
containing `x` such that every `K`-hyperplane and every `K`-sphere containing `x` contains
ALL of `L`. -/
theorem exists_minLocusM (F : CompleteOrderedFieldM N) {dim K x : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hx : IsFuncM x dim F.R) (hx_not : ¬ (x ∈ₘ funsM dim K)) :
    ∃ L : N, IsLocusM F dim K L ∧ MemLocusM F dim x L ∧
      (∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w x = b →
        ∀ p : N, MemLocusM F dim p L → dotM F dim w p = b) ∧
      (∀ c R : N, c ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim x c = R →
        ∀ p : N, MemLocusM F dim p L → sqDistM F dim p c = R) := by
  obtain ⟨m, u, d, v, a₀, _, _, hdω, hd_sub, _, hv, _, hvK, _, ha₀K, hx_decomp, hHyp⟩ :=
    exists_orthonormal_decompM F hdim hK hx
  have hd_in : d ∈ₘ succOrdM dim := by
    rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hdω) (isOrdinalM_mem omegaM_isOrdinal
      hdim)).mp hd_sub with hlt | heq
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
  have ha₀R := funsM_sub_R hK.1 ha₀K
  have hd_ne0 : d ≠ emptyM N := by
    intro hd0
    have hxa0 : x = a₀ := by
      rw [hx_decomp, hd0, linCombM_zero, vAddM_vZeroM F ha₀R]
    exact hx_not (hxa0 ▸ ha₀K)
  by_cases hsph : ∃ c : N, c ∈ₘ funsM dim K ∧ sqDistM F dim x c ∈ₘ K
  · -- Sphere case!
    rcases hsph with ⟨c, hcK, hR_K⟩
    have hcR := funsM_sub_R hK.1 hcK
    let R_el : ElemM F := ⟨sqDistM F dim x c, sqDistM_mem F hdim hx hcR⟩
    -- Project `c - a₀` onto `span(v)` to obtain the center `c₀ ∈ A ∩ K^dim`.
    let ca₀ := vSubM F dim c a₀
    have hca₀R := vSubM_isFunc F hcR ha₀R
    let coeff_c := coeffVecM F hdim d v ca₀
    have hcoeff_cR := coeffVecM_isFunc F hdim hv.1 hca₀R
    let pc := linCombM F dim d coeff_c v
    have hpcR := linCombM_isFunc_self F hdω hcoeff_cR hv.1
    let c₀ := vAddM F dim a₀ pc
    have hc₀R := vAddM_isFunc F ha₀R hpcR
    -- Show `c₀ ∈ funsM dim K`!
    have hca₀K_mem : ca₀ ∈ₘ funsM dim K := vSubM_mem_funsK hK hcK ha₀K
    have hcoeff_cK : IsFuncM coeff_c d K := coeffVecM_mem_K F hdim hK hv hvK hca₀K_mem
    have hvK_fn : IsFuncM v d (funsM dim K) := ⟨fun p hp => by
      rcases mem_prodM.mp (hv.1.1 p hp) with ⟨i, hi, y, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem hv.1 hp) ▸ hvK i hi⟩,
      fun i hi => by rcases hv.1.2 i hi with ⟨y, _, hiy, huniq⟩; exact ⟨y, (appM_eq_of_mem hv.1
        hiy) ▸ hvK i hi, hiy, huniq⟩⟩
    have hpcK : IsFuncM pc dim K := linCombM_mem_sub F hdω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1
      hcoeff_cK hvK_fn
    have hc₀K : c₀ ∈ₘ funsM dim K := mem_funsM.mpr ⟨fun p hp => by
      rcases mem_prodM.mp (hc₀R.1 p hp) with ⟨j, hj, y, _, rfl⟩
      have hy : y = (c₀ ⬝ₘ j) := (appM_eq_of_mem hc₀R hp).symm
      rw [hy, vAddM_app F ha₀R hpcR hj]
      exact opairM_mem_prodM.mpr ⟨hj, hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp ha₀K) hj)
        (appM_mem hpcK hj)⟩,
      fun j hj => by
        rcases hc₀R.2 j hj with ⟨y, _, hjy, huniq⟩
        have hy : y = (c₀ ⬝ₘ j) := (appM_eq_of_mem hc₀R hjy).symm
        exact ⟨y, (by rw [hy, vAddM_app F ha₀R hpcR hj]; exact hK.2.2.2.1 _ _ (appM_mem
          (mem_funsM.mp ha₀K) hj) (appM_mem hpcK hj)), hjy, huniq⟩⟩
    -- Pythagoras: `(c₀ - c) ⊥ v_i` for every `i ∈ d`!
    have hc₀c_orth : ∀ i : N, i ∈ₘ d → dotM F dim (v ⬝ₘ i) (vSubM F dim c₀ c) = F.zero :=
      fun i hi => by
      have hviR := mem_funsM.mp (appM_mem hv.1 hi)
      have hsub_eq : vSubM F dim c₀ c = vScaleM F dim (-(1 : ElemM F)).val (vSubM F dim ca₀ pc) :=
        funcM_ext (vSubM_isFunc F hc₀R hcR) (vScaleM_isFunc F (-(1 : ElemM F)).mem (vSubM_isFunc F
          hca₀R hpcR)) fun j hj => by
          have h1 := congrArg ElemM.val (vSubM_app F hc₀R hcR hj)
          have h2 := congrArg ElemM.val (vSubM_app F hca₀R hpcR hj)
          dsimp only at h1 h2
          rw [h1, vScaleM_app F (-(1 : ElemM F)).mem (vSubM_isFunc F hca₀R hpcR) hj, h2]
          have hc0j : (⟨c₀ ⬝ₘ j, appM_mem hc₀R hj⟩ : ElemM F) = ⟨a₀ ⬝ₘ j, appM_mem ha₀R hj⟩ +
            ⟨pc ⬝ₘ j, appM_mem hpcR hj⟩ :=
            ElemM.ext (vAddM_app F ha₀R hpcR hj)
          have hca0j : (⟨ca₀ ⬝ₘ j, appM_mem hca₀R hj⟩ : ElemM F) = ⟨c ⬝ₘ j, appM_mem hcR hj⟩ -
            ⟨a₀ ⬝ₘ j, appM_mem ha₀R hj⟩ :=
            vSubM_app F hcR ha₀R hj
          exact congrArg ElemM.val (show (⟨c₀ ⬝ₘ j, appM_mem hc₀R hj⟩ : ElemM F) - ⟨c ⬝ₘ j,
            appM_mem hcR hj⟩ =
            (-(1 : ElemM F)) * (⟨ca₀ ⬝ₘ j, appM_mem hca₀R hj⟩ - ⟨pc ⬝ₘ j, appM_mem hpcR hj⟩) by
              rw [hc0j, hca0j]
              ring)
      have hdot0 : dotElem F hdim (vSubM F dim ca₀ pc) (v ⬝ₘ i) (vSubM_isFunc F hca₀R hpcR) hviR =
        0 :=
        dotElem_sub_proj_zero F hdim hdω hv hca₀R hi
      have hdot1 : dotElem F hdim (v ⬝ₘ i) (vSubM F dim c₀ c) hviR (vSubM_isFunc F hc₀R hcR) =
        0 := by
        rw [dotElem_comm F hdim hviR (vSubM_isFunc F hc₀R hcR)]
        have : dotElem F hdim (vSubM F dim c₀ c) (v ⬝ₘ i) (vSubM_isFunc F hc₀R hcR) hviR =
            dotElem F hdim (vScaleM F dim (-(1 : ElemM F)).val (vSubM F dim ca₀ pc)) (v ⬝ₘ i)
              (vScaleM_isFunc F (-(1 : ElemM F)).mem (vSubM_isFunc F hca₀R hpcR)) hviR := by
          apply ElemM.ext; dsimp only [dotElem]; rw [← hsub_eq]
        rw [this, dotElem_scale_left F (-1) hdim (vSubM_isFunc F hca₀R hpcR) hviR, hdot0, mul_zero]
      exact congrArg ElemM.val hdot1
    -- For ANY `t : d → F.R`, `sqDist (c₀ + linComb d t v) c = sqDist c₀ c + dot t t`!
    have hpyth : ∀ t : N, ∀ ht : IsFuncM t d F.R,
        sqDistElem F hdim (vAddM F dim c₀ (linCombM F dim d t v)) c (vAddM_isFunc F hc₀R
          (linCombM_isFunc_self F hdω ht hv.1)) hcR =
          sqDistElem F hdim c₀ c hc₀R hcR + dotElem F hdω t t ht ht := fun t ht => by
      have hlt := linCombM_isFunc_self F hdω ht hv.1
      rw [sqDistElem_add_left F hdim hc₀R hlt hcR,
          dotElem_comm F hdim (vSubM_isFunc F hc₀R hcR) hlt,
          dotElem_linComb_orth_zero F hdim hdω ht hv.1 (vSubM_isFunc F hc₀R hcR) hc₀c_orth,
          dotElem_linComb_linComb_orthonormal F hdim hdω ht ht hv]
      ring
    -- Express `x = c₀ + linComb d t_x v`!
    let tx := vSubM F d (coeffVecM F hdim d v (vSubM F dim x a₀)) coeff_c
    have htxR : IsFuncM tx d F.R := vSubM_isFunc F (coeffVecM_isFunc F hdim hv.1 (vSubM_isFunc F
      hx ha₀R)) hcoeff_cR
    have hx_c₀ : x = vAddM F dim c₀ (linCombM F dim d tx v) := by
      have hsum : vAddM F d coeff_c tx = coeffVecM F hdim d v (vSubM F dim x a₀) := by
        rw [vAddM_comm F hcoeff_cR htxR]; exact vAddM_vSubM F (coeffVecM_isFunc F hdim hv.1
          (vSubM_isFunc F hx ha₀R)) hcoeff_cR
      rw [hx_decomp, ← hsum, ← linCombM_add_coeffs F hdω hcoeff_cR htxR hv.1,
          ← vAddM_assoc F ha₀R hpcR (linCombM_isFunc_self F hdω htxR hv.1)]
    -- Compute `R₀ := sqDist x c₀ = dot tx tx = R - sqDist c₀ c ∈ K`, `R₀ > 0`!
    let R₀_el : ElemM F := sqDistElem F hdim x c₀ hx hc₀R
    have hR₀_eq : R₀_el = dotElem F hdω tx tx htxR htxR := by
      have h1 : vSubM F dim x c₀ = linCombM F dim d tx v := by
        rw [hx_c₀]; exact vSubM_vAddM_left F hc₀R (linCombM_isFunc_self F hdω htxR hv.1)
      apply ElemM.ext
      change dotM F dim (vSubM F dim x c₀) (vSubM F dim x c₀) = dotM F d tx tx
      rw [h1]
      exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω htxR htxR hv)
    have hR₀_sub : R₀_el = R_el - sqDistElem F hdim c₀ c hc₀R hcR := by
      have hpy := hpyth tx htxR
      have hxc : sqDistElem F hdim (vAddM F dim c₀ (linCombM F dim d tx v)) c
          (vAddM_isFunc F hc₀R (linCombM_isFunc_self F hdω htxR hv.1)) hcR = R_el := by
        apply ElemM.ext; dsimp only [sqDistElem, R_el]; rw [← hx_c₀]
      rw [hxc, ← hR₀_eq] at hpy; linarith
    have hsq_c₀c_K : (sqDistElem F hdim c₀ c hc₀R hcR).val ∈ₘ K := by
      have hc₀cK := vSubM_mem_funsK hK hc₀K hcK
      exact dotM_mem_K F hdim hK hc₀cK hc₀cK
    have hR₀_K : R₀_el.val ∈ₘ K := by
      have h := hK.sub_mem (a := R_el) (b := sqDistElem F hdim c₀ c hc₀R hcR) hR_K hsq_c₀c_K
      have heq : (R_el - sqDistElem F hdim c₀ c hc₀R hcR).val = R₀_el.val := congrArg ElemM.val
        hR₀_sub.symm
      rwa [← heq]
    have hR₀_nn : 0 ≤ R₀_el := sqDistElem_nonneg F hdim hx hc₀R
    have hR₀_ne0 : R₀_el.val ≠ F.zero := fun h0 =>
      hx_not (((sqDistElem_eq_zero_iff F hdim hx hc₀R).mp (ElemM.ext h0)) ▸ hc₀K)
    have h1_in_d : succOrdM (emptyM N) ∈ₘ d :=
      successor_mem_of_sphere_over_subfield F hK hdω hd_ne0 hv hvK_fn hc₀K htxR hx_c₀ hx_not
        R₀_el hR₀_K hR₀_eq
    -- Assemble sphere locus `L = ⟨d, c₀, v, {R₀}⟩`!
    let L := opairM d (opairM c₀ (opairM v (singM R₀_el.val)))
    have hL_is : IsLocusM F dim K L :=
      ⟨d, c₀, v, singM R₀_el.val, rfl, hd_in, hd_ne0, hc₀K, hv, hvK,
       Or.inr ⟨R₀_el.val, rfl, hR₀_K, hR₀_nn, hR₀_ne0, h1_in_d⟩⟩
    have hL_mem_x : MemLocusM F dim x L := by
      simp only [MemLocusM, L, fstM_opairM, sndM_opairM]
      refine ⟨mem_funsM.mpr hx, ⟨tx, htxR, hx_c₀⟩, fun R' hR' => ?_⟩
      exact (mem_singM.mp hR').symm
    have hL_hyp : ∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w x = b →
        ∀ p : N, MemLocusM F dim p L → dotM F dim w p = b := fun w b hwK hbK hwx p hpL => by
      rcases hpL with ⟨_, ⟨t, htR, hp_eq⟩, _⟩
      simp only [L, fstM_opairM, sndM_opairM] at htR hp_eq
      have hp_a₀ : p = vAddM F dim a₀ (linCombM F dim d (vAddM F d coeff_c t) v) := by
        rw [hp_eq, ← linCombM_add_coeffs F hdω hcoeff_cR htR hv.1,
            ← vAddM_assoc F ha₀R hpcR (linCombM_isFunc_self F hdω htR hv.1)]
      rw [hp_a₀]
      exact hHyp w b (vAddM F d coeff_c t) hwK hbK hwx (vAddM_isFunc F hcoeff_cR htR)
    refine ⟨L, hL_is, hL_mem_x, hL_hyp, fun c' R' hc'K hR'K hx_sq p hpL => ?_⟩
    have hc'R := funsM_sub_R hK.1 hc'K
    have hpR := mem_funsM.mp hpL.1
    have hp_sq0 : sqDistM F dim p c₀ = R₀_el.val := by
      have h := hpL.2.2 R₀_el.val (by simp [L, mem_singM])
      simpa [L] using h
    -- Subtract the two spheres: `⟨c₀ - c', x⟩ ∈ K`!
    let w := vSubM F dim c₀ c'
    have hwR := vSubM_isFunc F hc₀R hc'R
    have hwK : w ∈ₘ funsM dim K := vSubM_mem_funsK hK hc₀K hc'K
    have hdiff_x := sqDistElem_sub_eq F hdim hx hc'R hc₀R
    have hdiff_p := sqDistElem_sub_eq F hdim hpR hc'R hc₀R
    have hdot_K : dotM F dim w x ∈ₘ K := by
      let R'_el : ElemM F := ⟨R', hK.1 _ hR'K⟩
      let d1 : ElemM F := dotElem F hdim c' c' hc'R hc'R
      let d0 : ElemM F := dotElem F hdim c₀ c₀ hc₀R hc₀R
      have h2K : ((2 : ElemM F)).val ∈ₘ K := by
        have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
        rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
      have hval : dotElem F hdim w x hwR hx = (R'_el - R₀_el - d1 + d0) / 2 := by
        have hR'eq : sqDistElem F hdim x c' hx hc'R = R'_el := ElemM.ext hx_sq
        have h2ne : (2 : ElemM F) ≠ 0 := two_ne_zero
        field_simp [h2ne]; linarith
      have hnumK : (R'_el - R₀_el - d1 + d0).val ∈ₘ K :=
        hK.2.2.2.1 _ _ (hK.sub_mem (a := R'_el - R₀_el) (b := d1) (hK.sub_mem (a := R'_el) (b :=
          R₀_el) hR'K hR₀_K) (dotM_mem_K F hdim hK hc'K hc'K))
          (dotM_mem_K F hdim hK hc₀K hc₀K)
      have hdivK := hK.div_mem (a := R'_el - R₀_el - d1 + d0) (b := 2) hnumK h2K two_ne_zero
      have heq : ((R'_el - R₀_el - d1 + d0) / 2).val = dotM F dim w x := congrArg ElemM.val
        hval.symm
      rwa [← heq]
    have hdot_eq : dotM F dim w p = dotM F dim w x := hL_hyp w (dotM F dim w x) hwK hdot_K rfl p hpL
    have hdot_el : dotElem F hdim w p hwR hpR = dotElem F hdim w x hwR hx := ElemM.ext hdot_eq
    have hp_eq : sqDistElem F hdim p c' hpR hc'R = sqDistElem F hdim x c' hx hc'R := by
      have hp0 : sqDistElem F hdim p c₀ hpR hc₀R = sqDistElem F hdim x c₀ hx hc₀R :=
        ElemM.ext hp_sq0
      linarith
    exact (congrArg ElemM.val hp_eq).trans hx_sq
  · -- Flat case: `L = ⟨d, a₀, v, ∅⟩`!
    let L := opairM d (opairM a₀ (opairM v (emptyM N)))
    refine ⟨L, ⟨d, a₀, v, emptyM N, rfl, hd_in, hd_ne0, ha₀K, hv, hvK, Or.inl rfl⟩,
      by simp only [MemLocusM, L, fstM_opairM, sndM_opairM]
         exact ⟨mem_funsM.mpr hx, ⟨coeffVecM F hdim d v (vSubM F dim x a₀),
           coeffVecM_isFunc F hdim hv.1 (vSubM_isFunc F hx ha₀R), hx_decomp⟩,
           fun R' hR' => (notMem_emptyM R' hR').elim⟩,
      fun w b hwK hbK hwx p hpL => by
        rcases hpL with ⟨_, ⟨t, htR, hp_eq⟩, _⟩
        simp only [L, fstM_opairM, sndM_opairM] at htR hp_eq
        rw [hp_eq]; exact hHyp w b t hwK hbK hwx htR,
      fun c R hcK hRK hx_sq => (hsph ⟨c, hcK, hx_sq.symm ▸ hRK⟩).elim⟩

/-- Distinct pairwise distances on a set `S ⊆ funsM dim F.R` for coloring `c : S → ω`. -/
def DistinctOnM (F : CompleteOrderedFieldM N) (dim S c : N) : Prop :=
  ∀ x y u v : N, x ∈ₘ S → y ∈ₘ S → u ∈ₘ S → v ∈ₘ S →
    (c ⬝ₘ x) = (c ⬝ₘ y) → (c ⬝ₘ x) = (c ⬝ₘ u) → (c ⬝ₘ x) = (c ⬝ₘ v) →
    x ≠ y → u ≠ v → sqDistM F dim x y = sqDistM F dim u v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- **Miracle Safety Lemma (`miracle_safetyM`)**:
If `c` has distinct pairwise distances on `K^dim`, `L` is minimal for `x ∉ K^dim` over `K`, and
color `k` has at least 3 distinct points `p₁, p₂, p₃ ∈ L ∩ K^dim`, then adding `x` to color `k`
creates zero repeated distances with `c⁻¹(k) ∩ K^dim`! -/
theorem miracle_safetyM (F : CompleteOrderedFieldM N) {dim K c x L k p₁ p₂ p₃ : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hDist : DistinctOnM F dim (funsM dim K) c)
    (hx : IsFuncM x dim F.R) (_hx_not : ¬ (x ∈ₘ funsM dim K))
    (hHyp : ∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w x = b →
      ∀ p : N, MemLocusM F dim p L → dotM F dim w p = b)
    (hSph : ∀ y R : N, y ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim x y = R →
      ∀ p : N, MemLocusM F dim p L → sqDistM F dim p y = R)
    (hp₁ : p₁ ∈ₘ funsM dim K ∧ MemLocusM F dim p₁ L ∧ (c ⬝ₘ p₁) = k)
    (hp₂ : p₂ ∈ₘ funsM dim K ∧ MemLocusM F dim p₂ L ∧ (c ⬝ₘ p₂) = k)
    (hp₃ : p₃ ∈ₘ funsM dim K ∧ MemLocusM F dim p₃ L ∧ (c ⬝ₘ p₃) = k)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (∀ y z : N, y ∈ₘ funsM dim K → z ∈ₘ funsM dim K →
      (c ⬝ₘ y) = k → (c ⬝ₘ z) = k → y ≠ z → sqDistM F dim x y ≠ sqDistM F dim x z) ∧
    (∀ y u v : N, y ∈ₘ funsM dim K → u ∈ₘ funsM dim K → v ∈ₘ funsM dim K →
      (c ⬝ₘ y) = k → (c ⬝ₘ u) = k → (c ⬝ₘ v) = k → u ≠ v →
      sqDistM F dim x y ≠ sqDistM F dim u v) := by
  have hsqK : ∀ a b : N, a ∈ₘ funsM dim K → b ∈ₘ funsM dim K → sqDistM F dim a b ∈ₘ K :=
    fun a b ha hb => by
    have haR := funsM_sub_R hK.1 ha; have hbR := funsM_sub_R hK.1 hb
    have hdR := vSubM_isFunc F haR hbR
    have habK := vSubM_mem_funsK hK ha hb
    have hPsum : Def1 N (fun j => j ⊆ₘ dim → sumM F j (vProdFnM F dim (vSubM F dim a b)
      (vSubM F dim a b)) ∈ₘ K) := by
      have h2 : Def2 N (fun j s => sumM F j (vProdFnM F dim (vSubM F dim a b) (vSubM F dim a b)) =
        s ∧ s ∈ₘ K) :=
        ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F dim (vSubM F dim a b) (vSubM F dim a
          b)))).comp defFn1_sndM).and
          (Def2.of_def1_right (Def1.mem_const K))
      exact (Def1.of_def2_right dim def2_subM).imp ((Def1.ex_of_def2 h2).iff_of_equiv fun j =>
        ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩)
    exact omegaM_ind hPsum (fun _ => by rw [sumM_zero]; exact hK.2.1)
      (fun j hj ih hsj => by
        have hjd : j ∈ₘ dim := hsj j (mem_succOrdM.mpr (Or.inl rfl))
        have hjsub : j ⊆ₘ dim := fun z' hz' => hsj z' (mem_succOrdM.mpr (Or.inr hz'))
        have hdom : j ∈ₘ domM (vProdFnM F dim (vSubM F dim a b) (vSubM F dim a b)) := by
          rw [domM_eq_of_isFuncM (vProdFnM_isFunc F hdR hdR)]; exact hjd
        rw [sumM_succ_of_mem F hj hdom, vProdFnM_app F hdR hdR hjd]
        have hdK := appM_mem (mem_funsM.mp habK) hjd
        exact hK.2.2.2.1 _ _ (ih hjsub) (hK.2.2.2.2.1 _ _ hdK hdK))
      dim hdim (subM_refl dim)
  constructor
  · -- Part 1: Apex isosceles `sqDist x y = sqDist x z` with `y ≠ z`.
    intro y z hyK hzK hcy hcz hyz hEq
    have hyR := funsM_sub_R hK.1 hyK; have hzR := funsM_sub_R hK.1 hzK
    have hp₁R := funsM_sub_R hK.1 hp₁.1
    let w := vSubM F dim z y
    have hwR := vSubM_isFunc F hzR hyR
    have hwK : w ∈ₘ funsM dim K := vSubM_mem_funsK hK hzK hyK
    have hsub_x := sqDistElem_sub_eq F hdim hx hyR hzR
    have hsub_p := sqDistElem_sub_eq F hdim hp₁R hyR hzR
    have hdot_K : dotM F dim w x ∈ₘ K := by
      have hEq_el : sqDistElem F hdim x y hx hyR = sqDistElem F hdim x z hx hzR := ElemM.ext hEq
      have hdot_val : dotElem F hdim w x hwR hx = (dotElem F hdim z z hzR hzR - dotElem F hdim y y
        hyR hyR) / 2 := by
        have h2ne : (2 : ElemM F) ≠ 0 := two_ne_zero
        field_simp [h2ne]; linarith
      have hdot_zz : (dotElem F hdim z z hzR hzR).val ∈ₘ K := by
        have hz0 : vZeroM F dim ∈ₘ funsM dim K := mem_funsM.mpr (mkFuncM_isFunc _ fun _ _ => hK.2.1)
        have h : sqDistM F dim z (vZeroM F dim) = dotM F dim z z := by
          have : vSubM F dim z (vZeroM F dim) = z := funcM_ext (vSubM_isFunc F hzR (vZeroM_isFunc
            F dim)) hzR fun j hj => by
            have h1 := congrArg ElemM.val (vSubM_app F hzR (vZeroM_isFunc F dim) hj)
            dsimp only at h1; rw [h1]
            have h0 : (⟨vZeroM F dim ⬝ₘ j, appM_mem (vZeroM_isFunc F dim) hj⟩ : ElemM F) = 0 :=
              ElemM.ext (vZeroM_app F hj)
            exact congrArg ElemM.val (show (⟨z ⬝ₘ j, appM_mem hzR hj⟩ : ElemM F) - ⟨vZeroM F dim
              ⬝ₘ j, appM_mem (vZeroM_isFunc F dim) hj⟩ = ⟨z ⬝ₘ j, appM_mem hzR hj⟩ by rw [h0]; ring)
          unfold sqDistM; rw [this]
        change dotM F dim z z ∈ₘ K; rw [← h]; exact hsqK z (vZeroM F dim) hzK hz0
      have hdot_yy : (dotElem F hdim y y hyR hyR).val ∈ₘ K := by
        have hz0 : vZeroM F dim ∈ₘ funsM dim K := mem_funsM.mpr (mkFuncM_isFunc _ fun _ _ => hK.2.1)
        have h : sqDistM F dim y (vZeroM F dim) = dotM F dim y y := by
          have : vSubM F dim y (vZeroM F dim) = y := funcM_ext (vSubM_isFunc F hyR (vZeroM_isFunc
            F dim)) hyR fun j hj => by
            have h1 := congrArg ElemM.val (vSubM_app F hyR (vZeroM_isFunc F dim) hj)
            dsimp only at h1; rw [h1]
            have h0 : (⟨vZeroM F dim ⬝ₘ j, appM_mem (vZeroM_isFunc F dim) hj⟩ : ElemM F) = 0 :=
              ElemM.ext (vZeroM_app F hj)
            exact congrArg ElemM.val (show (⟨y ⬝ₘ j, appM_mem hyR hj⟩ : ElemM F) - ⟨vZeroM F dim
              ⬝ₘ j, appM_mem (vZeroM_isFunc F dim) hj⟩ = ⟨y ⬝ₘ j, appM_mem hyR hj⟩ by rw [h0]; ring)
          unfold sqDistM; rw [this]
        change dotM F dim y y ∈ₘ K; rw [← h]; exact hsqK y (vZeroM F dim) hyK hz0
      have h2K : ((2 : ElemM F)).val ∈ₘ K := by
        have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
        rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
      have hdiv := hK.div_mem (a := dotElem F hdim z z hzR hzR - dotElem F hdim y y hyR hyR) (b :=
        2)
        (hK.sub_mem hdot_zz hdot_yy) h2K two_ne_zero
      have heq : ((dotElem F hdim z z hzR hzR - dotElem F hdim y y hyR hyR) / 2).val =
        dotM F dim w x :=
        congrArg ElemM.val hdot_val.symm
      rwa [← heq]
    have hdot_p : dotM F dim w p₁ = dotM F dim w x := hHyp w (dotM F dim w x) hwK hdot_K rfl p₁
      hp₁.2.1
    have hp_sq : sqDistM F dim p₁ y = sqDistM F dim p₁ z := by
      have h1 : sqDistElem F hdim x y hx hyR = sqDistElem F hdim x z hx hzR := ElemM.ext hEq
      have h2 : dotElem F hdim w p₁ hwR hp₁R = dotElem F hdim w x hwR hx := ElemM.ext hdot_p
      exact congrArg ElemM.val (show sqDistElem F hdim p₁ y hp₁R hyR = sqDistElem F hdim p₁ z hp₁R
        hzR by linarith)
    have hp₁_ne_y : p₁ ≠ y := fun h => by
      subst h
      have hz0 : sqDistElem F hdim p₁ p₁ hp₁R hp₁R = 0 := (sqDistElem_eq_zero_iff F hdim hp₁R
        hp₁R).mpr rfl
      have h0 : sqDistElem F hdim p₁ z hp₁R hzR = 0 := (ElemM.ext hp_sq).symm.trans hz0
      exact hyz ((sqDistElem_eq_zero_iff F hdim hp₁R hzR).mp h0)
    have hp₁_ne_z : p₁ ≠ z := fun h => by
      subst h
      have hz0 : sqDistElem F hdim p₁ p₁ hp₁R hp₁R = 0 := (sqDistElem_eq_zero_iff F hdim hp₁R
        hp₁R).mpr rfl
      have h0 : sqDistElem F hdim p₁ y hp₁R hyR = 0 := (ElemM.ext hp_sq).trans hz0
      exact hyz ((sqDistElem_eq_zero_iff F hdim hp₁R hyR).mp h0).symm
    rcases hDist p₁ y p₁ z hp₁.1 hyK hp₁.1 hzK (hp₁.2.2.trans hcy.symm) rfl (hp₁.2.2.trans hcz.symm)
        hp₁_ne_y hp₁_ne_z hp_sq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hyz h2
    · exact hp₁_ne_z h1
  · -- Part 2: Sphere `sqDist x y = sqDist u v` with `u ≠ v`.
    intro y u v hyK huK hvK hcy hcu hcv huv hEq
    -- Pick `p ∈ {p₁, p₂, p₃}` with `p ≠ u ∧ p ≠ v`!
    have hex_p : ∃ p : N, p ∈ₘ funsM dim K ∧ MemLocusM F dim p L ∧ (c ⬝ₘ p) = k ∧ p ≠ u ∧ p ≠ v :=
      by
      by_cases h1u : p₁ = u
      · by_cases h2v : p₂ = v
        · exact ⟨p₃, hp₃.1, hp₃.2.1, hp₃.2.2, fun h => h13 (h1u.trans h.symm), fun h => h23
          (h2v.trans h.symm)⟩
        · exact ⟨p₂, hp₂.1, hp₂.2.1, hp₂.2.2, fun h => h12 (h1u.trans h.symm), h2v⟩
      · by_cases h1v : p₁ = v
        · by_cases h2u : p₂ = u
          · exact ⟨p₃, hp₃.1, hp₃.2.1, hp₃.2.2, fun h => h23 (h2u.trans h.symm), fun h => h13
            (h1v.trans h.symm)⟩
          · exact ⟨p₂, hp₂.1, hp₂.2.1, hp₂.2.2, h2u, fun h => h12 (h1v.trans h.symm)⟩
        · exact ⟨p₁, hp₁.1, hp₁.2.1, hp₁.2.2, h1u, h1v⟩
    rcases hex_p with ⟨p, hpK, hpL, hcp, hpu, hpv⟩
    have hp_sq : sqDistM F dim p y = sqDistM F dim u v :=
      hSph y (sqDistM F dim u v) hyK (hsqK u v huK hvK) hEq p hpL
    have hpR := funsM_sub_R hK.1 hpK; have hyR := funsM_sub_R hK.1 hyK
    have huR := funsM_sub_R hK.1 huK; have hvR := funsM_sub_R hK.1 hvK
    have hpy : p ≠ y := fun h => by
      subst h
      have h0 : sqDistElem F hdim u v huR hvR = 0 :=
        (ElemM.ext hp_sq).symm.trans ((sqDistElem_eq_zero_iff F hdim hpR hpR).mpr rfl)
      exact huv ((sqDistElem_eq_zero_iff F hdim huR hvR).mp h0)
    rcases hDist p y u v hpK hyK huK hvK (hcp.trans hcy.symm) (hcp.trans hcu.symm)
      (hcp.trans hcv.symm)
        hpy huv hp_sq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpu h1
    · exact hpv h1

private lemma sumM_zero_vector (F : CompleteOrderedFieldM N) {d : N} (hd : d ∈ₘ omegaM N) :
    sumM F d (vZeroM F d) = F.zero :=
  (sumM_eq_zero_iff F hd (vZeroM_isFunc F d) (fun j hj => by
    rw [vZeroM_app F hj]
    exact F.le_refl _ F.zero_mem)).mpr (fun _ hj => vZeroM_app F hj)

private lemma not_constant_sqDist_on_flat (F : CompleteOrderedFieldM N) {dim d base basis y R : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (h0_in_d : emptyM N ∈ₘ d)
    (hbaseR : IsFuncM base dim F.R) (ho : IsOrthonormalM F dim d basis)
    (hyR : IsFuncM y dim F.R) (hR_mem : R ∈ₘ F.R)
    (hconst : ∀ p : N, MemLocusM F dim p (opairM d (opairM base (opairM basis (emptyM N)))) →
      sqDistM F dim p y = R) : False := by
  have hv0R := mem_funsM.mp (appM_mem ho.1 h0_in_d)
  let f_pt : ElemM F → N := fun t =>
    vAddM F dim base (linCombM F dim d (vScaleM F d t.val (eVecM F d (emptyM N))) basis)
  have hf_mem : ∀ t : ElemM F, MemLocusM F dim (f_pt t) (opairM d (opairM base (opairM basis
    (emptyM N)))) := fun t => by
    have hcR := vScaleM_isFunc F t.mem (eVecM_isFunc F d (emptyM N))
    simp only [MemLocusM, fstM_opairM, sndM_opairM]
    exact ⟨mem_funsM.mpr (vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω hcR ho.1)),
      ⟨_, hcR, rfl⟩, fun R' hR' => (notMem_emptyM R' hR').elim⟩
  have hf_sq : ∀ t : ElemM F,
      sqDistElem F hdim (f_pt t) y (mem_funsM.mp (hf_mem t).1) hyR =
        sqDistElem F hdim base y hbaseR hyR +
        2 * t * dotElem F hdim (vSubM F dim base y) (basis ⬝ₘ emptyM N) (vSubM_isFunc F hbaseR
          hyR) hv0R +
        t * t := fun t => by
    have hcR := vScaleM_isFunc F t.mem (eVecM_isFunc F d (emptyM N))
    have hlcR := linCombM_isFunc_self F hdω hcR ho.1
    rw [sqDistElem_add_left F hdim hbaseR hlcR hyR,
        dotElem_linComb_linComb_orthonormal F hdim hdω hcR hcR ho]
    -- Compute `dot c c = t * t` and `dot (base - y) (linComb c basis) = t * dot (base - y) v_0`!
    have hcc : dotElem F hdω (vScaleM F d t.val (eVecM F d (emptyM N)))
        (vScaleM F d t.val (eVecM F d (emptyM N))) hcR hcR = t * t := by
      rw [dotElem_scale_left F t hdω (eVecM_isFunc F d (emptyM N)) hcR,
          dotElem_comm F hdω (eVecM_isFunc F d (emptyM N)) hcR,
          dotElem_scale_left F t hdω (eVecM_isFunc F d (emptyM N)) (eVecM_isFunc F d (emptyM N)),
          dotElem_eVec F hdω (eVecM_isFunc F d (emptyM N)) h0_in_d]
      have h1 : (⟨eVecM F d (emptyM N) ⬝ₘ emptyM N, appM_mem (eVecM_isFunc F d
        (emptyM N)) h0_in_d⟩ : ElemM F) = 1 :=
        ElemM.ext (eVecM_app_eq F h0_in_d)
      rw [h1]; ring
    have hlin : dotElem F hdim (vSubM F dim base y) (linCombM F dim d (vScaleM F d t.val
      (eVecM F d (emptyM N))) basis)
        (vSubM_isFunc F hbaseR hyR) hlcR =
        t * dotElem F hdim (vSubM F dim base y) (basis ⬝ₘ emptyM N) (vSubM_isFunc F hbaseR hyR)
          hv0R := by
      rw [dotElem_comm F hdim (vSubM_isFunc F hbaseR hyR) hlcR]
      let s0 : ElemM F := t * dotElem F hdim (vSubM F dim base y) (basis ⬝ₘ emptyM N)
        (vSubM_isFunc F hbaseR hyR) hv0R
      let g := vScaleM F d s0.val (eVecM F d (emptyM N))
      have hgR : IsFuncM g d F.R := vScaleM_isFunc F s0.mem (eVecM_isFunc F d (emptyM N))
      rw [dotElem_linComb_left F hdim hdω hcR ho.1 (vSubM_isFunc F hbaseR hyR) hgR fun j hj => by
        rw [vScaleM_app F t.mem (eVecM_isFunc F d (emptyM N)) hj, vScaleM_app F s0.mem
          (eVecM_isFunc F d (emptyM N)) hj]
        by_cases h0 : j = emptyM N
        · subst h0; rw [eVecM_app_eq F h0_in_d]
          have hc := dotElem_comm F hdim (mem_funsM.mp (appM_mem ho.1 h0_in_d)) (vSubM_isFunc F
            hbaseR hyR)
          exact (congrArg ElemM.val (show s0 * 1 = (t * 1) * dotElem F hdim (basis ⬝ₘ emptyM N)
            (vSubM F dim base y) (mem_funsM.mp (appM_mem ho.1 h0_in_d)) (vSubM_isFunc F hbaseR
            hyR) by dsimp only [s0]; rw [hc]; ring))
        · rw [eVecM_app_ne F hj h0]
          exact (congrArg ElemM.val (show s0 * 0 = (t * 0) * dotElem F hdim (basis ⬝ₘ j)
            (vSubM F dim base y) (mem_funsM.mp (appM_mem ho.1 hj)) (vSubM_isFunc F hbaseR hyR)
            by ring))]
      have hsum := sumM_single F hdω hgR h0_in_d fun j hj hne => by
        rw [vScaleM_app F s0.mem (eVecM_isFunc F d (emptyM N)) hj, eVecM_app_ne F hj hne]
        exact congrArg ElemM.val (mul_zero s0)
      apply ElemM.ext; change sumM F d g = s0.val
      rw [hsum, vScaleM_app F s0.mem (eVecM_isFunc F d (emptyM N)) h0_in_d, eVecM_app_eq F
        h0_in_d]
      exact congrArg ElemM.val (mul_one s0)
    rw [hcc, hlin]; ring
  have h0 := hconst (f_pt 0) (hf_mem 0)
  have h1 := hconst (f_pt 1) (hf_mem 1)
  have hm1 := hconst (f_pt (-1)) (hf_mem (-1))
  have e0 : sqDistElem F hdim (f_pt 0) y (mem_funsM.mp (hf_mem 0).1) hyR = ⟨R, hR_mem⟩ :=
    ElemM.ext h0
  have e1 : sqDistElem F hdim (f_pt 1) y (mem_funsM.mp (hf_mem 1).1) hyR = ⟨R, hR_mem⟩ :=
    ElemM.ext h1
  have em1 : sqDistElem F hdim (f_pt (-1)) y (mem_funsM.mp (hf_mem (-1)).1) hyR = ⟨R, hR_mem⟩ :=
    ElemM.ext hm1
  rw [hf_sq 0] at e0; rw [hf_sq 1] at e1; rw [hf_sq (-1)] at em1
  have htwo : (2 : ElemM F) = 0 := by linarith
  exact two_ne_zero htwo

/-- **Axis-Disjointness Lemma (`axis_disjoint_validBallM`)**:
If `L` is a `K`-locus, `B` is a valid ball for `L`, `y ∈ B`, and `sqDist p y = R` is constant
for ALL `p ∈ L` with `R > 0` (actually `R ≠ 0`), then contradiction!
(Proof: Flat loci are unbounded, and on a sphere locus `L` of squared radius `R0`, the
parallelogram law with antipodal points `w, w'` gives `R ≥ R0`, whereas `w, y ∈ B` gives
`R = sqDist w y ≤ 2*(sqDist w q + sqDist y q) < 4*r² < R0`!) -/
theorem axis_disjoint_validBallM (F : CompleteOrderedFieldM N) {dim K L B y R : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hL : IsLocusM F dim K L) (hVB : ValidBallM F dim L B)
    (hyB : MemBallM F dim y B) (hR_mem : R ∈ₘ F.R)
    (hconst : ∀ p : N, MemLocusM F dim p L → sqDistM F dim p y = R) : False := by
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, hd_ne0, hbaseK, ho, _, hrad⟩
  have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
  have hbaseR := funsM_sub_R hK.1 hbaseK
  have hyR := mem_funsM.mp hyB.1
  have h0_in_d : emptyM N ∈ₘ d := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
      omegaM_isOrdinal hdω) with hlt | heq | hgt
    · exact hlt
    · exact (hd_ne0 heq.symm).elim
    · exact (notMem_emptyM d hgt).elim
  rcases hrad with rfl | ⟨R0, rfl, hR0K, hR0_nn, hR0_ne0, _⟩
  · exact not_constant_sqDist_on_flat F hdim hdω h0_in_d hbaseR ho hyR hR_mem hconst
  · -- Sphere case: use antipodal point `w'` of `w ∈ B ∩ L` and parallelogram law!
    rcases hVB.2.1 with ⟨w, hwB, hwL⟩
    have hwR := mem_funsM.mp hwL.1
    rcases hwL.2.1 with ⟨cw, hcwR, hw_eq⟩
    simp only [fstM_opairM, sndM_opairM] at hcwR hw_eq
    have hw_sq0 : sqDistM F dim w base = R0 := by
      have h := hwL.2.2 R0 (by simp [mem_singM])
      simpa using h
    let cw_neg := vScaleM F d (-(1 : ElemM F)).val cw
    have hcw_negR := vScaleM_isFunc F (-(1 : ElemM F)).mem hcwR
    let w' := vAddM F dim base (linCombM F dim d cw_neg basis)
    have hlc_w := linCombM_isFunc_self F hdω hcwR ho.1
    have hlc_w' := linCombM_isFunc_self F hdω hcw_negR ho.1
    have hw'R := vAddM_isFunc F hbaseR hlc_w'
    -- `linComb cw_neg basis = -(linComb cw basis)`!
    have hlc_neg : vAddM F dim (linCombM F dim d cw basis) (linCombM F dim d cw_neg basis) =
      vZeroM F dim := by
      rw [linCombM_add_coeffs F hdω hcwR hcw_negR ho.1]
      have hz : vAddM F d cw cw_neg = vZeroM F d :=
        funcM_ext (vAddM_isFunc F hcwR hcw_negR) (vZeroM_isFunc F d) fun i hi => by
          rw [vAddM_app F hcwR hcw_negR hi, vScaleM_app F (-(1 : ElemM F)).mem hcwR hi,
            vZeroM_app F hi]
          exact congrArg ElemM.val (show (⟨cw ⬝ₘ i, appM_mem hcwR hi⟩ : ElemM F) + (-1) *
            ⟨cw ⬝ₘ i, appM_mem hcwR hi⟩ = 0 by ring)
      rw [hz]
      -- `linComb vZeroM = vZeroM` by `omegaM_ind` or dot self = 0!
      have hdot0 : dotElem F hdim (linCombM F dim d (vZeroM F d) basis) (linCombM F dim d
        (vZeroM F d) basis)
          (linCombM_isFunc_self F hdω (vZeroM_isFunc F d) ho.1) (linCombM_isFunc_self F hdω
            (vZeroM_isFunc F d) ho.1) = 0 := by
        rw [dotElem_linComb_linComb_orthonormal F hdim hdω (vZeroM_isFunc F d) (vZeroM_isFunc F d)
          ho]
        apply ElemM.ext; change sumM F d (vProdFnM F d (vZeroM F d) (vZeroM F d)) = F.zero
        have hz2 : sumM F d (vProdFnM F d (vZeroM F d) (vZeroM F d)) = sumM F d (vZeroM F d) :=
          sumM_congr F hdω (vProdFnM_isFunc F (vZeroM_isFunc F d) (vZeroM_isFunc F d))
            (vZeroM_isFunc F d) fun i hi => by
            rw [vProdFnM_app F (vZeroM_isFunc F d) (vZeroM_isFunc F d) hi, vZeroM_app F hi]
            exact congrArg ElemM.val (mul_zero (0 : ElemM F))
        rw [hz2]
        have hnn : ∀ i : N, i ∈ₘ d →
            opairM F.zero (vZeroM F d ⬝ₘ i) ∈ₘ F.le := fun i hi => by
          rw [vZeroM_app F hi]
          exact F.le_refl _ F.zero_mem
        exact (sumM_eq_zero_iff F hdω (vZeroM_isFunc F d) hnn).mpr (fun _ hi => vZeroM_app F hi)
      exact (dotElem_self_eq_zero_iff F hdim (linCombM_isFunc_self F hdω (vZeroM_isFunc F d)
        ho.1)).mp hdot0
    have hw'_L : MemLocusM F dim w' (opairM d (opairM base (opairM basis (singM R0)))) := by
      simp only [MemLocusM, fstM_opairM, sndM_opairM]
      refine ⟨mem_funsM.mpr hw'R, ⟨cw_neg, hcw_negR, rfl⟩, fun R' hR' => ?_⟩
      rw [mem_singM.mp hR']
      have hs1 : sqDistElem F hdim w' base hw'R hbaseR = dotElem F hdω cw_neg cw_neg hcw_negR
        hcw_negR := by
        have hsub : vSubM F dim w' base = linCombM F dim d cw_neg basis := vSubM_vAddM_left F
          hbaseR hlc_w'
        apply ElemM.ext; change dotM F dim (vSubM F dim w' base) (vSubM F dim w' base) =
          dotM F d cw_neg cw_neg
        rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
          hcw_negR hcw_negR ho)
      have hs2 : sqDistElem F hdim w base hwR hbaseR = dotElem F hdω cw cw hcwR hcwR := by
        have hsub : vSubM F dim w base = linCombM F dim d cw basis := by
          rw [hw_eq]
          exact vSubM_vAddM_left F hbaseR hlc_w
        apply ElemM.ext; change dotM F dim (vSubM F dim w base) (vSubM F dim w base) =
          dotM F d cw cw
        rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω hcwR
          hcwR ho)
      have heq : dotElem F hdω cw_neg cw_neg hcw_negR hcw_negR = dotElem F hdω cw cw hcwR hcwR := by
        rw [dotElem_scale_left F (-1) hdω hcwR hcw_negR, dotElem_comm F hdω hcwR hcw_negR,
            dotElem_scale_left F (-1) hdω hcwR hcwR]; ring
      exact (congrArg ElemM.val (hs1.trans (heq.trans hs2.symm))).trans hw_sq0
    -- Parallelogram law: `sqDist w y + sqDist w' y = 2 * sqDist base y + 2 * R0`!
    have hwy_eq : sqDistElem F hdim w y hwR hyR = ⟨R, hR_mem⟩ := ElemM.ext (hconst w hwL)
    have hw'y_eq : sqDistElem F hdim w' y hw'R hyR = ⟨R, hR_mem⟩ := ElemM.ext (hconst w' hw'_L)
    have hsum_wy : sqDistElem F hdim w y hwR hyR + sqDistElem F hdim w' y hw'R hyR =
        2 * sqDistElem F hdim base y hbaseR hyR + 2 * ⟨R0, hK.1 _ hR0K⟩ := by
      have hw_e : sqDistElem F hdim w y hwR hyR =
          sqDistElem F hdim base y hbaseR hyR +
          2 * dotElem F hdim (vSubM F dim base y) (linCombM F dim d cw basis) (vSubM_isFunc F
            hbaseR hyR) hlc_w +
          dotElem F hdim (linCombM F dim d cw basis) (linCombM F dim d cw basis) hlc_w hlc_w := by
        have : sqDistElem F hdim w y hwR hyR = sqDistElem F hdim (vAddM F dim base (linCombM F dim
          d cw basis)) y
            (vAddM_isFunc F hbaseR hlc_w) hyR := by apply ElemM.ext; dsimp only [sqDistElem]; rw
              [← hw_eq]
        rw [this]; exact sqDistElem_add_left F hdim hbaseR hlc_w hyR
      have hw'_e := sqDistElem_add_left F hdim hbaseR hlc_w' hyR
      have hdot_sum : dotElem F hdim (vSubM F dim base y) (linCombM F dim d cw basis)
        (vSubM_isFunc F hbaseR hyR) hlc_w +
          dotElem F hdim (vSubM F dim base y) (linCombM F dim d cw_neg basis) (vSubM_isFunc F
            hbaseR hyR) hlc_w' = 0 := by
        rw [dotElem_comm F hdim (vSubM_isFunc F hbaseR hyR) hlc_w,
            dotElem_comm F hdim (vSubM_isFunc F hbaseR hyR) hlc_w',
            ← dotElem_add_left F hdim hlc_w hlc_w' (vSubM_isFunc F hbaseR hyR)]
        apply ElemM.ext; dsimp only [dotElem]; rw [hlc_neg]
        change sumM F dim (vProdFnM F dim (vZeroM F dim) (vSubM F dim base y)) = F.zero
        have hz := sumM_congr F hdim (vProdFnM_isFunc F (vZeroM_isFunc F dim) (vSubM_isFunc F
          hbaseR hyR))
          (vZeroM_isFunc F dim) fun j hj => by
            rw [vProdFnM_app F (vZeroM_isFunc F dim) (vSubM_isFunc F hbaseR hyR) hj, vZeroM_app F
              hj]
            exact congrArg ElemM.val (zero_mul (⟨vSubM F dim base y ⬝ₘ j, appM_mem (vSubM_isFunc F
              hbaseR hyR) hj⟩ : ElemM F))
        rw [hz]
        have hnn : ∀ j : N, j ∈ₘ dim →
            opairM F.zero (vZeroM F dim ⬝ₘ j) ∈ₘ F.le := fun j hj => by
          rw [vZeroM_app F hj]
          exact F.le_refl _ F.zero_mem
        exact (sumM_eq_zero_iff F hdim (vZeroM_isFunc F dim) hnn).mpr
          (fun _ hj => vZeroM_app F hj)
      have hlc_sq1 : dotElem F hdim (linCombM F dim d cw basis) (linCombM F dim d cw basis) hlc_w
        hlc_w = ⟨R0, hK.1 _ hR0K⟩ := by
        have hsub : vSubM F dim w base = linCombM F dim d cw basis := by
          rw [hw_eq]
          exact vSubM_vAddM_left F hbaseR hlc_w
        apply ElemM.ext; change dotM F dim (linCombM F dim d cw basis) (linCombM F dim d cw basis)
          = R0
        rw [← hsub]; exact hw_sq0
      have hlc_sq2 : dotElem F hdim (linCombM F dim d cw_neg basis) (linCombM F dim d cw_neg
        basis) hlc_w' hlc_w' = ⟨R0, hK.1 _ hR0K⟩ := by
        rw [dotElem_linComb_linComb_orthonormal F hdim hdω hcw_negR hcw_negR ho,
            dotElem_scale_left F (-1) hdω hcwR hcw_negR, dotElem_comm F hdω hcwR hcw_negR,
            dotElem_scale_left F (-1) hdω hcwR hcwR, ← dotElem_linComb_linComb_orthonormal F hdim
              hdω hcwR hcwR ho, hlc_sq1]
        ring
      change sqDistElem F hdim w y hwR hyR + sqDistElem F hdim (vAddM F dim base (linCombM F dim d
        cw_neg basis)) y hw'R hyR = _
      rw [hw_e, hw'_e, hlc_sq1, hlc_sq2]
      linarith
    have hR_ge : (⟨R0, hK.1 _ hR0K⟩ : ElemM F) ≤ ⟨R, hR_mem⟩ := by
      have hnn := sqDistElem_nonneg F hdim hbaseR hyR
      linarith
    -- Now compare against the ball radius bound `4 * r² < R0`!
    rcases mem_prodM.mp hVB.1 with ⟨q, hqQ, r, hrP, hBeq⟩
    have hqR := funsM_sub_R (ratSetM_sub F) hqQ
    have hrR : r ∈ₘ F.R := ratSetM_sub F r (mem_ratPosSetM.mp hrP).1
    let rEl : ElemM F := ⟨r, hrR⟩
    have hwq_lt : sqDistElem F hdim w q hwR hqR < rEl * rEl := by
      have h1 := hwB.2.2.1; have h2 := hwB.2.2.2
      rw [hBeq, fstM_opairM, sndM_opairM] at h1 h2
      exact lt_of_le_of_ne h1 (fun h => h2 (congrArg ElemM.val h))
    have hyq_lt : sqDistElem F hdim y q hyR hqR < rEl * rEl := by
      have h1 := hyB.2.2.1; have h2 := hyB.2.2.2
      rw [hBeq, fstM_opairM, sndM_opairM] at h1 h2
      exact lt_of_le_of_ne h1 (fun h => h2 (congrArg ElemM.val h))
    have hr4_lt : 2 * (rEl * rEl + rEl * rEl) < ⟨R0, hK.1 _ hR0K⟩ := by
      have h4 := hVB.2.2 R0 (by simp [mem_singM])
      rw [hBeq, sndM_opairM] at h4
      have hval : (2 * (rEl * rEl + rEl * rEl)).val =
          F.add ⬝ₘ opairM (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM r r) (F.mul ⬝ₘ opairM r r))
            (F.add ⬝ₘ opairM (F.mul ⬝ₘ opairM r r) (F.mul ⬝ₘ opairM r r)) :=
        congrArg ElemM.val (show 2 * (rEl * rEl + rEl * rEl) = (rEl * rEl + rEl * rEl) +
          (rEl * rEl + rEl * rEl) by ring)
      exact lt_of_le_of_ne (by change opairM _ R0 ∈ₘ F.le; rw [hval]; exact h4.1)
        (fun h => h4.2 (by rw [← hval]; exact congrArg ElemM.val h))
    have htri := sqDistElem_le_two_sum F hdim hwR hyR hqR
    linarith

/-- **Sub-Locus Valid-Ball Inheritance (`sub_locus_validBallM`)**:
If `L' ⊆ Lstar` (every point of `L'` lies in `Lstar`) and `B` is a valid ball for `L'`, then
`B` is ALSO a valid ball for `Lstar`! -/
theorem sub_locus_validBallM (F : CompleteOrderedFieldM N) {dim E K L' Lstar B : N}
    (hdim : dim ∈ₘ omegaM N) (hE : IsEuclidSubfieldM F E) (hK : IsEuclidSubfieldM F K)
    (hL' : IsLocusM F dim E L') (hLstar : IsLocusM F dim K Lstar)
    (hsub : ∀ p : N, MemLocusM F dim p L' → MemLocusM F dim p Lstar)
    (hVB : ValidBallM F dim L' B) : ValidBallM F dim Lstar B := by
  refine ⟨hVB.1, ?_, ?_⟩
  · rcases hVB.2.1 with ⟨p, hpB, hpL'⟩
    exact ⟨p, hpB, hsub p hpL'⟩
  · intro R0star hR0star
    rcases hLstar with ⟨dstar, baseS, basisS, radS, hLs_eq, _, _, hbaseSK, _, _, hradS⟩
    subst hLs_eq
    simp only [sndM_opairM] at hR0star
    rcases hradS with rfl | ⟨R0s, rfl, hR0sK, hR0s_nn, hR0s_ne0, _⟩
    · exact (notMem_emptyM R0star hR0star).elim
    · rw [mem_singM.mp hR0star]
      have hbaseSR := funsM_sub_R hK.1 hbaseSK
      -- Check `L'` cannot be flat (else unbounded distance to `baseS`!) and if sphere, `R0' ≤ R0s`!
      rcases hL' with ⟨d', base', basis', rad', hL'_eq, hd'1, hd'_ne0, hbase'E, ho', _, hrad'⟩
      subst hL'_eq
      have hd'ω : d' ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d' hd'1
      have hbase'R := funsM_sub_R hE.1 hbase'E
      have h0_in_d' : emptyM N ∈ₘ d' := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
          omegaM_isOrdinal hd'ω) with hlt | heq | hgt
        · exact hlt
        · exact (hd'_ne0 heq.symm).elim
        · exact (notMem_emptyM d' hgt).elim
      have hv0R := mem_funsM.mp (appM_mem ho'.1 h0_in_d')
      rcases hrad' with rfl | ⟨R0', rfl, hR0'E, hR0'_nn, hR0'_ne0, _⟩
      -- Flat `L'` cannot lie inside a sphere around `baseS`: apply the same 3-point `t = 0, 1,
      -- -1` trick!
      · exfalso
        let f_pt : ElemM F → N := fun t =>
          vAddM F dim base' (linCombM F dim d' (vScaleM F d' t.val (eVecM F d' (emptyM N))) basis')
        have hf_mem : ∀ t : ElemM F, MemLocusM F dim (f_pt t) (opairM d' (opairM base'
          (opairM basis' (emptyM N)))) := fun t => by
          have hcR := vScaleM_isFunc F t.mem (eVecM_isFunc F d' (emptyM N))
          simp only [MemLocusM, fstM_opairM, sndM_opairM]
          exact ⟨mem_funsM.mpr (vAddM_isFunc F hbase'R (linCombM_isFunc_self F hd'ω hcR ho'.1)),
           ⟨_, hcR, rfl⟩, fun R' hR' => (notMem_emptyM R' hR').elim⟩
        have hf_const : ∀ t : ElemM F, sqDistM F dim (f_pt t) baseS = R0s := fun t => by
          have h := (hsub (f_pt t) (hf_mem t)).2.2 R0s (by simp [mem_singM])
          simpa using h
        have hf_sq : ∀ t : ElemM F,
            sqDistElem F hdim (f_pt t) baseS (mem_funsM.mp (hf_mem t).1) hbaseSR =
              sqDistElem F hdim base' baseS hbase'R hbaseSR +
              2 * t * dotElem F hdim (vSubM F dim base' baseS) (basis' ⬝ₘ emptyM N) (vSubM_isFunc
                F hbase'R hbaseSR) hv0R +
              t * t := fun t => by
          have hcR := vScaleM_isFunc F t.mem (eVecM_isFunc F d' (emptyM N))
          have hlcR := linCombM_isFunc_self F hd'ω hcR ho'.1
          rw [sqDistElem_add_left F hdim hbase'R hlcR hbaseSR,
              dotElem_linComb_linComb_orthonormal F hdim hd'ω hcR hcR ho']
          have hcc : dotElem F hd'ω (vScaleM F d' t.val (eVecM F d' (emptyM N)))
              (vScaleM F d' t.val (eVecM F d' (emptyM N))) hcR hcR = t * t := by
            rw [dotElem_scale_left F t hd'ω (eVecM_isFunc F d' (emptyM N)) hcR,
                dotElem_comm F hd'ω (eVecM_isFunc F d' (emptyM N)) hcR,
                dotElem_scale_left F t hd'ω (eVecM_isFunc F d' (emptyM N)) (eVecM_isFunc F d'
                  (emptyM N)),
                dotElem_eVec F hd'ω (eVecM_isFunc F d' (emptyM N)) h0_in_d']
            have h1 : (⟨eVecM F d' (emptyM N) ⬝ₘ emptyM N, appM_mem (eVecM_isFunc F d'
              (emptyM N)) h0_in_d'⟩ : ElemM F) = 1 :=
              ElemM.ext (eVecM_app_eq F h0_in_d')
            rw [h1]; ring
          have hlin : dotElem F hdim (vSubM F dim base' baseS) (linCombM F dim d' (vScaleM F d'
            t.val (eVecM F d' (emptyM N))) basis')
              (vSubM_isFunc F hbase'R hbaseSR) hlcR =
              t * dotElem F hdim (vSubM F dim base' baseS) (basis' ⬝ₘ emptyM N) (vSubM_isFunc F
                hbase'R hbaseSR) hv0R := by
            rw [dotElem_comm F hdim (vSubM_isFunc F hbase'R hbaseSR) hlcR]
            let s0 : ElemM F := t * dotElem F hdim (vSubM F dim base' baseS) (basis' ⬝ₘ emptyM N)
              (vSubM_isFunc F hbase'R hbaseSR) hv0R
            let g := vScaleM F d' s0.val (eVecM F d' (emptyM N))
            have hgR : IsFuncM g d' F.R := vScaleM_isFunc F s0.mem (eVecM_isFunc F d' (emptyM N))
            rw [dotElem_linComb_left F hdim hd'ω hcR ho'.1 (vSubM_isFunc F hbase'R hbaseSR) hgR
              fun j hj => by
              rw [vScaleM_app F t.mem (eVecM_isFunc F d' (emptyM N)) hj, vScaleM_app F s0.mem
                (eVecM_isFunc F d' (emptyM N)) hj]
              by_cases h0 : j = emptyM N
              · subst h0; rw [eVecM_app_eq F h0_in_d']
                have hc := dotElem_comm F hdim (mem_funsM.mp (appM_mem ho'.1 h0_in_d'))
                  (vSubM_isFunc F hbase'R hbaseSR)
                exact (congrArg ElemM.val (show s0 * 1 = (t * 1) * dotElem F hdim
                  (basis' ⬝ₘ emptyM N) (vSubM F dim base' baseS) (mem_funsM.mp (appM_mem ho'.1
                  h0_in_d')) (vSubM_isFunc F hbase'R hbaseSR) by dsimp only [s0]; rw [hc]; ring))
              · rw [eVecM_app_ne F hj h0]
                exact (congrArg ElemM.val (show s0 * 0 = (t * 0) * dotElem F hdim (basis' ⬝ₘ j)
                  (vSubM F dim base' baseS) (mem_funsM.mp (appM_mem ho'.1 hj)) (vSubM_isFunc F
                  hbase'R hbaseSR) by ring))]
            have hsum := sumM_single F hd'ω hgR h0_in_d' fun j hj hne => by
              rw [vScaleM_app F s0.mem (eVecM_isFunc F d' (emptyM N)) hj, eVecM_app_ne F hj hne]
              exact congrArg ElemM.val (mul_zero s0)
            apply ElemM.ext; change sumM F d' g = s0.val
            rw [hsum, vScaleM_app F s0.mem (eVecM_isFunc F d' (emptyM N)) h0_in_d', eVecM_app_eq F
              h0_in_d']
            exact congrArg ElemM.val (mul_one s0)
          rw [hcc, hlin]; ring
        have e0 : sqDistElem F hdim (f_pt 0) baseS (mem_funsM.mp (hf_mem 0).1) hbaseSR = ⟨R0s,
          hK.1 _ hR0sK⟩ := ElemM.ext (hf_const 0)
        have e1 : sqDistElem F hdim (f_pt 1) baseS (mem_funsM.mp (hf_mem 1).1) hbaseSR = ⟨R0s,
          hK.1 _ hR0sK⟩ := ElemM.ext (hf_const 1)
        have em1 : sqDistElem F hdim (f_pt (-1)) baseS (mem_funsM.mp (hf_mem (-1)).1) hbaseSR =
          ⟨R0s, hK.1 _ hR0sK⟩ := ElemM.ext (hf_const (-1))
        rw [hf_sq 0] at e0; rw [hf_sq 1] at e1; rw [hf_sq (-1)] at em1
        exact two_ne_zero (show (2 : ElemM F) = 0 by linarith)
      -- Sphere `L'`: take antipodal points `base' ± √R0' • v'_0 ∈ L' ⊆ Lstar` to prove `R0' ≤
      -- R0s`!
      · let r0' : ElemM F := ElemM.sqrtM (⟨R0', hE.1 _ hR0'E⟩ : ElemM F)
        have hr0'_sq : r0' * r0' = ⟨R0', hE.1 _ hR0'E⟩ := ElemM.mul_self_sqrtM hR0'_nn
        let c1 := vScaleM F d' r0'.val (eVecM F d' (emptyM N))
        let c2 := vScaleM F d' (-r0').val (eVecM F d' (emptyM N))
        have hc1R := vScaleM_isFunc F r0'.mem (eVecM_isFunc F d' (emptyM N))
        have hc2R := vScaleM_isFunc F (-r0').mem (eVecM_isFunc F d' (emptyM N))
        let p1 := vAddM F dim base' (linCombM F dim d' c1 basis')
        let p2 := vAddM F dim base' (linCombM F dim d' c2 basis')
        have hp1R := vAddM_isFunc F hbase'R (linCombM_isFunc_self F hd'ω hc1R ho'.1)
        have hp2R := vAddM_isFunc F hbase'R (linCombM_isFunc_self F hd'ω hc2R ho'.1)
        have hdot_ce : ∀ s : ElemM F, ∀ hs : IsFuncM (vScaleM F d' s.val (eVecM F d' (emptyM N)))
          d' F.R,
            dotElem F hd'ω (vScaleM F d' s.val (eVecM F d' (emptyM N))) (vScaleM F d' s.val
              (eVecM F d' (emptyM N))) hs hs = s * s := fun s hs => by
          rw [dotElem_scale_left F s hd'ω (eVecM_isFunc F d' (emptyM N)) hs,
              dotElem_comm F hd'ω (eVecM_isFunc F d' (emptyM N)) hs,
              dotElem_scale_left F s hd'ω (eVecM_isFunc F d' (emptyM N)) (eVecM_isFunc F d'
                (emptyM N)),
              dotElem_eVec F hd'ω (eVecM_isFunc F d' (emptyM N)) h0_in_d']
          have h1 : (⟨eVecM F d' (emptyM N) ⬝ₘ emptyM N, appM_mem (eVecM_isFunc F d'
            (emptyM N)) h0_in_d'⟩ : ElemM F) = 1 :=
            ElemM.ext (eVecM_app_eq F h0_in_d')
          rw [h1]; ring
        have hp1L : MemLocusM F dim p1 (opairM d' (opairM base' (opairM basis' (singM R0')))) := by
          simp only [MemLocusM, fstM_opairM, sndM_opairM]
          refine ⟨mem_funsM.mpr hp1R, ⟨c1, hc1R, rfl⟩, fun R' hR' => ?_⟩
          rw [mem_singM.mp hR']
          have hsub := vSubM_vAddM_left F hbase'R (linCombM_isFunc_self F hd'ω hc1R ho'.1)
          have hsq : sqDistElem F hdim p1 base' hp1R hbase'R = dotElem F hd'ω c1 c1 hc1R hc1R := by
            apply ElemM.ext; change dotM F dim (vSubM F dim p1 base') (vSubM F dim p1 base') =
              dotM F d' c1 c1
            rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hd'ω
              hc1R hc1R ho')
          exact congrArg ElemM.val (hsq.trans ((hdot_ce r0' hc1R).trans hr0'_sq))
        have hp2L : MemLocusM F dim p2 (opairM d' (opairM base' (opairM basis' (singM R0')))) := by
          simp only [MemLocusM, fstM_opairM, sndM_opairM]
          refine ⟨mem_funsM.mpr hp2R, ⟨c2, hc2R, rfl⟩, fun R' hR' => ?_⟩
          rw [mem_singM.mp hR']
          have hsub := vSubM_vAddM_left F hbase'R (linCombM_isFunc_self F hd'ω hc2R ho'.1)
          have hsq : sqDistElem F hdim p2 base' hp2R hbase'R = dotElem F hd'ω c2 c2 hc2R hc2R := by
            apply ElemM.ext; change dotM F dim (vSubM F dim p2 base') (vSubM F dim p2 base') =
              dotM F d' c2 c2
            rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hd'ω
              hc2R hc2R ho')
          exact congrArg ElemM.val (hsq.trans ((hdot_ce (-r0') hc2R).trans (show (-r0') * (-r0') =
            ⟨R0', hE.1 _ hR0'E⟩ by linear_combination hr0'_sq)))
        have hp1s : sqDistElem F hdim p1 baseS hp1R hbaseSR = ⟨R0s, hK.1 _ hR0sK⟩ :=
          ElemM.ext (by have h := (hsub p1 hp1L).2.2 R0s (by simp [mem_singM]); simp only
            [fstM_opairM, sndM_opairM] at h; exact h)
        have hp2s : sqDistElem F hdim p2 baseS hp2R hbaseSR = ⟨R0s, hK.1 _ hR0sK⟩ :=
          ElemM.ext (by have h := (hsub p2 hp2L).2.2 R0s (by simp [mem_singM]); simp only
            [fstM_opairM, sndM_opairM] at h; exact h)
        -- Compute `sqDist p1 p2 = 4 * R0'`!
        have hp1p2 : sqDistElem F hdim p1 p2 hp1R hp2R = 4 * ⟨R0', hE.1 _ hR0'E⟩ := by
          have hsub : vSubM F dim p1 p2 = linCombM F dim d' (vScaleM F d' (2 * r0').val
            (eVecM F d' (emptyM N))) basis' := by
            -- `p1 - p2 = linComb c1 basis' - linComb c2 basis' = linComb (c1 - c2) basis'`!
            have hadd : vAddM F dim (linCombM F dim d' c2 basis')
                (linCombM F dim d' (vScaleM F d' (2 * r0').val (eVecM F d' (emptyM N))) basis') =
                linCombM F dim d' c1 basis' := by
              rw [linCombM_add_coeffs F hd'ω hc2R (vScaleM_isFunc F (2 * r0').mem (eVecM_isFunc F
                d' (emptyM N))) ho'.1]
              congr 1
              refine funcM_ext (vAddM_isFunc F hc2R (vScaleM_isFunc F (2 * r0').mem (eVecM_isFunc
                F d' (emptyM N)))) hc1R fun i hi => ?_
              rw [vAddM_app F hc2R (vScaleM_isFunc F (2 * r0').mem (eVecM_isFunc F d' (emptyM N)))
                hi,
                  vScaleM_app F (-r0').mem (eVecM_isFunc F d' (emptyM N)) hi,
                  vScaleM_app F (2 * r0').mem (eVecM_isFunc F d' (emptyM N)) hi,
                  vScaleM_app F r0'.mem (eVecM_isFunc F d' (emptyM N)) hi]
              exact congrArg ElemM.val (show (-r0') * ⟨eVecM F d' (emptyM N) ⬝ₘ i, appM_mem
                (eVecM_isFunc F d' (emptyM N)) hi⟩ +
                (2 * r0') * ⟨eVecM F d' (emptyM N) ⬝ₘ i, appM_mem (eVecM_isFunc F d'
                  (emptyM N)) hi⟩ =
                r0' * ⟨eVecM F d' (emptyM N) ⬝ₘ i, appM_mem (eVecM_isFunc F d' (emptyM N)) hi⟩ by
                  ring)
            have h2 := vAddM_assoc F hbase'R (linCombM_isFunc_self F hd'ω hc2R ho'.1)
              (linCombM_isFunc_self F hd'ω (vScaleM_isFunc F (2 * r0').mem (eVecM_isFunc F d'
                (emptyM N))) ho'.1)
            rw [hadd] at h2
            change vAddM F dim p2 (linCombM F dim d' (vScaleM F d' (2 * r0').val (eVecM F d'
              (emptyM N))) basis') = p1 at h2
            rw [← h2]; exact vSubM_vAddM_left F hp2R (linCombM_isFunc_self F hd'ω (vScaleM_isFunc
              F (2 * r0').mem (eVecM_isFunc F d' (emptyM N))) ho'.1)
          have h2R := vScaleM_isFunc F (2 * r0').mem (eVecM_isFunc F d' (emptyM N))
          apply ElemM.ext; change dotM F dim (vSubM F dim p1 p2) (vSubM F dim p1 p2) = (4 * (⟨R0',
            hE.1 _ hR0'E⟩ : ElemM F)).val
          rw [hsub]
          exact congrArg ElemM.val ((dotElem_linComb_linComb_orthonormal F hdim hd'ω h2R h2R
            ho').trans
            ((hdot_ce (2 * r0') h2R).trans (by linear_combination 4 * hr0'_sq)))
        have htri := sqDistElem_le_two_sum F hdim hp1R hp2R hbaseSR
        rw [hp1p2, hp1s, hp2s] at htri
        have hR0_le : (⟨R0', hE.1 _ hR0'E⟩ : ElemM F) ≤ ⟨R0s, hK.1 _ hR0sK⟩ := by linarith
        have h4 := hVB.2.2 R0' (by simp [mem_singM])
        have hrR : sndM B ∈ₘ F.R := by
          rcases mem_prodM.mp hVB.1 with ⟨_, _, r, hrP, hBeq⟩
          rw [hBeq, sndM_opairM]; exact ratSetM_sub F r (mem_ratPosSetM.mp hrP).1
        let rEl : ElemM F := ⟨sndM B, hrR⟩
        let r4El : ElemM F := (rEl * rEl + rEl * rEl) + (rEl * rEl + rEl * rEl)
        have hr4_lt' : r4El < ⟨R0', hE.1 _ hR0'E⟩ :=
          lt_of_le_of_ne h4.1 (fun h => h4.2 (congrArg ElemM.val h))
        have hr4_lt_s : r4El < ⟨R0s, hK.1 _ hR0sK⟩ := lt_of_lt_of_le hr4_lt' hR0_le
        exact ⟨le_of_lt hr4_lt_s, fun h => ne_of_lt hr4_lt_s (ElemM.ext h)⟩

/-! ### 4. Stereographic Parametrization, Generic Points, and Non-Isosceles Triples -/

/-- Weighted Cauchy–Schwarz / Young inequality for squared distance:
for any `c > 0`, `sqDist p q ≤ (1 + c) * sqDist p₀ q + (1 + c⁻¹) * sqDist p p₀`. -/
lemma sqDistElem_young (F : CompleteOrderedFieldM N) {dim p p₀ q : N} (hdim : dim ∈ₘ omegaM N)
    (hp : IsFuncM p dim F.R) (hp₀ : IsFuncM p₀ dim F.R) (hq : IsFuncM q dim F.R)
    {c : ElemM F} (hc : 0 < c) :
    sqDistElem F hdim p q hp hq ≤
      (1 + c) * sqDistElem F hdim p₀ q hp₀ hq + (1 + c⁻¹) * sqDistElem F hdim p p₀ hp hp₀ := by
  have ha := vSubM_isFunc F hp₀ hq
  have hb := vSubM_isFunc F hp hp₀
  have hsplit : vSubM F dim p q = vAddM F dim (vSubM F dim p₀ q) (vSubM F dim p p₀) :=
    funcM_ext (vSubM_isFunc F hp hq) (vAddM_isFunc F ha hb) fun i hi => by
      have h1 := congrArg ElemM.val (vSubM_app F hp hq hi)
      have h2 := vAddM_app F ha hb hi
      have h3 := vSubM_app F hp₀ hq hi
      have h4 := vSubM_app F hp hp₀ hi
      dsimp only at h1; rw [h1, h2]
      exact congrArg ElemM.val (show (⟨p ⬝ₘ i, appM_mem hp hi⟩ : ElemM F) - ⟨q ⬝ₘ i,
        appM_mem hq hi⟩ =
        ⟨vSubM F dim p₀ q ⬝ₘ i, appM_mem ha hi⟩ + ⟨vSubM F dim p p₀ ⬝ₘ i, appM_mem hb hi⟩ by
          rw [h3, h4]
          ring)
  have h1 : sqDistElem F hdim p q hp hq =
      dotElem F hdim (vAddM F dim (vSubM F dim p₀ q) (vSubM F dim p p₀))
        (vAddM F dim (vSubM F dim p₀ q) (vSubM F dim p p₀)) (vAddM_isFunc F ha hb) (vAddM_isFunc F
          ha hb) := by
    apply ElemM.ext; change dotM F dim (vSubM F dim p q) (vSubM F dim p q) = _; rw [hsplit]; rfl
  have h2 := dotElem_add_left F hdim ha hb (vAddM_isFunc F ha hb)
  have h3 := dotElem_comm F hdim ha (vAddM_isFunc F ha hb)
  have h4 := dotElem_add_left F hdim ha hb ha
  have h5 := dotElem_comm F hdim hb (vAddM_isFunc F ha hb)
  have h6 := dotElem_add_left F hdim ha hb hb
  have h7 := dotElem_comm F hdim hb ha
  rw [h1, h2, h3, h4, h5, h6, h7]
  -- `0 ≤ ⟨c • a - b, c • a - b⟩` divided by `c` gives `2 ⟨a, b⟩ ≤ c ⟨a, a⟩ + c⁻¹ ⟨b, b⟩`!
  have hca := vScaleM_isFunc F c.mem ha
  have hnn : 0 ≤ dotElem F hdim (vSubM F dim (vScaleM F dim c.val (vSubM F dim p₀ q)) (vSubM F dim
    p p₀))
      (vSubM F dim (vScaleM F dim c.val (vSubM F dim p₀ q)) (vSubM F dim p p₀))
      (vSubM_isFunc F hca hb) (vSubM_isFunc F hca hb) :=
    dotElem_self_nonneg F hdim (vSubM_isFunc F hca hb)
  have hs1 := dotElem_sub_left F hdim hca hb (vSubM_isFunc F hca hb)
  have hs2 := dotElem_comm F hdim hca (vSubM_isFunc F hca hb)
  have hs3 := dotElem_sub_left F hdim hca hb hca
  have hs4 := dotElem_comm F hdim hb (vSubM_isFunc F hca hb)
  have hs5 := dotElem_sub_left F hdim hca hb hb
  have hs6 := dotElem_comm F hdim hb hca
  have hsc1 := dotElem_scale_left F c hdim ha hca
  have hsc2 := dotElem_comm F hdim ha hca
  have hsc3 := dotElem_scale_left F c hdim ha ha
  have hsc4 := dotElem_scale_left F c hdim ha hb
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hsc1, hsc2, hsc3, hsc4] at hnn
  have hmul : 0 ≤ c⁻¹ * (c * (c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p₀ q) ha ha) -
      c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p p₀) ha hb -
      (c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p p₀) ha hb -
        dotElem F hdim (vSubM F dim p p₀) (vSubM F dim p p₀) hb hb)) :=
    mul_nonneg (le_of_lt (inv_pos.mpr hc)) hnn
  have hcne : c ≠ 0 := ne_of_gt hc
  have hsimp : c⁻¹ * (c * (c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p₀ q) ha ha) -
      c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p p₀) ha hb -
      (c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p p₀) ha hb -
        dotElem F hdim (vSubM F dim p p₀) (vSubM F dim p p₀) hb hb)) =
      c * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p₀ q) ha ha -
      2 * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p p₀) ha hb +
      c⁻¹ * dotElem F hdim (vSubM F dim p p₀) (vSubM F dim p p₀) hb hb := by
    field_simp [hcne]; ring
  rw [hsimp] at hmul
  change _ ≤ (1 + c) * dotElem F hdim (vSubM F dim p₀ q) (vSubM F dim p₀ q) ha ha +
    (1 + c⁻¹) * dotElem F hdim (vSubM F dim p p₀) (vSubM F dim p p₀) hb hb
  linarith

/-- Helper: predecessor `k ∈ ω` of any nonzero `d ∈ ω` (`d = succOrdM k`). -/
lemma exists_pred_omegaM {d : N} (hd : d ∈ₘ omegaM N) (hne : d ≠ emptyM N) :
    ∃ k : N, k ∈ₘ omegaM N ∧ d = succOrdM k := by
  have hP : Def1 N (fun x => x ≠ emptyM N → ∃ k : N, k ∈ₘ omegaM N ∧ x = succOrdM k) :=
    (Def1.eq_const (emptyM N)).not.imp
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
        (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
  exact omegaM_ind hP (fun h => (h rfl).elim) (fun m hm _ _ => ⟨m, hm, rfl⟩) d hd hne

/-- Helper: build `c : succOrdM k → F.R` by appending a scalar `val` at index `k` to `u : k →
  F.R`. -/
noncomputable def snocVecM (k u val : N) : N :=
  insertM (opairM k val) u

lemma snocVecM_isFunc {k A u val : N} (hk : k ∈ₘ omegaM N)
    (hu : IsFuncM u k A) (hval : val ∈ₘ A) : IsFuncM (snocVecM k u val) (succOrdM k) A := by
  have hknot : ¬ (k ∈ₘ k) := mem_irreflM k
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rcases mem_insertM.mp hp with rfl | hpu
    · exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl), hval⟩
    · rcases mem_prodM.mp (hu.1 p hpu) with ⟨j, hj, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hj), hy⟩
  · rcases mem_succOrdM.mp hi with rfl | hik
    · refine ⟨val, hval, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
      rcases mem_insertM.mp hy with h | h
      · exact (opairM_inj h).2
      · exact (hknot (opairM_mem_prodM.mp (hu.1 _ h)).1).elim
    · rcases hu.2 i hik with ⟨y, hy, hiy, huniq⟩
      refine ⟨y, hy, mem_insertM.mpr (Or.inr hiy), fun z hz => ?_⟩
      rcases mem_insertM.mp hz with h | h
      · exact (hknot ((opairM_inj h).1 ▸ hik)).elim
      · exact huniq z h

lemma snocVecM_app_lt {k A u val i : N} (hk : k ∈ₘ omegaM N)
    (hu : IsFuncM u k A) (hval : val ∈ₘ A) (hi : i ∈ₘ k) :
    (snocVecM k u val ⬝ₘ i) = (u ⬝ₘ i) :=
  appM_eq_of_mem (snocVecM_isFunc hk hu hval) (mem_insertM.mpr (Or.inr (opairM_appM_mem hu hi)))

lemma snocVecM_app_last {k A u val : N} (hk : k ∈ₘ omegaM N)
    (hu : IsFuncM u k A) (hval : val ∈ₘ A) :
    (snocVecM k u val ⬝ₘ k) = val :=
  appM_eq_of_mem (snocVecM_isFunc hk hu hval) (mem_insertM.mpr (Or.inl rfl))

/-- Dot product of two snoc'd vectors: `⟨snoc u a, snoc v b⟩ = ⟨u, v⟩ + a * b`. -/
lemma dotElem_snoc (F : CompleteOrderedFieldM N) {k u v : N} {a b : ElemM F}
    (hk : k ∈ₘ omegaM N) (hu : IsFuncM u k F.R) (hv : IsFuncM v k F.R) :
    dotElem F (mem_omegaM_succ hk) (snocVecM k u a.val) (snocVecM k v b.val)
      (snocVecM_isFunc hk hu a.mem) (snocVecM_isFunc hk hv b.mem) =
      dotElem F hk u v hu hv + a * b := by
  have hsu := snocVecM_isFunc hk hu a.mem
  have hsv := snocVecM_isFunc hk hv b.mem
  have hprod := vProdFnM_isFunc F hsu hsv
  have hdom : k ∈ₘ domM (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val)) := by
    rw [domM_eq_of_isFuncM hprod]; exact mem_succOrdM.mpr (Or.inl rfl)
  apply ElemM.ext
  change sumM F (succOrdM k) (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val)) =
    F.add ⬝ₘ opairM (sumM F k (vProdFnM F k u v)) (F.mul ⬝ₘ opairM a.val b.val)
  rw [sumM_succ_of_mem F hk hdom,
      vProdFnM_app F hsu hsv (mem_succOrdM.mpr (Or.inl rfl)),
      snocVecM_app_last hk hu a.mem, snocVecM_app_last hk hv b.mem]
  have hpre : sumM F k (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val)) =
      sumM F k (vProdFnM F k u v) := by
    -- Agree on all `j ∈ k`!
    have hP : Def1 N (fun j => j ⊆ₘ k →
        sumM F j (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val)) =
        sumM F j (vProdFnM F k u v)) := by
      have h3 : Definable N (k := 3) (fun zs =>
          sumM F (zs 0) (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val)) = zs 1 ∧
          sumM F (zs 0) (vProdFnM F k u v) = zs 2 ∧ zs 1 = zs 2) :=
        (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 3))
            ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F (succOrdM k) (snocVecM k u a.val)
              (snocVecM k v b.val)))).comp defFn1_sndM)).and
          ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3))
              ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F k u v))).comp defFn1_sndM)).and
            (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) Def2.eq))
      exact (Def1.of_def2_right k def2_subM).imp ((Definable.ex (Definable.ex h3)).iff_of_equiv
        fun xs => by
        constructor
        · rintro ⟨s1, s2, h1, h2, h3⟩; change sumM F (xs 0) _ = s1 at h1; change sumM F (xs 0) _ =
          s2 at h2; subst h1; subst h2; exact h3
        · intro h; exact ⟨_, _, rfl, rfl, h⟩)
    exact omegaM_ind hP (fun _ => by rw [sumM_zero, sumM_zero])
      (fun j hj ih hsj => by
        have hjk : j ∈ₘ k := hsj j (mem_succOrdM.mpr (Or.inl rfl))
        have hjsub : j ⊆ₘ k := fun z hz => hsj z (mem_succOrdM.mpr (Or.inr hz))
        have hd1 : j ∈ₘ domM (vProdFnM F (succOrdM k) (snocVecM k u a.val) (snocVecM k v b.val))
          := by
          rw [domM_eq_of_isFuncM hprod]; exact mem_succOrdM.mpr (Or.inr hjk)
        have hd2 : j ∈ₘ domM (vProdFnM F k u v) := by
          rw [domM_eq_of_isFuncM (vProdFnM_isFunc F hu hv)]; exact hjk
        rw [sumM_succ_of_mem F hj hd1, sumM_succ_of_mem F hj hd2, ih hjsub,
            vProdFnM_app F hsu hsv (mem_succOrdM.mpr (Or.inr hjk)),
            vProdFnM_app F hu hv hjk,
            snocVecM_app_lt hk hu a.mem hjk, snocVecM_app_lt hk hv b.mem hjk])
      k hk (subM_refl k)
  rw [hpre]

/-- Stereographic sphere coordinates `stereoCoeffsM F k r₀ σ t : succOrdM k → F.R`:
`u(i) = 2 r₀ t(i) / (1 + S)` for `i ∈ k`, `u(k) = σ r₀ (1 - S) / (1 + S)`, where `S = ⟨t, t⟩`. -/
noncomputable def stereoCoeffsM (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N)
    (r₀ σ : ElemM F) (t : N) (ht : IsFuncM t k F.R) : N :=
  let S : ElemM F := dotElem F hk t t ht ht
  let invD : ElemM F := (1 + S)⁻¹
  snocVecM k (vScaleM F k (2 * r₀ * invD).val t) (σ * r₀ * (1 - S) * invD).val

lemma stereoCoeffsM_isFunc (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N)
    (r₀ σ : ElemM F) {t : N} (ht : IsFuncM t k F.R) :
    IsFuncM (stereoCoeffsM F hk r₀ σ t ht) (succOrdM k) F.R :=
  snocVecM_isFunc hk (vScaleM_isFunc F (ElemM.mem _) ht) (ElemM.mem _)

lemma stereoCoeffsM_mem_K (F : CompleteOrderedFieldM N) {K k : N} (hk : k ∈ₘ omegaM N)
    (hK : IsEuclidSubfieldM F K) {r₀ σ : ElemM F} (hr₀K : r₀.val ∈ₘ K) (hσK : σ.val ∈ₘ K)
    {t : N} (htK : IsFuncM t k K) (htR : IsFuncM t k F.R) :
    IsFuncM (stereoCoeffsM F hk r₀ σ t htR) (succOrdM k) K := by
  have hS_K : (dotElem F hk t t htR htR).val ∈ₘ K := by
    have hPsum : Def1 N (fun j => j ⊆ₘ k → sumM F j (vProdFnM F k t t) ∈ₘ K) := by
      have h2 : Def2 N (fun j s => sumM F j (vProdFnM F k t t) = s ∧ s ∈ₘ K) :=
        ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F k t t))).comp defFn1_sndM).and
          (Def2.of_def1_right (Def1.mem_const K))
      exact (Def1.of_def2_right k def2_subM).imp ((Def1.ex_of_def2 h2).iff_of_equiv fun j =>
        ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩)
    exact omegaM_ind hPsum (fun _ => by rw [sumM_zero]; exact hK.2.1)
      (fun j hj ih hsj => by
        have hjk : j ∈ₘ k := hsj j (mem_succOrdM.mpr (Or.inl rfl))
        have hjsub : j ⊆ₘ k := fun z hz => hsj z (mem_succOrdM.mpr (Or.inr hz))
        have hdom : j ∈ₘ domM (vProdFnM F k t t) := by
          rw [domM_eq_of_isFuncM (vProdFnM_isFunc F htR htR)]
          exact hjk
        rw [sumM_succ_of_mem F hj hdom, vProdFnM_app F htR htR hjk]
        exact hK.2.2.2.1 _ _ (ih hjsub) (hK.2.2.2.2.1 _ _ (appM_mem htK hjk) (appM_mem htK hjk)))
      k hk (subM_refl k)
  let S : ElemM F := dotElem F hk t t htR htR
  have hSnn : 0 ≤ S := dotElem_self_nonneg F hk htR
  have h1S_pos : 0 < 1 + S := by linarith [zero_lt_one (α := ElemM F)]
  have h1S_K : (1 + S).val ∈ₘ K := hK.2.2.2.1 _ _ hK.2.2.1 hS_K
  have hinv_K : ((1 + S)⁻¹).val ∈ₘ K := hK.inv_mem (a := 1 + S) h1S_K (ne_of_gt h1S_pos)
  have h2K : ((2 : ElemM F)).val ∈ₘ K := by
    have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
    rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
  have hc_K : (2 * r₀ * (1 + S)⁻¹).val ∈ₘ K :=
    hK.2.2.2.2.1 _ _ (hK.2.2.2.2.1 _ _ h2K hr₀K) hinv_K
  have hlast_K : (σ * r₀ * (1 - S) * (1 + S)⁻¹).val ∈ₘ K :=
    hK.2.2.2.2.1 _ _ (hK.2.2.2.2.1 _ _ (hK.2.2.2.2.1 _ _ hσK hr₀K) (hK.sub_mem (a := 1) (b :=
      S) hK.2.2.1 hS_K)) hinv_K
  have hscK : IsFuncM (vScaleM F k (2 * r₀ * (1 + S)⁻¹).val t) k K := by
    have hscR := vScaleM_isFunc F (2 * r₀ * (1 + S)⁻¹).mem htR
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · rcases mem_prodM.mp (hscR.1 p hp) with ⟨i, hi, y, _, rfl⟩
      have hy : y = (vScaleM F k (2 * r₀ * (1 + S)⁻¹).val t ⬝ₘ i) := (appM_eq_of_mem hscR hp).symm
      rw [hy, vScaleM_app F (2 * r₀ * (1 + S)⁻¹).mem htR hi]
      exact opairM_mem_prodM.mpr ⟨hi, hK.2.2.2.2.1 _ _ hc_K (appM_mem htK hi)⟩
    · rcases hscR.2 i hi with ⟨y, _, hiy, huniq⟩
      have hy : y = (vScaleM F k (2 * r₀ * (1 + S)⁻¹).val t ⬝ₘ i) := (appM_eq_of_mem hscR hiy).symm
      have hyK : y ∈ₘ K := by
        rw [hy, vScaleM_app F (2 * r₀ * (1 + S)⁻¹).mem htR hi]
        exact hK.2.2.2.2.1 _ _ hc_K (appM_mem htK hi)
      exact ⟨y, hyK, hiy, huniq⟩
  exact snocVecM_isFunc hk hscK hlast_K

/-- Stereographic coordinates lie on the sphere of squared radius `r₀²`. -/
lemma stereoCoeffsM_dot_self (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N)
    {r₀ σ : ElemM F} (hσ : σ * σ = 1) {t : N} (ht : IsFuncM t k F.R) :
    dotElem F (mem_omegaM_succ hk) (stereoCoeffsM F hk r₀ σ t ht) (stereoCoeffsM F hk r₀ σ t ht)
      (stereoCoeffsM_isFunc F hk r₀ σ ht) (stereoCoeffsM_isFunc F hk r₀ σ ht) = r₀ * r₀ := by
  let S : ElemM F := dotElem F hk t t ht ht
  have h1S_ne : 1 + S ≠ 0 := ne_of_gt (by linarith [dotElem_self_nonneg F hk ht, zero_lt_one (α :=
    ElemM F)])
  unfold stereoCoeffsM
  rw [dotElem_snoc F hk (vScaleM_isFunc F (ElemM.mem _) ht) (vScaleM_isFunc F (ElemM.mem _) ht),
      dotElem_scale_left F (2 * r₀ * (1 + S)⁻¹) hk ht _,
      dotElem_comm F hk ht _,
      dotElem_scale_left F (2 * r₀ * (1 + S)⁻¹) hk ht ht]
  change (2 * r₀ * (1 + S)⁻¹) * ((2 * r₀ * (1 + S)⁻¹) * S) +
    (σ * r₀ * (1 - S) * (1 + S)⁻¹) * (σ * r₀ * (1 - S) * (1 + S)⁻¹) = r₀ * r₀
  have h1 : (σ * r₀ * (1 - S) * (1 + S)⁻¹) * (σ * r₀ * (1 - S) * (1 + S)⁻¹) =
      (σ * σ) * (r₀ * r₀ * (1 - S) * (1 - S) * ((1 + S)⁻¹ * (1 + S)⁻¹)) := by ring
  rw [h1, hσ, one_mul]
  field_simp [h1S_ne]; ring

/-- Exact stereographic distance identity:
`sqDist (stereo t₁) (stereo t₂) = 4 * r₀² * sqDist t₁ t₂ / ((1 + S₁) * (1 + S₂)) ≤ 4 * r₀² *
  sqDist t₁ t₂`! -/
lemma stereoCoeffsM_sqDist (F : CompleteOrderedFieldM N) {k : N} (hk : k ∈ₘ omegaM N)
    {r₀ σ : ElemM F} (hσ : σ * σ = 1) {t₁ t₂ : N} (ht₁ : IsFuncM t₁ k F.R) (ht₂ : IsFuncM t₂ k
      F.R) :
    sqDistElem F (mem_omegaM_succ hk) (stereoCoeffsM F hk r₀ σ t₁ ht₁) (stereoCoeffsM F hk r₀ σ t₂
      ht₂)
      (stereoCoeffsM_isFunc F hk r₀ σ ht₁) (stereoCoeffsM_isFunc F hk r₀ σ ht₂) =
      4 * (r₀ * r₀) * sqDistElem F hk t₁ t₂ ht₁ ht₂ *
        ((1 + dotElem F hk t₁ t₁ ht₁ ht₁) * (1 + dotElem F hk t₂ t₂ ht₂ ht₂))⁻¹ := by
  let u₁ := stereoCoeffsM F hk r₀ σ t₁ ht₁
  let u₂ := stereoCoeffsM F hk r₀ σ t₂ ht₂
  have hu₁ := stereoCoeffsM_isFunc F hk r₀ σ ht₁
  have hu₂ := stereoCoeffsM_isFunc F hk r₀ σ ht₂
  let S₁ := dotElem F hk t₁ t₁ ht₁ ht₁
  let S₂ := dotElem F hk t₂ t₂ ht₂ ht₂
  have h1S₁_ne : 1 + S₁ ≠ 0 := ne_of_gt (by
    linarith [dotElem_self_nonneg F hk ht₁, zero_lt_one (α := ElemM F)])
  have h1S₂_ne : 1 + S₂ ≠ 0 := ne_of_gt (by
    linarith [dotElem_self_nonneg F hk ht₂, zero_lt_one (α := ElemM F)])
  -- Expand `sqDist u₁ u₂ = ⟨u₁, u₁⟩ - 2 ⟨u₁, u₂⟩ + ⟨u₂, u₂⟩`.
  have hExp : ∀ {m a b : N} (hm : m ∈ₘ omegaM N) (ha : IsFuncM a m F.R) (hb : IsFuncM b m F.R),
      sqDistElem F hm a b ha hb = dotElem F hm a a ha ha - 2 * dotElem F hm a b ha hb
        + dotElem F hm b b hb hb := by
    intro m a b hm ha hb
    have hab := vSubM_isFunc F ha hb
    change dotElem F hm (vSubM F m a b) (vSubM F m a b) hab hab = _
    have h1 := dotElem_sub_left F hm ha hb hab
    have h2 := dotElem_comm F hm ha hab
    have h3 := dotElem_sub_left F hm ha hb ha
    have h4 := dotElem_comm F hm hb hab
    have h5 := dotElem_sub_left F hm ha hb hb
    have h6 := dotElem_comm F hm hb ha
    rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hExp (mem_omegaM_succ hk) hu₁ hu₂,
      stereoCoeffsM_dot_self F hk hσ ht₁, stereoCoeffsM_dot_self F hk hσ ht₂,
      hExp hk ht₁ ht₂]
  have hdot12 : dotElem F (mem_omegaM_succ hk) u₁ u₂ hu₁ hu₂ =
      (4 * (r₀ * r₀) * dotElem F hk t₁ t₂ ht₁ ht₂ + (r₀ * r₀) * (1 - S₁) * (1 - S₂)) *
        ((1 + S₁) * (1 + S₂))⁻¹ := by
    dsimp only [u₁, u₂, stereoCoeffsM]
    rw [dotElem_snoc F hk (vScaleM_isFunc F (ElemM.mem _) ht₁) (vScaleM_isFunc F (ElemM.mem _) ht₂),
        dotElem_scale_left F (2 * r₀ * (1 + S₁)⁻¹) hk ht₁ _,
        dotElem_comm F hk ht₁ _,
        dotElem_scale_left F (2 * r₀ * (1 + S₂)⁻¹) hk ht₂ ht₁,
        dotElem_comm F hk ht₂ ht₁]
    have h1 : (σ * r₀ * (1 - S₁) * (1 + S₁)⁻¹) * (σ * r₀ * (1 - S₂) * (1 + S₂)⁻¹) =
        (σ * σ) * ((r₀ * r₀) * (1 - S₁) * (1 - S₂) * ((1 + S₁)⁻¹ * (1 + S₂)⁻¹)) := by ring
    rw [h1, hσ, one_mul]
    field_simp [h1S₁_ne, h1S₂_ne]; ring
  rw [hdot12]
  change r₀ * r₀ - 2 * ((4 * (r₀ * r₀) * dotElem F hk t₁ t₂ ht₁ ht₂ + (r₀ * r₀) * (1 - S₁) *
    (1 - S₂)) *
      ((1 + S₁) * (1 + S₂))⁻¹) + r₀ * r₀ =
      4 * (r₀ * r₀) * (S₁ - 2 * dotElem F hk t₁ t₂ ht₁ ht₂ + S₂) * ((1 + S₁) * (1 + S₂))⁻¹
  field_simp [h1S₁_ne, h1S₂_ne]; ring

/-- Helper: `⟨w, base + linComb d t basis⟩ = ⟨w, base⟩ + ⟨coeffVec basis w, t⟩`. -/
lemma dotElem_vAdd_linComb (F : CompleteOrderedFieldM N) {dim d base basis w t : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N)
    (hbaseR : IsFuncM base dim F.R) (ho : IsOrthonormalM F dim d basis)
    (hw : IsFuncM w dim F.R) (ht : IsFuncM t d F.R) :
    dotElem F hdim w (vAddM F dim base (linCombM F dim d t basis)) hw
      (vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω ht ho.1)) =
      dotElem F hdim w base hw hbaseR +
      dotElem F hdω (coeffVecM F hdim d basis w) t (coeffVecM_isFunc F hdim ho.1 hw) ht := by
  have hlt := linCombM_isFunc_self F hdω ht ho.1
  rw [dotElem_comm F hdim hw (vAddM_isFunc F hbaseR hlt),
      dotElem_add_left F hdim hbaseR hlt hw,
      dotElem_comm F hdim hbaseR hw]
  congr 1
  exact dotElem_linComb_left F hdim hdω ht ho.1 hw
    (vProdFnM_isFunc F (coeffVecM_isFunc F hdim ho.1 hw) ht) fun j hj => by
      rw [vProdFnM_app F (coeffVecM_isFunc F hdim ho.1 hw) ht hj, coeffVecM_app F hdim ho.1 hw hj]
      exact F.mul_comm _ (dotM_mem F hdim (mem_funsM.mp (appM_mem ho.1 hj)) hw) _ (appM_mem ht hj)

/-- Helper: any point sufficiently close to `p₀ ∈ B` stays inside `B`. -/
lemma ball_of_closeM (F : CompleteOrderedFieldM N) {dim B p₀ : N} (hdim : dim ∈ₘ omegaM N)
    (hB : B ∈ₘ RatBallSetM F dim) (hp₀R : IsFuncM p₀ dim F.R) (hp₀B : MemBallM F dim p₀ B) :
    ∃ η : ElemM F, 0 < η ∧ ∀ p : N, ∀ hp : IsFuncM p dim F.R,
      sqDistElem F hdim p p₀ hp hp₀R < η → MemBallM F dim p B := by
  rcases mem_prodM.mp hB with ⟨qb, hqbQ, rb, hrbP, hBeq⟩
  have hqbR := funsM_sub_R (ratSetM_sub F) hqbQ
  have hrbR : rb ∈ₘ F.R := ratSetM_sub F rb (mem_ratPosSetM.mp hrbP).1
  let rEl : ElemM F := ⟨rb, hrbR⟩
  have hr_pos : 0 < rEl := lt_of_le_of_ne (mem_ratPosSetM.mp hrbP).2.1
    (fun h => (mem_ratPosSetM.mp hrbP).2.2 (congrArg ElemM.val h).symm)
  have hp₀_lt : sqDistElem F hdim p₀ qb hp₀R hqbR < rEl * rEl := by
    have h1 := hp₀B.2.2.1; have h2 := hp₀B.2.2.2
    rw [hBeq, fstM_opairM, sndM_opairM] at h1 h2
    exact lt_of_le_of_ne h1 (fun h => h2 (congrArg ElemM.val h))
  let gap : ElemM F := rEl * rEl - sqDistElem F hdim p₀ qb hp₀R hqbR
  have hgap_pos : 0 < gap := sub_pos.mpr hp₀_lt
  let cY : ElemM F := gap / (2 * (rEl * rEl))
  have hcY_pos : 0 < cY := div_pos hgap_pos (by nlinarith)
  have h1c_pos : (0 : ElemM F) < 1 + cY⁻¹ := by linarith [inv_pos.mpr hcY_pos, zero_lt_one (α :=
    ElemM F)]
  refine ⟨gap / (2 * (1 + cY⁻¹)), div_pos hgap_pos (by linarith), fun p hp hcl => ?_⟩
  have hmul : (1 + cY⁻¹) * sqDistElem F hdim p p₀ hp hp₀R < gap / 2 := by
    have h1 := mul_lt_mul_of_pos_left hcl h1c_pos
    have h2 : (1 + cY⁻¹) * (gap / (2 * (1 + cY⁻¹))) = gap / 2 := by field_simp [ne_of_gt h1c_pos]
    linarith
  have hyoung := sqDistElem_young F hdim hp hp₀R hqbR hcY_pos
  have h1 : cY * sqDistElem F hdim p₀ qb hp₀R hqbR < gap / 2 := by
    have h2 : cY * (rEl * rEl) = gap / 2 := by
      dsimp only [cY]
      field_simp [ne_of_gt (mul_pos hr_pos hr_pos)]
    have h3 := mul_lt_mul_of_pos_left hp₀_lt hcY_pos
    linarith
  have hlt : sqDistElem F hdim p qb hp hqbR < rEl * rEl := by dsimp only [gap] at h1; linarith
  refine ⟨mem_funsM.mpr hp, hB, ?_, ?_⟩
  · rw [hBeq, fstM_opairM, sndM_opairM]; exact le_of_lt hlt
  · rw [hBeq, fstM_opairM, sndM_opairM]; exact fun h => ne_of_lt hlt (ElemM.ext h)

/-- Stereographic inversion: any `c₀ : succOrdM k → F.R` with `⟨c₀, c₀⟩ = r₀²` (`r₀ > 0`)
equals `stereoCoeffsM F hk r₀ σ t₀` for some sign `σ ∈ {1, -1}` and `t₀ : k → F.R`. -/
lemma stereo_inverseM (F : CompleteOrderedFieldM N) {K k c₀ : N} (hkω : k ∈ₘ omegaM N)
    (hK : IsEuclidSubfieldM F K) {r₀ : ElemM F} (hr₀_pos : 0 < r₀)
    (hc₀R : IsFuncM c₀ (succOrdM k) F.R)
    (hc₀_sq : dotElem F (mem_omegaM_succ hkω) c₀ c₀ hc₀R hc₀R = r₀ * r₀) :
    ∃ (σ : ElemM F) (t₀ : N) (ht₀R : IsFuncM t₀ k F.R),
      σ * σ = 1 ∧ σ.val ∈ₘ K ∧ stereoCoeffsM F hkω r₀ σ t₀ ht₀R = c₀ := by
  have hk_in : k ∈ₘ succOrdM k := mem_succOrdM.mpr (Or.inl rfl)
  let c₀k : ElemM F := ⟨c₀ ⬝ₘ k, appM_mem hc₀R hk_in⟩
  let σ : ElemM F := if 0 ≤ c₀k then 1 else -1
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> ring
  have hσ_K : σ.val ∈ₘ K := by
    dsimp only [σ]; split_ifs
    · exact hK.2.2.1
    · exact hK.neg_mem (a := 1) hK.2.2.1
  have hσc_nn : 0 ≤ σ * c₀k := by
    dsimp only [σ]; split_ifs with h
    · linarith
    · push Not at h; linarith
  let den0 : ElemM F := r₀ + σ * c₀k
  have hden0_pos : 0 < den0 := by linarith
  let t₀ := mkFuncM k (f := fun i => F.mul ⬝ₘ opairM (c₀ ⬝ₘ i) den0⁻¹.val)
    ((DefFn2.fix_left defFn2_appM c₀).comp (DefFn2.fix_right (ElemM.defFn2_mulF F) den0⁻¹.val))
  have ht₀R : IsFuncM t₀ k F.R := mkFuncM_isFunc _ fun i hi =>
    appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc₀R (mem_succOrdM.mpr (Or.inr hi)),
      den0⁻¹.mem⟩)
  let c₀_pre := mkFuncM k (f := fun i => c₀ ⬝ₘ i) (DefFn2.fix_left defFn2_appM c₀)
  have hc₀_preR : IsFuncM c₀_pre k F.R := mkFuncM_isFunc _ fun i hi => appM_mem hc₀R
    (mem_succOrdM.mpr (Or.inr hi))
  have hc₀_snoc : c₀ = snocVecM k c₀_pre c₀k.val := by
    refine funcM_ext hc₀R (snocVecM_isFunc hkω hc₀_preR c₀k.mem) fun i hi => ?_
    rcases mem_succOrdM.mp hi with rfl | hik
    · exact (snocVecM_app_last hkω hc₀_preR c₀k.mem).symm
    · rw [snocVecM_app_lt hkω hc₀_preR c₀k.mem hik, mkFuncM_app' hc₀_preR hik]
  have hS₀_eq : dotElem F hkω t₀ t₀ ht₀R ht₀R = (r₀ - σ * c₀k) * den0⁻¹ := by
    have ht₀_sc : t₀ = vScaleM F k den0⁻¹.val c₀_pre :=
      funcM_ext ht₀R (vScaleM_isFunc F den0⁻¹.mem hc₀_preR) fun i hi => by
        rw [mkFuncM_app' ht₀R hi, vScaleM_app F den0⁻¹.mem hc₀_preR hi, mkFuncM_app' hc₀_preR hi]
        exact F.mul_comm _ (appM_mem hc₀R (mem_succOrdM.mpr (Or.inr hi))) _ den0⁻¹.mem
    have hdot_pre : dotElem F hkω c₀_pre c₀_pre hc₀_preR hc₀_preR + c₀k * c₀k = r₀ * r₀ := by
      have hsn := dotElem_snoc F hkω hc₀_preR hc₀_preR (a := c₀k) (b := c₀k)
      have h1 : dotElem F (mem_omegaM_succ hkω) (snocVecM k c₀_pre c₀k.val) (snocVecM k c₀_pre
        c₀k.val)
          (snocVecM_isFunc hkω hc₀_preR c₀k.mem) (snocVecM_isFunc hkω hc₀_preR c₀k.mem) =
            r₀ * r₀ := by
        apply ElemM.ext; change dotM F (succOrdM k) (snocVecM k c₀_pre c₀k.val) (snocVecM k c₀_pre
          c₀k.val) = _
        rw [← hc₀_snoc]; exact congrArg ElemM.val hc₀_sq
      rw [h1] at hsn; exact hsn.symm
    have h1 : dotElem F hkω t₀ t₀ ht₀R ht₀R =
        dotElem F hkω (vScaleM F k den0⁻¹.val c₀_pre) (vScaleM F k den0⁻¹.val c₀_pre)
          (vScaleM_isFunc F den0⁻¹.mem hc₀_preR) (vScaleM_isFunc F den0⁻¹.mem hc₀_preR) := by
      apply ElemM.ext; change dotM F k t₀ t₀ = _; rw [ht₀_sc]; rfl
    rw [h1, dotElem_scale_left F den0⁻¹ hkω hc₀_preR _, dotElem_comm F hkω hc₀_preR _,
        dotElem_scale_left F den0⁻¹ hkω hc₀_preR hc₀_preR]
    have hsub : dotElem F hkω c₀_pre c₀_pre hc₀_preR hc₀_preR = r₀ * r₀ - c₀k * c₀k := by linarith
    rw [hsub]
    have hσ2 : (σ * c₀k) * (σ * c₀k) = c₀k * c₀k := by
      calc (σ * c₀k) * (σ * c₀k) = (σ * σ) * (c₀k * c₀k) := by ring
        _ = c₀k * c₀k := by rw [hσ_sq, one_mul]
    have hden_ne : den0 ≠ 0 := ne_of_gt hden0_pos
    dsimp only [den0] at hden_ne ⊢
    field_simp [hden_ne]; nlinarith [hσ2]
  refine ⟨σ, t₀, ht₀R, hσ_sq, hσ_K, ?_⟩
  refine funcM_ext (stereoCoeffsM_isFunc F hkω r₀ σ ht₀R) hc₀R fun i hi => ?_
  have hden_ne : den0 ≠ 0 := ne_of_gt hden0_pos
  have h1S : 1 + dotElem F hkω t₀ t₀ ht₀R ht₀R = 2 * r₀ * den0⁻¹ := by
    rw [hS₀_eq]; dsimp only [den0] at hden_ne ⊢; field_simp [hden_ne]; ring
  have h1mS : 1 - dotElem F hkω t₀ t₀ ht₀R ht₀R = 2 * (σ * c₀k) * den0⁻¹ := by
    rw [hS₀_eq]; dsimp only [den0] at hden_ne ⊢; field_simp [hden_ne]; ring
  rcases mem_succOrdM.mp hi with rfl | hik
  · unfold stereoCoeffsM
    rw [snocVecM_app_last hkω (vScaleM_isFunc F (ElemM.mem _) ht₀R) (ElemM.mem _), h1S, h1mS]
    have hrne : r₀ ≠ 0 := ne_of_gt hr₀_pos
    exact congrArg ElemM.val (show σ * r₀ * (2 * (σ * c₀k) * den0⁻¹) * (2 * r₀ * den0⁻¹)⁻¹ = c₀k by
      have h2 : σ * r₀ * (2 * (σ * c₀k) * den0⁻¹) * (2 * r₀ * den0⁻¹)⁻¹ =
          (σ * σ) * (c₀k * (2 * r₀ * den0⁻¹) * (2 * r₀ * den0⁻¹)⁻¹) := by ring
      rw [h2, hσ_sq, one_mul]
      have hnz : 2 * r₀ * den0⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hrne) (inv_ne_zero
        hden_ne)
      field_simp [hnz])
  · unfold stereoCoeffsM
    rw [snocVecM_app_lt hkω (vScaleM_isFunc F (ElemM.mem _) ht₀R) (ElemM.mem _) hik,
        vScaleM_app F (ElemM.mem _) ht₀R hik, mkFuncM_app' ht₀R hik, h1S]
    let ci : ElemM F := ⟨c₀ ⬝ₘ i, appM_mem hc₀R (mem_succOrdM.mpr (Or.inr hik))⟩
    have hrne : r₀ ≠ 0 := ne_of_gt hr₀_pos
    have hnz : 2 * r₀ * den0⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hrne) (inv_ne_zero
      hden_ne)
    exact congrArg ElemM.val (show (2 * r₀ * (2 * r₀ * den0⁻¹)⁻¹) * (ci * den0⁻¹) = ci by
      field_simp [hnz, hden_ne, hrne])

/-- **Flat-locus case** of `exists_generic_pointM`. -/
lemma exists_generic_point_flatM (F : CompleteOrderedFieldM N) {dim K d base basis B p₀ c₀ : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (hd_ne0 : d ≠ emptyM N)
    (hK : IsEuclidSubfieldM F K) (hKcnt : CardLeM K (omegaM N))
    (hbaseK : base ∈ₘ funsM dim K) (ho : IsOrthonormalM F dim d basis)
    (hbasisK : ∀ j : N, j ∈ₘ d → (basis ⬝ₘ j) ∈ₘ funsM dim K)
    (hB : B ∈ₘ RatBallSetM F dim) (hp₀R : IsFuncM p₀ dim F.R) (hp₀B : MemBallM F dim p₀ B)
    (hc₀R : IsFuncM c₀ d F.R) (hp₀_eq : p₀ = vAddM F dim base (linCombM F dim d c₀ basis)) :
    let L := opairM d (opairM base (opairM basis (emptyM N)))
    ∃ p : N, MemBallM F dim p B ∧ MemLocusM F dim p L ∧ ¬ (p ∈ₘ funsM dim K) ∧
      (∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w p = b →
        ∀ q : N, MemLocusM F dim q L → dotM F dim w q = b) ∧
      (∀ c R : N, c ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim p c = R →
        ∀ q : N, MemLocusM F dim q L → sqDistM F dim q c = R) := by
  intro L
  have hbaseR := funsM_sub_R hK.1 hbaseK
  obtain ⟨η, hη_pos, hBall_close⟩ := ball_of_closeM F hdim hB hp₀R hp₀B
  have hd1_pos : (0 : ElemM F) < natToF F hdω + 1 := by
    linarith [natToF_nonneg F hdω, zero_lt_one (α := ElemM F)]
  let δ : ElemM F := ElemM.sqrtM (η / (2 * (natToF F hdω + 1)))
  have hδ2_pos : 0 < η / (2 * (natToF F hdω + 1)) := div_pos hη_pos (by linarith)
  have hδ_sq : δ * δ = η / (2 * (natToF F hdω + 1)) := ElemM.mul_self_sqrtM (le_of_lt hδ2_pos)
  have hδ_pos : 0 < δ := lt_of_le_of_ne (ElemM.sqrtM_nonneg _)
    (fun h0 => ne_of_gt hδ2_pos (by rw [← hδ_sq, ← h0, mul_zero]))
  let lo := mkFuncM d (f := fun i => F.add ⬝ₘ opairM (c₀ ⬝ₘ i) (-δ).val)
    ((DefFn2.fix_left defFn2_appM c₀).comp (DefFn2.fix_right (ElemM.defFn2_addF F) (-δ).val))
  let hi := mkFuncM d (f := fun i => F.add ⬝ₘ opairM (c₀ ⬝ₘ i) δ.val)
    ((DefFn2.fix_left defFn2_appM c₀).comp (DefFn2.fix_right (ElemM.defFn2_addF F) δ.val))
  have hloR : IsFuncM lo d F.R := mkFuncM_isFunc _ fun i hi' =>
    appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hc₀R hi', (-δ).mem⟩)
  have hhiR : IsFuncM hi d F.R := mkFuncM_isFunc _ fun i hi' =>
    appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem hc₀R hi', δ.mem⟩)
  have hlo_lt_hi : ∀ i : N, (hi' : i ∈ₘ d) →
      (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) < ⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ := fun i hi' => by
    have h1 : (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) = ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩ + (-δ) :=
      ElemM.ext (mkFuncM_app' hloR hi')
    have h2 : (⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ : ElemM F) = ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩ + δ :=
      ElemM.ext (mkFuncM_app' hhiR hi')
    rw [h1, h2]; linarith
  obtain ⟨t, htR, ht_box, ht_indep⟩ := exists_quad_indep_tupleM F hK hKcnt hdω hloR hhiR hlo_lt_hi
  let p := vAddM F dim base (linCombM F dim d t basis)
  have hpR : IsFuncM p dim F.R := vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω htR ho.1)
  have hp_ball : MemBallM F dim p B := by
    refine hBall_close p hpR ?_
    have hpp₀_sub : vSubM F dim p p₀ = linCombM F dim d (vSubM F d t c₀) basis := by
      have hadd : vAddM F dim (linCombM F dim d c₀ basis) (linCombM F dim d (vSubM F d t c₀)
        basis) =
          linCombM F dim d t basis := by
        rw [linCombM_add_coeffs F hdω hc₀R (vSubM_isFunc F htR hc₀R) ho.1,
            vAddM_comm F hc₀R (vSubM_isFunc F htR hc₀R), vAddM_vSubM F htR hc₀R]
      have h2 := vAddM_assoc F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)
        (linCombM_isFunc_self F hdω (vSubM_isFunc F htR hc₀R) ho.1)
      rw [hadd, ← hp₀_eq] at h2
      change vAddM F dim p₀ (linCombM F dim d (vSubM F d t c₀) basis) = p at h2
      rw [← h2]; exact vSubM_vAddM_left F hp₀R (linCombM_isFunc_self F hdω (vSubM_isFunc F htR
        hc₀R) ho.1)
    have hpp₀_eq : sqDistElem F hdim p p₀ hpR hp₀R = sqDistElem F hdω t c₀ htR hc₀R := by
      apply ElemM.ext; change dotM F dim (vSubM F dim p p₀) (vSubM F dim p p₀) = dotM F d
        (vSubM F d t c₀) (vSubM F d t c₀)
      rw [hpp₀_sub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
        (vSubM_isFunc F htR hc₀R) (vSubM_isFunc F htR hc₀R) ho)
    have htc_le : sqDistElem F hdω t c₀ htR hc₀R ≤ natToF F hdω * (δ * δ) :=
      sumM_le_mul_const F hdω (vProdFnM_isFunc F (vSubM_isFunc F htR hc₀R) (vSubM_isFunc F htR
        hc₀R)) (δ * δ) fun i hi' => by
        have h1 : (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) = ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩ +
          (-δ) := ElemM.ext (mkFuncM_app' hloR hi')
        have h2 : (⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ : ElemM F) = ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩ + δ :=
          ElemM.ext (mkFuncM_app' hhiR hi')
        have hlt1 := (ht_box i hi').1; have hlt2 := (ht_box i hi').2
        rw [h1] at hlt1; rw [h2] at hlt2
        have hterm : (⟨vProdFnM F d (vSubM F d t c₀) (vSubM F d t c₀) ⬝ₘ i,
            appM_mem (vProdFnM_isFunc F (vSubM_isFunc F htR hc₀R) (vSubM_isFunc F htR hc₀R)) hi'⟩
              : ElemM F) =
            (⟨t ⬝ₘ i, appM_mem htR hi'⟩ - ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩) *
            (⟨t ⬝ₘ i, appM_mem htR hi'⟩ - ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩) := by
          apply ElemM.ext; change (vProdFnM F d (vSubM F d t c₀) (vSubM F d t c₀) ⬝ₘ i) = _
          rw [vProdFnM_app F (vSubM_isFunc F htR hc₀R) (vSubM_isFunc F htR hc₀R) hi']
          have hs := congrArg ElemM.val (vSubM_app F htR hc₀R hi'); dsimp only at hs; rw [hs]; rfl
        rw [hterm]; nlinarith
    rw [hpp₀_eq]
    have hEq2 : (natToF F hdω + 1) * (δ * δ) = η / 2 := by rw [hδ_sq]; field_simp [ne_of_gt hd1_pos]
    have hlt1 : natToF F hdω * (δ * δ) < (natToF F hdω + 1) * (δ * δ) := by
      nlinarith [mul_pos hδ_pos hδ_pos]
    linarith
  have hp_L : MemLocusM F dim p L := by
    simp only [MemLocusM, L, fstM_opairM, sndM_opairM]
    exact ⟨mem_funsM.mpr hpR, ⟨t, htR, rfl⟩, fun R' hR' => (notMem_emptyM R' hR').elim⟩
  have hp_no_sph : ∀ c R : N, c ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim p c ≠ R := by
    intro c R hcK hRK hpsq
    have hcR := funsM_sub_R hK.1 hcK
    let u := vSubM F dim base c
    have huR := vSubM_isFunc F hbaseR hcR
    have huK := vSubM_mem_funsK hK hbaseK hcK
    have hsq_exp : sqDistElem F hdim p c hpR hcR =
        sqDistElem F hdim base c hbaseR hcR +
        2 * dotElem F hdω (coeffVecM F hdim d basis u) t (coeffVecM_isFunc F hdim ho.1 huR) htR +
        dotElem F hdω t t htR htR := by
      have hlc := linCombM_isFunc_self F hdω htR ho.1
      rw [sqDistElem_add_left F hdim hbaseR hlc hcR,
          dotElem_linComb_linComb_orthonormal F hdim hdω htR htR ho]
      congr 1; congr 1; congr 1
      rw [dotElem_comm F hdim huR hlc]
      exact dotElem_linComb_left F hdim hdω htR ho.1 huR
        (vProdFnM_isFunc F (coeffVecM_isFunc F hdim ho.1 huR) htR) fun j hj => by
          rw [vProdFnM_app F (coeffVecM_isFunc F hdim ho.1 huR) htR hj, coeffVecM_app F hdim ho.1
            huR hj]
          exact F.mul_comm _ (dotM_mem F hdim (mem_funsM.mp (appM_mem ho.1 hj)) huR) _
            (appM_mem htR hj)
    let bVec := vScaleM F d (2 : ElemM F).val (coeffVecM F hdim d basis u)
    have hbR := vScaleM_isFunc F (2 : ElemM F).mem (coeffVecM_isFunc F hdim ho.1 huR)
    have hbK : IsFuncM bVec d K := by
      have h2K : ((2 : ElemM F)).val ∈ₘ K := by
        have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
        rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
      have hcwK := coeffVecM_mem_K F hdim hK ho hbasisK huK
      refine ⟨fun q hq => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (hbR.1 q hq) with ⟨j, hj, y, _, rfl⟩
        have hy : y = (bVec ⬝ₘ j) := (appM_eq_of_mem hbR hq).symm
        rw [hy, vScaleM_app F (2 : ElemM F).mem (coeffVecM_isFunc F hdim ho.1 huR) hj]
        exact opairM_mem_prodM.mpr ⟨hj, hK.2.2.2.2.1 _ _ h2K (appM_mem hcwK hj)⟩
      · rcases hbR.2 j hj with ⟨y, _, hjy, huniq⟩
        have hy : y = (bVec ⬝ₘ j) := (appM_eq_of_mem hbR hjy).symm
        have hyK : y ∈ₘ K := by
          rw [hy, vScaleM_app F (2 : ElemM F).mem (coeffVecM_isFunc F hdim ho.1 huR) hj]
          exact hK.2.2.2.2.1 _ _ h2K (appM_mem hcwK hj)
        exact ⟨y, hyK, hjy, huniq⟩
    let c0El : ElemM F := sqDistElem F hdim base c hbaseR hcR - ⟨R, hK.1 R hRK⟩
    have hbcK : (sqDistElem F hdim base c hbaseR hcR).val ∈ₘ K := dotM_mem_K F hdim hK huK huK
    have hc0_K : c0El.val ∈ₘ K :=
      hK.sub_mem (a := sqDistElem F hdim base c hbaseR hcR) (b := ⟨R, hK.1 R hRK⟩) hbcK hRK
    have hquad : (1 : ElemM F) * dotElem F hdω t t htR htR + dotElem F hdω bVec t hbR htR + c0El =
      0 := by
      dsimp only [c0El]
      rw [dotElem_scale_left F 2 hdω (coeffVecM_isFunc F hdim ho.1 huR) htR]
      have heq : sqDistElem F hdim p c hpR hcR = ⟨R, hK.1 R hRK⟩ := ElemM.ext hpsq
      rw [hsq_exp] at heq
      linarith
    exact one_ne_zero ((ht_indep (1 : ElemM F) c0El bVec hK.2.2.1 hc0_K hbK hbR hquad).1 hd_ne0)
  refine ⟨p, hp_ball, hp_L,
    fun hpK => hp_no_sph p F.zero hpK hK.2.1 (congrArg ElemM.val ((sqDistElem_eq_zero_iff F hdim
      hpR hpR).mpr rfl)),
    ?_, fun c R hcK hRK hpsq _ _ => (hp_no_sph c R hcK hRK hpsq).elim⟩
  intro w b hwK hbK hwp q hqL
  have hwR := funsM_sub_R hK.1 hwK
  have hcwK := coeffVecM_mem_K F hdim hK ho hbasisK hwK
  have hcwR := coeffVecM_isFunc F hdim ho.1 hwR
  let wbEl : ElemM F := dotElem F hdim w base hwR hbaseR - ⟨b, hK.1 b hbK⟩
  have hwb_K : wbEl.val ∈ₘ K :=
    hK.sub_mem (a := dotElem F hdim w base hwR hbaseR) (b := ⟨b, hK.1 b hbK⟩) (dotM_mem_K F hdim
      hK hwK hbaseK) hbK
  have hlin0 : (0 : ElemM F) * dotElem F hdω t t htR htR + dotElem F hdω (coeffVecM F hdim d basis
    w) t hcwR htR + wbEl = 0 := by
    dsimp only [wbEl]
    have h1 := dotElem_vAdd_linComb F hdim hdω hbaseR ho hwR htR
    have h2 : dotElem F hdim w p hwR hpR = ⟨b, hK.1 b hbK⟩ := ElemM.ext hwp
    change dotElem F hdim w p hwR hpR = _ at h1
    linarith
  have ⟨_, hcw0, hwb0⟩ := ht_indep 0 wbEl (coeffVecM F hdim d basis w) hK.2.1 hwb_K hcwK hcwR hlin0
  rcases hqL with ⟨_, ⟨tq, htqR, hq_eq⟩, _⟩
  simp only [L, fstM_opairM, sndM_opairM] at htqR hq_eq
  rw [hq_eq]
  have h1 := dotElem_vAdd_linComb F hdim hdω hbaseR ho hwR htqR
  have hdot0 : dotElem F hdω (coeffVecM F hdim d basis w) tq hcwR htqR = 0 := by
    apply ElemM.ext; change sumM F d (vProdFnM F d (coeffVecM F hdim d basis w) tq) = F.zero
    have hz := sumM_congr F hdω (vProdFnM_isFunc F hcwR htqR) (vZeroM_isFunc F d) fun j hj => by
      rw [vProdFnM_app F hcwR htqR hj, hcw0 j hj, vZeroM_app F hj]
      exact congrArg ElemM.val (zero_mul (⟨tq ⬝ₘ j, appM_mem htqR hj⟩ : ElemM F))
    rw [hz]
    exact sumM_zero_vector F hdω
  rw [hdot0, add_zero] at h1
  exact congrArg ElemM.val (h1.trans (sub_eq_zero.mp hwb0))

private lemma sqDist_stereo_affine_lt (F : CompleteOrderedFieldM N)
    {dim d k base basis p₀ c₀ t t₀ : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (hkω : k ∈ₘ omegaM N) (hd_eq : d = succOrdM k)
    (ho : IsOrthonormalM F dim d basis) (hbaseR : IsFuncM base dim F.R)
    (hc₀R : IsFuncM c₀ d F.R) (hp₀R : IsFuncM p₀ dim F.R)
    (hp₀_eq : p₀ = vAddM F dim base (linCombM F dim d c₀ basis))
    (htR : IsFuncM t k F.R) (ht₀R : IsFuncM t₀ k F.R)
    {r₀ σ R0_el η δ : ElemM F}
    (hσ_sq : σ * σ = 1) (hr₀_sq : r₀ * r₀ = R0_el) (hR0_pos : 0 < R0_el)
    (hstereo_t₀ : stereoCoeffsM F hkω r₀ σ t₀ ht₀R = c₀)
    (hδ_pos : 0 < δ)
    (hδ_sq : δ * δ = η / (2 * (4 * R0_el * (natToF F hkω + 1))))
    (ht_box : ∀ i : N, (hi' : i ∈ₘ k) →
      -δ < (⟨t ⬝ₘ i, appM_mem htR hi'⟩ : ElemM F) - ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ ∧
      (⟨t ⬝ₘ i, appM_mem htR hi'⟩ : ElemM F) - ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ < δ) :
    let u := stereoCoeffsM F hkω r₀ σ t htR
    let p := vAddM F dim base (linCombM F dim d u basis)
    ∀ (hpR : IsFuncM p dim F.R), sqDistElem F hdim p p₀ hpR hp₀R < η := by
  intro u p hpR
  have huR : IsFuncM u d F.R := hd_eq ▸ stereoCoeffsM_isFunc F hkω r₀ σ htR
  let denom : ElemM F := (4 * R0_el) * (natToF F hkω + 1)
  have hdenom_pos : 0 < denom := mul_pos (by linarith)
    (by linarith [natToF_nonneg F hkω, zero_lt_one (α := ElemM F)])
  have hpp₀_sub : vSubM F dim p p₀ = linCombM F dim d (vSubM F d u c₀) basis := by
    have hadd : vAddM F dim (linCombM F dim d c₀ basis) (linCombM F dim d (vSubM F d u c₀)
      basis) =
        linCombM F dim d u basis := by
      rw [linCombM_add_coeffs F hdω hc₀R (vSubM_isFunc F huR hc₀R) ho.1,
          vAddM_comm F hc₀R (vSubM_isFunc F huR hc₀R), vAddM_vSubM F huR hc₀R]
    have h2 := vAddM_assoc F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)
      (linCombM_isFunc_self F hdω (vSubM_isFunc F huR hc₀R) ho.1)
    rw [hadd, ← hp₀_eq] at h2
    change vAddM F dim p₀ (linCombM F dim d (vSubM F d u c₀) basis) = p at h2
    rw [← h2]; exact vSubM_vAddM_left F hp₀R (linCombM_isFunc_self F hdω (vSubM_isFunc F huR
      hc₀R) ho.1)
  have hpp₀_eq : sqDistElem F hdim p p₀ hpR hp₀R = sqDistElem F hdω u c₀ huR hc₀R := by
    apply ElemM.ext; change dotM F dim (vSubM F dim p p₀) (vSubM F dim p p₀) = dotM F d
      (vSubM F d u c₀) (vSubM F d u c₀)
    rw [hpp₀_sub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
      (vSubM_isFunc F huR hc₀R) (vSubM_isFunc F huR hc₀R) ho)
  have huc₀_le : sqDistElem F hdω u c₀ huR hc₀R ≤ 4 * R0_el * sqDistElem F hkω t t₀ htR ht₀R
    := by
    have hst := stereoCoeffsM_sqDist F hkω (r₀ := r₀) hσ_sq htR ht₀R
    have h1 : sqDistElem F hdω u c₀ huR hc₀R =
        sqDistElem F (mem_omegaM_succ hkω) (stereoCoeffsM F hkω r₀ σ t htR) (stereoCoeffsM F
          hkω r₀ σ t₀ ht₀R)
          (stereoCoeffsM_isFunc F hkω r₀ σ htR) (stereoCoeffsM_isFunc F hkω r₀ σ ht₀R) := by
      apply ElemM.ext; change sqDistM F d u c₀ = sqDistM F (succOrdM k) u (stereoCoeffsM F hkω
        r₀ σ t₀ ht₀R)
      rw [hd_eq, hstereo_t₀]
    rw [h1, hst, hr₀_sq]
    have hden_ge : (1 : ElemM F) ≤ (1 + dotElem F hkω t t htR htR) * (1 + dotElem F hkω t₀ t₀
      ht₀R ht₀R) := by
      nlinarith [dotElem_self_nonneg F hkω htR, dotElem_self_nonneg F hkω ht₀R]
    have hinv_le : ((1 + dotElem F hkω t t htR htR) * (1 + dotElem F hkω t₀ t₀ ht₀R ht₀R))⁻¹ ≤
      1 := by
      rw [inv_le_one₀ (by linarith [zero_lt_one (α := ElemM F)])]; exact hden_ge
    have hnn : 0 ≤ 4 * R0_el * sqDistElem F hkω t t₀ htR ht₀R :=
      mul_nonneg (by linarith) (sqDistElem_nonneg F hkω htR ht₀R)
    calc 4 * R0_el * sqDistElem F hkω t t₀ htR ht₀R *
          ((1 + dotElem F hkω t t htR htR) * (1 + dotElem F hkω t₀ t₀ ht₀R ht₀R))⁻¹
        ≤ 4 * R0_el * sqDistElem F hkω t t₀ htR ht₀R * 1 := mul_le_mul_of_nonneg_left hinv_le
          hnn
      _ = 4 * R0_el * sqDistElem F hkω t t₀ htR ht₀R := mul_one _
  have htt₀_le : sqDistElem F hkω t t₀ htR ht₀R ≤ natToF F hkω * (δ * δ) :=
    sumM_le_mul_const F hkω (vProdFnM_isFunc F (vSubM_isFunc F htR ht₀R) (vSubM_isFunc F htR
      ht₀R)) (δ * δ) fun i hi' => by
      obtain ⟨hlt1, hlt2⟩ := ht_box i hi'
      have hterm : (⟨vProdFnM F k (vSubM F k t t₀) (vSubM F k t t₀) ⬝ₘ i,
          appM_mem (vProdFnM_isFunc F (vSubM_isFunc F htR ht₀R) (vSubM_isFunc F htR ht₀R))
            hi'⟩ : ElemM F) =
          (⟨t ⬝ₘ i, appM_mem htR hi'⟩ - ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩) *
          (⟨t ⬝ₘ i, appM_mem htR hi'⟩ - ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩) := by
        apply ElemM.ext; change (vProdFnM F k (vSubM F k t t₀) (vSubM F k t t₀) ⬝ₘ i) = _
        rw [vProdFnM_app F (vSubM_isFunc F htR ht₀R) (vSubM_isFunc F htR ht₀R) hi']
        have hs := congrArg ElemM.val (vSubM_app F htR ht₀R hi'); dsimp only at hs; rw [hs]; rfl
      rw [hterm]; nlinarith
  rw [hpp₀_eq]
  change δ * δ = η / (2 * denom) at hδ_sq
  have hEq2 : denom * (δ * δ) = η / 2 := by
    rw [hδ_sq]
    field_simp [ne_of_gt hdenom_pos]
  have hη_pos : 0 < η := by
    have := mul_pos hdenom_pos (mul_pos hδ_pos hδ_pos)
    linarith
  have hlt1 : 4 * R0_el * (natToF F hkω * (δ * δ)) < denom * (δ * δ) := by
    dsimp only [denom]; nlinarith [mul_pos hδ_pos hδ_pos]
  have hle2 : sqDistElem F hdω u c₀ huR hc₀R ≤ 4 * R0_el * (natToF F hkω * (δ * δ)) :=
    le_trans huc₀_le (mul_le_mul_of_nonneg_left htt₀_le (by linarith))
  linarith

private lemma stereo_hyperplane_contains_sphere (F : CompleteOrderedFieldM N)
    {dim d k K base basis t R0 : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (hkω : k ∈ₘ omegaM N)
    (hd_eq : d = succOrdM k) (hk_ne0 : k ≠ emptyM N)
    (hK : IsEuclidSubfieldM F K) (hbaseK : base ∈ₘ funsM dim K)
    (ho : IsOrthonormalM F dim d basis)
    (hbasisK : ∀ i : N, i ∈ₘ d → (basis ⬝ₘ i) ∈ₘ funsM dim K)
    {r₀ σ : ElemM F} (hr₀_pos : 0 < r₀) (hr₀K : r₀.val ∈ₘ K)
    (hσ_sq : σ * σ = 1) (hσ_K : σ.val ∈ₘ K) (htR : IsFuncM t k F.R)
    (ht_indep : ∀ (a c : ElemM F) (b : N), a.val ∈ₘ K → c.val ∈ₘ K → IsFuncM b k K →
      ∀ (hbR : IsFuncM b k F.R), a * dotElem F hkω t t htR htR + dotElem F hkω b t hbR htR + c = 0 →
        (k ≠ emptyM N → a = 0) ∧ (∀ i : N, i ∈ₘ k → (b ⬝ₘ i) = F.zero) ∧ c = 0) :
    let u := stereoCoeffsM F hkω r₀ σ t htR
    let p := vAddM F dim base (linCombM F dim d u basis)
    ∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w p = b →
      ∀ q : N, MemLocusM F dim q (opairM d (opairM base (opairM basis (singM R0)))) →
        dotM F dim w q = b := by
  intro u p
  have hbaseR := funsM_sub_R hK.1 hbaseK
  have hk_in_d : k ∈ₘ d := hd_eq ▸ mem_succOrdM.mpr (Or.inl rfl)
  have huR : IsFuncM u d F.R := hd_eq ▸ stereoCoeffsM_isFunc F hkω r₀ σ htR
  have hpR : IsFuncM p dim F.R := vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω huR ho.1)
  intro w b hwK hbK hwp q hqL
  have hwR := funsM_sub_R hK.1 hwK
  have hcwK := coeffVecM_mem_K F hdim hK ho hbasisK hwK
  have hcwR := coeffVecM_isFunc F hdim ho.1 hwR
  -- Split `cw = snocVecM k cw_pre cwk`!
  let cwk : ElemM F := ⟨coeffVecM F hdim d basis w ⬝ₘ k, appM_mem hcwR hk_in_d⟩
  have hcwkK : cwk.val ∈ₘ K := appM_mem hcwK hk_in_d
  let cw_pre := mkFuncM k (f := fun i => coeffVecM F hdim d basis w ⬝ₘ i) (DefFn2.fix_left
    defFn2_appM _)
  have hcw_preR : IsFuncM cw_pre k F.R := mkFuncM_isFunc _ fun i hi => appM_mem hcwR
    (hd_eq ▸ mem_succOrdM.mpr (Or.inr hi))
  have hcw_preK : IsFuncM cw_pre k K := mkFuncM_isFunc _ fun i hi => appM_mem hcwK
    (hd_eq ▸ mem_succOrdM.mpr (Or.inr hi))
  have hcw_snoc : coeffVecM F hdim d basis w = snocVecM k cw_pre cwk.val := by
    refine funcM_ext hcwR (hd_eq ▸ snocVecM_isFunc hkω hcw_preR cwk.mem) fun i hi => ?_
    rw [hd_eq] at hi
    rcases mem_succOrdM.mp hi with rfl | hik
    · exact (snocVecM_app_last hkω hcw_preR cwk.mem).symm
    · rw [snocVecM_app_lt hkω hcw_preR cwk.mem hik, mkFuncM_app' hcw_preR hik]
  let S := dotElem F hkω t t htR htR
  have h1S_ne : 1 + S ≠ 0 := ne_of_gt (by
    linarith [dotElem_self_nonneg F hkω htR, zero_lt_one (α := ElemM F)])
  have hdot_cwu : dotElem F hdω (coeffVecM F hdim d basis w) u hcwR huR =
      (2 * r₀ * dotElem F hkω cw_pre t hcw_preR htR + σ * r₀ * cwk * (1 - S)) * (1 + S)⁻¹ := by
    have h1 : dotElem F hdω (coeffVecM F hdim d basis w) u hcwR huR =
        dotElem F (mem_omegaM_succ hkω) (snocVecM k cw_pre cwk.val) (stereoCoeffsM F hkω r₀ σ
          t htR)
          (snocVecM_isFunc hkω hcw_preR cwk.mem) (stereoCoeffsM_isFunc F hkω r₀ σ htR) := by
      apply ElemM.ext; change dotM F d (coeffVecM F hdim d basis w) u = dotM F (succOrdM k)
        (snocVecM k cw_pre cwk.val) u
      rw [← hcw_snoc, hd_eq]
    rw [h1]
    dsimp only [stereoCoeffsM]
    rw [dotElem_snoc F hkω hcw_preR (vScaleM_isFunc F (ElemM.mem _) htR) (a := cwk) (b :=
      σ * r₀ * (1 - S) * (1 + S)⁻¹),
        dotElem_comm F hkω hcw_preR (vScaleM_isFunc F (ElemM.mem _) htR),
        dotElem_scale_left F (2 * r₀ * (1 + S)⁻¹) hkω htR hcw_preR,
        dotElem_comm F hkω htR hcw_preR]
    ring
  let α₀ : ElemM F := dotElem F hdim w base hwR hbaseR - ⟨b, hK.1 b hbK⟩
  have hα₀K : α₀.val ∈ₘ K := hK.sub_mem (a := dotElem F hdim w base hwR hbaseR) (b := ⟨b,
    hK.1 b hbK⟩) (dotM_mem_K F hdim hK hwK hbaseK) hbK
  let aCoeff : ElemM F := α₀ - σ * r₀ * cwk
  let cCoeff : ElemM F := α₀ + σ * r₀ * cwk
  let bVec := vScaleM F k (2 * r₀).val cw_pre
  have hbVecR := vScaleM_isFunc F (2 * r₀).mem hcw_preR
  have h2K : ((2 : ElemM F)).val ∈ₘ K := by
    have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
    rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
  have h2rK : (2 * r₀).val ∈ₘ K := hK.2.2.2.2.1 _ _ h2K hr₀K
  have hbVecK : IsFuncM bVec k K := ⟨fun z hz => by
    rcases mem_prodM.mp (hbVecR.1 z hz) with ⟨i, hi, y, _, rfl⟩
    have hy : y = (bVec ⬝ₘ i) := (appM_eq_of_mem hbVecR hz).symm
    rw [hy, vScaleM_app F (2 * r₀).mem hcw_preR hi]
    exact opairM_mem_prodM.mpr ⟨hi, hK.2.2.2.2.1 _ _ h2rK (appM_mem hcw_preK hi)⟩,
    fun i hi => by
      rcases hbVecR.2 i hi with ⟨y, _, hiy, huniq⟩
      have hy : y = (bVec ⬝ₘ i) := (appM_eq_of_mem hbVecR hiy).symm
      have hyK : y ∈ₘ K := by
        rw [hy, vScaleM_app F (2 * r₀).mem hcw_preR hi]
        exact hK.2.2.2.2.1 _ _ h2rK (appM_mem hcw_preK hi)
      exact ⟨y, hyK, hiy, huniq⟩⟩
  have hσrcK : (σ * r₀ * cwk).val ∈ₘ K := hK.2.2.2.2.1 _ _ (hK.2.2.2.2.1 _ _ hσ_K hr₀K) hcwkK
  have haK : aCoeff.val ∈ₘ K := hK.sub_mem (a := α₀) (b := σ * r₀ * cwk) hα₀K hσrcK
  have hcK : cCoeff.val ∈ₘ K := hK.2.2.2.1 _ _ hα₀K hσrcK
  have hquad : aCoeff * S + dotElem F hkω bVec t hbVecR htR + cCoeff = 0 := by
    have h1 := dotElem_vAdd_linComb F hdim hdω hbaseR ho hwR huR
    have h2 : dotElem F hdim w p hwR hpR = ⟨b, hK.1 b hbK⟩ := ElemM.ext hwp
    change dotElem F hdim w p hwR hpR = _ at h1
    rw [hdot_cwu] at h1
    have hzero : α₀ + (2 * r₀ * dotElem F hkω cw_pre t hcw_preR htR + σ * r₀ * cwk *
      (1 - S)) * (1 + S)⁻¹ = 0 := by
      dsimp only [α₀]; linarith
    have hmul := congrArg (fun z => z * (1 + S)) hzero
    rw [zero_mul] at hmul
    rw [dotElem_scale_left F (2 * r₀) hkω hcw_preR htR]
    have hcleared : (α₀ + (2 * r₀ * dotElem F hkω cw_pre t hcw_preR htR + σ * r₀ * cwk *
      (1 - S)) * (1 + S)⁻¹) * (1 + S) =
        aCoeff * S + 2 * r₀ * dotElem F hkω cw_pre t hcw_preR htR + cCoeff := by
      dsimp only [aCoeff, cCoeff]; field_simp [h1S_ne]; ring
    rw [← hcleared]; exact hmul
  have ⟨ha0, hb0, hc0⟩ := ht_indep aCoeff cCoeff bVec haK hcK hbVecK hbVecR hquad
  have ha0' : aCoeff = 0 := ha0 hk_ne0
  have hα0 : α₀ = 0 := by dsimp only [aCoeff, cCoeff] at ha0' hc0; linarith
  have hcwk0 : cwk = 0 := by
    have h1 : σ * r₀ * cwk = 0 := by dsimp only [aCoeff, cCoeff] at ha0' hc0; linarith
    have hσne : σ ≠ 0 := fun h0 => one_ne_zero (by rw [← hσ_sq, h0, zero_mul])
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hσne (ne_of_gt hr₀_pos))
  have hcw_all0 : ∀ j : N, j ∈ₘ d → (coeffVecM F hdim d basis w ⬝ₘ j) = F.zero := fun j hj => by
    rw [hd_eq] at hj
    rcases mem_succOrdM.mp hj with rfl | hjk
    · exact congrArg ElemM.val hcwk0
    · have hbj := hb0 j hjk
      rw [vScaleM_app F (2 * r₀).mem hcw_preR hjk, mkFuncM_app' hcw_preR hjk] at hbj
      have hmul0 : (2 * r₀) * (⟨coeffVecM F hdim d basis w ⬝ₘ j, appM_mem hcwR
        (hd_eq ▸ mem_succOrdM.mpr (Or.inr hjk))⟩ : ElemM F) = 0 :=
        ElemM.ext hbj
      exact congrArg ElemM.val ((mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero
        (ne_of_gt hr₀_pos)))
  rcases hqL with ⟨_, ⟨tq, htqR, hq_eq⟩, _⟩
  simp only [fstM_opairM, sndM_opairM] at htqR hq_eq
  rw [hq_eq]
  have h1 := dotElem_vAdd_linComb F hdim hdω hbaseR ho hwR htqR
  have hdot0 : dotElem F hdω (coeffVecM F hdim d basis w) tq hcwR htqR = 0 := by
    apply ElemM.ext; change sumM F d (vProdFnM F d (coeffVecM F hdim d basis w) tq) = F.zero
    have hz := sumM_congr F hdω (vProdFnM_isFunc F hcwR htqR) (vZeroM_isFunc F d) fun j hj => by
      rw [vProdFnM_app F hcwR htqR hj, hcw_all0 j hj, vZeroM_app F hj]
      exact congrArg ElemM.val (zero_mul (⟨tq ⬝ₘ j, appM_mem htqR hj⟩ : ElemM F))
    rw [hz]
    exact sumM_zero_vector F hdω
  rw [hdot0, add_zero] at h1
  exact congrArg ElemM.val (h1.trans (sub_eq_zero.mp hα0))

private lemma sphere_contains_of_hyperplane_containment (F : CompleteOrderedFieldM N)
    {dim d K base basis p R0 : N} (hdim : dim ∈ₘ omegaM N)
    (hK : IsEuclidSubfieldM F K) (hbaseK : base ∈ₘ funsM dim K) (hR0K : R0 ∈ₘ K)
    (hp_L : MemLocusM F dim p (opairM d (opairM base (opairM basis (singM R0)))))
    (hp_hyp : ∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w p = b →
      ∀ q : N, MemLocusM F dim q (opairM d (opairM base (opairM basis (singM R0)))) →
        dotM F dim w q = b) :
    ∀ c R : N, c ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim p c = R →
      ∀ q : N, MemLocusM F dim q (opairM d (opairM base (opairM basis (singM R0)))) →
        sqDistM F dim q c = R := by
  have hbaseR := funsM_sub_R hK.1 hbaseK
  have hpR := mem_funsM.mp hp_L.1
  let R0_el : ElemM F := ⟨R0, hK.1 R0 hR0K⟩
  intro c R hcK hRK hpsq q hqL
  have hcR := funsM_sub_R hK.1 hcK
  have hqR := mem_funsM.mp hqL.1
  have hp_sq0 : sqDistM F dim p base = R0 := by
    have h := hp_L.2.2 R0 (by simp [mem_singM]); simp only [fstM_opairM, sndM_opairM] at h;
      exact h
  have hq_sq0 : sqDistM F dim q base = R0 := by
    have h := hqL.2.2 R0 (by simp [mem_singM]); simp only [fstM_opairM, sndM_opairM] at h;
      exact h
  let w := vSubM F dim base c
  have hwR := vSubM_isFunc F hbaseR hcR
  have hwK := vSubM_mem_funsK hK hbaseK hcK
  have hdp := sqDistElem_sub_eq F hdim hpR hcR hbaseR
  have hdq := sqDistElem_sub_eq F hdim hqR hcR hbaseR
  have hdot_K : dotM F dim w p ∈ₘ K := by
    let R_el : ElemM F := ⟨R, hK.1 R hRK⟩
    let d1 := dotElem F hdim c c hcR hcR
    let d0 := dotElem F hdim base base hbaseR hbaseR
    have hval : dotElem F hdim w p hwR hpR = (R_el - R0_el - d1 + d0) / 2 := by
      have he1 : sqDistElem F hdim p c hpR hcR = R_el := ElemM.ext hpsq
      have he0 : sqDistElem F hdim p base hpR hbaseR = R0_el := ElemM.ext hp_sq0
      have h2ne : (2 : ElemM F) ≠ 0 := two_ne_zero
      field_simp [h2ne]; linarith
    have h2K : ((2 : ElemM F)).val ∈ₘ K := by
      have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
      rw [h]; exact hK.2.2.2.1 _ _ hK.2.2.1 hK.2.2.1
    have hnumK : (R_el - R0_el - d1 + d0).val ∈ₘ K :=
      hK.2.2.2.1 _ _ (hK.sub_mem (a := R_el - R0_el) (b := d1) (hK.sub_mem (a := R_el) (b :=
        R0_el) hRK hR0K) (dotM_mem_K F hdim hK hcK hcK)) (dotM_mem_K F hdim hK hbaseK hbaseK)
    have hdivK := hK.div_mem (a := R_el - R0_el - d1 + d0) (b := 2) hnumK h2K two_ne_zero
    have heq : ((R_el - R0_el - d1 + d0) / 2).val = dotM F dim w p := congrArg ElemM.val
      hval.symm
    rwa [← heq]
  have hdot_eq : dotM F dim w q = dotM F dim w p := hp_hyp w (dotM F dim w p) hwK hdot_K rfl q
    hqL
  have hdot_el : dotElem F hdim w q hwR hqR = dotElem F hdim w p hwR hpR := ElemM.ext hdot_eq
  have hq_eq : sqDistElem F hdim q c hqR hcR = sqDistElem F hdim p c hpR hcR := by
    have h0 : sqDistElem F hdim q base hqR hbaseR = sqDistElem F hdim p base hpR hbaseR :=
      ElemM.ext (hq_sq0.trans hp_sq0.symm)
    linarith
  exact (congrArg ElemM.val hq_eq).trans hpsq

/-- **Existence of Generic Point (`exists_generic_pointM`)**:
Given a countable Euclidean subfield `K`, a `K`-locus `L`, and a rational ball `B` meeting `L`,
there exists a point `p ∈ B ∩ L` outside `K^dim` such that every `K`-hyperplane and every
`K`-sphere containing `p` contains ALL of `L`! -/
theorem exists_generic_pointM (F : CompleteOrderedFieldM N) {dim K L B : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K) (hKcnt : CardLeM K (omegaM N))
    (hL : IsLocusM F dim K L) (hB : B ∈ₘ RatBallSetM F dim)
    (hMeet : ∃ p₀ : N, MemBallM F dim p₀ B ∧ MemLocusM F dim p₀ L) :
    ∃ p : N, MemBallM F dim p B ∧ MemLocusM F dim p L ∧ ¬ (p ∈ₘ funsM dim K) ∧
      (∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w p = b →
        ∀ q : N, MemLocusM F dim q L → dotM F dim w q = b) ∧
      (∀ c R : N, c ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim p c = R →
        ∀ q : N, MemLocusM F dim q L → sqDistM F dim q c = R) := by
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, hd_ne0, hbaseK, ho, hbasisK, hrad⟩
  have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
  have hbaseR := funsM_sub_R hK.1 hbaseK
  rcases hMeet with ⟨p₀, hp₀B, hp₀L⟩
  have hp₀R := mem_funsM.mp hp₀L.1
  rcases hp₀L.2.1 with ⟨c₀, hc₀R, hp₀_eq⟩
  simp only [fstM_opairM, sndM_opairM] at hc₀R hp₀_eq
  rcases hrad with rfl | ⟨R0, rfl, hR0K, hR0_nn, hR0_ne0, h1_in_d⟩
  · exact exists_generic_point_flatM F hdim hdω hd_ne0 hK hKcnt hbaseK ho hbasisK hB hp₀R hp₀B
      hc₀R hp₀_eq
  · -- **Sphere Case**: `d = succOrdM k` (`k ≠ 0`), stereographic projection around `c₀`!
    obtain ⟨η, hη_pos, hBall_close⟩ := ball_of_closeM F hdim hB hp₀R hp₀B
    obtain ⟨k, hkω, hd_eq⟩ := exists_pred_omegaM hdω hd_ne0
    have hk_ne0 : k ≠ emptyM N := by
      intro hk0; rw [hk0] at hd_eq; rw [hd_eq] at h1_in_d
      exact mem_irreflM _ h1_in_d
    have hk_in_d : k ∈ₘ d := hd_eq ▸ mem_succOrdM.mpr (Or.inl rfl)
    let R0_el : ElemM F := ⟨R0, hK.1 R0 hR0K⟩
    have hR0_pos : 0 < R0_el := lt_of_le_of_ne hR0_nn (fun h => hR0_ne0 (congrArg ElemM.val h).symm)
    let r₀ : ElemM F := ElemM.sqrtM R0_el
    have hr₀_sq : r₀ * r₀ = R0_el := ElemM.mul_self_sqrtM (le_of_lt hR0_pos)
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne (ElemM.sqrtM_nonneg R0_el)
      (fun h0 => ne_of_gt hR0_pos (by rw [← hr₀_sq, ← h0, mul_zero]))
    have hr₀K : r₀.val ∈ₘ K := hK.sqrtM_mem (a := R0_el) hR0K (le_of_lt hR0_pos)
    have hc₀_sq : dotElem F (mem_omegaM_succ hkω) c₀ c₀ (hd_eq ▸ hc₀R) (hd_eq ▸ hc₀R) = r₀ * r₀ :=
      by
      have hp₀_sq0 : sqDistM F dim p₀ base = R0 := by
        have h := hp₀L.2.2 R0 (by simp [mem_singM]); simp only [fstM_opairM, sndM_opairM] at h;
          exact h
      have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)
      rw [← hp₀_eq] at hsub
      apply ElemM.ext
      have h1 : dotM F dim (linCombM F dim d c₀ basis) (linCombM F dim d c₀ basis) =
        dotM F d c₀ c₀ :=
        congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω hc₀R hc₀R ho)
      change dotM F (succOrdM k) c₀ c₀ = (r₀ * r₀).val
      rw [← hd_eq, ← h1, ← hsub, hr₀_sq]; exact hp₀_sq0
    obtain ⟨σ, t₀, ht₀R, hσ_sq, hσ_K, hstereo_t₀⟩ := stereo_inverseM F hkω hK hr₀_pos
      (hd_eq ▸ hc₀R) hc₀_sq
    let denom : ElemM F := (4 * R0_el) * (natToF F hkω + 1)
    have hdenom_pos : 0 < denom := by
      have h2 : (0 : ElemM F) < natToF F hkω + 1 := by
        linarith [natToF_nonneg F hkω, zero_lt_one (α := ElemM F)]
      exact mul_pos (by linarith) h2
    let δ : ElemM F := ElemM.sqrtM (η / (2 * denom))
    have hδ2_pos : 0 < η / (2 * denom) := div_pos hη_pos (by linarith)
    have hδ_sq : δ * δ = η / (2 * denom) := ElemM.mul_self_sqrtM (le_of_lt hδ2_pos)
    have hδ_pos : 0 < δ := lt_of_le_of_ne (ElemM.sqrtM_nonneg _)
      fun h0 => ne_of_gt hδ2_pos (by rw [← hδ_sq, ← h0, mul_zero])
    let lo := mkFuncM k (f := fun i => F.add ⬝ₘ opairM (t₀ ⬝ₘ i) (-δ).val)
      ((DefFn2.fix_left defFn2_appM t₀).comp (DefFn2.fix_right (ElemM.defFn2_addF F) (-δ).val))
    let hi := mkFuncM k (f := fun i => F.add ⬝ₘ opairM (t₀ ⬝ₘ i) δ.val)
      ((DefFn2.fix_left defFn2_appM t₀).comp (DefFn2.fix_right (ElemM.defFn2_addF F) δ.val))
    have hloR : IsFuncM lo k F.R := mkFuncM_isFunc _ fun i hi' =>
      appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem ht₀R hi', (-δ).mem⟩)
    have hhiR : IsFuncM hi k F.R := mkFuncM_isFunc _ fun i hi' =>
      appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨appM_mem ht₀R hi', δ.mem⟩)
    have hlo_lt_hi : ∀ i : N, (hi' : i ∈ₘ k) →
        (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) < ⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ := fun i hi' => by
      have h1 : (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) = ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ + (-δ) :=
        ElemM.ext (mkFuncM_app' hloR hi')
      have h2 : (⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ : ElemM F) = ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ + δ :=
        ElemM.ext (mkFuncM_app' hhiR hi')
      rw [h1, h2]; linarith
    obtain ⟨t, htR, ht_box, ht_indep⟩ := exists_quad_indep_tupleM F hK hKcnt hkω hloR hhiR hlo_lt_hi
    let u := stereoCoeffsM F hkω r₀ σ t htR
    have huR : IsFuncM u d F.R := hd_eq ▸ stereoCoeffsM_isFunc F hkω r₀ σ htR
    let p := vAddM F dim base (linCombM F dim d u basis)
    have hpR : IsFuncM p dim F.R := vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω huR ho.1)
    have hp_ball : MemBallM F dim p B := by
      refine hBall_close p hpR (sqDist_stereo_affine_lt F hdim hdω hkω hd_eq ho hbaseR hc₀R hp₀R
        hp₀_eq htR ht₀R hσ_sq hr₀_sq hR0_pos hstereo_t₀ hδ_pos hδ_sq ?_ hpR)
      intro i hi'
      have h1 : (⟨lo ⬝ₘ i, appM_mem hloR hi'⟩ : ElemM F) =
        ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ + (-δ) := ElemM.ext (mkFuncM_app' hloR hi')
      have h2 : (⟨hi ⬝ₘ i, appM_mem hhiR hi'⟩ : ElemM F) =
        ⟨t₀ ⬝ₘ i, appM_mem ht₀R hi'⟩ + δ := ElemM.ext (mkFuncM_app' hhiR hi')
      have hleft := (ht_box i hi').1
      have hright := (ht_box i hi').2
      rw [h1] at hleft
      rw [h2] at hright
      exact ⟨by linarith, by linarith⟩
    have hp_L : MemLocusM F dim p (opairM d (opairM base (opairM basis (singM R0)))) := by
      simp only [MemLocusM, fstM_opairM, sndM_opairM]
      refine ⟨mem_funsM.mpr hpR, ⟨u, huR, rfl⟩, fun R' hR' => ?_⟩
      rw [mem_singM.mp hR']
      have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω huR ho.1)
      have h1 := dotElem_linComb_linComb_orthonormal F hdim hdω huR huR ho
      have h2 := stereoCoeffsM_dot_self F hkω (r₀ := r₀) hσ_sq htR
      change dotM F dim (vSubM F dim p base) (vSubM F dim p base) = R0
      rw [hsub]
      have h3 : dotM F d u u = R0 := by
        rw [hd_eq]; exact (congrArg ElemM.val h2).trans (congrArg ElemM.val hr₀_sq)
      exact (congrArg ElemM.val h1).trans h3
    have hp_hyp := stereo_hyperplane_contains_sphere F (R0 := R0) hdim hdω hkω hd_eq hk_ne0
      hK hbaseK ho hbasisK hr₀_pos hr₀K hσ_sq hσ_K htR ht_indep
    have hp_sph := sphere_contains_of_hyperplane_containment F hdim hK hbaseK hR0K hp_L hp_hyp
    have hp_notK : ¬ (p ∈ₘ funsM dim K) := fun hpK => by
      -- Two antipodal points `base ± r₀ • v_0` lie in `L`, contradicting `∀ q ∈ L, sqDist q p = 0`!
      have h0_in_d : emptyM N ∈ₘ d := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
          omegaM_isOrdinal hdω) with hlt | heq | hgt
        · exact hlt
        · exact (hd_ne0 heq.symm).elim
        · exact (notMem_emptyM d hgt).elim
      let c1 := vScaleM F d r₀.val (eVecM F d (emptyM N))
      let c2 := vScaleM F d (-r₀).val (eVecM F d (emptyM N))
      have hc1R := vScaleM_isFunc F r₀.mem (eVecM_isFunc F d (emptyM N))
      have hc2R := vScaleM_isFunc F (-r₀).mem (eVecM_isFunc F d (emptyM N))
      let q1 := vAddM F dim base (linCombM F dim d c1 basis)
      let q2 := vAddM F dim base (linCombM F dim d c2 basis)
      have hq1R := vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω hc1R ho.1)
      have hq2R := vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω hc2R ho.1)
      have hdot_ce : ∀ s : ElemM F, ∀ hs : IsFuncM (vScaleM F d s.val (eVecM F d (emptyM N))) d F.R,
          dotElem F hdω (vScaleM F d s.val (eVecM F d (emptyM N))) (vScaleM F d s.val (eVecM F d
            (emptyM N))) hs hs = s * s := fun s hs => by
        rw [dotElem_scale_left F s hdω (eVecM_isFunc F d (emptyM N)) hs,
            dotElem_comm F hdω (eVecM_isFunc F d (emptyM N)) hs,
            dotElem_scale_left F s hdω (eVecM_isFunc F d (emptyM N)) (eVecM_isFunc F d (emptyM N)),
            dotElem_eVec F hdω (eVecM_isFunc F d (emptyM N)) h0_in_d]
        have h1 : (⟨eVecM F d (emptyM N) ⬝ₘ emptyM N, appM_mem (eVecM_isFunc F d
          (emptyM N)) h0_in_d⟩ : ElemM F) = 1 :=
          ElemM.ext (eVecM_app_eq F h0_in_d)
        rw [h1]; ring
      have hq1L : MemLocusM F dim q1 (opairM d (opairM base (opairM basis (singM R0)))) := by
        simp only [MemLocusM, fstM_opairM, sndM_opairM]
        refine ⟨mem_funsM.mpr hq1R, ⟨c1, hc1R, rfl⟩, fun R' hR' => ?_⟩
        rw [mem_singM.mp hR']
        have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc1R ho.1)
        change dotM F dim (vSubM F dim q1 base) (vSubM F dim q1 base) = R0
        rw [hsub]; exact congrArg ElemM.val ((dotElem_linComb_linComb_orthonormal F hdim hdω hc1R
          hc1R ho).trans ((hdot_ce r₀ hc1R).trans hr₀_sq))
      have hq2L : MemLocusM F dim q2 (opairM d (opairM base (opairM basis (singM R0)))) := by
        simp only [MemLocusM, fstM_opairM, sndM_opairM]
        refine ⟨mem_funsM.mpr hq2R, ⟨c2, hc2R, rfl⟩, fun R' hR' => ?_⟩
        rw [mem_singM.mp hR']
        have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc2R ho.1)
        change dotM F dim (vSubM F dim q2 base) (vSubM F dim q2 base) = R0
        rw [hsub]; exact congrArg ElemM.val ((dotElem_linComb_linComb_orthonormal F hdim hdω hc2R
          hc2R ho).trans
          ((hdot_ce (-r₀) hc2R).trans (show (-r₀) * (-r₀) = R0_el by linear_combination hr₀_sq)))
      have hsq1 := hp_sph p F.zero hpK hK.2.1 (congrArg ElemM.val ((sqDistElem_eq_zero_iff F hdim
        hpR hpR).mpr rfl)) q1 hq1L
      have hsq2 := hp_sph p F.zero hpK hK.2.1 (congrArg ElemM.val ((sqDistElem_eq_zero_iff F hdim
        hpR hpR).mpr rfl)) q2 hq2L
      have hq1_eq : q1 = p := (sqDistElem_eq_zero_iff F hdim hq1R hpR).mp (ElemM.ext hsq1)
      have hq2_eq : q2 = p := (sqDistElem_eq_zero_iff F hdim hq2R hpR).mp (ElemM.ext hsq2)
      have h12 : q1 = q2 := hq1_eq.trans hq2_eq.symm
      have hlc12 : linCombM F dim d c1 basis = linCombM F dim d c2 basis := by
        have h1 := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc1R ho.1)
        have h2 := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc2R ho.1)
        change vSubM F dim q1 base = _ at h1; change vSubM F dim q2 base = _ at h2
        rw [← h1, h12, h2]
      have hd1 := dotElem_linComb_orthonormal F hdim hdω hc1R ho h0_in_d
      have hd2 := dotElem_linComb_orthonormal F hdim hdω hc2R ho h0_in_d
      have hce : (⟨c1 ⬝ₘ emptyM N, appM_mem hc1R h0_in_d⟩ : ElemM F) = ⟨c2 ⬝ₘ emptyM N,
        appM_mem hc2R h0_in_d⟩ := by
        rw [← hd1, ← hd2]; apply ElemM.ext; dsimp only [dotElem]; rw [hlc12]
      have hc1_v : (⟨c1 ⬝ₘ emptyM N, appM_mem hc1R h0_in_d⟩ : ElemM F) = r₀ := by
        apply ElemM.ext; dsimp only [c1]; rw [vScaleM_app F r₀.mem (eVecM_isFunc F d
          (emptyM N)) h0_in_d, eVecM_app_eq F h0_in_d]
        exact congrArg ElemM.val (mul_one r₀)
      have hc2_v : (⟨c2 ⬝ₘ emptyM N, appM_mem hc2R h0_in_d⟩ : ElemM F) = -r₀ := by
        apply ElemM.ext; dsimp only [c2]; rw [vScaleM_app F (-r₀).mem (eVecM_isFunc F d
          (emptyM N)) h0_in_d, eVecM_app_eq F h0_in_d]
        exact congrArg ElemM.val (mul_one (-r₀))
      rw [hc1_v, hc2_v] at hce; linarith
    exact ⟨p, hp_ball, hp_L, hp_notK, hp_hyp, hp_sph⟩

/-- Every nonempty finite subset `T ⊆ F.R` has a maximum element in `T`. -/
lemma finite_sub_R_has_max (F : CompleteOrderedFieldM N) {T : N}
    (hTR : T ⊆ₘ F.R) (hTfin : IsFiniteM T) (hTne : ∃ x : N, x ∈ₘ T) :
    ∃ m : N, m ∈ₘ T ∧ ∀ y : N, y ∈ₘ T → opairM y m ∈ₘ F.le := by
  rcases hTfin with ⟨k, hk, hEq⟩
  rcases cardEqM_symm hEq with ⟨f, hf_bij⟩
  -- Induct on `j ⊆ k` (for `j ≠ ∅`): `funcImgM f j` has a maximum!
  let P : N → Prop := fun j => j ⊆ₘ k → j ≠ emptyM N →
    ∃ m : N, m ∈ₘ T ∧ (∃ i : N, i ∈ₘ j ∧ opairM i m ∈ₘ f) ∧
      ∀ p : N, p ∈ₘ f → fstM p ∈ₘ j → opairM (sndM p) m ∈ₘ F.le
  have hP : Def1 N P := by
    have hFstMem : Def2 N (fun p j => fstM p ∈ₘ j) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv fun p j =>
        ⟨fun ⟨u, hu, huj⟩ => hu ▸ huj, fun h => ⟨fstM p, rfl, h⟩⟩
    have hSndLe : Def2 N (fun p m => opairM (sndM p) m ∈ₘ F.le) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12 (ElemM.def2_leF
        F).swap))).iff_of_equiv fun p m =>
        ⟨fun ⟨u, hu, hle⟩ => hu ▸ hle, fun h => ⟨sndM p, rfl, h⟩⟩
    have hExWit : Def2 N (fun j m => ∃ i : N, i ∈ₘ j ∧ opairM i m ∈ₘ f) := by
      have h4 : Definable N (k := 4) (fun zs => zs 2 ∈ₘ zs 0 ∧ opairM (zs 2) (zs 1) = zs 3 ∧
        zs 3 ∈ₘ f) :=
        (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 4)) Def2.mem).and
          ((Definable.reindex (g := (![2, 1, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
            (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const f)))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨i, p, h1, h2, h3⟩; change opairM i (xs 1) = p at h2; exact ⟨i, h1, h2 ▸ h3⟩
        · rintro ⟨i, h1, h3⟩; exact ⟨i, opairM i (xs 1), h1, rfl, h3⟩
    have hAllLe : Def2 N (fun j m => ∀ p : N, p ∈ₘ f → fstM p ∈ₘ j → opairM (sndM p) m ∈ₘ F.le) :=
      Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const f)).imp
        ((Def3.of_def2_02 hFstMem.swap).imp (Def3.of_def2_12 hSndLe.swap)))
    exact (Def1.of_def2_right k def2_subM).imp
      ((Def1.eq_const (emptyM N)).not.imp
        (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const T)).and (hExWit.and hAllLe))))
  have hk_ne0 : k ≠ emptyM N := by
    intro hk0; rcases hTne with ⟨x, hx⟩
    rcases hf_bij.2 x hx with ⟨i, hik, _⟩
    exact notMem_emptyM i (hk0 ▸ hik)
  have hres : P k := omegaM_ind hP (fun _ h0 => (h0 rfl).elim)
    (fun j _ ih hsj _ => by
      have hjk : j ∈ₘ k := hsj j (mem_succOrdM.mpr (Or.inl rfl))
      have hjsub : j ⊆ₘ k := fun z hz => hsj z (mem_succOrdM.mpr (Or.inr hz))
      let fj := f ⬝ₘ j
      have hfjT : fj ∈ₘ T := appM_mem hf_bij.1.1 hjk
      have hfjR : fj ∈ₘ F.R := hTR fj hfjT
      by_cases hj0 : j = emptyM N
      · refine ⟨fj, hfjT, ⟨j, mem_succOrdM.mpr (Or.inl rfl), opairM_appM_mem hf_bij.1.1 hjk⟩,
        fun p hpf hpj => ?_⟩
        rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, _, rfl⟩
        rw [fstM_opairM] at hpj; rw [sndM_opairM]
        rcases mem_succOrdM.mp hpj with rfl | hij
        · rw [← appM_eq_of_mem hf_bij.1.1 hpf]; exact F.le_refl fj hfjR
        · exact (notMem_emptyM i (hj0 ▸ hij)).elim
      · rcases ih hjsub hj0 with ⟨m, hmT, ⟨i₀, hi₀j, hi₀f⟩, hm_max⟩
        have hmR : m ∈ₘ F.R := hTR m hmT
        rcases F.le_total fj hfjR m hmR with hle | hle
        · refine ⟨m, hmT, ⟨i₀, mem_succOrdM.mpr (Or.inr hi₀j), hi₀f⟩, fun p hpf hpj => ?_⟩
          rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, _, rfl⟩
          rw [fstM_opairM] at hpj; rw [sndM_opairM]
          rcases mem_succOrdM.mp hpj with rfl | hij
          · rwa [← appM_eq_of_mem hf_bij.1.1 hpf]
          · have := hm_max (opairM i y) hpf (by rw [fstM_opairM]; exact hij)
            rwa [sndM_opairM] at this
        · refine ⟨fj, hfjT, ⟨j, mem_succOrdM.mpr (Or.inl rfl), opairM_appM_mem hf_bij.1.1 hjk⟩,
          fun p hpf hpj => ?_⟩
          rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, hyT, rfl⟩
          rw [fstM_opairM] at hpj; rw [sndM_opairM]
          rcases mem_succOrdM.mp hpj with rfl | hij
          · rw [← appM_eq_of_mem hf_bij.1.1 hpf]; exact F.le_refl fj hfjR
          · have hy_le_m : opairM y m ∈ₘ F.le := by
              have := hm_max (opairM i y) hpf (by rw [fstM_opairM]; exact hij)
              rwa [sndM_opairM] at this
            exact F.le_trans y (hTR y hyT) m hmR fj hfjR hy_le_m hle)
    k hk
  rcases hres (subM_refl k) hk_ne0 with ⟨m, hmT, _, hm_max⟩
  refine ⟨m, hmT, fun y hyT => ?_⟩
  rcases hf_bij.2 y hyT with ⟨i, hik, hfi⟩
  have hmem : opairM i y ∈ₘ f := hfi ▸ opairM_appM_mem hf_bij.1.1 hik
  have := hm_max (opairM i y) hmem (by rw [fstM_opairM]; exact hik)
  rwa [sndM_opairM] at this

/-- Every nonempty open interval `(a, b)` in `F.R` contains a rational `r ∈ ratSetM F` avoiding
any given finite set `S`! -/
lemma exists_rat_Ioo_not_mem_fin (F : CompleteOrderedFieldM N) {a b : ElemM F} (hab : a < b)
    {S : N} (hSfin : IsFiniteM S) :
    ∃ r : ElemM F, r.val ∈ₘ ratSetM F ∧ a < r ∧ r < b ∧ ¬ (r.val ∈ₘ S) := by
  let T := sepM S ((Def1.mem_const F.R).and
    ((Def1.of_def2_left a.val (ElemM.def2_leF F)).and
      ((Def1.eq_const a.val).not.and
        ((Def1.of_def2_right b.val (ElemM.def2_leF F)).and (Def1.eq_const b.val).not))))
  have hTsubS : T ⊆ₘ S := fun _ hx => ((mem_sepM _).mp hx).1
  have hTR : T ⊆ₘ F.R := fun _ hx => ((mem_sepM _).mp hx).2.1
  have hTfin : IsFiniteM T := isFiniteM_of_subM hTsubS hSfin
  by_cases hTne : ∃ x : N, x ∈ₘ T
  · obtain ⟨m, hmT, hm_max⟩ := finite_sub_R_has_max F hTR hTfin hTne
    have hsp := ((mem_sepM _).mp hmT).2
    let mEl : ElemM F := ⟨m, hsp.1⟩
    have ha_lt_m : a < mEl := lt_of_le_of_ne hsp.2.1 (fun h => hsp.2.2.1 (congrArg ElemM.val
      h).symm)
    have hm_lt_b : mEl < b := lt_of_le_of_ne hsp.2.2.2.1 (fun h => hsp.2.2.2.2 (congrArg ElemM.val
      h))
    obtain ⟨r, hrQ, hm_lt_r, hr_lt_b⟩ := ratSetM_dense F hm_lt_b
    refine ⟨r, hrQ, lt_trans ha_lt_m hm_lt_r, hr_lt_b, fun hrS => ?_⟩
    have hrT : r.val ∈ₘ T := (mem_sepM _).mpr ⟨hrS, r.mem, le_of_lt (lt_trans ha_lt_m hm_lt_r),
      fun h => ne_of_gt (lt_trans ha_lt_m hm_lt_r) (ElemM.ext h), le_of_lt hr_lt_b,
      fun h => ne_of_lt hr_lt_b (ElemM.ext h)⟩
    have hr_le_m : r ≤ mEl := hm_max r.val hrT
    exact not_lt_of_ge hr_le_m hm_lt_r
  · obtain ⟨r, hrQ, ha_lt_r, hr_lt_b⟩ := ratSetM_dense F hab
    refine ⟨r, hrQ, ha_lt_r, hr_lt_b, fun hrS => hTne ⟨r.val, (mem_sepM _).mpr ⟨hrS, r.mem,
      le_of_lt ha_lt_r, fun h => ne_of_gt ha_lt_r (ElemM.ext h), le_of_lt hr_lt_b,
      fun h => ne_of_lt hr_lt_b (ElemM.ext h)⟩⟩⟩

/-- Update coordinate `0` of a vector `q : k → A` to `s` (for `emptyM N ∈ₘ k`). -/
noncomputable def update0M (k q s : N) : N :=
  mkFuncM k (f := fun i => by classical exact if i = emptyM N then s else q ⬝ₘ i) (by
    have h1 : Def2 N (fun i y => i = emptyM N ∧ y = s) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM N))).and (Def2.of_def1_right (Def1.eq_const s))
    have h2 : Def2 N (fun i y => i ≠ emptyM N ∧ (q ⬝ₘ i) = y) :=
      (Def2.of_def1_left (Def1.eq_const (emptyM N)).not).and (DefFn2.fix_left defFn2_appM q)
    exact (h1.or h2).iff_of_equiv fun i y => by
      classical
      by_cases h : i = emptyM N
      · simp [h, eq_comm]
      · simp [h, eq_comm])

lemma update0M_isFunc {k A q s : N} (hq : IsFuncM q k A) (hs : s ∈ₘ A) :
    IsFuncM (update0M k q s) k A :=
  mkFuncM_isFunc _ fun i hi => by
    classical by_cases h : i = emptyM N
    · simp [h, hs]
    · simp [h, appM_mem hq hi]

lemma update0M_app_zero {k A q s : N} (hq : IsFuncM q k A) (hs : s ∈ₘ A) (h0 : emptyM N ∈ₘ k) :
    (update0M k q s ⬝ₘ emptyM N) = s := by
  unfold update0M; rw [mkFuncM_app' (update0M_isFunc hq hs) h0]; simp

lemma update0M_app_ne {k A q s i : N} (hq : IsFuncM q k A) (hs : s ∈ₘ A) (hi : i ∈ₘ k) (hne :
  i ≠ emptyM N) :
    (update0M k q s ⬝ₘ i) = (q ⬝ₘ i) := by
  unfold update0M; rw [mkFuncM_app' (update0M_isFunc hq hs) hi]; simp [hne]

/-- Squared distance between `update0M k q s₁` and `update0M k q s₂` is `(s₁ - s₂)²`! -/
lemma sqDistElem_update0 (F : CompleteOrderedFieldM N) {k q : N} {s₁ s₂ : ElemM F}
    (hk : k ∈ₘ omegaM N) (h0 : emptyM N ∈ₘ k) (hq : IsFuncM q k F.R) :
    sqDistElem F hk (update0M k q s₁.val) (update0M k q s₂.val)
      (update0M_isFunc hq s₁.mem) (update0M_isFunc hq s₂.mem) = (s₁ - s₂) * (s₁ - s₂) := by
  have hu1 := update0M_isFunc hq s₁.mem
  have hu2 := update0M_isFunc hq s₂.mem
  have hdiff := vSubM_isFunc F hu1 hu2
  have hprod := vProdFnM_isFunc F hdiff hdiff
  have hsingle := sumM_single F hk hprod h0 fun j hj hne => by
    rw [vProdFnM_app F hdiff hdiff hj]
    have h1 := vSubM_app F hu1 hu2 hj
    have h2 : (⟨update0M k q s₁.val ⬝ₘ j, appM_mem hu1 hj⟩ : ElemM F) = ⟨q ⬝ₘ j, appM_mem hq hj⟩ :=
      ElemM.ext (update0M_app_ne hq s₁.mem hj hne)
    have h3 : (⟨update0M k q s₂.val ⬝ₘ j, appM_mem hu2 hj⟩ : ElemM F) = ⟨q ⬝ₘ j, appM_mem hq hj⟩ :=
      ElemM.ext (update0M_app_ne hq s₂.mem hj hne)
    have h0' : (vSubM F k (update0M k q s₁.val) (update0M k q s₂.val) ⬝ₘ j) = F.zero := by
      have := congrArg ElemM.val h1; dsimp only at this; rw [this, h2, h3, sub_self]; rfl
    rw [h0']; exact congrArg ElemM.val (mul_zero (0 : ElemM F))
  apply ElemM.ext; change sumM F k (vProdFnM F k (vSubM F k _ _) (vSubM F k _ _)) = ((s₁ - s₂) *
    (s₁ - s₂)).val
  rw [hsingle, vProdFnM_app F hdiff hdiff h0]
  have h1 := vSubM_app F hu1 hu2 h0
  have h2 : (⟨update0M k q s₁.val ⬝ₘ emptyM N, appM_mem hu1 h0⟩ : ElemM F) = s₁ := ElemM.ext
    (update0M_app_zero hq s₁.mem h0)
  have h3 : (⟨update0M k q s₂.val ⬝ₘ emptyM N, appM_mem hu2 h0⟩ : ElemM F) = s₂ := ElemM.ext
    (update0M_app_zero hq s₂.mem h0)
  have hs : (vSubM F k (update0M k q s₁.val) (update0M k q s₂.val) ⬝ₘ emptyM N) = (s₁ - s₂).val :=
    by
    have := congrArg ElemM.val h1; dsimp only at this; rw [this, h2, h3]
  rw [hs]; rfl

/-- Helper: pick a rational approximation `q : k → ratSetM F` within `δ` of `c₀ : k → F.R`. -/
lemma exists_rat_vec_closeM (F : CompleteOrderedFieldM N) {k c₀ : N} (hk : k ∈ₘ omegaM N)
    (hc₀ : IsFuncM c₀ k F.R) {δ : ElemM F} (hδ : 0 < δ) :
    ∃ q : N, ∃ _hqQ : IsFuncM q k (ratSetM F), ∃ hqR : IsFuncM q k F.R,
      ∀ i : N, (hi : i ∈ₘ k) →
        (⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ : ElemM F) - δ < ⟨q ⬝ₘ i, appM_mem hqR hi⟩ ∧
        (⟨q ⬝ₘ i, appM_mem hqR hi⟩ : ElemM F) < ⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ + δ := by
  -- Use `exists_small_ratBallM` with `ε = δ`: `sqDist c₀ q < r² < δ²` implies `|c₀(i) - q(i)| <
  -- δ` for every `i ∈ k`!
  obtain ⟨q, r, hqQ, hrP, hMem, hr_le, hr_ne⟩ := exists_small_ratBallM F hk hc₀ hδ
  have hq_fnQ := mem_funsM.mp hqQ
  have hq_fnR := funsM_sub_R (ratSetM_sub F) hqQ
  refine ⟨q, hq_fnQ, hq_fnR, fun i hi => ?_⟩
  have hrR : r ∈ₘ F.R := ratSetM_sub F r (mem_ratPosSetM.mp hrP).1
  let rEl : ElemM F := ⟨r, hrR⟩
  have hr_pos : 0 < rEl := lt_of_le_of_ne (mem_ratPosSetM.mp hrP).2.1 (fun h => (mem_ratPosSetM.mp
    hrP).2.2 (congrArg ElemM.val h).symm)
  have hr_lt : rEl < δ := lt_of_le_of_ne hr_le (fun h => hr_ne (congrArg ElemM.val h))
  have hsd_lt : sqDistElem F hk c₀ q hc₀ hq_fnR < rEl * rEl := by
    have h1 := hMem.2.2.1; have h2 := hMem.2.2.2
    rw [fstM_opairM, sndM_opairM] at h1 h2
    exact lt_of_le_of_ne h1 (fun h => h2 (congrArg ElemM.val h))
  -- Single coordinate square `≤ sqDist c₀ q < r² < δ²`!
  have hdiff := vSubM_isFunc F hc₀ hq_fnR
  have hprod := vProdFnM_isFunc F hdiff hdiff
  have hterm_le : (⟨vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i, appM_mem hprod hi⟩ :
    ElemM F) ≤
      sqDistElem F hk c₀ q hc₀ hq_fnR := by
    -- `sumM k f ≥ f(i)` for nonnegative `f`: `f(i) ≤ sumM (succ i) f ≤ sumM k f`!
    have hPmono : Def1 N (fun m => m ⊆ₘ k → succOrdM i ⊆ₘ m →
        opairM (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i) (sumM F m (vProdFnM F k
          (vSubM F k c₀ q) (vSubM F k c₀ q))) ∈ₘ F.le) := by
      have h2 : Def2 N (fun m s => sumM F m (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q)) = s ∧
          opairM (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i) s ∈ₘ F.le) :=
        ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀
          q)))).comp defFn1_sndM).and
          (Def2.of_def1_right (Def1.of_def2_left _ (ElemM.def2_leF F)))
      exact (Def1.of_def2_right k def2_subM).imp ((Def1.of_def2_left (succOrdM i) def2_subM).imp
        ((Def1.ex_of_def2 h2).iff_of_equiv fun m => ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl,
          h⟩⟩))
    have hsi_sub : succOrdM i ⊆ₘ k := fun z hz => by
      rcases mem_succOrdM.mp hz with rfl | hzi
      · exact hi
      · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 i hi z hzi
    exact omegaM_ind hPmono
      (fun _ h0 => (notMem_emptyM i (h0 i (mem_succOrdM.mpr (Or.inl rfl)))).elim)
      (fun m hm ih hsm hsi_sm => by
        have hmk : m ∈ₘ k := hsm m (mem_succOrdM.mpr (Or.inl rfl))
        have hmsub : m ⊆ₘ k := fun z hz => hsm z (mem_succOrdM.mpr (Or.inr hz))
        have hdom : m ∈ₘ domM (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q)) :=
          by rw [domM_eq_of_isFuncM hprod]; exact hmk
        rw [sumM_succ_of_mem F hm hdom]
        let fmEl : ElemM F := ⟨vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ m, appM_mem hprod
          hmk⟩
        have hfm_nn : (0 : ElemM F) ≤ fmEl := by
          change opairM F.zero (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ m) ∈ₘ F.le
          rw [vProdFnM_app F hdiff hdiff hmk]
          exact mul_self_nonneg (⟨vSubM F k c₀ q ⬝ₘ m, appM_mem hdiff hmk⟩ : ElemM F)
        let fiEl : ElemM F := ⟨vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i, appM_mem hprod
          hi⟩
        let smEl : ElemM F := ⟨sumM F m (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q)),
          sumM_mem F hk hprod m hmsub hm⟩
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ
          (omegaM_isOrdinal.1 k hk i hi)))
            (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hm)) with hlt | heq | hgt
        · have hsi_m : succOrdM i ⊆ₘ m := by
            rcases mem_succOrdM.mp hlt with h1 | h1
            · rw [h1]; exact subM_refl m
            · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ h1
          have h1 : fiEl ≤ smEl := ih hmsub hsi_m
          exact (ElemM.le_iff_val fiEl (smEl + fmEl)).mp (by linarith)
        · have him : i = m := by
            have hi_sm : i ∈ₘ succOrdM m := heq ▸ mem_succOrdM.mpr (Or.inl rfl)
            have hm_si : m ∈ₘ succOrdM i := heq.symm ▸ mem_succOrdM.mpr (Or.inl rfl)
            rcases mem_succOrdM.mp hi_sm with rfl | him
            · rfl
            · rcases mem_succOrdM.mp hm_si with rfl | hmi
              · rfl
              · exact (mem_irreflM i ((isOrdinalM_mem omegaM_isOrdinal (omegaM_isOrdinal.1 k hk i
                hi)).1 m hmi i him)).elim
          subst him
          have hsum_nn : (0 : ElemM F) ≤ smEl :=
            sumM_nonneg_sub F hk hprod (fun j hj => by
              rw [vProdFnM_app F hdiff hdiff hj]
              exact mul_self_nonneg (⟨vSubM F k c₀ q ⬝ₘ j, appM_mem hdiff hj⟩ : ElemM F)) i hmsub hm
          exact (ElemM.le_iff_val fiEl (smEl + fmEl)).mp (by linarith)
        · exact (mem_irreflM _ (hsi_sm _ hgt)).elim)
      k hk (subM_refl k) hsi_sub
  have hsq_eq : (⟨vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i, appM_mem hprod hi⟩ :
    ElemM F) =
      (⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ - ⟨q ⬝ₘ i, appM_mem hq_fnR hi⟩) *
      (⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ - ⟨q ⬝ₘ i, appM_mem hq_fnR hi⟩) := by
    apply ElemM.ext; change (vProdFnM F k (vSubM F k c₀ q) (vSubM F k c₀ q) ⬝ₘ i) = _
    rw [vProdFnM_app F hdiff hdiff hi]
    have hs := congrArg ElemM.val (vSubM_app F hc₀ hq_fnR hi); dsimp only at hs; rw [hs]; rfl
  rw [hsq_eq] at hterm_le
  have hlt : (⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ - ⟨q ⬝ₘ i, appM_mem hq_fnR hi⟩) *
      (⟨c₀ ⬝ₘ i, appM_mem hc₀ hi⟩ - ⟨q ⬝ₘ i, appM_mem hq_fnR hi⟩) < δ * δ :=
    lt_of_le_of_lt hterm_le (lt_trans hsd_lt (by nlinarith))
  constructor <;> nlinarith

/-- Definable projection `p ↦ if p ∈ F.R^dim then dot (p - base) w else ∅`. -/
lemma defFn1_dotSubM (F : CompleteOrderedFieldM N) {dim base w : N} (hdim : dim ∈ₘ omegaM N)
    (hbaseR : IsFuncM base dim F.R) (hwR : w ∈ₘ funsM dim F.R) :
    DefFn1 N (fun p => by
      classical
      exact if p ∈ₘ funsM dim F.R then dotM F dim (vSubM F dim p base) w else emptyM N) := by
  have hPos : Def2 N (fun p s => p ∈ₘ funsM dim F.R ∧ dotM F dim (vSubM F dim p base) w = s) := by
    have hDotW : Def2 N (fun d s => d ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧ dotM F dim d w = s) :=
      Definable.fix_last w (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_dotM_on F
        hdim))
    have h3 : Definable N (k := 3) (fun zs =>
        zs 0 ∈ₘ funsM dim F.R ∧ vSubM F dim (zs 0) base = zs 2 ∧
        (zs 2 ∈ₘ funsM dim F.R ∧ w ∈ₘ funsM dim F.R ∧ dotM F dim (zs 2) w = zs 1)) :=
      (Definable.reindex (g := (![0] : Fin 1 → Fin 3)) (Def1.mem_const (funsM dim F.R))).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) (DefFn2.fix_right (defFn2_vSubM F
          dim) base)).and
          (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) hDotW))
    exact (Definable.ex h3).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨d, hp, hd, _, _, hdot⟩; change vSubM F dim (xs 0) base = d at hd; subst hd; exact
        ⟨hp, hdot⟩
      · rintro ⟨hp, hdot⟩
        exact ⟨vSubM F dim (xs 0) base, hp, rfl,
          mem_funsM.mpr (vSubM_isFunc F (mem_funsM.mp hp) hbaseR), hwR, hdot⟩
  have hNeg : Def2 N (fun p s => ¬ (p ∈ₘ funsM dim F.R) ∧ s = emptyM N) :=
    (Def2.of_def1_left (Def1.mem_const (funsM dim F.R)).not).and (Def2.of_def1_right
      (Def1.eq_const (emptyM N)))
  refine (hPos.or hNeg).iff_of_equiv fun p s => by
    classical
    by_cases h : p ∈ₘ funsM dim F.R
    · simp [h]
    · simp [h, eq_comm]

/-- Helper: `base + linComb d u basis ∈ K^dim` whenever `base`, `basis`, and `u` are over `K`. -/
lemma vAdd_linComb_mem_K (F : CompleteOrderedFieldM N) {dim K d base basis u : N}
    (hdω : d ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hbaseK : base ∈ₘ funsM dim K) (ho : IsOrthonormalM F dim d basis)
    (hbasisK : ∀ j : N, j ∈ₘ d → (basis ⬝ₘ j) ∈ₘ funsM dim K) (huK : IsFuncM u d K) :
    vAddM F dim base (linCombM F dim d u basis) ∈ₘ funsM dim K := by
  have hbaseR := funsM_sub_R hK.1 hbaseK
  have hbasisK_fn : IsFuncM basis d (funsM dim K) := ⟨fun p hp => by
    rcases mem_prodM.mp (ho.1.1 p hp) with ⟨i, hi, y, _, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem ho.1 hp) ▸ hbasisK i hi⟩,
    fun i hi => by rcases ho.1.2 i hi with ⟨y, _, hiy, huniq⟩; exact ⟨y, (appM_eq_of_mem ho.1 hiy)
      ▸ hbasisK i hi, hiy, huniq⟩⟩
  have hlcK := linCombM_mem_sub F hdω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 huK hbasisK_fn
  have hlcR := funsM_sub_R hK.1 (mem_funsM.mpr hlcK)
  have hsumR := vAddM_isFunc F hbaseR hlcR
  exact mem_funsM.mpr ⟨fun p hp => by
    rcases mem_prodM.mp (hsumR.1 p hp) with ⟨j, hj, y, _, rfl⟩
    have hy : y = (vAddM F dim base (linCombM F dim d u basis) ⬝ₘ j) := (appM_eq_of_mem hsumR
      hp).symm
    rw [hy, vAddM_app F hbaseR hlcR hj]
    exact opairM_mem_prodM.mpr ⟨hj, hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hbaseK) hj)
      (appM_mem hlcK hj)⟩,
    fun j hj => by
      rcases hsumR.2 j hj with ⟨y, _, hjy, huniq⟩
      have hy : y = (vAddM F dim base (linCombM F dim d u basis) ⬝ₘ j) := (appM_eq_of_mem hsumR
        hjy).symm
      have hyK : y ∈ₘ K := by
        rw [hy, vAddM_app F hbaseR hlcR hj]
        exact hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hbaseK) hj) (appM_mem hlcK hj)
      exact ⟨y, hyK, hjy, huniq⟩⟩

/-- **Flat-locus case** of `exists_non_isosceles_tripleM`. -/
lemma exists_non_isosceles_triple_flatM (F : CompleteOrderedFieldM N) {dim K d base basis B D p₀
  c₀ : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (hd_ne0 : d ≠ emptyM N)
    (hK : IsEuclidSubfieldM F K) (hbaseK : base ∈ₘ funsM dim K)
    (ho : IsOrthonormalM F dim d basis) (hbasisK : ∀ j : N, j ∈ₘ d → (basis ⬝ₘ j) ∈ₘ funsM dim K)
    (hB : B ∈ₘ RatBallSetM F dim) (hp₀R : IsFuncM p₀ dim F.R) (hp₀B : MemBallM F dim p₀ B)
    (hc₀R : IsFuncM c₀ d F.R) (hp₀_eq : p₀ = vAddM F dim base (linCombM F dim d c₀ basis))
    (hDfin : IsFiniteM D) :
    let L := opairM d (opairM base (opairM basis (emptyM N)))
    ∃ p₁ p₂ p₃ : N,
      p₁ ∈ₘ funsM dim K ∧ p₂ ∈ₘ funsM dim K ∧ p₃ ∈ₘ funsM dim K ∧
      ¬ (p₁ ∈ₘ D) ∧ ¬ (p₂ ∈ₘ D) ∧ ¬ (p₃ ∈ₘ D) ∧
      MemBallM F dim p₁ B ∧ MemBallM F dim p₂ B ∧ MemBallM F dim p₃ B ∧
      MemLocusM F dim p₁ L ∧ MemLocusM F dim p₂ L ∧ MemLocusM F dim p₃ L ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₁ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₂ p₃ ∧
      sqDistM F dim p₁ p₃ ≠ sqDistM F dim p₂ p₃ := by
  intro L
  have hbaseR := funsM_sub_R hK.1 hbaseK
  obtain ⟨η, hη_pos, hBall_close⟩ := ball_of_closeM F hdim hB hp₀R hp₀B
  have h0_in_d : emptyM N ∈ₘ d := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
      omegaM_isOrdinal hdω) with hlt | heq | hgt
    · exact hlt
    · exact (hd_ne0 heq.symm).elim
    · exact (notMem_emptyM d hgt).elim
  let D_R := sepM D (Def1.mem_const (funsM dim F.R))
  have hD_R_fin : IsFiniteM D_R := isFiniteM_of_subM (fun _ h => ((mem_sepM _).mp h).1) hDfin
  have hd1_pos : (0 : ElemM F) < natToF F hdω + 1 := by
    linarith [natToF_nonneg F hdω, zero_lt_one (α := ElemM F)]
  let δ : ElemM F := ElemM.sqrtM (η / (2 * (natToF F hdω + 1)))
  have hδ2_pos : 0 < η / (2 * (natToF F hdω + 1)) := div_pos hη_pos (by linarith)
  have hδ_sq : δ * δ = η / (2 * (natToF F hdω + 1)) := ElemM.mul_self_sqrtM (le_of_lt hδ2_pos)
  have hδ_pos : 0 < δ := lt_of_le_of_ne (ElemM.sqrtM_nonneg _)
    (fun h0 => ne_of_gt hδ2_pos (by rw [← hδ_sq, ← h0, mul_zero]))
  obtain ⟨q, hqQ, hqR, hq_close⟩ := exists_rat_vec_closeM F hdω hc₀R hδ_pos
  have hqK : IsFuncM q d K := ⟨fun p hp => by
    rcases mem_prodM.mp (hqQ.1 p hp) with ⟨i, hi, y, hy, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hK.ratSetM_sub y hy⟩,
    fun i hi => by rcases hqQ.2 i hi with ⟨y, hy, h1, h2⟩; exact ⟨y, hK.ratSetM_sub y hy, h1, h2⟩⟩
  let c00 : ElemM F := ⟨c₀ ⬝ₘ emptyM N, appM_mem hc₀R h0_in_d⟩
  let lo0 : ElemM F := c00 - δ
  let hi0 : ElemM F := c00 + δ
  have hlo_lt_hi : lo0 < hi0 := by dsimp only [lo0, hi0]; linarith
  let γ : ElemM F → N := fun s => vAddM F dim base (linCombM F dim d (update0M d q s.val) basis)
  have hγR : ∀ s : ElemM F, IsFuncM (γ s) dim F.R := fun s =>
    vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω (update0M_isFunc hqR s.mem) ho.1)
  have hγK : ∀ s : ElemM F, s.val ∈ₘ ratSetM F → γ s ∈ₘ funsM dim K := fun s hsQ =>
    vAdd_linComb_mem_K F hdω hK hbaseK ho hbasisK (update0M_isFunc hqK (hK.ratSetM_sub s.val hsQ))
  have hγL : ∀ s : ElemM F, MemLocusM F dim (γ s) L := fun s => by
    simp only [MemLocusM, L, fstM_opairM, sndM_opairM]
    exact ⟨mem_funsM.mpr (hγR s), ⟨update0M d q s.val, update0M_isFunc hqR s.mem, rfl⟩,
      fun R' hR' => (notMem_emptyM R' hR').elim⟩
  have hγB : ∀ s : ElemM F, lo0 < s → s < hi0 → MemBallM F dim (γ s) B := fun s hlo hhi => by
    refine hBall_close (γ s) (hγR s) ?_
    let us := update0M d q s.val
    have husR := update0M_isFunc hqR s.mem
    have hsub : vSubM F dim (γ s) p₀ = linCombM F dim d (vSubM F d us c₀) basis := by
      have hadd : vAddM F dim (linCombM F dim d c₀ basis) (linCombM F dim d (vSubM F d us c₀)
        basis) =
          linCombM F dim d us basis := by
        rw [linCombM_add_coeffs F hdω hc₀R (vSubM_isFunc F husR hc₀R) ho.1,
            vAddM_comm F hc₀R (vSubM_isFunc F husR hc₀R), vAddM_vSubM F husR hc₀R]
      have h2 := vAddM_assoc F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)
        (linCombM_isFunc_self F hdω (vSubM_isFunc F husR hc₀R) ho.1)
      rw [hadd, ← hp₀_eq] at h2
      change vAddM F dim p₀ (linCombM F dim d (vSubM F d us c₀) basis) = γ s at h2
      rw [← h2]; exact vSubM_vAddM_left F hp₀R (linCombM_isFunc_self F hdω (vSubM_isFunc F husR
        hc₀R) ho.1)
    have heq : sqDistElem F hdim (γ s) p₀ (hγR s) hp₀R = sqDistElem F hdω us c₀ husR hc₀R := by
      apply ElemM.ext; change dotM F dim (vSubM F dim (γ s) p₀) (vSubM F dim (γ s) p₀) = dotM F d
        (vSubM F d us c₀) (vSubM F d us c₀)
      rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
        (vSubM_isFunc F husR hc₀R) (vSubM_isFunc F husR hc₀R) ho)
    have hle : sqDistElem F hdω us c₀ husR hc₀R ≤ natToF F hdω * (δ * δ) :=
      sumM_le_mul_const F hdω (vProdFnM_isFunc F (vSubM_isFunc F husR hc₀R) (vSubM_isFunc F husR
        hc₀R)) (δ * δ) fun i hi' => by
        have hterm : (⟨vProdFnM F d (vSubM F d us c₀) (vSubM F d us c₀) ⬝ₘ i,
            appM_mem (vProdFnM_isFunc F (vSubM_isFunc F husR hc₀R) (vSubM_isFunc F husR hc₀R))
              hi'⟩ : ElemM F) =
            (⟨us ⬝ₘ i, appM_mem husR hi'⟩ - ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩) *
            (⟨us ⬝ₘ i, appM_mem husR hi'⟩ - ⟨c₀ ⬝ₘ i, appM_mem hc₀R hi'⟩) := by
          apply ElemM.ext; change (vProdFnM F d (vSubM F d us c₀) (vSubM F d us c₀) ⬝ₘ i) = _
          rw [vProdFnM_app F (vSubM_isFunc F husR hc₀R) (vSubM_isFunc F husR hc₀R) hi']
          have hs := congrArg ElemM.val (vSubM_app F husR hc₀R hi'); dsimp only at hs; rw [hs]; rfl
        rw [hterm]
        by_cases hi0' : i = emptyM N
        · subst hi0'
          have hu0 : (⟨us ⬝ₘ emptyM N, appM_mem husR hi'⟩ : ElemM F) = s := ElemM.ext
            (update0M_app_zero hqR s.mem h0_in_d)
          rw [hu0]; dsimp only [lo0, hi0, c00] at hlo hhi; nlinarith
        · have hui : (⟨us ⬝ₘ i, appM_mem husR hi'⟩ : ElemM F) = ⟨q ⬝ₘ i, appM_mem hqR hi'⟩ :=
            ElemM.ext (update0M_app_ne hqR s.mem hi' hi0')
          rw [hui]; have hcl := hq_close i hi'; nlinarith [hcl.1, hcl.2]
    rw [heq]
    have hEq2 : (natToF F hdω + 1) * (δ * δ) = η / 2 := by rw [hδ_sq]; field_simp [ne_of_gt hd1_pos]
    have hlt1 : natToF F hdω * (δ * δ) < (natToF F hdω + 1) * (δ * δ) := by
      nlinarith [mul_pos hδ_pos hδ_pos]
    linarith
  have hγ_sq : ∀ s t : ElemM F, sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) = (s - t) *
    (s - t) := fun s t => by
    have hus := update0M_isFunc hqR s.mem; have hut := update0M_isFunc hqR t.mem
    have hsub : vSubM F dim (γ s) (γ t) = linCombM F dim d (vSubM F d (update0M d q s.val)
      (update0M d q t.val)) basis := by
      have hadd : vAddM F dim (linCombM F dim d (update0M d q t.val) basis)
          (linCombM F dim d (vSubM F d (update0M d q s.val) (update0M d q t.val)) basis) =
          linCombM F dim d (update0M d q s.val) basis := by
        rw [linCombM_add_coeffs F hdω hut (vSubM_isFunc F hus hut) ho.1,
            vAddM_comm F hut (vSubM_isFunc F hus hut), vAddM_vSubM F hus hut]
      have h2 := vAddM_assoc F hbaseR (linCombM_isFunc_self F hdω hut ho.1)
        (linCombM_isFunc_self F hdω (vSubM_isFunc F hus hut) ho.1)
      rw [hadd] at h2
      change vAddM F dim (γ t) (linCombM F dim d (vSubM F d (update0M d q s.val) (update0M d q
        t.val)) basis) = γ s at h2
      rw [← h2]; exact vSubM_vAddM_left F (hγR t) (linCombM_isFunc_self F hdω (vSubM_isFunc F hus
        hut) ho.1)
    have heq : sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) =
        sqDistElem F hdω (update0M d q s.val) (update0M d q t.val) hus hut := by
      apply ElemM.ext; change dotM F dim (vSubM F dim (γ s) (γ t)) (vSubM F dim (γ s) (γ t)) = _
      rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
        (vSubM_isFunc F hus hut) (vSubM_isFunc F hus hut) ho)
    rw [heq]; exact sqDistElem_update0 F hdω h0_in_d hqR
  let proj0 := fun p => by
    classical
    exact if p ∈ₘ funsM dim F.R then
      dotM F dim (vSubM F dim p base) (basis ⬝ₘ emptyM N)
    else emptyM N
  have hproj0_def : DefFn1 N proj0 := defFn1_dotSubM F hdim hbaseR (appM_mem ho.1 h0_in_d)
  let Bad := imageM D_R hproj0_def
  have hBad_fin : IsFiniteM Bad := isFiniteM_of_cardLeM (cardLeM_imageM D_R hproj0_def) hD_R_fin
  have hnotD : ∀ s : ElemM F, ¬ (s.val ∈ₘ Bad) → ¬ (γ s ∈ₘ D) := fun s hsnot hγD => by
    have hγDR : γ s ∈ₘ D_R := (mem_sepM _).mpr ⟨hγD, mem_funsM.mpr (hγR s)⟩
    have hproj_eq : proj0 (γ s) = s.val := by
      classical
      dsimp only [proj0]
      rw [ite_eq_left_iff.mpr (fun h => (h (mem_funsM.mpr (hγR s))).elim),
          vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω (update0M_isFunc hqR s.mem) ho.1)]
      have hdot := dotElem_linComb_orthonormal F hdim hdω (update0M_isFunc hqR s.mem) ho h0_in_d
      exact (congrArg ElemM.val hdot).trans (update0M_app_zero hqR s.mem h0_in_d)
    exact hsnot ((mem_imageM hproj0_def).mpr ⟨γ s, hγDR, hproj_eq⟩)
  obtain ⟨s₁, hs₁Q, hlo1, hhi1, hs₁Bad⟩ := exists_rat_Ioo_not_mem_fin F hlo_lt_hi hBad_fin
  obtain ⟨s₂, hs₂Q, hs₁2, hhi2, hs₂Bad⟩ := exists_rat_Ioo_not_mem_fin F hhi1 hBad_fin
  have hmid_lt : s₁ < (s₁ + s₂) / 2 := by linarith
  obtain ⟨s₃, hs₃Q, hs₁3, hs₃mid, hs₃Bad⟩ := exists_rat_Ioo_not_mem_fin F hmid_lt hBad_fin
  have hs₃2 : s₃ < s₂ := by linarith
  have hne12 : γ s₁ ≠ γ s₂ := fun h => by
    have h0 : sqDistElem F hdim (γ s₁) (γ s₂) (hγR s₁) (hγR s₂) = 0 := (sqDistElem_eq_zero_iff F
      hdim (hγR s₁) (hγR s₂)).mpr h
    rw [hγ_sq s₁ s₂] at h0; nlinarith
  have hne13 : γ s₁ ≠ γ s₃ := fun h => by
    have h0 : sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) = 0 := (sqDistElem_eq_zero_iff F
      hdim (hγR s₁) (hγR s₃)).mpr h
    rw [hγ_sq s₁ s₃] at h0; nlinarith
  have hne23 : γ s₂ ≠ γ s₃ := fun h => by
    have h0 : sqDistElem F hdim (γ s₂) (γ s₃) (hγR s₂) (hγR s₃) = 0 := (sqDistElem_eq_zero_iff F
      hdim (hγR s₂) (hγR s₃)).mpr h
    rw [hγ_sq s₂ s₃] at h0; nlinarith
  refine ⟨γ s₁, γ s₂, γ s₃, hγK s₁ hs₁Q, hγK s₂ hs₂Q, hγK s₃ hs₃Q,
    hnotD s₁ hs₁Bad, hnotD s₂ hs₂Bad, hnotD s₃ hs₃Bad,
    hγB s₁ hlo1 hhi1, hγB s₂ (lt_trans hlo1 hs₁2) hhi2, hγB s₃ (lt_trans hlo1 hs₁3) (lt_trans hs₃2
      hhi2),
    hγL s₁, hγL s₂, hγL s₃, hne12, hne13, hne23, ?_, ?_, ?_⟩
  · intro h
    have he : sqDistElem F hdim (γ s₁) (γ s₂) (hγR s₁) (hγR s₂) =
        sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) := ElemM.ext h
    rw [hγ_sq, hγ_sq] at he; nlinarith
  · intro h
    have he : sqDistElem F hdim (γ s₁) (γ s₂) (hγR s₁) (hγR s₂) =
        sqDistElem F hdim (γ s₂) (γ s₃) (hγR s₂) (hγR s₃) := ElemM.ext h
    rw [hγ_sq, hγ_sq] at he; nlinarith
  · intro h
    have he : sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) =
        sqDistElem F hdim (γ s₂) (γ s₃) (hγR s₂) (hγR s₃) := ElemM.ext h
    rw [hγ_sq, hγ_sq] at he; nlinarith

private lemma finite_excluded_stereo_curve_parameters (F : CompleteOrderedFieldM N)
    {dim d k base basis q D : N}
    (hdim : dim ∈ₘ omegaM N) (hdω : d ∈ₘ omegaM N) (hkω : k ∈ₘ omegaM N)
    (hd_eq : d = succOrdM k) (h0_in_d : emptyM N ∈ₘ d) (h0_in_k : emptyM N ∈ₘ k)
    (hbaseR : IsFuncM base dim F.R) (ho : IsOrthonormalM F dim d basis)
    (hqR : IsFuncM q k F.R) (hDfin : IsFiniteM D)
    {r₀ σ : ElemM F} (hr₀_pos : 0 < r₀) (hσ_sq : σ * σ = 1) :
    let uOf : ElemM F → N := fun s => stereoCoeffsM F hkω r₀ σ (update0M k q s.val)
      (update0M_isFunc hqR s.mem)
    let γ : ElemM F → N := fun s => vAddM F dim base (linCombM F dim d (uOf s) basis)
    ∃ Bad : N, IsFiniteM Bad ∧ ∀ s : ElemM F, ¬ (s.val ∈ₘ Bad) → ¬ (γ s ∈ₘ D) := by
  intro uOf γ
  have hk_in_d : k ∈ₘ d := hd_eq ▸ mem_succOrdM.mpr (Or.inl rfl)
  have huR : ∀ s : ElemM F, IsFuncM (uOf s) d F.R := fun s =>
    hd_eq ▸ stereoCoeffsM_isFunc F hkω r₀ σ (update0M_isFunc hqR s.mem)
  have hγR : ∀ s : ElemM F, IsFuncM (γ s) dim F.R := fun s =>
    vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω (huR s) ho.1)
  let D_R := sepM D (Def1.mem_const (funsM dim F.R))
  have hD_R_fin : IsFiniteM D_R := isFiniteM_of_subM (fun _ h => ((mem_sepM _).mp h).1) hDfin
  have hDotSub_def := fun (w : N) (hw : w ∈ₘ funsM dim F.R) => defFn1_dotSubM F hdim hbaseR hw
  -- Forbidden scalars from `D` via explicit left-inverse `invS(p) = u₀(p) / (r₀ + σ * u_k(p))`!
  let proj0 := fun p => by
    classical
    exact if p ∈ₘ funsM dim F.R then
      dotM F dim (vSubM F dim p base) (basis ⬝ₘ emptyM N)
    else emptyM N
  let projk := fun p => by
    classical
    exact if p ∈ₘ funsM dim F.R then
      dotM F dim (vSubM F dim p base) (basis ⬝ₘ k)
    else emptyM N
  have hproj0_def : DefFn1 N proj0 := hDotSub_def (basis ⬝ₘ emptyM N) (appM_mem ho.1 h0_in_d)
  have hprojk_def : DefFn1 N projk := hDotSub_def (basis ⬝ₘ k) (appM_mem ho.1 hk_in_d)
  let invS : N → N := fun p => by
    classical exact if h : p ∈ₘ funsM dim F.R ∧
        (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p))) ≠ F.zero
      then (⟨proj0 p, by
          dsimp only [proj0]; rw [ite_eq_left_iff.mpr (fun h' => (h' h.1).elim)]
          exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp h.1) hbaseR) (mem_funsM.mp
            (appM_mem ho.1 h0_in_d))⟩ /
        ⟨F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p)), by
          have hpk : projk p ∈ₘ F.R := by
            dsimp only [projk]; rw [ite_eq_left_iff.mpr (fun h' => (h' h.1).elim)]
            exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp h.1) hbaseR) (mem_funsM.mp
              (appM_mem ho.1 hk_in_d))
          exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨r₀.mem, appM_mem F.mul_fn
            (opairM_mem_prodM.mpr ⟨σ.mem, hpk⟩)⟩)⟩ : ElemM F).val
      else emptyM N
  have hinvS_def : DefFn1 N invS := by
    -- `s = u₀ / den ↔ s ∈ F.R ∧ s * den = u₀`!
    have hPos : Def2 N (fun p s => p ∈ₘ funsM dim F.R ∧
        (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p))) ≠ F.zero ∧
        s ∈ₘ F.R ∧ (F.mul ⬝ₘ opairM s (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val
          (projk p)))) = proj0 p) := by
      have h6 : Definable N (k := 6) (fun zs =>
          zs 0 ∈ₘ funsM dim F.R ∧ proj0 (zs 0) = zs 2 ∧ projk (zs 0) = zs 3 ∧
          (F.mul ⬝ₘ opairM σ.val (zs 3)) = zs 4 ∧ (F.add ⬝ₘ opairM r₀.val (zs 4)) = zs 5 ∧
          zs 5 ≠ F.zero ∧ zs 1 ∈ₘ F.R ∧ (F.mul ⬝ₘ opairM (zs 1) (zs 5)) = zs 2) :=
        (Definable.reindex (g := (![0] : Fin 1 → Fin 6)) (Def1.mem_const (funsM dim F.R))).and
          ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 6)) hproj0_def).and
            ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 6)) hprojk_def).and
              ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 6)) (DefFn2.fix_left
                (ElemM.defFn2_mulF F) σ.val)).and
                ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) (DefFn2.fix_left
                  (ElemM.defFn2_addF F) r₀.val)).and
                  ((Definable.reindex (g := (![5] : Fin 1 → Fin 6)) (Def1.eq_const
                    F.zero).not).and
                    ((Definable.reindex (g := (![1] : Fin 1 → Fin 6)) (Def1.mem_const F.R)).and
                      (Definable.reindex (g := (![1, 5, 2] : Fin 3 → Fin 6)) (ElemM.defFn2_mulF
                        F))))))))
      exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex h6)))).iff_of_equiv
        fun xs => by
        constructor
        · rintro ⟨u0, uk, suk, den, h1, h2, h3, h4, h5, h6, h7, h8⟩
          change proj0 (xs 0) = u0 at h2; change projk (xs 0) = uk at h3
          change (F.mul ⬝ₘ opairM σ.val uk) = suk at h4; change (F.add ⬝ₘ opairM r₀.val suk) =
            den at h5
          subst h2; subst h3; subst h4; subst h5; exact ⟨h1, h6, h7, h8⟩
        · rintro ⟨h1, h6, h7, h8⟩; exact ⟨_, _, _, _, h1, rfl, rfl, rfl, rfl, h6, h7, h8⟩
    have hCond : Def1 N (fun p => p ∈ₘ funsM dim F.R ∧
        (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p))) ≠ F.zero) := by
      have hDenFn : DefFn1 N (fun p => F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val
        (projk p))) :=
        (hprojk_def.comp (DefFn2.fix_left (ElemM.defFn2_mulF F) σ.val)).comp (DefFn2.fix_left
          (ElemM.defFn2_addF F) r₀.val)
      exact (Def1.mem_const (funsM dim F.R)).and ((Def1.eq_const F.zero).not.comp_fn hDenFn)
    have hNeg : Def2 N (fun p s => (¬ (p ∈ₘ funsM dim F.R ∧
        (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p))) ≠ F.zero)) ∧ s = emptyM N) :=
      (Def2.of_def1_left hCond.not).and (Def2.of_def1_right (Def1.eq_const (emptyM N)))
    refine (hPos.or hNeg).iff_of_equiv fun p s => by
      classical
      dsimp only [invS]
      by_cases h : p ∈ₘ funsM dim F.R ∧ (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val
        (projk p))) ≠ F.zero
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        let u0El : ElemM F := ⟨proj0 p, by
          dsimp only [proj0]
          rw [ite_eq_left_iff.mpr (fun hnot => (hnot h.1).elim)]
          exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp h.1) hbaseR)
            (mem_funsM.mp (appM_mem ho.1 h0_in_d))⟩
        let denEl : ElemM F := ⟨F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk p)), by
          have hpk : projk p ∈ₘ F.R := by
            dsimp only [projk]
            rw [ite_eq_left_iff.mpr (fun hnot => (hnot h.1).elim)]
            exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp h.1) hbaseR)
              (mem_funsM.mp (appM_mem ho.1 hk_in_d))
          exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨r₀.mem, appM_mem F.mul_fn
            (opairM_mem_prodM.mpr ⟨σ.mem, hpk⟩)⟩)⟩
        have hden_ne : denEl ≠ 0 := fun h0 => h.2 (congrArg ElemM.val h0)
        constructor
        · rintro (⟨_, _, hsR, hmul⟩ | ⟨hnot, _⟩)
          · have heq : (⟨s, hsR⟩ : ElemM F) * denEl = u0El := ElemM.ext hmul
            have hdiv : u0El / denEl = ⟨s, hsR⟩ := (div_eq_iff hden_ne).mpr heq.symm
            exact congrArg ElemM.val hdiv
          · exact (hnot h).elim
        · rintro rfl
          exact Or.inl ⟨h.1, h.2, (u0El / denEl).mem, congrArg ElemM.val (div_mul_cancel₀ u0El
            hden_ne)⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        constructor
        · rintro (⟨h1, h2, _, _⟩ | ⟨_, hs⟩)
          · exact (h ⟨h1, h2⟩).elim
          · exact hs.symm
        · intro hs; exact Or.inr ⟨h, hs.symm⟩
  let Bad := imageM D_R hinvS_def
  have hBad_fin : IsFiniteM Bad := isFiniteM_of_cardLeM (cardLeM_imageM D_R hinvS_def) hD_R_fin
  have hnotD : ∀ s : ElemM F, ¬ (s.val ∈ₘ Bad) → ¬ (γ s ∈ₘ D) := fun s hsnot hγD => by
    have hγDR : γ s ∈ₘ D_R := (mem_sepM _).mpr ⟨hγD, mem_funsM.mpr (hγR s)⟩
    let S := dotElem F hkω (update0M k q s.val) (update0M k q s.val) (update0M_isFunc hqR s.mem)
      (update0M_isFunc hqR s.mem)
    have h1S_ne : 1 + S ≠ 0 := ne_of_gt (by
      linarith [dotElem_self_nonneg F hkω (update0M_isFunc hqR s.mem), zero_lt_one (α := ElemM F)])
    have hu0_eq : proj0 (γ s) = (2 * r₀ * s * (1 + S)⁻¹).val := by
      classical
      dsimp only [proj0]; rw [ite_eq_left_iff.mpr (fun h' => (h' (mem_funsM.mpr (hγR s))).elim),
        vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω (huR s) ho.1)]
      have hdot := dotElem_linComb_orthonormal F hdim hdω (huR s) ho h0_in_d
      have h1 : (uOf s ⬝ₘ emptyM N) = (2 * r₀ * s * (1 + S)⁻¹).val := by
        dsimp only [uOf, stereoCoeffsM]
        rw [snocVecM_app_lt hkω (vScaleM_isFunc F (ElemM.mem _) (update0M_isFunc hqR s.mem))
          (ElemM.mem _) h0_in_k,
            vScaleM_app F (ElemM.mem _) (update0M_isFunc hqR s.mem) h0_in_k,
            update0M_app_zero hqR s.mem h0_in_k]
        exact congrArg ElemM.val (show 2 * r₀ * (1 + S)⁻¹ * s = 2 * r₀ * s * (1 + S)⁻¹ by ring)
      exact (congrArg ElemM.val hdot).trans h1
    have huk_eq : projk (γ s) = (σ * r₀ * (1 - S) * (1 + S)⁻¹).val := by
      classical
      dsimp only [projk]; rw [ite_eq_left_iff.mpr (fun h' => (h' (mem_funsM.mpr (hγR s))).elim),
        vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω (huR s) ho.1)]
      have hdot := dotElem_linComb_orthonormal F hdim hdω (huR s) ho hk_in_d
      have h1 : (uOf s ⬝ₘ k) = (σ * r₀ * (1 - S) * (1 + S)⁻¹).val := by
        dsimp only [uOf, stereoCoeffsM]
        rw [snocVecM_app_last hkω (vScaleM_isFunc F (ElemM.mem _) (update0M_isFunc hqR s.mem))
          (ElemM.mem _)]
      exact (congrArg ElemM.val hdot).trans h1
    have hden_el : r₀ + σ * (σ * r₀ * (1 - S) * (1 + S)⁻¹) = 2 * r₀ * (1 + S)⁻¹ := by
      have h1 : σ * (σ * r₀ * (1 - S) * (1 + S)⁻¹) = (σ * σ) * (r₀ * (1 - S) * (1 + S)⁻¹) :=
        by ring
      rw [h1, hσ_sq, one_mul]; field_simp [h1S_ne]; ring
    have hden_ne0 : (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk (γ s)))) ≠ F.zero := by
      rw [huk_eq]
      change (r₀ + σ * (σ * r₀ * (1 - S) * (1 + S)⁻¹)).val ≠ F.zero
      rw [hden_el]
      exact fun h0 => mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hr₀_pos)) (inv_ne_zero
        h1S_ne) (ElemM.ext h0)
    have hinv_eq : invS (γ s) = s.val := by
      classical
      dsimp only [invS]
      have hcond : γ s ∈ₘ funsM dim F.R ∧ (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk
        (γ s)))) ≠ F.zero :=
        ⟨mem_funsM.mpr (hγR s), hden_ne0⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      apply congrArg ElemM.val
      have hnum : (⟨proj0 (γ s), by
          dsimp only [proj0]; rw [ite_eq_left_iff.mpr (fun h' => (h' hcond.1).elim)]
          exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp hcond.1) hbaseR) (mem_funsM.mp
            (appM_mem ho.1 h0_in_d))⟩ : ElemM F) =
          2 * r₀ * s * (1 + S)⁻¹ := ElemM.ext hu0_eq
      have hden : (⟨F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk (γ s))), by
          have hpk : projk (γ s) ∈ₘ F.R := by
            dsimp only [projk]; rw [ite_eq_left_iff.mpr (fun h' => (h' hcond.1).elim)]
            exact dotM_mem F hdim (vSubM_isFunc F (mem_funsM.mp hcond.1) hbaseR) (mem_funsM.mp
              (appM_mem ho.1 hk_in_d))
          exact appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨r₀.mem, appM_mem F.mul_fn
            (opairM_mem_prodM.mpr ⟨σ.mem, hpk⟩)⟩)⟩ : ElemM F) =
          2 * r₀ * (1 + S)⁻¹ := by
        apply ElemM.ext; change (F.add ⬝ₘ opairM r₀.val (F.mul ⬝ₘ opairM σ.val (projk (γ s)))) =
          (2 * r₀ * (1 + S)⁻¹).val
        rw [huk_eq]; exact congrArg ElemM.val hden_el
      rw [hnum, hden]
      have hnz : 2 * r₀ * (1 + S)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
        (ne_of_gt hr₀_pos)) (inv_ne_zero h1S_ne)
      field_simp [hnz, h1S_ne, ne_of_gt hr₀_pos]
    exact hsnot ((mem_imageM hinvS_def).mpr ⟨γ s, hγDR, hinv_eq⟩)
  exact ⟨Bad, hBad_fin, hnotD⟩

private lemma exists_non_isosceles_on_stereo_curve (F : CompleteOrderedFieldM N)
    {dim K L B D Bad : N} (hdim : dim ∈ₘ omegaM N)
    (γ : ElemM F → N) (hγR : ∀ s : ElemM F, IsFuncM (γ s) dim F.R)
    (hγK : ∀ s : ElemM F, s.val ∈ₘ ratSetM F → γ s ∈ₘ funsM dim K)
    (hγL : ∀ s : ElemM F, MemLocusM F dim (γ s) L)
    {lo0 hi0 : ElemM F} (hlo_lt_hi : lo0 < hi0)
    (hγB : ∀ s : ElemM F, lo0 < s → s < hi0 → MemBallM F dim (γ s) B)
    (hBad_fin : IsFiniteM Bad) (hnotD : ∀ s : ElemM F, ¬ (s.val ∈ₘ Bad) → ¬ (γ s ∈ₘ D))
    {C_el R0_el : ElemM F} (hC_nn : 0 ≤ C_el) (hR0_pos : 0 < R0_el)
    (hγ_sq : ∀ s t : ElemM F, sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) =
      4 * R0_el * ((s - t) * (s - t)) * ((1 + (C_el + s * s)) * (1 + (C_el + t * t)))⁻¹) :
    ∃ p₁ p₂ p₃ : N,
      p₁ ∈ₘ funsM dim K ∧ p₂ ∈ₘ funsM dim K ∧ p₃ ∈ₘ funsM dim K ∧
      ¬ (p₁ ∈ₘ D) ∧ ¬ (p₂ ∈ₘ D) ∧ ¬ (p₃ ∈ₘ D) ∧
      MemBallM F dim p₁ B ∧ MemBallM F dim p₂ B ∧ MemBallM F dim p₃ B ∧
      MemLocusM F dim p₁ L ∧ MemLocusM F dim p₂ L ∧ MemLocusM F dim p₃ L ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₁ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₂ p₃ ∧
      sqDistM F dim p₁ p₃ ≠ sqDistM F dim p₂ p₃ := by
  obtain ⟨s₁, hs₁Q, hlo1, hhi1, hs₁Bad⟩ := exists_rat_Ioo_not_mem_fin F hlo_lt_hi hBad_fin
  obtain ⟨s₂, hs₂Q, hs₁2, hhi2, hs₂Bad⟩ := exists_rat_Ioo_not_mem_fin F hhi1 hBad_fin
  let d₁₂ : ElemM F := sqDistElem F hdim (γ s₁) (γ s₂) (hγR s₁) (hγR s₂)
  have hd₁₂_pos : 0 < d₁₂ := by
    dsimp only [d₁₂]; rw [hγ_sq s₁ s₂]
    have h1 : 0 < (s₁ - s₂) * (s₁ - s₂) := by nlinarith
    have h2 : 0 < (1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)) := by nlinarith
    exact mul_pos (mul_pos (by linarith) h1) (inv_pos.mpr h2)
  -- At most one `s ≠ s₁` solves `sqDist (γ s) (γ s₂) = d₁₂`!
  let A_c : ElemM F := (1 + C_el + s₁ * s₁) - (s₁ - s₂) * (s₁ - s₂)
  let B_c : ElemM F := 2 * s₂ * (1 + C_el + s₁ * s₁) - A_c * s₁
  let sStar : ElemM F := if A_c = 0 then s₁ else B_c / A_c
  let Bad' := insertM sStar.val Bad
  have hBad'_fin : IsFiniteM Bad' := isFiniteM_insert hBad_fin
  -- Pick `δ' > 0` with `s₁ + δ' < s₂` and `4 * R0_el * (δ')² < d₁₂ / 4`!
  have h32R_pos : (0 : ElemM F) < 32 * R0_el := mul_pos (by norm_num) hR0_pos
  have hd32_pos : 0 < d₁₂ / (32 * R0_el) := div_pos hd₁₂_pos h32R_pos
  let δ' : ElemM F := min ((s₂ - s₁) / 2) (ElemM.sqrtM (d₁₂ / (32 * R0_el)))
  have hδ'1_pos : 0 < (s₂ - s₁) / 2 := by linarith
  have hδ'2_sq : ElemM.sqrtM (d₁₂ / (32 * R0_el)) * ElemM.sqrtM (d₁₂ / (32 * R0_el)) = d₁₂ /
    (32 * R0_el) :=
    ElemM.mul_self_sqrtM (le_of_lt hd32_pos)
  have hδ'2_pos : 0 < ElemM.sqrtM (d₁₂ / (32 * R0_el)) :=
    lt_of_le_of_ne (ElemM.sqrtM_nonneg _) fun h0 => ne_of_gt hd32_pos (by rw [← hδ'2_sq, ← h0,
      mul_zero])
  have hδ'_pos : 0 < δ' := lt_min hδ'1_pos hδ'2_pos
  obtain ⟨s₃, hs₃Q, hs₁3, hs₃hi, hs₃Bad'⟩ := exists_rat_Ioo_not_mem_fin F (show s₁ < s₁
    + δ' by linarith) hBad'_fin
  have hs₃Bad : ¬ (s₃.val ∈ₘ Bad) := fun h => hs₃Bad' (mem_insertM.mpr (Or.inr h))
  have hs₃_ne_star : s₃ ≠ sStar := fun h => hs₃Bad' (mem_insertM.mpr (Or.inl (congrArg ElemM.val
    h)))
  have hs₃_lt_s₂ : s₃ < s₂ := by
    have hδ'_le : δ' ≤ (s₂ - s₁) / 2 := min_le_left _ _
    linarith
  have h13_lt : sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) < d₁₂ / 4 := by
    rw [hγ_sq s₁ s₃]
    have hden_ge : (1 : ElemM F) ≤ (1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₃ * s₃)) := by
      have h1 : (1 : ElemM F) ≤ 1 + (C_el + s₁ * s₁) := by linarith [hC_nn, mul_self_nonneg s₁]
      have h3 : (1 : ElemM F) ≤ 1 + (C_el + s₃ * s₃) := by linarith [hC_nn, mul_self_nonneg s₃]
      exact one_le_mul_of_one_le_of_one_le h1 h3
    have hinv_le : ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₃ * s₃)))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (lt_of_lt_of_le zero_lt_one hden_ge)]; exact hden_ge
    have h4R_pos : (0 : ElemM F) < 4 * R0_el := mul_pos (by norm_num) hR0_pos
    have hstep1 : 4 * R0_el * ((s₁ - s₃) * (s₁ - s₃)) * ((1 + (C_el + s₁ * s₁)) * (1 + (C_el
      + s₃ * s₃)))⁻¹ ≤
        4 * R0_el * ((s₁ - s₃) * (s₁ - s₃)) := by
      calc _ ≤ 4 * R0_el * ((s₁ - s₃) * (s₁ - s₃)) * 1 :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (le_of_lt h4R_pos) (mul_self_nonneg _))
        _ = 4 * R0_el * ((s₁ - s₃) * (s₁ - s₃)) := mul_one _
    have hδ'_le : δ' ≤ ElemM.sqrtM (d₁₂ / (32 * R0_el)) := min_le_right _ _
    have hdiff_lt : (s₁ - s₃) * (s₁ - s₃) < δ' * δ' := by
      have h1 : 0 < s₃ - s₁ := sub_pos.mpr hs₁3
      have h2 : s₃ - s₁ < δ' := by linarith
      have h3 : (s₁ - s₃) * (s₁ - s₃) = (s₃ - s₁) * (s₃ - s₁) := by ring
      rw [h3]
      exact mul_lt_mul'' h2 h2 (le_of_lt h1) (le_of_lt h1)
    have hδ'sq_le : δ' * δ' ≤ d₁₂ / (32 * R0_el) := by
      rw [← hδ'2_sq]
      exact mul_le_mul hδ'_le hδ'_le (le_of_lt hδ'_pos) (le_of_lt hδ'2_pos)
    have h4le : 4 * R0_el * (d₁₂ / (32 * R0_el)) = d₁₂ / 8 := by
      field_simp [ne_of_gt hR0_pos]
      ring
    have hstep2 : 4 * R0_el * ((s₁ - s₃) * (s₁ - s₃)) < d₁₂ / 8 := by
      calc 4 * R0_el * ((s₁ - s₃) * (s₁ - s₃))
          < 4 * R0_el * (δ' * δ') := mul_lt_mul_of_pos_left hdiff_lt h4R_pos
        _ ≤ 4 * R0_el * (d₁₂ / (32 * R0_el)) := mul_le_mul_of_nonneg_left hδ'sq_le
          (le_of_lt h4R_pos)
        _ = d₁₂ / 8 := h4le
    linarith
  have hpos1C : ∀ s : ElemM F, (0 : ElemM F) < 1 + (C_el + s * s) := fun s =>
    add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg hC_nn (mul_self_nonneg s))
  have h4R_pos' : (0 : ElemM F) < 4 * R0_el := mul_pos (by norm_num) hR0_pos
  have hne_dist : ∀ s t : ElemM F, s ≠ t → γ s ≠ γ t := fun s t hst h => by
    have h0 : sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) = 0 := (sqDistElem_eq_zero_iff F
      hdim (hγR s) (hγR t)).mpr h
    rw [hγ_sq s t] at h0
    have hpos : 0 < 4 * R0_el * ((s - t) * (s - t)) * ((1 + (C_el + s * s)) * (1 + (C_el
      + t * t)))⁻¹ :=
      mul_pos (mul_pos h4R_pos' (mul_self_pos.mpr (sub_ne_zero.mpr hst))) (inv_pos.mpr (mul_pos
        (hpos1C s) (hpos1C t)))
    exact ne_of_gt hpos h0
  refine ⟨γ s₁, γ s₂, γ s₃, hγK s₁ hs₁Q, hγK s₂ hs₂Q, hγK s₃ hs₃Q,
    hnotD s₁ hs₁Bad, hnotD s₂ hs₂Bad, hnotD s₃ hs₃Bad,
    hγB s₁ hlo1 hhi1, hγB s₂ (lt_trans hlo1 hs₁2) hhi2, hγB s₃ (lt_trans hlo1 hs₁3)
      (lt_trans hs₃_lt_s₂ hhi2),
    hγL s₁, hγL s₂, hγL s₃, hne_dist s₁ s₂ (ne_of_lt hs₁2), hne_dist s₁ s₃ (ne_of_lt hs₁3),
    hne_dist s₂ s₃ (ne_of_gt hs₃_lt_s₂), ?_, ?_, ?_⟩
  · intro h
    have he : d₁₂ = sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) := ElemM.ext h
    linarith
  · -- `sqDist p₁ p₂ ≠ sqDist p₂ p₃` since `s₃ ≠ s₁` and `s₃ ≠ sStar`!
    intro h
    have he : sqDistElem F hdim (γ s₁) (γ s₂) (hγR s₁) (hγR s₂) = sqDistElem F hdim (γ s₂)
      (γ s₃) (hγR s₂) (hγR s₃) := ElemM.ext h
    rw [hγ_sq s₁ s₂, hγ_sq s₂ s₃] at he
    have hd1 : 1 + (C_el + s₁ * s₁) ≠ 0 := ne_of_gt (hpos1C s₁)
    have hd2 : 1 + (C_el + s₂ * s₂) ≠ 0 := ne_of_gt (hpos1C s₂)
    have hd3 : 1 + (C_el + s₃ * s₃) ≠ 0 := ne_of_gt (hpos1C s₃)
    have h4ne : 4 * R0_el ≠ 0 := ne_of_gt h4R_pos'
    have hcross : (s₃ - s₂) * (s₃ - s₂) * (1 + C_el + s₁ * s₁) = (s₁ - s₂) * (s₁ - s₂) * (1
      + C_el + s₃ * s₃) := by
      have h1 : (s₁ - s₂) * (s₁ - s₂) * ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)))⁻¹ =
          (s₂ - s₃) * (s₂ - s₃) * ((1 + (C_el + s₂ * s₂)) * (1 + (C_el + s₃ * s₃)))⁻¹ := by
        have hmul := congrArg (fun z => (4 * R0_el)⁻¹ * z) he
        have hl : (4 * R0_el)⁻¹ * (4 * R0_el * ((s₁ - s₂) * (s₁ - s₂)) * ((1 + (C_el
          + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)))⁻¹) =
            (s₁ - s₂) * (s₁ - s₂) * ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)))⁻¹ :=
              by field_simp [h4ne]
        have hr : (4 * R0_el)⁻¹ * (4 * R0_el * ((s₂ - s₃) * (s₂ - s₃)) * ((1 + (C_el
          + s₂ * s₂)) * (1 + (C_el + s₃ * s₃)))⁻¹) =
            (s₂ - s₃) * (s₂ - s₃) * ((1 + (C_el + s₂ * s₂)) * (1 + (C_el + s₃ * s₃)))⁻¹ :=
              by field_simp [h4ne]
        rw [hl, hr] at hmul; exact hmul
      have h2 := congrArg (fun z => z * ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)) * (1 +
        (C_el + s₃ * s₃)))) h1
      have hl : (s₁ - s₂) * (s₁ - s₂) * ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)))⁻¹ *
          ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)) * (1 + (C_el + s₃ * s₃))) =
          (s₁ - s₂) * (s₁ - s₂) * (1 + C_el + s₃ * s₃) := by field_simp [hd1, hd2]; ring
      have hr : (s₂ - s₃) * (s₂ - s₃) * ((1 + (C_el + s₂ * s₂)) * (1 + (C_el + s₃ * s₃)))⁻¹ *
          ((1 + (C_el + s₁ * s₁)) * (1 + (C_el + s₂ * s₂)) * (1 + (C_el + s₃ * s₃))) =
          (s₃ - s₂) * (s₃ - s₂) * (1 + C_el + s₁ * s₁) := by field_simp [hd2, hd3]; ring
      rw [hl, hr] at h2; exact h2.symm
    have hfac : (s₃ - s₁) * (A_c * s₃ - B_c) = 0 := by
      dsimp only [A_c, B_c]; linear_combination hcross
    have hlin : A_c * s₃ = B_c := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (sub_ne_zero.mpr (ne_of_gt hs₁3)))
    by_cases hA0 : A_c = 0
    · rw [hA0, zero_mul] at hlin
      have hB0 : 2 * s₂ * (1 + C_el + s₁ * s₁) = 0 := by
        dsimp only [B_c] at hlin
        rw [hA0, zero_mul, sub_zero] at hlin
        exact hlin.symm
      have hs₂0 : s₂ = 0 := by
        have hpos : 0 < 2 * (1 + C_el + s₁ * s₁) := mul_pos two_pos (by
          have := hpos1C s₁
          linarith)
        have : s₂ * (2 * (1 + C_el + s₁ * s₁)) = 0 := by linear_combination hB0
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hpos)
      dsimp only [A_c] at hA0; rw [hs₂0] at hA0
      have h1C : (0 : ElemM F) < 1 + C_el := add_pos_of_pos_of_nonneg zero_lt_one hC_nn
      have : 1 + C_el = 0 := by linear_combination hA0
      exact ne_of_gt h1C this
    · have hs3_eq : s₃ = sStar := by
        dsimp only [sStar]; rw [ite_eq_right_iff.mpr (fun h => (hA0 h).elim)]
        exact ((eq_div_iff hA0).mpr (by rw [mul_comm]; exact hlin))
      exact hs₃_ne_star hs3_eq
  · -- `sqDist p₁ p₃ ≠ sqDist p₂ p₃` by `sqDistElem_le_two_sum`!
    intro h
    have he : sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) = sqDistElem F hdim (γ s₂)
      (γ s₃) (hγR s₂) (hγR s₃) := ElemM.ext h
    have htri := sqDistElem_le_two_sum F hdim (hγR s₁) (hγR s₂) (hγR s₃)
    change d₁₂ ≤ 2 * (sqDistElem F hdim (γ s₁) (γ s₃) (hγR s₁) (hγR s₃) + sqDistElem F hdim
      (γ s₂) (γ s₃) (hγR s₂) (hγR s₃)) at htri
    linarith only [htri, h13_lt, he]

/-- **Existence of Non-Isosceles Triple in `B ∩ L ∩ K^dim \ D` (`exists_non_isosceles_tripleM`)**:
Given any Euclidean subfield `K`, `K`-locus `L`, rational ball `B` meeting `L`, and finite set
`D`, there exist three pairwise distinct points `p₁, p₂, p₃ ∈ (B ∩ L ∩ K^dim) \ D` whose three
pairwise squared distances are all distinct! -/
theorem exists_non_isosceles_tripleM (F : CompleteOrderedFieldM N) {dim K L B D : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hL : IsLocusM F dim K L) (hB : B ∈ₘ RatBallSetM F dim)
    (hMeet : ∃ p₀ : N, MemBallM F dim p₀ B ∧ MemLocusM F dim p₀ L) (hDfin : IsFiniteM D) :
    ∃ p₁ p₂ p₃ : N,
      p₁ ∈ₘ funsM dim K ∧ p₂ ∈ₘ funsM dim K ∧ p₃ ∈ₘ funsM dim K ∧
      ¬ (p₁ ∈ₘ D) ∧ ¬ (p₂ ∈ₘ D) ∧ ¬ (p₃ ∈ₘ D) ∧
      MemBallM F dim p₁ B ∧ MemBallM F dim p₂ B ∧ MemBallM F dim p₃ B ∧
      MemLocusM F dim p₁ L ∧ MemLocusM F dim p₂ L ∧ MemLocusM F dim p₃ L ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₁ p₃ ∧
      sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₂ p₃ ∧
      sqDistM F dim p₁ p₃ ≠ sqDistM F dim p₂ p₃ := by
  rcases hL with ⟨d, base, basis, radOpt, rfl, hd1, hd_ne0, hbaseK, ho, hbasisK, hrad⟩
  have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
  have hbaseR := funsM_sub_R hK.1 hbaseK
  rcases hMeet with ⟨p₀, hp₀B, hp₀L⟩
  have hp₀R := mem_funsM.mp hp₀L.1
  rcases hp₀L.2.1 with ⟨c₀, hc₀R, hp₀_eq⟩
  simp only [fstM_opairM, sndM_opairM] at hc₀R hp₀_eq
  rcases hrad with rfl | ⟨R0, rfl, hR0K, hR0_nn, hR0_ne0, h1_in_d⟩
  · exact exists_non_isosceles_triple_flatM F hdim hdω hd_ne0 hK hbaseK ho hbasisK hB hp₀R hp₀B
      hc₀R hp₀_eq hDfin
  · -- **Sphere case**: vary coordinate `0` of a rational `q` near `t₀` under `stereoCoeffsM`!
    obtain ⟨η, hη_pos, hBall_close⟩ := ball_of_closeM F hdim hB hp₀R hp₀B
    have h0_in_d : emptyM N ∈ₘ d := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
        omegaM_isOrdinal hdω) with hlt | heq | hgt
      · exact hlt
      · exact (hd_ne0 heq.symm).elim
      · exact (notMem_emptyM d hgt).elim
    have hvAddK : ∀ u : N, IsFuncM u d K → vAddM F dim base (linCombM F dim d u basis) ∈ₘ funsM
      dim K :=
      fun u huK => vAdd_linComb_mem_K F hdω hK hbaseK ho hbasisK huK
    obtain ⟨k, hkω, hd_eq⟩ := exists_pred_omegaM hdω hd_ne0
    have hk_ne0 : k ≠ emptyM N := by
      intro hk0; rw [hk0] at hd_eq; rw [hd_eq] at h1_in_d; exact mem_irreflM _ h1_in_d
    have h0_in_k : emptyM N ∈ₘ k := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
        omegaM_isOrdinal hkω) with hlt | heq | hgt
      · exact hlt
      · exact (hk_ne0 heq.symm).elim
      · exact (notMem_emptyM k hgt).elim
    let R0_el : ElemM F := ⟨R0, hK.1 R0 hR0K⟩
    have hR0_pos : 0 < R0_el := lt_of_le_of_ne hR0_nn (fun h => hR0_ne0 (congrArg ElemM.val h).symm)
    let r₀ : ElemM F := ElemM.sqrtM R0_el
    have hr₀_sq : r₀ * r₀ = R0_el := ElemM.mul_self_sqrtM (le_of_lt hR0_pos)
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne (ElemM.sqrtM_nonneg R0_el)
      (fun h0 => ne_of_gt hR0_pos (by rw [← hr₀_sq, ← h0, mul_zero]))
    have hr₀K : r₀.val ∈ₘ K := hK.sqrtM_mem (a := R0_el) hR0K (le_of_lt hR0_pos)
    have hc₀_sq : dotElem F (mem_omegaM_succ hkω) c₀ c₀ (hd_eq ▸ hc₀R) (hd_eq ▸ hc₀R) = r₀ * r₀ :=
      by
      have hp₀_sq0 : sqDistM F dim p₀ base = R0 := by
        have h := hp₀L.2.2 R0 (by simp [mem_singM]); simp only [fstM_opairM, sndM_opairM] at h;
          exact h
      have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)
      rw [← hp₀_eq] at hsub
      apply ElemM.ext
      have h1 : dotM F dim (linCombM F dim d c₀ basis) (linCombM F dim d c₀ basis) =
        dotM F d c₀ c₀ :=
        congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω hc₀R hc₀R ho)
      change dotM F (succOrdM k) c₀ c₀ = (r₀ * r₀).val
      rw [← hd_eq, ← h1, ← hsub, hr₀_sq]; exact hp₀_sq0
    obtain ⟨σ, t₀, ht₀R, hσ_sq, hσ_K, hstereo_t₀⟩ := stereo_inverseM F hkω hK hr₀_pos
      (hd_eq ▸ hc₀R) hc₀_sq
    let denom : ElemM F := (4 * R0_el) * (natToF F hkω + 1)
    have hdenom_pos : 0 < denom := by
      have h2 : (0 : ElemM F) < natToF F hkω + 1 := by
        linarith [natToF_nonneg F hkω, zero_lt_one (α := ElemM F)]
      exact mul_pos (by linarith) h2
    let δ : ElemM F := ElemM.sqrtM (η / (2 * denom))
    have hδ2_pos : 0 < η / (2 * denom) := div_pos hη_pos (by linarith)
    have hδ_sq : δ * δ = η / (2 * denom) := ElemM.mul_self_sqrtM (le_of_lt hδ2_pos)
    have hδ_pos : 0 < δ := lt_of_le_of_ne (ElemM.sqrtM_nonneg _)
      (fun h0 => ne_of_gt hδ2_pos (by rw [← hδ_sq, ← h0, mul_zero]))
    obtain ⟨q, hqQ, hqR, hq_close⟩ := exists_rat_vec_closeM F hkω ht₀R hδ_pos
    have hqK : IsFuncM q k K := ⟨fun p hp => by
      rcases mem_prodM.mp (hqQ.1 p hp) with ⟨i, hi, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, hK.ratSetM_sub y hy⟩,
      fun i hi => by rcases hqQ.2 i hi with ⟨y, hy, h1, h2⟩; exact ⟨y, hK.ratSetM_sub y hy, h1, h2⟩⟩
    let t00 : ElemM F := ⟨t₀ ⬝ₘ emptyM N, appM_mem ht₀R h0_in_k⟩
    let lo0 : ElemM F := t00 - δ
    let hi0 : ElemM F := t00 + δ
    have hlo_lt_hi : lo0 < hi0 := by dsimp only [lo0, hi0]; linarith
    let uOf : ElemM F → N := fun s => stereoCoeffsM F hkω r₀ σ (update0M k q s.val)
      (update0M_isFunc hqR s.mem)
    have huR : ∀ s : ElemM F, IsFuncM (uOf s) d F.R := fun s => hd_eq ▸ stereoCoeffsM_isFunc F hkω
      r₀ σ (update0M_isFunc hqR s.mem)
    let γ : ElemM F → N := fun s => vAddM F dim base (linCombM F dim d (uOf s) basis)
    have hγR : ∀ s : ElemM F, IsFuncM (γ s) dim F.R := fun s =>
      vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω (huR s) ho.1)
    have hγK : ∀ s : ElemM F, s.val ∈ₘ ratSetM F → γ s ∈ₘ funsM dim K := fun s hsQ =>
      hvAddK (uOf s) (hd_eq ▸ stereoCoeffsM_mem_K F hkω hK hr₀K hσ_K (update0M_isFunc hqK
        (hK.ratSetM_sub s.val hsQ)) (update0M_isFunc hqR s.mem))
    have hγL : ∀ s : ElemM F, MemLocusM F dim (γ s) (opairM d (opairM base (opairM basis
      (singM R0)))) := fun s => by
      simp only [MemLocusM, fstM_opairM, sndM_opairM]
      refine ⟨mem_funsM.mpr (hγR s), ⟨uOf s, huR s, rfl⟩, fun R' hR' => ?_⟩
      rw [mem_singM.mp hR']
      have hsub := vSubM_vAddM_left F hbaseR (linCombM_isFunc_self F hdω (huR s) ho.1)
      have h1 := dotElem_linComb_linComb_orthonormal F hdim hdω (huR s) (huR s) ho
      have h2 := stereoCoeffsM_dot_self F hkω (r₀ := r₀) hσ_sq (update0M_isFunc hqR s.mem)
      change dotM F dim (vSubM F dim (γ s) base) (vSubM F dim (γ s) base) = R0
      rw [hsub]
      have h3 : dotM F d (uOf s) (uOf s) = R0 := by
        rw [hd_eq]; exact (congrArg ElemM.val h2).trans (congrArg ElemM.val hr₀_sq)
      exact (congrArg ElemM.val h1).trans h3
    have hγB : ∀ s : ElemM F, lo0 < s → s < hi0 → MemBallM F dim (γ s) B := fun s hlo hhi => by
      let ts := update0M k q s.val
      have htsR := update0M_isFunc hqR s.mem
      refine hBall_close (γ s) (hγR s)
        (sqDist_stereo_affine_lt F hdim hdω hkω hd_eq ho hbaseR hc₀R hp₀R hp₀_eq
          htsR ht₀R hσ_sq hr₀_sq hR0_pos hstereo_t₀ hδ_pos hδ_sq ?_ (hγR s))
      intro i hi'
      by_cases hi0' : i = emptyM N
      · subst hi0'
        have hu0 : (⟨ts ⬝ₘ emptyM N, appM_mem htsR hi'⟩ : ElemM F) = s :=
          ElemM.ext (update0M_app_zero hqR s.mem h0_in_k)
        rw [hu0]
        dsimp only [lo0, hi0, t00] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · have hui : (⟨ts ⬝ₘ i, appM_mem htsR hi'⟩ : ElemM F) =
            ⟨q ⬝ₘ i, appM_mem hqR hi'⟩ := ElemM.ext (update0M_app_ne hqR s.mem hi' hi0')
        rw [hui]
        have hcl := hq_close i hi'
        exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
    -- Compute `S(s) = dot (update0M k q s) (update0M k q s) = C + s²` where `C = dot (update0M k
    -- q 0) (update0M k q 0) ≥ 0`!
    let C_el : ElemM F := dotElem F hkω (update0M k q F.zero) (update0M k q F.zero)
      (update0M_isFunc hqR F.zero_mem) (update0M_isFunc hqR F.zero_mem)
    have hC_nn : 0 ≤ C_el := dotElem_self_nonneg F hkω (update0M_isFunc hqR F.zero_mem)
    have hS_eq : ∀ s : ElemM F, dotElem F hkω (update0M k q s.val) (update0M k q s.val)
        (update0M_isFunc hqR s.mem) (update0M_isFunc hqR s.mem) = C_el + s * s := fun s => by
      -- Compare `update0M k q s` with `update0M k q 0 + s • e_0`!
      have hq0R := update0M_isFunc hqR F.zero_mem
      have hsq := sqDistElem_update0 F hkω h0_in_k hqR (s₁ := s) (s₂ := 0)
      have hdot0 : dotElem F hkω (update0M k q s.val) (update0M k q F.zero) (update0M_isFunc hqR
        s.mem) hq0R = C_el := by
        apply ElemM.ext; change sumM F k (vProdFnM F k (update0M k q s.val) (update0M k q F.zero))
          = sumM F k (vProdFnM F k (update0M k q F.zero) (update0M k q F.zero))
        exact sumM_congr F hkω (vProdFnM_isFunc F (update0M_isFunc hqR s.mem) hq0R)
          (vProdFnM_isFunc F hq0R hq0R) fun j hj => by
          rw [vProdFnM_app F (update0M_isFunc hqR s.mem) hq0R hj, vProdFnM_app F hq0R hq0R hj]
          by_cases hj0 : j = emptyM N
          · subst hj0
            rw [update0M_app_zero hqR F.zero_mem h0_in_k, update0M_app_zero hqR s.mem h0_in_k]
            exact (congrArg ElemM.val (mul_zero s)).trans (congrArg ElemM.val (mul_zero (0 :
              ElemM F))).symm
          · rw [update0M_app_ne hqR s.mem hj hj0, update0M_app_ne hqR F.zero_mem hj hj0]
      have hExp : sqDistElem F hkω (update0M k q s.val) (update0M k q F.zero) (update0M_isFunc hqR
        s.mem) hq0R =
          dotElem F hkω (update0M k q s.val) (update0M k q s.val) (update0M_isFunc hqR s.mem)
            (update0M_isFunc hqR s.mem) -
          2 * dotElem F hkω (update0M k q s.val) (update0M k q F.zero) (update0M_isFunc hqR s.mem)
            hq0R + C_el := by
        have hus := update0M_isFunc hqR s.mem
        have hab := vSubM_isFunc F hus hq0R
        change dotElem F hkω (vSubM F k _ _) (vSubM F k _ _) hab hab = _
        have h1 := dotElem_sub_left F hkω hus hq0R hab
        have h2 := dotElem_comm F hkω hus hab
        have h3 := dotElem_sub_left F hkω hus hq0R hus
        have h4 := dotElem_comm F hkω hq0R hab
        have h5 := dotElem_sub_left F hkω hus hq0R hq0R
        have h6 := dotElem_comm F hkω hq0R hus
        rw [h1, h2, h3, h4, h5, h6]; ring
      rw [hdot0] at hExp
      have hsq' : sqDistElem F hkω (update0M k q s.val) (update0M k q F.zero) (update0M_isFunc hqR
        s.mem) hq0R = s * s := by
        simpa [sub_zero] using hsq
      linarith
    have hγ_sq : ∀ s t : ElemM F, sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) =
        4 * R0_el * ((s - t) * (s - t)) * ((1 + (C_el + s * s)) * (1 + (C_el + t * t)))⁻¹ :=
          fun s t => by
      have hsub : vSubM F dim (γ s) (γ t) = linCombM F dim d (vSubM F d (uOf s) (uOf t)) basis := by
        have hadd : vAddM F dim (linCombM F dim d (uOf t) basis) (linCombM F dim d (vSubM F d
          (uOf s) (uOf t)) basis) =
            linCombM F dim d (uOf s) basis := by
          rw [linCombM_add_coeffs F hdω (huR t) (vSubM_isFunc F (huR s) (huR t)) ho.1,
              vAddM_comm F (huR t) (vSubM_isFunc F (huR s) (huR t)), vAddM_vSubM F (huR s) (huR t)]
        have h2 := vAddM_assoc F hbaseR (linCombM_isFunc_self F hdω (huR t) ho.1)
          (linCombM_isFunc_self F hdω (vSubM_isFunc F (huR s) (huR t)) ho.1)
        rw [hadd] at h2
        change vAddM F dim (γ t) (linCombM F dim d (vSubM F d (uOf s) (uOf t)) basis) = γ s at h2
        rw [← h2]; exact vSubM_vAddM_left F (hγR t) (linCombM_isFunc_self F hdω (vSubM_isFunc F
          (huR s) (huR t)) ho.1)
      have heq : sqDistElem F hdim (γ s) (γ t) (hγR s) (hγR t) = sqDistElem F hdω (uOf s) (uOf t)
        (huR s) (huR t) := by
        apply ElemM.ext; change dotM F dim (vSubM F dim (γ s) (γ t)) (vSubM F dim (γ s) (γ t)) = _
        rw [hsub]; exact congrArg ElemM.val (dotElem_linComb_linComb_orthonormal F hdim hdω
          (vSubM_isFunc F (huR s) (huR t)) (vSubM_isFunc F (huR s) (huR t)) ho)
      have hst := stereoCoeffsM_sqDist F hkω (r₀ := r₀) hσ_sq (update0M_isFunc hqR s.mem)
        (update0M_isFunc hqR t.mem)
      have heq2 : sqDistElem F hdω (uOf s) (uOf t) (huR s) (huR t) =
          sqDistElem F (mem_omegaM_succ hkω) (uOf s) (uOf t) (stereoCoeffsM_isFunc F hkω r₀ σ
            (update0M_isFunc hqR s.mem))
            (stereoCoeffsM_isFunc F hkω r₀ σ (update0M_isFunc hqR t.mem)) := by
        apply ElemM.ext; change sqDistM F d (uOf s) (uOf t) = sqDistM F (succOrdM k) (uOf s)
          (uOf t); rw [hd_eq]
      rw [heq, heq2, hst, hr₀_sq, sqDistElem_update0 F hkω h0_in_k hqR, hS_eq s, hS_eq t]
    obtain ⟨Bad, hBad_fin, hnotD⟩ :=
      finite_excluded_stereo_curve_parameters F hdim hdω hkω hd_eq h0_in_d h0_in_k
        hbaseR ho hqR hDfin hr₀_pos hσ_sq
    exact exists_non_isosceles_on_stereo_curve F hdim γ hγR hγK hγL hlo_lt_hi
      hγB hBad_fin hnotD hC_nn hR0_pos hγ_sq

end KunenLocus

end Internal
end Erdos1127
