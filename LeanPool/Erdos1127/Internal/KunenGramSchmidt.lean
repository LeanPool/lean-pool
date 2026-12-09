/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.KunenAlgebra

/-!
# Internal Gram–Schmidt Orthonormalization and Orthogonal Decomposition Inside `N ⊨ ZFC`

Working over an internal complete ordered field `F : CompleteOrderedFieldM N` and dimension
`dim ∈ₘ omegaM N`:

1. `IsOrthonormalM F dim m u`: orthonormal `m`-tuples in `funsM dim F.R`.
2. `dotElem_linComb_orthonormal` & `dotElem_linComb_self_orthonormal`: exact Parseval identities.
3. `linIndep_le_support` & `orthonormal_le_dim`: Steinitz exchange bound `m ⊆ₘ dim` via
  `omegaM_ind`.
4. `exists_max_orthonormalM`: via `ord_least` on `succOrdM (succOrdM dim)`, every internal
   `K`-subspace `W ⊆ₘ funsM dim K` (for a Euclidean subfield `K`) admits an orthonormal basis `u :
     m → W`.
5. `exists_orthonormal_decompM`: orthogonal decomposition of `funsM dim F.R` adapted to any point
   `x ∈ funsM dim F.R` over a Euclidean subfield `K`, plus orthogonal projection & Pythagoras.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section GramSchmidt

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Evaluate `mkFuncM` given its `IsFuncM` proof directly. -/
lemma mkFuncM_app' {k B : N} {f : N → N} {hf : DefFn1 N f}
    (hfn : IsFuncM (mkFuncM k hf) k B) {i : N} (hi : i ∈ₘ k) :
    (mkFuncM k hf ⬝ₘ i) = f i :=
  appM_eq_of_mem hfn ((mem_imageM _).mpr ⟨i, hi, rfl⟩)

/-- An internal `m`-tuple `u : m → funsM dim F.R` is orthonormal. -/
def IsOrthonormalM (F : CompleteOrderedFieldM N) (dim m u : N) : Prop :=
  IsFuncM u m (funsM dim F.R) ∧
  (∀ i : N, i ∈ₘ m → dotM F dim (u ⬝ₘ i) (u ⬝ₘ i) = F.one) ∧
  (∀ i : N, i ∈ₘ m → ∀ j : N, j ∈ₘ m → i ≠ j → dotM F dim (u ⬝ₘ i) (u ⬝ₘ j) = F.zero)

lemma def2_isOrthonormalM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def2 N (fun m u => IsOrthonormalM F dim m u) := by
  have c1 : Def2 N (fun m u => IsFuncM u m (funsM dim F.R)) :=
    (Def2.of_def3_third (funsM dim F.R) (def3_isFuncM (M := N))).swap
  have hdot_pair : Def3 N (fun x y s => x ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ dotM F dim x y =
    s) :=
    def3_dotM_on F hdim
  have c2 : Def2 N (fun m u => ∀ i : N, i ∈ₘ m →
      (u ⬝ₘ i) ∈ₘ funsM dim F.R ∧ dotM F dim (u ⬝ₘ i) (u ⬝ₘ i) = F.one) := by
    have h4 : Definable N (k := 4) (fun zs =>
        (zs 1 ⬝ₘ zs 2) = zs 3 ∧ (zs 3 ∈ₘ funsM dim F.R ∧ zs 3 ∈ₘ funsM dim F.R ∧ dotM F dim (zs 3)
          (zs 3) = F.one)) :=
      (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_appM).and
        (Definable.reindex (g := (![3] : Fin 1 → Fin 4))
          (Def1.of_def2_right F.one
            (show Def2 N (fun x s => x ∈ₘ funsM dim F.R ∧ x ∈ₘ funsM dim F.R ∧ dotM F dim x x =
              s) from
              (Definable.reindex (g := (![0, 0, 1] : Fin 3 → Fin 2)) hdot_pair).iff_of_equiv
                fun _ => by simp)))
    have h3 : Def3 N (fun _ u i => (u ⬝ₘ i) ∈ₘ funsM dim F.R ∧ dotM F dim (u ⬝ₘ i) (u ⬝ₘ i) =
      F.one) :=
      (Definable.ex h4).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨ui, hui, h1, _, h2⟩; change (xs 1 ⬝ₘ xs 2) = ui at hui; subst hui; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨xs 1 ⬝ₘ xs 2, rfl, h1, h1, h2⟩
    exact Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp h3)
  have c3 : Def2 N (fun m u => ∀ i j : N, i ∈ₘ m → j ∈ₘ m → i ≠ j →
      (u ⬝ₘ i) ∈ₘ funsM dim F.R ∧ (u ⬝ₘ j) ∈ₘ funsM dim F.R ∧ dotM F dim (u ⬝ₘ i) (u ⬝ₘ j) =
        F.zero) := by
    have h6 : Definable N (k := 6) (fun zs =>
        (zs 1 ⬝ₘ zs 2) = zs 4 ∧ (zs 1 ⬝ₘ zs 3) = zs 5 ∧
        (zs 4 ∈ₘ funsM dim F.R ∧ zs 5 ∈ₘ funsM dim F.R ∧ dotM F dim (zs 4) (zs 5) = F.zero)) :=
      (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 6)) defFn2_appM).and
        ((Definable.reindex (g := (![1, 3, 5] : Fin 3 → Fin 6)) defFn2_appM).and
          (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) (Def2.of_def3_third F.zero
            hdot_pair)))
    have hbody : Definable N (k := 4) (fun zs =>
        zs 2 ∈ₘ zs 0 → zs 3 ∈ₘ zs 0 → zs 2 ≠ zs 3 →
        (zs 1 ⬝ₘ zs 2) ∈ₘ funsM dim F.R ∧ (zs 1 ⬝ₘ zs 3) ∈ₘ funsM dim F.R ∧
          dotM F dim (zs 1 ⬝ₘ zs 2) (zs 1 ⬝ₘ zs 3) = F.zero) :=
      (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 4)) Def2.mem).imp
        ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem).imp
          ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq.not).imp
            ((Definable.ex (Definable.ex h6)).iff_of_equiv fun xs => by
              constructor
              · rintro ⟨ui, uj, h1, h2, h3⟩
                change (xs 1 ⬝ₘ xs 2) = ui at h1; change (xs 1 ⬝ₘ xs 3) = uj at h2
                subst h1; subst h2; exact h3
              · intro h; exact ⟨_, _, rfl, rfl, h⟩)))
    exact (Definable.all (Definable.all hbody)).iff_of_equiv fun _ => Iff.rfl
  exact (c1.and (c2.and c3)).iff_of_equiv fun m u => by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun i hi => (h2 i hi).2, fun i hi j hj hne => (h3 i j hi hj
      hne).2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun i hi => ⟨appM_mem h1 hi, h2 i hi⟩,
        fun i j hi hj hne => ⟨appM_mem h1 hi, appM_mem h1 hj, h3 i hi j hj hne⟩⟩

/-- Inner product of `linCombM m c u` with a basis vector `u(j)` for orthonormal `u`. -/
lemma dotElem_linComb_orthonormal (F : CompleteOrderedFieldM N) {dim m c u j : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hu : IsOrthonormalM F dim m u) (hj : j ∈ₘ m) :
    dotElem F hdim (linCombM F dim m c u) (u ⬝ₘ j) (linCombM_isFunc_self F hm hc hu.1)
      (mem_funsM.mp (appM_mem hu.1 hj)) = ⟨c ⬝ₘ j, appM_mem hc hj⟩ := by
  let f := vScaleM F m (c ⬝ₘ j) (eVecM F m j)
  have hf : IsFuncM f m F.R := vScaleM_isFunc F (appM_mem hc hj) (eVecM_isFunc F m j)
  have hf_eq : ∀ i : N, i ∈ₘ m → (f ⬝ₘ i) = (F.mul ⬝ₘ opairM (c ⬝ₘ i) (dotM F dim (u ⬝ₘ i)
    (u ⬝ₘ j))) := by
    intro i hi
    rw [vScaleM_app F (appM_mem hc hj) (eVecM_isFunc F m j) hi]
    by_cases hij : i = j
    · subst hij
      rw [eVecM_app_eq F hi, hu.2.1 i hi]
    · rw [eVecM_app_ne F hi hij, hu.2.2 i hi j hj hij]
      have h1 : (⟨c ⬝ₘ j, appM_mem hc hj⟩ : ElemM F) * 0 = 0 := mul_zero _
      have h2 : (⟨c ⬝ₘ i, appM_mem hc hi⟩ : ElemM F) * 0 = 0 := mul_zero _
      exact (congrArg ElemM.val h1).trans (congrArg ElemM.val h2).symm
  rw [dotElem_linComb_left F hdim hm hc hu.1 (mem_funsM.mp (appM_mem hu.1 hj)) hf hf_eq]
  apply ElemM.ext
  change sumM F m f = (c ⬝ₘ j)
  rw [sumM_single F hm hf hj fun i hi hne => by
    rw [vScaleM_app F (appM_mem hc hj) (eVecM_isFunc F m j) hi, eVecM_app_ne F hi hne]
    exact congrArg ElemM.val (mul_zero (⟨c ⬝ₘ j, appM_mem hc hj⟩ : ElemM F))]
  rw [vScaleM_app F (appM_mem hc hj) (eVecM_isFunc F m j) hj, eVecM_app_eq F hj]
  exact congrArg ElemM.val (mul_one (⟨c ⬝ₘ j, appM_mem hc hj⟩ : ElemM F))

/-- Parseval identity: for orthonormal `u : m → F.R^dim`, `⟨∑ c_j u_j, ∑ d_j u_j⟩ = ∑ c_j d_j`. -/
lemma dotElem_linComb_linComb_orthonormal (F : CompleteOrderedFieldM N) {dim m c d u : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hd : IsFuncM d m F.R) (hu : IsOrthonormalM F dim m u) :
    dotElem F hdim (linCombM F dim m c u) (linCombM F dim m d u)
      (linCombM_isFunc_self F hm hc hu.1) (linCombM_isFunc_self F hm hd hu.1) =
      dotElem F hm c d hc hd := by
  let f := vProdFnM F m c d
  have hf : IsFuncM f m F.R := vProdFnM_isFunc F hc hd
  refine dotElem_linComb_left F hdim hm hc hu.1 (linCombM_isFunc_self F hm hd hu.1) hf
    fun j hj => ?_
  rw [vProdFnM_app F hc hd hj]
  have h1 : dotElem F hdim (u ⬝ₘ j) (linCombM F dim m d u)
      (mem_funsM.mp (appM_mem hu.1 hj)) (linCombM_isFunc_self F hm hd hu.1) = ⟨d ⬝ₘ j,
        appM_mem hd hj⟩ := by
    rw [dotElem_comm]; exact dotElem_linComb_orthonormal F hdim hm hd hu hj
  have h1' : dotM F dim (u ⬝ₘ j) (linCombM F dim m d u) = (d ⬝ₘ j) := congrArg ElemM.val h1
  rw [h1']

/-- Inner product of `linCombM m c u` with a vector `w` orthogonal to every `u(j)` is `0`. -/
lemma dotElem_linComb_orth_zero (F : CompleteOrderedFieldM N) {dim m c u w : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hu : IsFuncM u m (funsM dim F.R)) (hw : IsFuncM w dim F.R)
    (horth : ∀ j : N, j ∈ₘ m → dotM F dim (u ⬝ₘ j) w = F.zero) :
    dotElem F hdim (linCombM F dim m c u) w (linCombM_isFunc_self F hm hc hu) hw = 0 := by
  rw [dotElem_linComb_left F hdim hm hc hu hw (vZeroM_isFunc F m) fun j hj => by
    rw [vZeroM_app F hj, horth j hj]
    exact (congrArg ElemM.val (mul_zero (⟨c ⬝ₘ j, appM_mem hc hj⟩ : ElemM F))).symm]
  apply ElemM.ext
  exact (sumM_eq_zero_iff F hm (vZeroM_isFunc F m) fun j hj => by
    rw [vZeroM_app F hj]; exact F.le_refl _ F.zero_mem).mpr fun j hj => vZeroM_app F hj

lemma def1_coeffVec (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) (u x : N) :
    Def1 N (fun p => ∃ j s : N, opairM j s = p ∧
      (u ⬝ₘ j) ∈ₘ funsM dim F.R ∧ x ∈ₘ funsM dim F.R ∧ dotM F dim (u ⬝ₘ j) x = s) := by
  have hdot_x : Def2 N (fun v s => v ∈ₘ funsM dim F.R ∧ x ∈ₘ funsM dim F.R ∧ dotM F dim v x = s) :=
    Def2.of_def3_third x
      (show Def3 N (fun v s y => v ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ dotM F dim v y = s) from
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_dotM_on F hdim)).iff_of_equiv
          fun _ => by simp)
  have h4 : Definable N (k := 4) (fun zs =>
      opairM (zs 1) (zs 2) = zs 0 ∧ (u ⬝ₘ zs 1) = zs 3 ∧
      (zs 3 ∈ₘ funsM dim F.R ∧ x ∈ₘ funsM dim F.R ∧ dotM F dim (zs 3) x = zs 2)) :=
    (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 4)) defFn2_opairM).and
      ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM u)).and
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hdot_x))
  exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨j, s, uj, hop, huj, h1, h2, h3⟩
      change opairM j s = xs 0 at hop; change (u ⬝ₘ j) = uj at huj; subst huj
      exact ⟨j, s, hop, h1, h2, h3⟩
    · rintro ⟨j, s, hop, h1, h2, h3⟩; exact ⟨j, s, u ⬝ₘ j, hop, rfl, h1, h2, h3⟩

/-- Coefficient extraction function `j ↦ dotM F dim (u ⬝ₘ j) x` on `m`. -/
noncomputable def coeffVecM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N)
    (m u x : N) : N :=
  sepM (m ×ₘ F.R) (def1_coeffVec F hdim u x)

lemma coeffVecM_isFunc (F : CompleteOrderedFieldM N) {dim m u x : N} (hdim : dim ∈ₘ omegaM N)
    (hu : IsFuncM u m (funsM dim F.R)) (hx : IsFuncM x dim F.R) :
    IsFuncM (coeffVecM F hdim m u x) m F.R := by
  refine ⟨fun p hp => (mem_sepM (def1_coeffVec F hdim u x)).mp hp |>.1, fun j hj => ?_⟩
  have huj : IsFuncM (u ⬝ₘ j) dim F.R := mem_funsM.mp (appM_mem hu hj)
  refine ⟨dotM F dim (u ⬝ₘ j) x, dotM_mem F hdim huj hx,
    (mem_sepM (def1_coeffVec F hdim u x)).mpr ⟨opairM_mem_prodM.mpr ⟨hj, dotM_mem F hdim huj hx⟩,
      j, dotM F dim (u ⬝ₘ j) x, rfl, mem_funsM.mpr huj, mem_funsM.mpr hx, rfl⟩,
    fun s hs => ?_⟩
  rcases ((mem_sepM (def1_coeffVec F hdim u x)).mp hs).2 with ⟨j', s', hop, _, _, hdot⟩
  rcases opairM_inj hop with ⟨rfl, rfl⟩
  exact hdot.symm

lemma coeffVecM_app (F : CompleteOrderedFieldM N) {dim m u x j : N} (hdim : dim ∈ₘ omegaM N)
    (hu : IsFuncM u m (funsM dim F.R)) (hx : IsFuncM x dim F.R) (hj : j ∈ₘ m) :
    (coeffVecM F hdim m u x ⬝ₘ j) = dotM F dim (u ⬝ₘ j) x :=
  appM_eq_of_mem (coeffVecM_isFunc F hdim hu hx)
    ((mem_sepM (def1_coeffVec F hdim u x)).mpr ⟨opairM_mem_prodM.mpr ⟨hj, dotM_mem F hdim
      (mem_funsM.mp (appM_mem hu hj)) hx⟩,
      j, dotM F dim (u ⬝ₘ j) x, rfl, appM_mem hu hj, mem_funsM.mpr hx, rfl⟩)

/-- Orthogonal projection of `x` onto `span(u)`: `∑_{j<m} ⟨u_j, x⟩ • u_j`. -/
noncomputable def projM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N)
    (m u x : N) : N :=
  linCombM F dim m (coeffVecM F hdim m u x) u

lemma projM_isFunc (F : CompleteOrderedFieldM N) {dim m u x : N} (hdim : dim ∈ₘ omegaM N)
    (hm : m ∈ₘ omegaM N) (hu : IsFuncM u m (funsM dim F.R)) (hx : IsFuncM x dim F.R) :
    IsFuncM (projM F hdim m u x) dim F.R :=
  linCombM_isFunc_self F hm (coeffVecM_isFunc F hdim hu hx) hu

/-- Residual `x - projM u x` is orthogonal to every `u(j)` when `u` is orthonormal. -/
lemma dotElem_sub_proj_zero (F : CompleteOrderedFieldM N) {dim m u x j : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hu : IsOrthonormalM F dim m u) (hx : IsFuncM x dim F.R) (hj : j ∈ₘ m) :
    dotElem F hdim (vSubM F dim x (projM F hdim m u x)) (u ⬝ₘ j)
      (vSubM_isFunc F hx (projM_isFunc F hdim hm hu.1 hx)) (mem_funsM.mp (appM_mem hu.1 hj)) =
        0 := by
  have huj := mem_funsM.mp (appM_mem hu.1 hj)
  rw [dotElem_sub_left F hdim hx (projM_isFunc F hdim hm hu.1 hx) huj]
  have h1 := dotElem_linComb_orthonormal F hdim hm (coeffVecM_isFunc F hdim hu.1 hx) hu hj
  have h2 : (⟨coeffVecM F hdim m u x ⬝ₘ j, appM_mem (coeffVecM_isFunc F hdim hu.1 hx) hj⟩ :
    ElemM F) =
      dotElem F hdim (u ⬝ₘ j) x huj hx := ElemM.ext (coeffVecM_app F hdim hu.1 hx hj)
  change dotElem F hdim x (u ⬝ₘ j) hx huj -
      dotElem F hdim (linCombM F dim m (coeffVecM F hdim m u x) u) (u ⬝ₘ j) _ huj = 0
  rw [h1, h2, dotElem_comm F hdim huj hx, sub_self]

/-- Coordinatewise identity: `vAddM (vSubM a b) b = a`. -/
lemma vAddM_vSubM (F : CompleteOrderedFieldM N) {dim a b : N}
    (ha : IsFuncM a dim F.R) (hb : IsFuncM b dim F.R) :
    vAddM F dim (vSubM F dim a b) b = a :=
  funcM_ext (vAddM_isFunc F (vSubM_isFunc F ha hb) hb) ha fun i hi => by
    rw [vAddM_app F (vSubM_isFunc F ha hb) hb hi]
    have hs := vSubM_app F ha hb hi
    have h1 : (⟨vSubM F dim a b ⬝ₘ i, appM_mem (vSubM_isFunc F ha hb) hi⟩ : ElemM F) +
        ⟨b ⬝ₘ i, appM_mem hb hi⟩ = ⟨a ⬝ₘ i, appM_mem ha hi⟩ := by rw [hs]; ring
    exact congrArg ElemM.val h1

/-- Linearly independent `m`-tuple in `funsM dim F.R`. -/
def IsLinIndepM (F : CompleteOrderedFieldM N) (dim m u : N) : Prop :=
  IsFuncM u m (funsM dim F.R) ∧
  ∀ c : N, IsFuncM c m F.R → linCombM F dim m c u = vZeroM F dim →
    ∀ j : N, j ∈ₘ m → (c ⬝ₘ j) = F.zero

lemma IsOrthonormalM.isLinIndep (F : CompleteOrderedFieldM N) {dim m u : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N) (hu : IsOrthonormalM F dim m u) :
    IsLinIndepM F dim m u := by
  refine ⟨hu.1, fun c hc h0 j hj => ?_⟩
  have h1 := dotElem_linComb_orthonormal F hdim hm hc hu hj
  have h2 : dotElem F hdim (linCombM F dim m c u) (u ⬝ₘ j)
      (linCombM_isFunc_self F hm hc hu.1) (mem_funsM.mp (appM_mem hu.1 hj)) = 0 := by
    have hzero : vZeroM F dim = vScaleM F dim (0 : ElemM F).val (u ⬝ₘ j) :=
      funcM_ext (vZeroM_isFunc F dim) (vScaleM_isFunc F F.zero_mem (mem_funsM.mp (appM_mem hu.1
        hj))) fun i hi => by
        rw [vZeroM_app F hi, vScaleM_app F (0 : ElemM F).mem (mem_funsM.mp (appM_mem hu.1 hj)) hi]
        have h0' : (0 : ElemM F) * ⟨(u ⬝ₘ j) ⬝ₘ i, appM_mem (mem_funsM.mp (appM_mem hu.1 hj)) hi⟩
          = 0 := zero_mul _
        exact (congrArg ElemM.val h0').symm
    calc dotElem F hdim (linCombM F dim m c u) (u ⬝ₘ j)
            (linCombM_isFunc_self F hm hc hu.1) (mem_funsM.mp (appM_mem hu.1 hj))
        = dotElem F hdim (vScaleM F dim (0 : ElemM F).val (u ⬝ₘ j)) (u ⬝ₘ j)
            (vScaleM_isFunc F F.zero_mem (mem_funsM.mp (appM_mem hu.1 hj))) (mem_funsM.mp
              (appM_mem hu.1 hj)) := by
            apply ElemM.ext; dsimp only [dotElem]; rw [h0, hzero]
      _ = 0 * dotElem F hdim (u ⬝ₘ j) (u ⬝ₘ j) (mem_funsM.mp (appM_mem hu.1 hj)) (mem_funsM.mp
        (appM_mem hu.1 hj)) :=
            dotElem_scale_left F 0 hdim _ _
      _ = 0 := zero_mul _
  exact congrArg ElemM.val (h1.symm.trans h2)

/-- Helper: coordinate `t` of `linCombM F dim m c u` is `∑_{j < m} c(j) * (u(j) ⬝ₘ t)`. -/
lemma linCombM_app_coord (F : CompleteOrderedFieldM N) {dim m c u t : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hu : IsFuncM u m (funsM dim F.R)) (ht : t ∈ₘ dim) :
    (⟨linCombM F dim m c u ⬝ₘ t, appM_mem (linCombM_isFunc_self F hm hc hu) ht⟩ : ElemM F) =
      dotElem F hdim (linCombM F dim m c u) (eVecM F dim t)
        (linCombM_isFunc_self F hm hc hu) (eVecM_isFunc F dim t) :=
  (dotElem_eVec F hdim (linCombM_isFunc_self F hm hc hu) ht).symm

/-- Helper: `linCombM` of vectors all vanishing at coordinate `t` vanishes at coordinate `t`. -/
lemma linCombM_coord_zero (F : CompleteOrderedFieldM N) {dim m c u t : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hu : IsFuncM u m (funsM dim F.R)) (ht : t ∈ₘ dim)
    (h0 : ∀ j : N, j ∈ₘ m → ((u ⬝ₘ j) ⬝ₘ t) = F.zero) :
    (linCombM F dim m c u ⬝ₘ t) = F.zero := by
  have heq := linCombM_app_coord F hdim hm hc hu ht
  have hd0 : dotElem F hdim (linCombM F dim m c u) (eVecM F dim t)
      (linCombM_isFunc_self F hm hc hu) (eVecM_isFunc F dim t) = 0 :=
    dotElem_linComb_orth_zero F hdim hm hc hu (eVecM_isFunc F dim t) fun j hj => by
      have h := dotElem_eVec F hdim (mem_funsM.mp (appM_mem hu hj)) ht
      exact (congrArg ElemM.val h).trans (h0 j hj)
  exact congrArg ElemM.val (heq.trans hd0)

/-- Helper: `linCombM` distributes over scaling/adding vectors at index `j`:
if `v(j) = u(j) + s(j) • w` for all `j ∈ m`, then `linCombM m c v = linCombM m c u + (∑ c_j s_j) •
  w`. -/
lemma linCombM_add_rank1 (F : CompleteOrderedFieldM N) {dim m c u v s w : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N)
    (hc : IsFuncM c m F.R) (hu : IsFuncM u m (funsM dim F.R))
    (hv : IsFuncM v m (funsM dim F.R)) (hs : IsFuncM s m F.R) (hw : IsFuncM w dim F.R)
    (hrel : ∀ j : N, j ∈ₘ m → (v ⬝ₘ j) = vAddM F dim (u ⬝ₘ j) (vScaleM F dim (s ⬝ₘ j) w)) :
    linCombM F dim m c v =
      vAddM F dim (linCombM F dim m c u) (vScaleM F dim (dotM F m c s) w) := by
  refine funcM_ext (linCombM_isFunc_self F hm hc hv)
    (vAddM_isFunc F (linCombM_isFunc_self F hm hc hu) (vScaleM_isFunc F (dotM_mem F hm hc hs) hw))
    fun t ht => ?_
  rw [vAddM_app F (linCombM_isFunc_self F hm hc hu) (vScaleM_isFunc F (dotM_mem F hm hc hs) hw) ht,
      vScaleM_app F (dotM_mem F hm hc hs) hw ht]
  -- Evaluate coordinate `t` of both sides via `dotElem _ (eVecM t)`!
  have hv_t := linCombM_app_coord F hdim hm hc hv ht
  have hu_t := linCombM_app_coord F hdim hm hc hu ht
  let fu := mkFuncM m (f := fun j => F.mul ⬝ₘ opairM (c ⬝ₘ j) ((u ⬝ₘ j) ⬝ₘ t)) (by
    have h5 : Definable N (k := 5) (fun zs =>
        (c ⬝ₘ zs 0) = zs 2 ∧ (u ⬝ₘ zs 0) = zs 3 ∧ (zs 3 ⬝ₘ t) = zs 4 ∧
        (F.mul ⬝ₘ opairM (zs 2) (zs 4)) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM c)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM u)).and
          ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_right defFn2_appM t)).and
            (Definable.reindex (g := (![2, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_mulF F))))
    exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨cj, uj, ujt, h1, h2, h3, h4⟩
        change (c ⬝ₘ xs 0) = cj at h1; change (u ⬝ₘ xs 0) = uj at h2; change (uj ⬝ₘ t) = ujt at h3
        subst h1; subst h2; subst h3; exact h4
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
  have hfu : IsFuncM fu m F.R := mkFuncM_isFunc _ fun j hj =>
    appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc hj, appM_mem (mem_funsM.mp (appM_mem hu
      hj)) ht⟩)
  let fv := mkFuncM m (f := fun j => F.mul ⬝ₘ opairM (c ⬝ₘ j) ((v ⬝ₘ j) ⬝ₘ t)) (by
    have h5 : Definable N (k := 5) (fun zs =>
        (c ⬝ₘ zs 0) = zs 2 ∧ (v ⬝ₘ zs 0) = zs 3 ∧ (zs 3 ⬝ₘ t) = zs 4 ∧
        (F.mul ⬝ₘ opairM (zs 2) (zs 4)) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM c)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM v)).and
          ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_right defFn2_appM t)).and
            (Definable.reindex (g := (![2, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_mulF F))))
    exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨cj, vj, vjt, h1, h2, h3, h4⟩
        change (c ⬝ₘ xs 0) = cj at h1; change (v ⬝ₘ xs 0) = vj at h2; change (vj ⬝ₘ t) = vjt at h3
        subst h1; subst h2; subst h3; exact h4
      · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
  have hfv : IsFuncM fv m F.R := mkFuncM_isFunc _ fun j hj =>
    appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc hj, appM_mem (mem_funsM.mp (appM_mem hv
      hj)) ht⟩)
  let fw := vScaleM F m (w ⬝ₘ t) (vProdFnM F m c s)
  have hfw : IsFuncM fw m F.R := vScaleM_isFunc F (appM_mem hw ht) (vProdFnM_isFunc F hc hs)
  have hfu_app : ∀ j : N, j ∈ₘ m → (fu ⬝ₘ j) = (F.mul ⬝ₘ opairM (c ⬝ₘ j) ((u ⬝ₘ j) ⬝ₘ t)) :=
    fun j hj => mkFuncM_app _ (fun i hi => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc
      hi, appM_mem (mem_funsM.mp (appM_mem hu hi)) ht⟩)) hj
  have hfv_app : ∀ j : N, j ∈ₘ m → (fv ⬝ₘ j) = (F.mul ⬝ₘ opairM (c ⬝ₘ j) ((v ⬝ₘ j) ⬝ₘ t)) :=
    fun j hj => mkFuncM_app _ (fun i hi => appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc
      hi, appM_mem (mem_funsM.mp (appM_mem hv hi)) ht⟩)) hj
  have hdv := dotElem_linComb_left F hdim hm hc hv (eVecM_isFunc F dim t) hfv fun j hj => by
    rw [hfv_app j hj]
    have h : dotM F dim (v ⬝ₘ j) (eVecM F dim t) = ((v ⬝ₘ j) ⬝ₘ t) :=
      congrArg ElemM.val (dotElem_eVec F hdim (mem_funsM.mp (appM_mem hv hj)) ht)
    rw [h]
  have hdu := dotElem_linComb_left F hdim hm hc hu (eVecM_isFunc F dim t) hfu fun j hj => by
    rw [hfu_app j hj]
    have h : dotM F dim (u ⬝ₘ j) (eVecM F dim t) = ((u ⬝ₘ j) ⬝ₘ t) :=
      congrArg ElemM.val (dotElem_eVec F hdim (mem_funsM.mp (appM_mem hu hj)) ht)
    rw [h]
  have hadd := sumM_add F hm hfu hfw hfv fun j hj => by
    rw [hfv_app j hj, hfu_app j hj, vScaleM_app F (appM_mem hw ht) (vProdFnM_isFunc F hc hs) hj,
        vProdFnM_app F hc hs hj, hrel j hj,
        vAddM_app F (mem_funsM.mp (appM_mem hu hj)) (vScaleM_isFunc F (appM_mem hs hj) hw) ht,
        vScaleM_app F (appM_mem hs hj) hw ht]
    let cj : ElemM F := ⟨c ⬝ₘ j, appM_mem hc hj⟩
    let uj : ElemM F := ⟨(u ⬝ₘ j) ⬝ₘ t, appM_mem (mem_funsM.mp (appM_mem hu hj)) ht⟩
    let sj : ElemM F := ⟨s ⬝ₘ j, appM_mem hs hj⟩
    let wt : ElemM F := ⟨w ⬝ₘ t, appM_mem hw ht⟩
    exact congrArg ElemM.val (show cj * (uj + sj * wt) = cj * uj + wt * (cj * sj) by ring)
  have hsc := sumM_scale F ⟨w ⬝ₘ t, appM_mem hw ht⟩ hm (vProdFnM_isFunc F hc hs) hfw fun j hj =>
    vScaleM_app F (appM_mem hw ht) (vProdFnM_isFunc F hc hs) hj
  have hfinal : (⟨linCombM F dim m c v ⬝ₘ t, appM_mem (linCombM_isFunc_self F hm hc hv) ht⟩ :
    ElemM F) =
      ⟨linCombM F dim m c u ⬝ₘ t, appM_mem (linCombM_isFunc_self F hm hc hu) ht⟩ +
      dotElem F hm c s hc hs * ⟨w ⬝ₘ t, appM_mem hw ht⟩ := by
    rw [hv_t, hdv, hadd, ← hdu, ← hu_t, hsc]
    change _ + ⟨w ⬝ₘ t, appM_mem hw ht⟩ * dotElem F hm c s hc hs = _
    ring
  exact congrArg ElemM.val hfinal

private lemma def1_linIndep_support (F : CompleteOrderedFieldM N) (dim : N) :
    Def1 N (fun k => k ⊆ₘ dim → ∀ m u : N, m ∈ₘ omegaM N →
      IsFuncM u m (funsM dim F.R) →
      (∀ c : N, IsFuncM c m F.R → linCombM F dim m c u = vZeroM F dim → ∀ j : N, j ∈ₘ m →
        (c ⬝ₘ j) = F.zero) →
      (∀ j : N, j ∈ₘ m → ∀ t : N, t ∈ₘ dim → ¬ (t ∈ₘ k) → ((u ⬝ₘ j) ⬝ₘ t) = F.zero) →
      m ⊆ₘ k) := by
  -- Notice: `linCombM F dim m c u = vZeroM F dim` is definable in `(m, c, u)` via the unique
  -- recursion `g : succ m → F.R^dim`!
  have hlc_def : Def3 N (fun m c u => m ∈ₘ omegaM N ∧ IsFuncM c m F.R ∧ IsFuncM u m
    (funsM dim F.R) ∧
      linCombM F dim m c u = vZeroM F dim) := by
    -- Characterize via `∃ g, IsFuncM g (succ m) (funsM dim F.R) ∧ g(0) = 0 ∧ (∀ i ∈ m, g(succ
    -- i) = g(i) + c(i) • u(i)) ∧ g(m) = 0`!
    have hg_body : Definable N (k := 4) (fun zs =>
        IsFuncM (zs 3) (succOrdM (zs 0)) (funsM dim F.R) ∧
        (zs 3 ⬝ₘ emptyM N) = vZeroM F dim ∧
        (∀ i : N, i ∈ₘ zs 0 → (zs 3 ⬝ₘ succOrdM i) = vAddM F dim (zs 3 ⬝ₘ i) (vScaleM F dim
          (zs 1 ⬝ₘ i) (zs 2 ⬝ₘ i))) ∧
        (zs 3 ⬝ₘ zs 0) = vZeroM F dim) := by
      have c1 : Definable N (k := 4) (fun zs => IsFuncM (zs 3) (succOrdM (zs 0))
        (funsM dim F.R)) :=
        (Definable.ex ((Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5)) defFn1_succOrdM).and
          (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5))
            (Def2.of_def3_third (funsM dim F.R) (def3_isFuncM (M := N)))))).iff_of_equiv
              fun xs => by
          constructor
          · rintro ⟨sm, hsm, hfn⟩; change succOrdM (xs 0) = sm at hsm; subst hsm; exact hfn
          · intro h; exact ⟨succOrdM (xs 0), rfl, h⟩
      have c2 : Definable N (k := 4) (fun zs => (zs 3 ⬝ₘ emptyM N) = vZeroM F dim) :=
        Definable.reindex (g := (![3] : Fin 1 → Fin 4))
          ((Def1.eq_const (vZeroM F dim)).comp_fn (DefFn2.fix_right defFn2_appM (emptyM N)))
      have c3 : Definable N (k := 4) (fun zs =>
          ∀ i : N, i ∈ₘ zs 0 → (zs 3 ⬝ₘ succOrdM i) = vAddM F dim (zs 3 ⬝ₘ i) (vScaleM F dim
            (zs 1 ⬝ₘ i) (zs 2 ⬝ₘ i))) := by
        have h11 : Definable N (k := 11) (fun ws =>
            succOrdM (ws 4) = ws 5 ∧ (ws 3 ⬝ₘ ws 4) = ws 6 ∧ (ws 1 ⬝ₘ ws 4) = ws 7 ∧
              (ws 2 ⬝ₘ ws 4) = ws 8 ∧
            vScaleM F dim (ws 7) (ws 8) = ws 9 ∧ vAddM F dim (ws 6) (ws 9) = ws 10 ∧
              (ws 3 ⬝ₘ ws 5) = ws 10) :=
          (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 11)) defFn1_succOrdM).and
            ((Definable.reindex (g := (![3, 4, 6] : Fin 3 → Fin 11)) defFn2_appM).and
              ((Definable.reindex (g := (![1, 4, 7] : Fin 3 → Fin 11)) defFn2_appM).and
                ((Definable.reindex (g := (![2, 4, 8] : Fin 3 → Fin 11)) defFn2_appM).and
                  ((Definable.reindex (g := (![7, 8, 9] : Fin 3 → Fin 11)) (defFn2_vScaleM F
                    dim)).and
                    ((Definable.reindex (g := (![6, 9, 10] : Fin 3 → Fin 11)) (defFn2_vAddM F
                      dim)).and
                      (Definable.reindex (g := (![3, 5, 10] : Fin 3 → Fin 11)) defFn2_appM))))))
        have heq : Definable N (k := 5) (fun ys =>
            (ys 3 ⬝ₘ succOrdM (ys 4)) = vAddM F dim (ys 3 ⬝ₘ ys 4) (vScaleM F dim (ys 1 ⬝ₘ ys 4)
              (ys 2 ⬝ₘ ys 4))) :=
          (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
            h11))))))
            |>.iff_of_equiv fun xs => by
              constructor
              · rintro ⟨si, gi, ci, ui, sc, ad, h1, h2, h3, h4, h5, h6, h7⟩
                change succOrdM (xs 4) = si at h1; change (xs 3 ⬝ₘ xs 4) = gi at h2
                change (xs 1 ⬝ₘ xs 4) = ci at h3; change (xs 2 ⬝ₘ xs 4) = ui at h4
                change vScaleM F dim ci ui = sc at h5; change vAddM F dim gi sc = ad at h6
                change (xs 3 ⬝ₘ si) = ad at h7
                subst h1; subst h2; subst h3; subst h4; subst h5; rw [← h6] at h7; exact h7
              · intro h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩
        exact (Definable.all ((Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem).imp
          heq))
          |>.iff_of_equiv fun _ => Iff.rfl
      have c4 : Definable N (k := 4) (fun zs => (zs 3 ⬝ₘ zs 0) = vZeroM F dim) :=
        Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4))
          (Def2.of_def3_third (vZeroM F dim) defFn2_appM)
      exact c1.and (c2.and (c3.and c4))
    have hbase : Definable N (k := 3) (fun xs =>
        xs 0 ∈ₘ omegaM N ∧ IsFuncM (xs 1) (xs 0) F.R ∧ IsFuncM (xs 2) (xs 0) (funsM dim F.R)) :=
      (Definable.reindex (g := (![0] : Fin 1 → Fin 3)) (Def1.mem_const (omegaM N))).and
        ((Definable.reindex (g := (![1, 0] : Fin 2 → Fin 3)) (Def2.of_def3_third F.R
          (def3_isFuncM (M := N)))).and
          (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 3)) (Def2.of_def3_third
            (funsM dim F.R) (def3_isFuncM (M := N)))))
    exact (hbase.and (Definable.ex hg_body)).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨⟨hm, hc, hu⟩, g, hg_fn, hg0, hgst, hgm⟩
        refine ⟨hm, hc, hu, ?_⟩
        have hQ : Def1 N (fun j => j ∈ₘ succOrdM (xs 0) → (g ⬝ₘ j) = linCombM F dim j (xs 1)
          (xs 2)) :=
          (Def1.mem_const (succOrdM (xs 0))).imp
            ((Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM g).and
              ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim (xs 1) (xs 2))).comp
                defFn1_sndM))).iff_of_equiv fun j =>
              ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩)
        have heq := omegaM_ind hQ (fun _ => hg0.trans (linCombM_zero F dim (xs 1) (xs 2)).symm)
          (fun i hi ih hsi => by
            have him : i ∈ₘ xs 0 := by
              rcases mem_succOrdM.mp hsi with heq | hlt
              · exact heq ▸ mem_succOrdM.mpr (Or.inl rfl)
              · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 _ hlt i (mem_succOrdM.mpr
                (Or.inl rfl))
            have h1 : (g ⬝ₘ succOrdM i) = vAddM F dim (g ⬝ₘ i) (vScaleM F dim (xs 1 ⬝ₘ i)
              (xs 2 ⬝ₘ i)) := hgst i him
            have h2 := linCombM_succ F dim (xs 1) (xs 2) hi
            have h3 := ih (mem_succOrdM.mpr (Or.inr him))
            exact h1.trans (by rw [h3]; exact h2.symm))
          (xs 0) hm (mem_succOrdM.mpr (Or.inl rfl))
        exact heq.symm.trans hgm
      · rintro ⟨hm, hc, hu, h0⟩
        have hgf : DefFn1 N (fun j => linCombM F dim j (xs 1) (xs 2)) :=
          (DefFn2.fix_left defFn2_appM (linCombSeqM F dim (xs 1) (xs 2))).comp defFn1_sndM
        have hmem : ∀ j : N, j ∈ₘ succOrdM (xs 0) → linCombM F dim j (xs 1) (xs 2) ∈ₘ funsM dim
          F.R := fun j hj => by
          have hjω := omegaM_isOrdinal.1 (succOrdM (xs 0)) (mem_omegaM_succ hm) j hj
          have hjsub : j ⊆ₘ xs 0 := by
            rcases mem_succOrdM.mp hj with heq | hlt
            · rw [heq]; exact subM_refl (xs 0)
            · exact (isOrdinalM_mem omegaM_isOrdinal hm).1 j hlt
          exact mem_funsM.mpr (linCombM_isFunc F hm hc hu j hjsub hjω)
        let g := mkFuncM (succOrdM (xs 0)) hgf
        have hg_app : ∀ j : N, j ∈ₘ succOrdM (xs 0) → (g ⬝ₘ j) = linCombM F dim j (xs 1) (xs 2) :=
          fun j hj => mkFuncM_app hgf hmem hj
        refine ⟨⟨hm, hc, hu⟩, g, mkFuncM_isFunc hgf hmem, ?_, ?_, ?_⟩
        · have h0in : emptyM N ∈ₘ succOrdM (xs 0) := by
            rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero)
                (isOrdinalM_mem omegaM_isOrdinal hm) with h | h | h
            · exact mem_succOrdM.mpr (Or.inr h)
            · exact mem_succOrdM.mpr (Or.inl h)
            · exact (notMem_emptyM _ h).elim
          exact (hg_app _ h0in).trans (linCombM_zero F dim (xs 1) (xs 2))
        · intro i hi
          have hiω := omegaM_isOrdinal.1 (xs 0) hm i hi
          have hsi_in : succOrdM i ∈ₘ succOrdM (xs 0) := by
            have hmord := isOrdinalM_mem omegaM_isOrdinal hm
            have hsi_ord := isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hiω)
            rcases ord_trichotomy hsi_ord hmord with hlt | heq | hgt
            · exact mem_succOrdM.mpr (Or.inr hlt)
            · exact mem_succOrdM.mpr (Or.inl heq)
            · rcases mem_succOrdM.mp hgt with rfl | hmi
              · exact (mem_irreflM _ hi).elim
              · exact (mem_irreflM _ (hmord.1 i hi _ hmi)).elim
          exact (hg_app _ hsi_in).trans ((linCombM_succ F dim (xs 1) (xs 2) hiω).trans
            (by rw [← hg_app i (mem_succOrdM.mpr (Or.inr hi))]; rfl))
        · exact (hg_app _ (mem_succOrdM.mpr (Or.inl rfl))).trans h0
  -- Assemble `hP` cleanly from `hlc_def`!
  have hli : Def2 N (fun m u => m ∈ₘ omegaM N → IsFuncM u m (funsM dim F.R) →
      ∀ c : N, IsFuncM c m F.R → linCombM F dim m c u = vZeroM F dim → ∀ j : N, j ∈ₘ m →
        (c ⬝ₘ j) = F.zero) := by
    have hall_j : Def3 N (fun m c _ => ∀ j : N, j ∈ₘ m → (c ⬝ₘ j) = F.zero) :=
      Def3.of_def2_01 (Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp
        (Def3.of_def2_12 (Def2.of_def3_third F.zero defFn2_appM))))
    have h3 : Def3 N (fun m u c =>
        (m ∈ₘ omegaM N ∧ IsFuncM c m F.R ∧ IsFuncM u m (funsM dim F.R) ∧ linCombM F dim m c u =
          vZeroM F dim) →
        ∀ j : N, j ∈ₘ m → (c ⬝ₘ j) = F.zero) :=
      ((Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) hlc_def).iff_of_equiv
        fun _ => by simp).imp
        ((Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) hall_j).iff_of_equiv
          fun _ => by simp)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun m u => by
      constructor
      · intro h hm hu c hc h0; exact h c ⟨hm, hc, hu, h0⟩
      · intro h c ⟨hm, hc, hu, h0⟩; exact h hm hu c hc h0
  have hsupp : Def3 N (fun k m u => ∀ j : N, j ∈ₘ m → ∀ t : N, t ∈ₘ dim → ¬ (t ∈ₘ k) →
    ((u ⬝ₘ j) ⬝ₘ t) = F.zero) := by
    have h5 : Definable N (k := 5) (fun zs =>
        zs 3 ∈ₘ zs 1 → zs 4 ∈ₘ dim → ¬ (zs 4 ∈ₘ zs 0) → ((zs 2 ⬝ₘ zs 3) ⬝ₘ zs 4) = F.zero) := by
      have hval : Definable N (k := 5) (fun zs => ((zs 2 ⬝ₘ zs 3) ⬝ₘ zs 4) = F.zero) :=
        (Definable.ex ((Definable.reindex (g := (![2, 3, 5] : Fin 3 → Fin 6)) defFn2_appM).and
          (Definable.reindex (g := (![5, 4] : Fin 2 → Fin 6)) (Def2.of_def3_third F.zero
            defFn2_appM))))
          |>.iff_of_equiv fun xs => by
            constructor
            · rintro ⟨uj, huj, h0⟩; change (xs 2 ⬝ₘ xs 3) = uj at huj; subst huj; exact h0
            · intro h; exact ⟨_, rfl, h⟩
      exact (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 5)) Def2.mem).imp
        ((Definable.reindex (g := (![4] : Fin 1 → Fin 5)) (Def1.mem_const dim)).imp
          ((Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5)) Def2.mem.not).imp hval))
    exact (Definable.all (Definable.all h5)).iff_of_equiv fun xs =>
      ⟨fun h j hj t ht hnot => h j t hj ht hnot, fun h j t hj ht hnot => h j hj t ht hnot⟩
  have hbody : Def3 N (fun k m u =>
      (m ∈ₘ omegaM N → IsFuncM u m (funsM dim F.R) →
        ∀ c : N, IsFuncM c m F.R → linCombM F dim m c u = vZeroM F dim → ∀ j : N, j ∈ₘ m →
          (c ⬝ₘ j) = F.zero) →
      (∀ j : N, j ∈ₘ m → ∀ t : N, t ∈ₘ dim → ¬ (t ∈ₘ k) → ((u ⬝ₘ j) ⬝ₘ t) = F.zero) →
      m ∈ₘ omegaM N → IsFuncM u m (funsM dim F.R) → m ⊆ₘ k) :=
    (Def3.of_def2_12 hli).imp (hsupp.imp
      ((Def3.of_def1_1 (Def1.mem_const (omegaM N))).imp
        ((Def3.of_def2_12 ((Def2.of_def3_third (funsM dim F.R) (def3_isFuncM (M := N))).swap)).imp
          (Def3.of_def2_01 def2_subM.swap))))
  exact ((Def1.of_def2_right dim def2_subM).imp (Def1.all_of_def2 (Def2.all_of_def3
    hbody))).iff_of_equiv fun k => by
    constructor
    · intro h hkd m u hm hu hli' hsp; exact h hkd m u (fun _ _ => hli') hsp hm hu
    · intro h hkd m u hli' hsp hm hu; exact h hkd m u hm hu (hli' hm hu) hsp

private noncomputable def swapIndex (r m j : N) : N := by
  classical
  exact if j = r then m else if j = m then r else j

private lemma sumM_swapIndex (F : CompleteOrderedFieldM N) {r m' : N}
    (hm' : m' ∈ₘ omegaM N) (hr : r ∈ₘ succOrdM m') :
    let swapIdx := swapIndex r m'
    ∀ f g : N, IsFuncM f (succOrdM m') F.R → IsFuncM g (succOrdM m') F.R →
      (∀ j : N, j ∈ₘ succOrdM m' → (f ⬝ₘ j) = (g ⬝ₘ swapIdx j)) →
      sumM F (succOrdM m') f = sumM F (succOrdM m') g := by
  intro swapIdx f g hf hg hfg
  have hm'_in : m' ∈ₘ succOrdM m' := mem_succOrdM.mpr (Or.inl rfl)
  by_cases hrm : r = m'
  · refine sumM_congr F (mem_omegaM_succ hm') hf hg fun j hj => ?_
    rw [hfg j hj]; congr 1; dsimp only [swapIdx, swapIndex]; classical rw [hrm]; by_cases h : j =
      m' <;> simp [h]
  -- `f - g` is supported ONLY on `{r, m'}` where `(f-g)(r) = g(m') - g(r)` and
  -- `(f-g)(m') = g(r) - g(m')`!
  · -- Use `sumM_add` with `d(j) = f(j) - g(j)` and show `sumM (succ m') d = (g(m') -
    -- g(r)) + (g(r) - g(m')) = 0`!
    let d := vSubM F (succOrdM m') f g
    have hd : IsFuncM d (succOrdM m') F.R := vSubM_isFunc F hf hg
    have hd_m' : (d ⬝ₘ m') = ((⟨g ⬝ₘ r, appM_mem hg hr⟩ : ElemM F) - ⟨g ⬝ₘ m',
      appM_mem hg hm'_in⟩).val := by
      have hsub := vSubM_app F hf hg hm'_in
      have hfm' : (f ⬝ₘ m') = (g ⬝ₘ r) := by
        rw [hfg m' hm'_in]; congr 1; dsimp only [swapIdx, swapIndex]; classical simp [Ne.symm hrm]
      exact congrArg ElemM.val (hsub.trans (by congr 1; exact ElemM.ext hfm'))
    have hr_m' : r ∈ₘ m' := by
      rcases mem_succOrdM.mp hr with heq | hlt
      · exact (hrm heq).elim
      · exact hlt
    have hd_r : (d ⬝ₘ r) = ((⟨g ⬝ₘ m', appM_mem hg hm'_in⟩ : ElemM F) - ⟨g ⬝ₘ r,
      appM_mem hg hr⟩).val := by
      have hsub := vSubM_app F hf hg hr
      have hfr : (f ⬝ₘ r) = (g ⬝ₘ m') := by
        rw [hfg r hr]; congr 1; dsimp only [swapIdx, swapIndex]; classical simp
      exact congrArg ElemM.val (hsub.trans (by congr 1; exact ElemM.ext hfr))
    have hd_other : ∀ j : N, j ∈ₘ m' → j ≠ r → (d ⬝ₘ j) = F.zero := fun j hj hne => by
      have hj_s := mem_succOrdM.mpr (Or.inr hj)
      have hne_m' : j ≠ m' := fun h => mem_irreflM m' (h ▸ hj)
      have hfj : (f ⬝ₘ j) = (g ⬝ₘ j) := by
        rw [hfg j hj_s]; congr 1; dsimp only [swapIdx, swapIndex]; classical simp [hne, hne_m']
      have hsub := vSubM_app F hf hg hj_s
      have hfeq : (⟨f ⬝ₘ j, appM_mem hf hj_s⟩ : ElemM F) = ⟨g ⬝ₘ j, appM_mem hg hj_s⟩
        := ElemM.ext hfj
      have h0 : (⟨f ⬝ₘ j, appM_mem hf hj_s⟩ : ElemM F) - ⟨g ⬝ₘ j, appM_mem hg hj_s⟩ =
        0 := by
        rw [hfeq, sub_self]
      exact congrArg ElemM.val (hsub.trans h0)
    have hdm_dom : m' ∈ₘ domM d := by rw [domM_eq_of_isFuncM hd]; exact hm'_in
    let d' := mkFuncM m' (f := fun j => d ⬝ₘ j) (DefFn2.fix_left defFn2_appM d)
    have hd' : IsFuncM d' m' F.R := mkFuncM_isFunc _ fun j hj => appM_mem hd
      (mem_succOrdM.mpr (Or.inr hj))
    have hsum_d_m' : sumM F m' d = (d ⬝ₘ r) := by
      have heq_s : sumM F m' d = sumM F m' d' := by
        have hQ : Def1 N (fun j => j ⊆ₘ m' → sumM F j d = sumM F j d') :=
          (Def1.of_def2_right m' def2_subM).imp
            ((Def1.ex_of_def2 (((DefFn2.fix_left defFn2_appM (sumSeqM F d)).comp
              defFn1_sndM).and
              ((DefFn2.fix_left defFn2_appM (sumSeqM F d')).comp
                defFn1_sndM))).iff_of_equiv fun j =>
              ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩)
        refine omegaM_ind hQ (fun _ => by rw [sumM_zero, sumM_zero]) (fun i hi ih hsi
          => by
          have him' := hsi i (mem_succOrdM.mpr (Or.inl rfl))
          have hisub : i ⊆ₘ m' := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
          have hi_dom : i ∈ₘ domM d := by
            rw [domM_eq_of_isFuncM hd]
            exact mem_succOrdM.mpr (Or.inr him')
          have hi_dom' : i ∈ₘ domM d' := by
            rw [domM_eq_of_isFuncM hd']
            exact him'
          rw [sumM_succ_of_mem F hi hi_dom, sumM_succ_of_mem F hi hi_dom',
            ih hisub, mkFuncM_app' hd' him'])
          m' hm' (subM_refl m')
      rw [heq_s, sumM_single F hm' hd' hr_m' fun j hj hne => by
        rw [mkFuncM_app' hd' hj]; exact hd_other j hj hne, mkFuncM_app' hd' hr_m']
    have hsum_d0 : sumElem F (mem_omegaM_succ hm') hd = 0 := by
      apply ElemM.ext
      change sumM F (succOrdM m') d = F.zero
      rw [sumM_succ_of_mem F hm' hdm_dom, hsum_d_m', hd_r, hd_m']
      let gr : ElemM F := ⟨g ⬝ₘ r, appM_mem hg hr⟩
      let gm : ElemM F := ⟨g ⬝ₘ m', appM_mem hg hm'_in⟩
      exact congrArg ElemM.val (show (gm - gr) + (gr - gm) = 0 by ring)
    have hadd_fg := sumM_add F (mem_omegaM_succ hm') hg hd hf fun j hj => by
      have hs := vSubM_app F hf hg hj
      exact congrArg ElemM.val (show ⟨f ⬝ₘ j, appM_mem hf hj⟩ =
        ⟨g ⬝ₘ j, appM_mem hg hj⟩ + ⟨d ⬝ₘ j, appM_mem hd hj⟩ by rw [hs]; ring)
    rw [hsum_d0, add_zero] at hadd_fg
    exact congrArg ElemM.val hadd_fg

private lemma rankOneElimination_isLinIndep (F : CompleteOrderedFieldM N)
    {dim m' r u u_sw u' v s : N} (hdim : dim ∈ₘ omegaM N)
    (hm' : m' ∈ₘ omegaM N) (hr : r ∈ₘ succOrdM m')
    (hu : IsFuncM u (succOrdM m') (funsM dim F.R))
    (hli : ∀ c : N, IsFuncM c (succOrdM m') F.R →
      linCombM F dim (succOrdM m') c u = vZeroM F dim →
      ∀ j : N, j ∈ₘ succOrdM m' → (c ⬝ₘ j) = F.zero)
    (hu_sw : IsFuncM u_sw (succOrdM m') (funsM dim F.R))
    (hu' : IsFuncM u' m' (funsM dim F.R))
    (hu'_app : ∀ j : N, j ∈ₘ m' → (u' ⬝ₘ j) = (u_sw ⬝ₘ j))
    (hv : IsFuncM v m' (funsM dim F.R))
    (hs : IsFuncM s m' F.R) (hw : IsFuncM (u_sw ⬝ₘ m') dim F.R)
    (hv_app : ∀ j : N, j ∈ₘ m' →
      (v ⬝ₘ j) = vAddM F dim (u' ⬝ₘ j) (vScaleM F dim (s ⬝ₘ j) (u_sw ⬝ₘ m'))) :
    let swapIdx := swapIndex r m'
    DefFn1 N swapIdx →
    (∀ j : N, j ∈ₘ succOrdM m' → swapIdx j ∈ₘ succOrdM m') →
    (∀ j : N, swapIdx (swapIdx j) = j) →
    (∀ j : N, j ∈ₘ succOrdM m' → (u_sw ⬝ₘ j) = (u ⬝ₘ swapIdx j)) →
    ∀ c : N, IsFuncM c m' F.R → linCombM F dim m' c v = vZeroM F dim →
      ∀ j : N, j ∈ₘ m' → (c ⬝ₘ j) = F.zero := by
  intro swapIdx hswap_def hswap_in hswap_invol hu_sw_app c hc h0
  have hm'_in : m' ∈ₘ succOrdM m' := mem_succOrdM.mpr (Or.inl rfl)
  let w := u_sw ⬝ₘ m'
  have hlin := linCombM_add_rank1 F hdim hm' hc hu' hv hs hw hv_app
  rw [h0] at hlin
  -- Extend `c` to `c_ext : succOrdM m' → F.R` with `c_ext(m') = dotM m' c s`, then
  -- un-swap to `c_orig`!
  let c_ext := insertM (opairM m' (dotM F m' c s)) c
  have hc_ext : IsFuncM c_ext (succOrdM m') F.R := by
    refine ⟨fun p hp => ?_, fun j hj => ?_⟩
    · rcases mem_insertM.mp hp with rfl | hp'
      · exact opairM_mem_prodM.mpr ⟨hm'_in, dotM_mem F hm' hc hs⟩
      · rcases mem_prodM.mp (hc.1 p hp') with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hi), hy⟩
    · rcases mem_succOrdM.mp hj with hjeq | hjm
      · rw [hjeq]; refine ⟨dotM F m' c s, dotM_mem F hm' hc hs, mem_insertM.mpr
        (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with hop | hy'
        · exact (opairM_inj hop).2
        · exact (mem_irreflM m' (opairM_mem_prodM.mp (hc.1 _ hy')).1).elim
      · obtain ⟨y, hy, hiy, huniq⟩ := hc.2 j hjm
        refine ⟨y, hy, mem_insertM.mpr (Or.inr hiy), fun y' hy' => ?_⟩
        rcases mem_insertM.mp hy' with hop | hy'0
        · exact (mem_irreflM m' ((opairM_inj hop).1 ▸ hjm)).elim
        · exact huniq y' hy'0
  have hc_ext_m' : (c_ext ⬝ₘ m') = dotM F m' c s := appM_eq_of_mem hc_ext (mem_insertM.mpr
    (Or.inl rfl))
  have hc_ext_old : ∀ j : N, j ∈ₘ m' → (c_ext ⬝ₘ j) = (c ⬝ₘ j) := fun j hj =>
    appM_eq_of_mem hc_ext (mem_insertM.mpr (Or.inr (opairM_appM_mem hc hj)))
  have hlc_ext0 : linCombM F dim (succOrdM m') c_ext u_sw = vZeroM F dim := by
    rw [linCombM_succ F dim c_ext u_sw hm', hc_ext_m']
    have hpref_eq : linCombM F dim m' c_ext u_sw = linCombM F dim m' c u' := by
      have hQ : Def1 N (fun j => j ⊆ₘ m' → linCombM F dim j c_ext u_sw = linCombM F dim j
        c u') :=
        (Def1.of_def2_right m' def2_subM).imp
          ((Def1.ex_of_def2 (((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c_ext
            u_sw)).comp defFn1_sndM).and
            ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim c u')).comp
              defFn1_sndM))).iff_of_equiv fun j =>
            ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩)
      refine omegaM_ind hQ (fun _ => by rw [linCombM_zero, linCombM_zero]) (fun i hi ih
        hsi => ?_) m' hm' (subM_refl m')
      have him' := hsi i (mem_succOrdM.mpr (Or.inl rfl))
      have hisub : i ⊆ₘ m' := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
      rw [linCombM_succ F dim c_ext u_sw hi, linCombM_succ F dim c u' hi, ih hisub,
          hc_ext_old i him', hu'_app i him']
    rw [hpref_eq]; exact hlin.symm
  -- Un-swap `c_ext` back to `c_orig(j) = c_ext(swapIdx j)`: `linCombM (succ m') c_orig u
  -- = linCombM (succ m') c_ext u_sw = 0`!
  let c_orig := mkFuncM (succOrdM m') (f := fun j => c_ext ⬝ₘ swapIdx j)
    (hswap_def.comp (DefFn2.fix_left defFn2_appM c_ext))
  have hc_orig : IsFuncM c_orig (succOrdM m') F.R :=
    mkFuncM_isFunc _ fun j hj => appM_mem hc_ext (hswap_in j hj)
  have hlc_orig0 : linCombM F dim (succOrdM m') c_orig u = vZeroM F dim := by
    -- Both sums have the exact same summands (just positions `r` and `m'` swapped)!
    refine funcM_ext (linCombM_isFunc_self F (mem_omegaM_succ hm') hc_orig hu)
      (vZeroM_isFunc F dim) fun t ht => ?_
    rw [vZeroM_app F ht]
    -- Prove coordinatewise sum invariance under transposition `(r, m')`!
    -- Apply `hswap_sum` to the coordinate-`t` summands of `linCombM c_orig u` and
    -- `linCombM c_ext u_sw`!
    let f_o := mkFuncM (succOrdM m') (f := fun j => F.mul ⬝ₘ opairM (c_orig ⬝ₘ j)
      ((u ⬝ₘ j) ⬝ₘ t)) (by
      have h5 : Definable N (k := 5) (fun zs =>
          (c_orig ⬝ₘ zs 0) = zs 2 ∧ (u ⬝ₘ zs 0) = zs 3 ∧ (zs 3 ⬝ₘ t) = zs 4 ∧
          (F.mul ⬝ₘ opairM (zs 2) (zs 4)) = zs 1) :=
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
          c_orig)).and
          ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left
            defFn2_appM u)).and
            ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_right
              defFn2_appM t)).and
              (Definable.reindex (g := (![2, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_mulF
                F))))
      exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨cj, uj, ujt, h1, h2, h3, h4⟩
          change (c_orig ⬝ₘ xs 0) = cj at h1; change (u ⬝ₘ xs 0) = uj at h2; change
            (uj ⬝ₘ t) = ujt at h3
          subst h1; subst h2; subst h3; exact h4
        · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
    have hf_o : IsFuncM f_o (succOrdM m') F.R := mkFuncM_isFunc _ fun j hj =>
      appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc_orig hj, appM_mem (mem_funsM.mp
        (appM_mem hu hj)) ht⟩)
    let f_s := mkFuncM (succOrdM m') (f := fun j => F.mul ⬝ₘ opairM (c_ext ⬝ₘ j)
      ((u_sw ⬝ₘ j) ⬝ₘ t)) (by
      have h5 : Definable N (k := 5) (fun zs =>
          (c_ext ⬝ₘ zs 0) = zs 2 ∧ (u_sw ⬝ₘ zs 0) = zs 3 ∧ (zs 3 ⬝ₘ t) = zs 4 ∧
          (F.mul ⬝ₘ opairM (zs 2) (zs 4)) = zs 1) :=
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
          c_ext)).and
          ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left
            defFn2_appM u_sw)).and
            ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_right
              defFn2_appM t)).and
              (Definable.reindex (g := (![2, 4, 1] : Fin 3 → Fin 5)) (ElemM.defFn2_mulF
                F))))
      exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨cj, uj, ujt, h1, h2, h3, h4⟩
          change (c_ext ⬝ₘ xs 0) = cj at h1; change (u_sw ⬝ₘ xs 0) = uj at h2; change
            (uj ⬝ₘ t) = ujt at h3
          subst h1; subst h2; subst h3; exact h4
        · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
    have hf_s : IsFuncM f_s (succOrdM m') F.R := mkFuncM_isFunc _ fun j hj =>
      appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨appM_mem hc_ext hj, appM_mem (mem_funsM.mp
        (appM_mem hu_sw hj)) ht⟩)
    have hdo := (linCombM_app_coord F hdim (mem_omegaM_succ hm') hc_orig hu ht).trans
      (dotElem_linComb_left F hdim (mem_omegaM_succ hm') hc_orig hu (eVecM_isFunc F dim t)
        hf_o fun j hj => by
        rw [mkFuncM_app' hf_o hj]
        have h : dotM F dim (u ⬝ₘ j) (eVecM F dim t) = ((u ⬝ₘ j) ⬝ₘ t) :=
          congrArg ElemM.val (dotElem_eVec F hdim (mem_funsM.mp (appM_mem hu hj)) ht)
        rw [h])
    have hds := (linCombM_app_coord F hdim (mem_omegaM_succ hm') hc_ext hu_sw ht).trans
      (dotElem_linComb_left F hdim (mem_omegaM_succ hm') hc_ext hu_sw (eVecM_isFunc F dim
        t) hf_s fun j hj => by
        rw [mkFuncM_app' hf_s hj]
        have h : dotM F dim (u_sw ⬝ₘ j) (eVecM F dim t) = ((u_sw ⬝ₘ j) ⬝ₘ t) :=
          congrArg ElemM.val (dotElem_eVec F hdim (mem_funsM.mp (appM_mem hu_sw hj)) ht)
        rw [h])
    have hsum_eq := sumM_swapIndex F hm' hr f_o f_s hf_o hf_s fun j hj => by
      rw [mkFuncM_app' hf_o hj, mkFuncM_app' hf_s (hswap_in j hj), mkFuncM_app' hc_orig hj,
          hu_sw_app (swapIdx j) (hswap_in j hj), hswap_invol j]
    have h0s : (linCombM F dim (succOrdM m') c_ext u_sw ⬝ₘ t) = F.zero := by
      rw [hlc_ext0, vZeroM_app F ht]
    exact (congrArg ElemM.val hdo).trans (hsum_eq.trans ((congrArg ElemM.val
      hds).symm.trans h0s))
  have hall_orig := hli c_orig hc_orig hlc_orig0
  intro j hj
  have h1 := hall_orig (swapIdx j) (hswap_in j (mem_succOrdM.mpr (Or.inr hj)))
  rw [mkFuncM_app' hc_orig (hswap_in j (mem_succOrdM.mpr (Or.inr hj))), hswap_invol j,
    hc_ext_old j hj] at h1
  exact h1

/-- **Steinitz Exchange Bound**: any linearly independent `m`-tuple in `funsM dim F.R` supported on
coordinates `< k` (`k ⊆ dim`) satisfies `m ⊆ k`! -/
lemma linIndep_le_support (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    ∀ k : N, k ∈ₘ omegaM N → k ⊆ₘ dim →
      ∀ m u : N, m ∈ₘ omegaM N → IsLinIndepM F dim m u →
        (∀ j : N, j ∈ₘ m → ∀ t : N, t ∈ₘ dim → ¬ (t ∈ₘ k) → ((u ⬝ₘ j) ⬝ₘ t) = F.zero) →
        m ⊆ₘ k := by
  have hP := def1_linIndep_support F dim
  intro k hk hkd m u hm hli hsupp
  refine omegaM_ind hP (fun _ m u hm hu hli hsupp => ?_) (fun k' hk' ih hsk m u hm hu hli hsupp =>
    ?_) k hk hkd m u hm hli.1 hli.2 hsupp
  · -- Base case `k = 0`: every `u(j) = 0`, so `m = 0`.
    intro j hj
    have he := eVecM_isFunc F m j
    have h0 : linCombM F dim m (eVecM F m j) u = vZeroM F dim :=
      funcM_ext (linCombM_isFunc_self F hm he hu) (vZeroM_isFunc F dim) fun t ht => by
        rw [vZeroM_app F ht]
        exact linCombM_coord_zero F hdim hm he hu ht fun i hi => hsupp i hi t ht (notMem_emptyM t)
    have h1 := hli (eVecM F m j) he h0 j hj
    rw [eVecM_app_eq F hj] at h1
    exact (F.zero_ne_one h1.symm).elim
  · -- Successor step `k' → succOrdM k'`:
    have hk'd : k' ∈ₘ dim := hsk k' (mem_succOrdM.mpr (Or.inl rfl))
    have hk'sub : k' ⊆ₘ dim := fun z hz => hsk z (mem_succOrdM.mpr (Or.inr hz))
    by_cases hm0 : m = emptyM N
    · rw [hm0]; exact fun z hz => (notMem_emptyM z hz).elim
    · -- Check whether all `u(j)` vanish at coordinate `k'`.
      by_cases hall0 : ∀ j : N, j ∈ₘ m → ((u ⬝ₘ j) ⬝ₘ k') = F.zero
      · have hle := ih hk'sub m u hm hu hli fun j hj t ht hnot => by
          by_cases htk : t = k'
          · rw [htk]; exact hall0 j hj
          · refine hsupp j hj t ht ?_
            intro h
            rcases mem_succOrdM.mp h with rfl | h'
            · exact htk rfl
            · exact hnot h'
        exact fun z hz => mem_succOrdM.mpr (Or.inr (hle z hz))
      · push Not at hall0
        rcases hall0 with ⟨r, hr, hrne⟩
        -- Write `m = succOrdM m'`!
        have hpred : ∃ m' : N, m' ∈ₘ omegaM N ∧ m = succOrdM m' := by
          have hQ : Def1 N (fun n => n ≠ emptyM N → ∃ m' : N, m' ∈ₘ omegaM N ∧ n = succOrdM m') :=
            (Def1.eq_const (emptyM N)).not.imp
              (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
                (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
          exact omegaM_ind hQ (fun h => (h rfl).elim) (fun a ha _ _ => ⟨a, ha, rfl⟩) m hm hm0
        rcases hpred with ⟨m', hm', rfl⟩
        have hm'_in : m' ∈ₘ succOrdM m' := mem_succOrdM.mpr (Or.inl rfl)
        -- Swap index `r` with `m'` to get `u_sw : succOrdM m' → F.R^dim` with `u_sw(m')(k') ≠ 0`!
        let swapIdx := swapIndex r m'
        have hswap_def : DefFn1 N swapIdx := by
          have c1 : Def2 N (fun j y => j = r ∧ y = m') :=
            (Def2.of_def1_left (Def1.eq_const r)).and (Def2.of_def1_right (Def1.eq_const m'))
          have c2 : Def2 N (fun j y => (j ≠ r ∧ j = m') ∧ y = r) :=
            (Def2.of_def1_left ((Def1.eq_const r).not.and (Def1.eq_const m'))).and
              (Def2.of_def1_right (Def1.eq_const r))
          have c3 : Def2 N (fun j y => (j ≠ r ∧ j ≠ m') ∧ y = j) :=
            (Def2.of_def1_left ((Def1.eq_const r).not.and (Def1.eq_const m').not)).and Def2.eq.swap
          exact ((c1.or c2).or c3).iff_of_equiv fun j y => by
            classical by_cases h1 : j = r <;> by_cases h2 : j = m' <;> by_cases h3 : r = m' <;>
              simp [swapIdx, swapIndex, h1, h2, h3, Ne.symm, eq_comm]
        have hswap_in : ∀ j : N, j ∈ₘ succOrdM m' → swapIdx j ∈ₘ succOrdM m' := fun j hj => by
          classical dsimp only [swapIdx, swapIndex]; split_ifs <;> assumption
        have hswap_invol : ∀ j : N, swapIdx (swapIdx j) = j := fun j => by
          classical dsimp only [swapIdx, swapIndex]
          by_cases h1 : j = r
          · rw [h1]; by_cases h2 : m' = r <;> simp [h2]
          · by_cases h2 : j = m'
            · rw [h2]; simp
            · simp [h1, h2]
        let u_sw := mkFuncM (succOrdM m') (f := fun j => u ⬝ₘ swapIdx j)
          (hswap_def.comp (DefFn2.fix_left defFn2_appM u))
        have hu_sw : IsFuncM u_sw (succOrdM m') (funsM dim F.R) :=
          mkFuncM_isFunc _ fun j hj => appM_mem hu (hswap_in j hj)
        have hu_sw_app : ∀ j : N, j ∈ₘ succOrdM m' → (u_sw ⬝ₘ j) = (u ⬝ₘ swapIdx j) := fun j hj =>
          mkFuncM_app _ (fun i hi => appM_mem hu (hswap_in i hi)) hj
        have hwm'_eq : (u_sw ⬝ₘ m') = (u ⬝ₘ r) := by
          rw [hu_sw_app m' hm'_in]; dsimp only [swapIdx, swapIndex]
          classical by_cases hrm : m' = r <;> simp [hrm]
        let w := u_sw ⬝ₘ m'
        have hw : IsFuncM w dim F.R := mem_funsM.mp (appM_mem hu_sw hm'_in)
        have hwk_ne : (w ⬝ₘ k') ≠ F.zero := by dsimp only [w]; rw [hwm'_eq]; exact hrne
        let wk : ElemM F := ⟨w ⬝ₘ k', appM_mem hw hk'd⟩
        have hwk_el_ne : wk ≠ 0 := fun h => hwk_ne (congrArg ElemM.val h)
        -- Eliminate coordinate `k'` from `u_sw(j)` for `j ∈ m'`: `v(j) = u_sw(j) + (-
        -- (u_sw(j)(k') / wk)) • w`.
        let s : N := mkFuncM m' (f := fun j => F.mul ⬝ₘ opairM (-(wk⁻¹)).val ((u_sw ⬝ₘ j) ⬝ₘ k'))
          (by
          have h4 : Definable N (k := 4) (fun zs =>
              (u_sw ⬝ₘ zs 0) = zs 2 ∧ (zs 2 ⬝ₘ k') = zs 3 ∧ (F.mul ⬝ₘ opairM (-(wk⁻¹)).val (zs 3))
                = zs 1) :=
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM
              u_sw)).and
              ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) (DefFn2.fix_right defFn2_appM
                k')).and
                (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) (DefFn2.fix_left
                  (ElemM.defFn2_mulF F) (-(wk⁻¹)).val)))
          exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
            constructor
            · rintro ⟨uj, ujk, h1, h2, h3⟩; change (u_sw ⬝ₘ xs 0) = uj at h1; change (uj ⬝ₘ k') =
              ujk at h2
              subst h1; subst h2; exact h3
            · intro h; exact ⟨_, _, rfl, rfl, h⟩)
        have hs : IsFuncM s m' F.R := mkFuncM_isFunc _ fun j hj =>
          appM_mem F.mul_fn (opairM_mem_prodM.mpr ⟨(-(wk⁻¹)).mem,
            appM_mem (mem_funsM.mp (appM_mem hu_sw (mem_succOrdM.mpr (Or.inr hj)))) hk'd⟩)
        let u' := mkFuncM m' (f := fun j => u_sw ⬝ₘ j) (DefFn2.fix_left defFn2_appM u_sw)
        have hu' : IsFuncM u' m' (funsM dim F.R) :=
          mkFuncM_isFunc _ fun j hj => appM_mem hu_sw (mem_succOrdM.mpr (Or.inr hj))
        let v := mkFuncM m' (f := fun j => vAddM F dim (u' ⬝ₘ j) (vScaleM F dim (s ⬝ₘ j) w)) (by
          have h5 : Definable N (k := 5) (fun zs =>
              (u' ⬝ₘ zs 0) = zs 2 ∧ (s ⬝ₘ zs 0) = zs 3 ∧ vScaleM F dim (zs 3) w = zs 4 ∧
              vAddM F dim (zs 2) (zs 4) = zs 1) :=
            (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
              u')).and
              ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM
                s)).and
                ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_right
                  (defFn2_vScaleM F dim) w)).and
                  (Definable.reindex (g := (![2, 4, 1] : Fin 3 → Fin 5)) (defFn2_vAddM F dim))))
          exact (Definable.ex (Definable.ex (Definable.ex h5))).iff_of_equiv fun xs => by
            constructor
            · rintro ⟨uj, sj, sc, h1, h2, h3, h4⟩
              change (u' ⬝ₘ xs 0) = uj at h1; change (s ⬝ₘ xs 0) = sj at h2; change vScaleM F dim
                sj w = sc at h3
              subst h1; subst h2; subst h3; exact h4
            · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩)
        have hv : IsFuncM v m' (funsM dim F.R) := mkFuncM_isFunc _ fun j hj =>
          mem_funsM.mpr (vAddM_isFunc F (mem_funsM.mp (appM_mem hu' hj)) (vScaleM_isFunc F
            (appM_mem hs hj) hw))
        have hv_app : ∀ j : N, j ∈ₘ m' → (v ⬝ₘ j) = vAddM F dim (u' ⬝ₘ j) (vScaleM F dim
          (s ⬝ₘ j) w) :=
          fun j hj => mkFuncM_app _ (fun i hi => mem_funsM.mpr (vAddM_isFunc F (mem_funsM.mp
            (appM_mem hu' hi)) (vScaleM_isFunc F (appM_mem hs hi) hw))) hj
        -- Check `v` is supported on `< k'`!
        have hv_supp : ∀ j : N, j ∈ₘ m' → ∀ t : N, t ∈ₘ dim → ¬ (t ∈ₘ k') → ((v ⬝ₘ j) ⬝ₘ t) =
          F.zero := by
          intro j hj t ht hnot
          have huj := mem_funsM.mp (appM_mem hu' hj)
          rw [hv_app j hj, vAddM_app F huj (vScaleM_isFunc F (appM_mem hs hj) hw) ht,
              vScaleM_app F (appM_mem hs hj) hw ht]
          by_cases htk : t = k'
          · subst htk
            have hsj : (s ⬝ₘ j) = (F.mul ⬝ₘ opairM (-(wk⁻¹)).val ((u_sw ⬝ₘ j) ⬝ₘ t)) :=
              mkFuncM_app' hs hj
            have hu'j : (u' ⬝ₘ j) = (u_sw ⬝ₘ j) := mkFuncM_app' hu' hj
            rw [hsj, hu'j]
            let a : ElemM F := ⟨(u_sw ⬝ₘ j) ⬝ₘ t, appM_mem (mem_funsM.mp (appM_mem hu_sw
              (mem_succOrdM.mpr (Or.inr hj)))) ht⟩
            have h0 : a + (-(wk⁻¹) * a) * wk = 0 := by field_simp [hwk_el_ne]; ring
            exact congrArg ElemM.val h0
          · have hnot_sk : ¬ (t ∈ₘ succOrdM k') := fun h => by
              rcases mem_succOrdM.mp h with rfl | h'
              · exact htk rfl
              · exact hnot h'
            have hu'j : (u' ⬝ₘ j) = (u ⬝ₘ swapIdx j) := by
              rw [mkFuncM_app' hu' hj, hu_sw_app j (mem_succOrdM.mpr (Or.inr hj))]
            have hwt0 : (w ⬝ₘ t) = F.zero := by
              dsimp only [w]; rw [hwm'_eq]; exact hsupp r hr t ht hnot_sk
            rw [hu'j, hsupp (swapIdx j) (hswap_in j (mem_succOrdM.mpr (Or.inr hj))) t ht hnot_sk,
              hwt0]
            exact congrArg ElemM.val (show (0 : ElemM F) + ⟨s ⬝ₘ j, appM_mem hs hj⟩ * 0 = 0 by ring)
        -- Check `v` is linearly independent!
        have hv_li :=
          rankOneElimination_isLinIndep F hdim hm' hr hu hli hu_sw hu'
            (fun _ hj => mkFuncM_app' hu' hj) hv hs hw hv_app hswap_def hswap_in
            hswap_invol hu_sw_app
        have hm'_le : m' ⊆ₘ k' := ih hk'sub m' v hm' hv hv_li hv_supp
        intro z hz
        rcases mem_succOrdM.mp hz with rfl | hzm'
        · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm') (isOrdinalM_mem
          omegaM_isOrdinal hk')).mp hm'_le with hlt | heq
          · exact mem_succOrdM.mpr (Or.inr hlt)
          · exact mem_succOrdM.mpr (Or.inl heq)
        · exact mem_succOrdM.mpr (Or.inr (hm'_le z hzm'))

/-- Any orthonormal `m`-tuple in `funsM dim F.R` satisfies `m ⊆ dim`. -/
lemma orthonormal_le_dim (F : CompleteOrderedFieldM N) {dim m u : N}
    (hdim : dim ∈ₘ omegaM N) (hm : m ∈ₘ omegaM N) (hu : IsOrthonormalM F dim m u) :
    m ⊆ₘ dim :=
  linIndep_le_support F hdim dim hdim (subM_refl dim) m u hm (hu.isLinIndep F hdim hm)
    (fun _ _ _ ht hnot => (hnot ht).elim)

private lemma isFuncM_of_mem_funsM_sub_field (F : CompleteOrderedFieldM N) {x dim K : N}
    (hK : K ⊆ₘ F.R) (hx : x ∈ₘ funsM dim K) : IsFuncM x dim F.R := by
  obtain ⟨hsub, hex⟩ := mem_funsM.mp hx
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rcases mem_prodM.mp (hsub p hp) with ⟨i, hi, y, hy, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hK y hy⟩
  · obtain ⟨y, hy, hmem, huniq⟩ := hex i hi
    exact ⟨y, hK y hy, hmem, huniq⟩

/-- **Internal Gram–Schmidt**: for any Euclidean subfield `K` and any `K`-subspace `W ⊆ funsM dim K`
(closed under `vZeroM`, `vAddM`, `vScaleM` by `K`), there exist `m ∈ ω` (`m ⊆ dim`) and an
  orthonormal
`m`-tuple `u : m → W` spanning `W`: `∀ w ∈ W, w = projM u w`! -/
theorem exists_max_orthonormalM (F : CompleteOrderedFieldM N) {dim K W : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K)
    (hW_sub : W ⊆ₘ funsM dim K)
    (hW_add : ∀ x y : N, x ∈ₘ W → y ∈ₘ W → vAddM F dim x y ∈ₘ W)
    (hW_scale : ∀ c x : N, c ∈ₘ K → x ∈ₘ W → vScaleM F dim c x ∈ₘ W) :
    ∃ m u : N, m ∈ₘ omegaM N ∧ m ⊆ₘ dim ∧ IsOrthonormalM F dim m u ∧
      (∀ j : N, j ∈ₘ m → (u ⬝ₘ j) ∈ₘ W) ∧
      ∀ w : N, w ∈ₘ W → w = projM F hdim m u w := by
  have hKR_fn : ∀ x : N, x ∈ₘ funsM dim K → IsFuncM x dim F.R :=
    fun _ hx => isFuncM_of_mem_funsM_sub_field F hK.1 hx
  -- `Bad m` := `m ∈ ω` and no orthonormal `m`-tuple lies in `W`.
  have hHas : Def1 N (fun m => ∃ u : N, IsOrthonormalM F dim m u ∧ ∀ j : N, j ∈ₘ m →
    (u ⬝ₘ j) ∈ₘ W) := by
    have hmem_W : Def2 N (fun u j => (u ⬝ₘ j) ∈ₘ W) :=
      (Definable.ex ((Definable.reindex (g := (![0, 1, 2] : Fin 3 → Fin 3)) defFn2_appM).and
        (Definable.reindex (g := (![2] : Fin 1 → Fin 3)) (Def1.mem_const W)))).iff_of_equiv
          fun xs => by
        constructor
        · rintro ⟨y, h1, h2⟩; change (xs 0 ⬝ₘ xs 1) = y at h1; rw [h1]; exact h2
        · intro h; exact ⟨xs 0 ⬝ₘ xs 1, rfl, h⟩
    have hWmem : Def2 N (fun m u => ∀ j : N, j ∈ₘ m → (u ⬝ₘ j) ∈ₘ W) :=
      Def2.all_of_def3 ((Def3.of_def2_02 Def2.mem.swap).imp (Def3.of_def2_12 hmem_W))
    exact Def1.ex_of_def2 ((def2_isOrthonormalM F hdim).and hWmem)
  have hBad : Def1 N (fun m => m ∈ₘ omegaM N ∧ ¬ ∃ u : N, IsOrthonormalM F dim m u ∧ ∀ j : N,
    j ∈ₘ m → (u ⬝ₘ j) ∈ₘ W) :=
    (Def1.mem_const (omegaM N)).and hHas.not
  have hBad_succ : ¬ ∃ u : N, IsOrthonormalM F dim (succOrdM dim) u ∧ ∀ j : N, j ∈ₘ succOrdM dim →
    (u ⬝ₘ j) ∈ₘ W := by
    rintro ⟨u, hu, _⟩
    have hle := orthonormal_le_dim F hdim (mem_omegaM_succ hdim) hu
    exact mem_irreflM dim (hle dim (mem_succOrdM.mpr (Or.inl rfl)))
  obtain ⟨m₀, _, ⟨hm₀ω, hm₀bad⟩, hm₀min⟩ :=
    ord_least hBad ⟨succOrdM dim, isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hdim),
      mem_omegaM_succ hdim, hBad_succ⟩
  have hm₀_ne0 : m₀ ≠ emptyM N := fun h0 => hm₀bad (by
    rw [h0]
    exact ⟨emptyM N, ⟨⟨fun p hp => (notMem_emptyM p hp).elim, fun j hj => (notMem_emptyM j
      hj).elim⟩,
      fun j hj => (notMem_emptyM j hj).elim, fun j hj => (notMem_emptyM j hj).elim⟩,
      fun j hj => (notMem_emptyM j hj).elim⟩)
  have hpred : ∃ m : N, m ∈ₘ omegaM N ∧ m₀ = succOrdM m := by
    have hQ : Def1 N (fun n => n ≠ emptyM N → ∃ m : N, m ∈ₘ omegaM N ∧ n = succOrdM m) :=
      (Def1.eq_const (emptyM N)).not.imp
        (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and
          (defFn1_succOrdM.swap.iff_of_equiv fun _ _ => eq_comm)))
    exact omegaM_ind hQ (fun h => (h rfl).elim) (fun a ha _ _ => ⟨a, ha, rfl⟩) m₀ hm₀ω hm₀_ne0
  rcases hpred with ⟨m, hmω, rfl⟩
  have hm_lt : m ∈ₘ succOrdM m := mem_succOrdM.mpr (Or.inl rfl)
  have hex : ∃ u : N, IsOrthonormalM F dim m u ∧ ∀ j : N, j ∈ₘ m → (u ⬝ₘ j) ∈ₘ W := by
    by_contra hnot; exact hm₀min m hm_lt ⟨hmω, hnot⟩
  rcases hex with ⟨u, hu, huW⟩
  refine ⟨m, u, hmω, orthonormal_le_dim F hdim hmω hu, hu, huW, fun w hwW => ?_⟩
  have hwR : IsFuncM w dim F.R := hKR_fn w (hW_sub w hwW)
  -- Show `projM u w ∈ W` (by `omegaM_ind`, since every `dotM (u j) w ∈ K`!).
  have hdot_in_K : ∀ x y : N, x ∈ₘ funsM dim K → y ∈ₘ funsM dim K → dotM F dim x y ∈ₘ K := by
    intro x y hxK hyK
    have hQ : Def1 N (fun i => i ⊆ₘ dim → sumM F i (vProdFnM F dim x y) ∈ₘ K) :=
      (Def1.of_def2_right dim def2_subM).imp
        ((Def1.mem_const K).comp_fn ((DefFn2.fix_left defFn2_appM (sumSeqM F (vProdFnM F dim x
          y))).comp defFn1_sndM))
    refine omegaM_ind hQ (fun _ => by rw [sumM_zero]; exact hK.2.1) (fun i hi ih hsi => ?_) dim
      hdim (subM_refl dim)
    have hid := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ dim := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    have hdom : i ∈ₘ domM (vProdFnM F dim x y) := by
      rw [domM_eq_of_isFuncM (vProdFnM_isFunc F (hKR_fn x hxK) (hKR_fn y hyK))]; exact hid
    rw [sumM_succ_of_mem F hi hdom, vProdFnM_app F (hKR_fn x hxK) (hKR_fn y hyK) hid]
    exact hK.2.2.2.1 _ _ (ih hisub) (hK.2.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hxK) hid) (appM_mem
      (mem_funsM.mp hyK) hid))
  have hproj_in_W : ∀ j : N, j ∈ₘ omegaM N → j ⊆ₘ m →
      linCombM F dim j (coeffVecM F hdim m u w) u = vZeroM F dim ∨
      linCombM F dim j (coeffVecM F hdim m u w) u ∈ₘ W := by
    have hQ : Def1 N (fun j => j ⊆ₘ m →
        linCombM F dim j (coeffVecM F hdim m u w) u = vZeroM F dim ∨
        linCombM F dim j (coeffVecM F hdim m u w) u ∈ₘ W) :=
      (Def1.of_def2_right m def2_subM).imp
        (((Def1.eq_const (vZeroM F dim)).or (Def1.mem_const W)).comp_fn
          ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim (coeffVecM F hdim m u w) u)).comp
            defFn1_sndM))
    refine fun j hj => omegaM_ind hQ (fun _ => Or.inl (linCombM_zero F dim _ _)) (fun i hi ih hsi
      => ?_) j hj
    have him := hsi i (mem_succOrdM.mpr (Or.inl rfl))
    have hisub : i ⊆ₘ m := fun z hz => hsi z (mem_succOrdM.mpr (Or.inr hz))
    rw [linCombM_succ F dim _ _ hi, coeffVecM_app F hdim hu.1 hwR him]
    have hciK : dotM F dim (u ⬝ₘ i) w ∈ₘ K := hdot_in_K _ _ (hW_sub _ (huW i him)) (hW_sub w hwW)
    have htermW : vScaleM F dim (dotM F dim (u ⬝ₘ i) w) (u ⬝ₘ i) ∈ₘ W := hW_scale _ _ hciK
      (huW i him)
    rcases ih hisub with h0 | hW'
    · right
      have h0eq : vAddM F dim (vZeroM F dim) (vScaleM F dim (dotM F dim (u ⬝ₘ i) w) (u ⬝ₘ i)) =
          vScaleM F dim (dotM F dim (u ⬝ₘ i) w) (u ⬝ₘ i) :=
        funcM_ext (vAddM_isFunc F (vZeroM_isFunc F dim) (vScaleM_isFunc F (hK.1 _ hciK)
          (mem_funsM.mp (appM_mem hu.1 him))))
          (vScaleM_isFunc F (hK.1 _ hciK) (mem_funsM.mp (appM_mem hu.1 him))) fun t ht => by
          rw [vAddM_app F (vZeroM_isFunc F dim) (vScaleM_isFunc F (hK.1 _ hciK) (mem_funsM.mp
            (appM_mem hu.1 him))) ht, vZeroM_app F ht]
          exact congrArg ElemM.val (zero_add (⟨vScaleM F dim (dotM F dim (u ⬝ₘ i) w) (u ⬝ₘ i) ⬝ₘ t,
            appM_mem (vScaleM_isFunc F (hK.1 _ hciK) (mem_funsM.mp (appM_mem hu.1 him))) ht⟩ :
              ElemM F))
      rw [h0, h0eq]; exact htermW
    · exact Or.inr (hW_add _ _ hW' htermW)
  let r := vSubM F dim w (projM F hdim m u w)
  have hrR : IsFuncM r dim F.R := vSubM_isFunc F hwR (projM_isFunc F hdim hmω hu.1 hwR)
  have hrW : r ∈ₘ W := by
    rcases hproj_in_W m hmω (subM_refl m) with h0 | hpW
    · have hreq : r = w := funcM_ext hrR hwR fun t ht => by
        have hs := vSubM_app F hwR (projM_isFunc F hdim hmω hu.1 hwR) ht
        have hp0 : (projM F hdim m u w ⬝ₘ t) = F.zero := by unfold projM; rw [h0, vZeroM_app F ht]
        exact congrArg ElemM.val (hs.trans (by
          have hp0' : (⟨projM F hdim m u w ⬝ₘ t, appM_mem (projM_isFunc F hdim hmω hu.1 hwR) ht⟩ :
            ElemM F) = 0 :=
            ElemM.ext hp0
          rw [hp0', sub_zero]))
      rw [hreq]; exact hwW
    · exact hW_add w _ hwW (hW_scale _ _ (hK.neg_mem hK.2.2.1) hpW)
  -- If `r ≠ 0`, normalize `e := (1 / √⟨r, r⟩) • r ∈ W` and extend `u` to `succOrdM m`,
  -- contradicting `hm₀bad`!
  by_contra hne
  have hr_ne0 : r ≠ vZeroM F dim := fun hr0 => hne (by
    have := vAddM_vSubM F hwR (projM_isFunc F hdim hmω hu.1 hwR)
    change vAddM F dim r (projM F hdim m u w) = w at this
    rw [hr0] at this
    have h0add : vAddM F dim (vZeroM F dim) (projM F hdim m u w) = projM F hdim m u w :=
      funcM_ext (vAddM_isFunc F (vZeroM_isFunc F dim) (projM_isFunc F hdim hmω hu.1 hwR))
        (projM_isFunc F hdim hmω hu.1 hwR) fun t ht => by
        rw [vAddM_app F (vZeroM_isFunc F dim) (projM_isFunc F hdim hmω hu.1 hwR) ht, vZeroM_app F
          ht]
        exact congrArg ElemM.val (zero_add (⟨projM F hdim m u w ⬝ₘ t, appM_mem (projM_isFunc F
          hdim hmω hu.1 hwR) ht⟩ : ElemM F))
    exact (this.symm.trans h0add))
  have hrr_pos : (0 : ElemM F) < dotElem F hdim r r hrR hrR :=
    lt_of_le_of_ne (dotElem_self_nonneg F hdim hrR)
      (fun h => hr_ne0 ((dotElem_self_eq_zero_iff F hdim hrR).mp h.symm))
  set normR : ElemM F := ElemM.sqrtM (dotElem F hdim r r hrR hrR)
  have hnorm_pos : (0 : ElemM F) < normR := by
    rcases lt_or_eq_of_le (ElemM.sqrtM_nonneg (dotElem F hdim r r hrR hrR)) with hlt | h0
    · exact hlt
    · exfalso; have hsq := ElemM.mul_self_sqrtM (le_of_lt hrr_pos)
      rw [← h0, zero_mul] at hsq; exact ne_of_lt hrr_pos hsq
  have hrrK : (dotElem F hdim r r hrR hrR).val ∈ₘ K := hdot_in_K r r (hW_sub r hrW) (hW_sub r hrW)
  have hinvK : normR⁻¹.val ∈ₘ K := hK.inv_mem (hK.sqrtM_mem hrrK (le_of_lt hrr_pos))
    (ne_of_gt hnorm_pos)
  let e := vScaleM F dim normR⁻¹.val r
  have heR : IsFuncM e dim F.R := vScaleM_isFunc F normR⁻¹.mem hrR
  have heW : e ∈ₘ W := hW_scale normR⁻¹.val r hinvK hrW
  have he_norm : dotM F dim e e = F.one := by
    have h1 : dotElem F hdim e e heR heR = 1 := by
      dsimp only [e]
      rw [dotElem_scale_left F normR⁻¹ hdim hrR heR, dotElem_comm F hdim hrR heR,
          dotElem_scale_left F normR⁻¹ hdim hrR hrR]
      have hsq : normR * normR = dotElem F hdim r r hrR hrR := ElemM.mul_self_sqrtM
        (le_of_lt hrr_pos)
      rw [← hsq]; field_simp [ne_of_gt hnorm_pos]
    exact congrArg ElemM.val h1
  have he_orth : ∀ j : N, j ∈ₘ m → dotM F dim e (u ⬝ₘ j) = F.zero := fun j hj => by
    have h1 : dotElem F hdim e (u ⬝ₘ j) heR (mem_funsM.mp (appM_mem hu.1 hj)) = 0 := by
      dsimp only [e]
      rw [dotElem_scale_left F normR⁻¹ hdim hrR _, dotElem_sub_proj_zero F hdim hmω hu hwR hj,
        mul_zero]
    exact congrArg ElemM.val h1
  let u₁ := insertM (opairM m e) u
  have hu₁ : IsFuncM u₁ (succOrdM m) (funsM dim F.R) := by
    refine ⟨fun p hp => ?_, fun j hj => ?_⟩
    · rcases mem_insertM.mp hp with rfl | hp'
      · exact opairM_mem_prodM.mpr ⟨hm_lt, mem_funsM.mpr heR⟩
      · rcases mem_prodM.mp (hu.1.1 p hp') with ⟨i, hi, y, hy, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inr hi), hy⟩
    · rcases mem_succOrdM.mp hj with hjeq | hjm
      · rw [hjeq]; refine ⟨e, mem_funsM.mpr heR, mem_insertM.mpr (Or.inl rfl), fun y hy => ?_⟩
        rcases mem_insertM.mp hy with hop | hy'
        · exact (opairM_inj hop).2
        · exact (mem_irreflM m (opairM_mem_prodM.mp (hu.1.1 _ hy')).1).elim
      · obtain ⟨y, hy, hiy, huniq⟩ := hu.1.2 j hjm
        refine ⟨y, hy, mem_insertM.mpr (Or.inr hiy), fun y' hy' => ?_⟩
        rcases mem_insertM.mp hy' with hop | hy'0
        · exact (mem_irreflM m ((opairM_inj hop).1 ▸ hjm)).elim
        · exact huniq y' hy'0
  have hu₁_m : (u₁ ⬝ₘ m) = e := appM_eq_of_mem hu₁ (mem_insertM.mpr (Or.inl rfl))
  have hu₁_old : ∀ j : N, j ∈ₘ m → (u₁ ⬝ₘ j) = (u ⬝ₘ j) := fun j hj =>
    appM_eq_of_mem hu₁ (mem_insertM.mpr (Or.inr (opairM_appM_mem hu.1 hj)))
  refine hm₀bad ⟨u₁, ⟨hu₁, fun i hi => ?_, fun i hi j hj hne => ?_⟩, fun j hj => ?_⟩
  · rcases mem_succOrdM.mp hi with hieq | him
    · rw [hieq, hu₁_m]; exact he_norm
    · rw [hu₁_old i him]; exact hu.2.1 i him
  · rcases mem_succOrdM.mp hi with hieq | him <;> rcases mem_succOrdM.mp hj with hjeq | hjm
    · exact (hne (hieq.trans hjeq.symm)).elim
    · rw [hieq, hu₁_m, hu₁_old j hjm]; exact he_orth j hjm
    · rw [hjeq, hu₁_m, hu₁_old i him]
      exact (congrArg ElemM.val (dotElem_comm F hdim (mem_funsM.mp (appM_mem hu.1 him))
        heR)).trans (he_orth i him)
    · rw [hu₁_old i him, hu₁_old j hjm]; exact hu.2.2 i him j hjm hne
  · rcases mem_succOrdM.mp hj with hjeq | hjm
    · rw [hjeq, hu₁_m]; exact heW
    · rw [hu₁_old j hjm]; exact huW j hjm

private lemma exists_orthonormal_dot_subfield_pair (F : CompleteOrderedFieldM N) {dim K x : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K) (hx : IsFuncM x dim F.R) :
    ∃ W Wp m u d v : N, m ∈ₘ omegaM N ∧ m ⊆ₘ dim ∧ d ∈ₘ omegaM N ∧ d ⊆ₘ dim ∧
      IsOrthonormalM F dim m u ∧ IsOrthonormalM F dim d v ∧
      (∀ w : N, w ∈ₘ W ↔ w ∈ₘ funsM dim K ∧ dotM F dim w x ∈ₘ K) ∧
      (∀ z : N, z ∈ₘ Wp ↔ z ∈ₘ funsM dim K ∧ ∀ j : N, j ∈ₘ m →
        dotM F dim z (u ⬝ₘ j) = F.zero) ∧
      (∀ j : N, j ∈ₘ m → (u ⬝ₘ j) ∈ₘ W) ∧
      (∀ i : N, i ∈ₘ d → (v ⬝ₘ i) ∈ₘ Wp) ∧
      (∀ w : N, w ∈ₘ W → w = projM F hdim m u w) ∧
      (∀ w : N, w ∈ₘ Wp → w = projM F hdim d v w) := by
  have hKR_fn : ∀ z : N, z ∈ₘ funsM dim K → IsFuncM z dim F.R :=
    fun _ hz => isFuncM_of_mem_funsM_sub_field F hK.1 hz
  -- 1. `W := { w ∈ funsM dim K | dotM F dim w x ∈ K }`.
  have hW_def : Def1 N (fun w => ∃ s : N, s ∈ₘ K ∧ (w ∈ₘ funsM dim F.R ∧ x ∈ₘ funsM dim F.R ∧
    dotM F dim w x = s)) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const K)).and
      (Def2.of_def3_third x
        (show Def3 N (fun w s y => w ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ dotM F dim w y =
          s) from
          (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) (def3_dotM_on F
            hdim)).iff_of_equiv fun _ => by simp)))
  let W := sepM (funsM dim K) hW_def
  have hmemW : ∀ w : N, w ∈ₘ W ↔ w ∈ₘ funsM dim K ∧ dotM F dim w x ∈ₘ K := fun w => by
    rw [mem_sepM]; constructor
    · rintro ⟨hwK, s, hsK, _, _, rfl⟩; exact ⟨hwK, hsK⟩
    · rintro ⟨hwK, hdK⟩; exact ⟨hwK, dotM F dim w x, hdK, mem_funsM.mpr (hKR_fn w hwK),
      mem_funsM.mpr hx, rfl⟩
  have hW_add : ∀ y z : N, y ∈ₘ W → z ∈ₘ W → vAddM F dim y z ∈ₘ W := fun y z hy hz => by
    rcases (hmemW y).mp hy with ⟨hyK, hyd⟩; rcases (hmemW z).mp hz with ⟨hzK, hzd⟩
    refine (hmemW _).mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _ fun i hi =>
      hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hyK) hi) (appM_mem (mem_funsM.mp hzK) hi)), ?_⟩
    have h1 : dotM F dim (vAddM F dim y z) x = (F.add ⬝ₘ opairM (dotM F dim y x) (dotM F dim z x))
      :=
      congrArg ElemM.val (dotElem_add_left F hdim (hKR_fn y hyK) (hKR_fn z hzK) hx)
    rw [h1]; exact hK.2.2.2.1 _ _ hyd hzd
  have hW_scale : ∀ c y : N, c ∈ₘ K → y ∈ₘ W → vScaleM F dim c y ∈ₘ W := fun c y hc hy => by
    rcases (hmemW y).mp hy with ⟨hyK, hyd⟩
    refine (hmemW _).mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _ fun i hi =>
      hK.2.2.2.2.1 _ _ hc (appM_mem (mem_funsM.mp hyK) hi)), ?_⟩
    have h1 : dotM F dim (vScaleM F dim c y) x = (F.mul ⬝ₘ opairM c (dotM F dim y x)) :=
      congrArg ElemM.val (dotElem_scale_left F ⟨c, hK.1 c hc⟩ hdim (hKR_fn y hyK) hx)
    rw [h1]; exact hK.2.2.2.2.1 _ _ hc hyd
  obtain ⟨m, u, hmω, hm_dim, hu, huW, hu_span⟩ :=
    exists_max_orthonormalM F hdim hK (fun _ h => ((hmemW _).mp h).1) hW_add hW_scale
  -- 2. `Wperp := { z ∈ funsM dim K | ∀ j ∈ m, dotM F dim z (u j) = F.zero }`.
  have hWp_def : Def1 N (fun z => ∀ j : N, j ∈ₘ m →
      z ∈ₘ funsM dim F.R ∧ (u ⬝ₘ j) ∈ₘ funsM dim F.R ∧ dotM F dim z (u ⬝ₘ j) = F.zero) := by
    have h3 : Definable N (k := 3) (fun zs =>
        (u ⬝ₘ zs 1) = zs 2 ∧ (zs 0 ∈ₘ funsM dim F.R ∧ zs 2 ∈ₘ funsM dim F.R ∧ dotM F dim (zs 0)
          (zs 2) = F.zero)) :=
      (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) (DefFn2.fix_left defFn2_appM u)).and
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) (Def2.of_def3_third F.zero
          (def3_dotM_on F hdim)))
    have h2 : Def2 N (fun z j => z ∈ₘ funsM dim F.R ∧ (u ⬝ₘ j) ∈ₘ funsM dim F.R ∧ dotM F dim z
      (u ⬝ₘ j) = F.zero) :=
      (Definable.ex h3).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨uj, huj, h⟩; change (u ⬝ₘ xs 1) = uj at huj; subst huj; exact h
        · intro h; exact ⟨u ⬝ₘ xs 1, rfl, h⟩
    exact Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const m)).imp h2)
  let Wp := sepM (funsM dim K) hWp_def
  have hmemWp : ∀ z : N, z ∈ₘ Wp ↔ z ∈ₘ funsM dim K ∧ ∀ j : N, j ∈ₘ m → dotM F dim z (u ⬝ₘ j) =
    F.zero := fun z => by
    rw [mem_sepM]; constructor
    · rintro ⟨hzK, hall⟩; exact ⟨hzK, fun j hj => (hall j hj).2.2⟩
    · rintro ⟨hzK, hall⟩; exact ⟨hzK, fun j hj => ⟨mem_funsM.mpr (hKR_fn z hzK), appM_mem hu.1 hj,
      hall j hj⟩⟩
  have hWp_add : ∀ y z : N, y ∈ₘ Wp → z ∈ₘ Wp → vAddM F dim y z ∈ₘ Wp := fun y z hy hz => by
    rcases (hmemWp y).mp hy with ⟨hyK, hyo⟩; rcases (hmemWp z).mp hz with ⟨hzK, hzo⟩
    refine (hmemWp _).mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _ fun i hi =>
      hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hyK) hi) (appM_mem (mem_funsM.mp hzK) hi)),
        fun j hj => ?_⟩
    have h1 : dotM F dim (vAddM F dim y z) (u ⬝ₘ j) = (F.add ⬝ₘ opairM (dotM F dim y (u ⬝ₘ j))
      (dotM F dim z (u ⬝ₘ j))) :=
      congrArg ElemM.val (dotElem_add_left F hdim (hKR_fn y hyK) (hKR_fn z hzK) (mem_funsM.mp
        (appM_mem hu.1 hj)))
    rw [h1, hyo j hj, hzo j hj]
    exact congrArg ElemM.val (add_zero (0 : ElemM F))
  have hWp_scale : ∀ c y : N, c ∈ₘ K → y ∈ₘ Wp → vScaleM F dim c y ∈ₘ Wp := fun c y hc hy => by
    rcases (hmemWp y).mp hy with ⟨hyK, hyo⟩
    refine (hmemWp _).mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _ fun i hi =>
      hK.2.2.2.2.1 _ _ hc (appM_mem (mem_funsM.mp hyK) hi)), fun j hj => ?_⟩
    have h1 : dotM F dim (vScaleM F dim c y) (u ⬝ₘ j) = (F.mul ⬝ₘ opairM c (dotM F dim y
      (u ⬝ₘ j))) :=
      congrArg ElemM.val (dotElem_scale_left F ⟨c, hK.1 c hc⟩ hdim (hKR_fn y hyK) (mem_funsM.mp
        (appM_mem hu.1 hj)))
    rw [h1, hyo j hj]
    exact congrArg ElemM.val (mul_zero (⟨c, hK.1 c hc⟩ : ElemM F))
  obtain ⟨d, v, hdω, hd_dim, hv, hvWp, hv_span⟩ :=
    exists_max_orthonormalM F hdim hK (fun _ h => ((hmemWp _).mp h).1) hWp_add hWp_scale
  exact ⟨W, Wp, m, u, d, v, hmω, hm_dim, hdω, hd_dim, hu, hv, hmemW, hmemWp,
    huW, hvWp, hu_span, hv_span⟩

/-- **Orthogonal Decomposition Theorem Adapted to `x ∈ funsM dim F.R` over `K`**:
Given a Euclidean subfield `K` and `x ∈ funsM dim F.R`, there exist `m, d ∈ ω` (`m, d ⊆ dim`),
orthonormal `u : m → funsM dim K` and `v : d → funsM dim K`, and `a₀ := projM u x ∈ funsM dim K`
  such that:
1. Every `u(j)` is orthogonal to every `v(i)`.
2. For EVERY `y ∈ funsM dim F.R`, `y = projM u y + projM v y`; in particular `x = a₀ + projM v
  (x - a₀)`.
3. For EVERY `w ∈ funsM dim K` and `b ∈ K` with `dotM w x = b`, and EVERY `c : d → F.R`,
   `dotM w (a₀ + linComb d c v) = b`! -/
theorem exists_orthonormal_decompM (F : CompleteOrderedFieldM N) {dim K x : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K) (hx : IsFuncM x dim F.R) :
    ∃ m u d v a₀ : N,
      m ∈ₘ omegaM N ∧ m ⊆ₘ dim ∧ d ∈ₘ omegaM N ∧ d ⊆ₘ dim ∧
      IsOrthonormalM F dim m u ∧ IsOrthonormalM F dim d v ∧
      (∀ j : N, j ∈ₘ m → (u ⬝ₘ j) ∈ₘ funsM dim K) ∧
      (∀ i : N, i ∈ₘ d → (v ⬝ₘ i) ∈ₘ funsM dim K) ∧
      (∀ j : N, j ∈ₘ m → ∀ i : N, i ∈ₘ d → dotM F dim (u ⬝ₘ j) (v ⬝ₘ i) = F.zero) ∧
      a₀ ∈ₘ funsM dim K ∧
      x = vAddM F dim a₀ (linCombM F dim d (coeffVecM F hdim d v (vSubM F dim x a₀)) v) ∧
      (∀ w b c : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w x = b → IsFuncM c d F.R →
        dotM F dim w (vAddM F dim a₀ (linCombM F dim d c v)) = b) := by
  have hKR_fn : ∀ z : N, z ∈ₘ funsM dim K → IsFuncM z dim F.R :=
    fun _ hz => isFuncM_of_mem_funsM_sub_field F hK.1 hz
  obtain ⟨W, Wp, m, u, d, v, hmω, hm_dim, hdω, hd_dim, hu, hv, hmemW, hmemWp,
    huW, hvWp, hu_span, hv_span⟩ := exists_orthonormal_dot_subfield_pair F hdim hK hx
  -- 3. `a₀ := projM u x ∈ funsM dim K`!
  let a₀ := projM F hdim m u x
  have ha₀K : a₀ ∈ₘ funsM dim K := by
    have hcK : IsFuncM (coeffVecM F hdim m u x) m K := by
      have hcR := coeffVecM_isFunc F hdim hu.1 hx
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (hcR.1 p hp) with ⟨j, hj, y, _, rfl⟩
        have hy : y = dotM F dim (u ⬝ₘ j) x := (appM_eq_of_mem hcR hp).symm.trans (coeffVecM_app F
          hdim hu.1 hx hj)
        exact opairM_mem_prodM.mpr ⟨hj, hy ▸ ((hmemW _).mp (huW j hj)).2⟩
      · obtain ⟨y, _, hjy, huniq⟩ := hcR.2 j hj
        have hy : y = dotM F dim (u ⬝ₘ j) x := (appM_eq_of_mem hcR hjy).symm.trans (coeffVecM_app
          F hdim hu.1 hx hj)
        exact ⟨y, hy ▸ ((hmemW _).mp (huW j hj)).2, hjy, huniq⟩
    have huK : IsFuncM u m (funsM dim K) := by
      refine ⟨fun p hp => ?_, fun j hj => ?_⟩
      · rcases mem_prodM.mp (hu.1.1 p hp) with ⟨j, hj, y, _, rfl⟩
        have hy : (u ⬝ₘ j) = y := appM_eq_of_mem hu.1 hp
        exact opairM_mem_prodM.mpr ⟨hj, hy ▸ ((hmemW _).mp (huW j hj)).1⟩
      · obtain ⟨y, _, hjy, huniq⟩ := hu.1.2 j hj
        have hy : (u ⬝ₘ j) = y := appM_eq_of_mem hu.1 hjy
        exact ⟨y, hy ▸ ((hmemW _).mp (huW j hj)).1, hjy, huniq⟩
    exact mem_funsM.mpr (linCombM_mem_sub F hmω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hcK huK)
  have ha₀R : IsFuncM a₀ dim F.R := hKR_fn a₀ ha₀K
  -- 4. Prove `x = a₀ + projM v (x - a₀)`: set `r := (x - a₀) - projM v (x - a₀)` and show `dot r
  -- (e_t) = 0` for all `t ∈ dim`!
  have hxa₀R := vSubM_isFunc F hx ha₀R
  have hpvR := projM_isFunc F hdim hdω hv.1 hxa₀R
  have hdot_uv : ∀ j : N, j ∈ₘ m → ∀ i : N, i ∈ₘ d → dotM F dim (u ⬝ₘ j) (v ⬝ₘ i) = F.zero :=
    fun j hj i hi =>
    (congrArg ElemM.val (dotElem_comm F hdim (mem_funsM.mp (appM_mem hu.1 hj)) (mem_funsM.mp
      (appM_mem hv.1 hi)))).trans
      (((hmemWp _).mp (hvWp i hi)).2 j hj)
  have hx_decomp : x = vAddM F dim a₀ (projM F hdim d v (vSubM F dim x a₀)) := by
    let r := vSubM F dim (vSubM F dim x a₀) (projM F hdim d v (vSubM F dim x a₀))
    have hrR : IsFuncM r dim F.R := vSubM_isFunc F hxa₀R hpvR
    have hr_orth_u : ∀ j : N, j ∈ₘ m → dotM F dim r (u ⬝ₘ j) = F.zero := fun j hj => by
      have huj := mem_funsM.mp (appM_mem hu.1 hj)
      have h1 : dotElem F hdim r (u ⬝ₘ j) hrR huj =
          dotElem F hdim (vSubM F dim x a₀) (u ⬝ₘ j) hxa₀R huj -
          dotElem F hdim (projM F hdim d v (vSubM F dim x a₀)) (u ⬝ₘ j) hpvR huj :=
        dotElem_sub_left F hdim hxa₀R hpvR huj
      have h2 := dotElem_sub_proj_zero F hdim hmω hu hx hj
      have h3 : dotElem F hdim (projM F hdim d v (vSubM F dim x a₀)) (u ⬝ₘ j) hpvR huj = 0 :=
        dotElem_linComb_orth_zero F hdim hdω (coeffVecM_isFunc F hdim hv.1 hxa₀R) hv.1 huj
          fun i hi => ((hmemWp _).mp (hvWp i hi)).2 j hj
      rw [h2, h3, sub_self] at h1
      exact congrArg ElemM.val h1
    have hr_orth_v : ∀ i : N, i ∈ₘ d → dotM F dim r (v ⬝ₘ i) = F.zero := fun i hi =>
      congrArg ElemM.val (dotElem_sub_proj_zero F hdim hdω hv hxa₀R hi)
    -- For every `t ∈ dim`, `e_t - projM u e_t ∈ Wp`, hence `e_t = projM u e_t + projM v (e_t -
    -- projM u e_t)`, so `r(t) = ⟨r, e_t⟩ = 0`!
    have hr0 : r = vZeroM F dim := by
      refine funcM_ext hrR (vZeroM_isFunc F dim) fun t ht => ?_
      rw [vZeroM_app F ht]
      let et := eVecM F dim t
      have hetR := eVecM_isFunc F dim t
      have hetK : et ∈ₘ funsM dim K := mem_funsM.mpr (mkFuncM_isFunc _ fun i _ => by
        classical by_cases h : i = t <;> simp [h, hK.2.2.1, hK.2.1])
      have hpetR := projM_isFunc F hdim hmω hu.1 hetR
      let z := vSubM F dim et (projM F hdim m u et)
      have hzR : IsFuncM z dim F.R := vSubM_isFunc F hetR hpetR
      have hzK : z ∈ₘ funsM dim K := by
        have hdot_K : ∀ j : N, j ∈ₘ m → dotM F dim (u ⬝ₘ j) et ∈ₘ K := fun j hj => by
          have h : dotM F dim (u ⬝ₘ j) et = ((u ⬝ₘ j) ⬝ₘ t) :=
            congrArg ElemM.val (dotElem_eVec F hdim (mem_funsM.mp (appM_mem hu.1 hj)) ht)
          rw [h]; exact appM_mem (mem_funsM.mp ((hmemW _).mp (huW j hj)).1) ht
        have hcK : IsFuncM (coeffVecM F hdim m u et) m K := by
          have hcR := coeffVecM_isFunc F hdim hu.1 hetR
          refine ⟨fun p hp => ?_, fun j hj => ?_⟩
          · rcases mem_prodM.mp (hcR.1 p hp) with ⟨j, hj, y, _, rfl⟩
            have hy : y = dotM F dim (u ⬝ₘ j) et := (appM_eq_of_mem hcR hp).symm.trans
              (coeffVecM_app F hdim hu.1 hetR hj)
            exact opairM_mem_prodM.mpr ⟨hj, hy ▸ hdot_K j hj⟩
          · obtain ⟨y, _, hjy, huniq⟩ := hcR.2 j hj
            have hy : y = dotM F dim (u ⬝ₘ j) et := (appM_eq_of_mem hcR hjy).symm.trans
              (coeffVecM_app F hdim hu.1 hetR hj)
            exact ⟨y, hy ▸ hdot_K j hj, hjy, huniq⟩
        have huK : IsFuncM u m (funsM dim K) := by
          refine ⟨fun p hp => ?_, fun j hj => ?_⟩
          · rcases mem_prodM.mp (hu.1.1 p hp) with ⟨j, hj, y, _, rfl⟩
            exact opairM_mem_prodM.mpr ⟨hj, (appM_eq_of_mem hu.1 hp) ▸ ((hmemW _).mp (huW j hj)).1⟩
          · obtain ⟨y, _, hjy, huniq⟩ := hu.1.2 j hj
            exact ⟨y, (appM_eq_of_mem hu.1 hjy) ▸ ((hmemW _).mp (huW j hj)).1, hjy, huniq⟩
        have hpetK : projM F hdim m u et ∈ₘ funsM dim K :=
          mem_funsM.mpr (linCombM_mem_sub F hmω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hcK huK)
        have hziK : ∀ i : N, i ∈ₘ dim → (z ⬝ₘ i) ∈ₘ K := fun i hi => by
          change (vAddM F dim et (vScaleM F dim (-(1 : ElemM F)).val (projM F hdim m u et)) ⬝ₘ i)
            ∈ₘ K
          rw [vAddM_app F hetR (vScaleM_isFunc F (-(1 : ElemM F)).mem hpetR) hi,
              vScaleM_app F (-(1 : ElemM F)).mem hpetR hi]
          exact hK.2.2.2.1 _ _ (appM_mem (mem_funsM.mp hetK) hi)
            (hK.2.2.2.2.1 _ _ (hK.neg_mem hK.2.2.1) (appM_mem (mem_funsM.mp hpetK) hi))
        exact mem_funsM.mpr ⟨fun p hp => by
          rcases mem_prodM.mp (hzR.1 p hp) with ⟨i, hi, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem hzR hp) ▸ hziK i hi⟩,
          fun i hi => by
            obtain ⟨y, _, hiy, huniq⟩ := hzR.2 i hi
            exact ⟨y, (appM_eq_of_mem hzR hiy) ▸ hziK i hi, hiy, huniq⟩⟩
      have hzWp : z ∈ₘ Wp := (hmemWp z).mpr ⟨hzK, fun j hj =>
        congrArg ElemM.val (dotElem_sub_proj_zero F hdim hmω hu hetR hj)⟩
      have hz_eq : z = projM F hdim d v z := hv_span z hzWp
      have het_eq : et = vAddM F dim (projM F hdim d v z) (projM F hdim m u et) := by
        rw [← hz_eq]; exact (vAddM_vSubM F hetR hpetR).symm
      have hrt : dotElem F hdim r et hrR hetR = 0 := by
        have h1 : dotElem F hdim r et hrR hetR =
            dotElem F hdim (vAddM F dim (projM F hdim d v z) (projM F hdim m u et)) r
              (vAddM_isFunc F (projM_isFunc F hdim hdω hv.1 hzR) hpetR) hrR := by
          rw [dotElem_comm F hdim hrR hetR]; apply ElemM.ext; dsimp only [dotElem]; rw [← het_eq]
        rw [h1, dotElem_add_left F hdim (projM_isFunc F hdim hdω hv.1 hzR) hpetR hrR]
        have h2 : dotElem F hdim (projM F hdim d v z) r (projM_isFunc F hdim hdω hv.1 hzR) hrR =
          0 :=
          dotElem_linComb_orth_zero F hdim hdω (coeffVecM_isFunc F hdim hv.1 hzR) hv.1 hrR
            (fun i hi => (congrArg ElemM.val (dotElem_comm F hdim (mem_funsM.mp (appM_mem hv.1
              hi)) hrR)).trans (hr_orth_v i hi))
        have h3 : dotElem F hdim (projM F hdim m u et) r hpetR hrR = 0 :=
          dotElem_linComb_orth_zero F hdim hmω (coeffVecM_isFunc F hdim hu.1 hetR) hu.1 hrR
            (fun j hj => (congrArg ElemM.val (dotElem_comm F hdim (mem_funsM.mp (appM_mem hu.1
              hj)) hrR)).trans (hr_orth_u j hj))
        rw [h2, h3, add_zero]
      exact (congrArg ElemM.val (dotElem_eVec F hdim hrR ht)).symm.trans (congrArg ElemM.val hrt)
    -- `r = 0` implies `x - a₀ = projM v (x - a₀)`, hence `x = a₀ + projM v (x - a₀)`!
    have hdiff : vSubM F dim x a₀ = projM F hdim d v (vSubM F dim x a₀) := by
      have := vAddM_vSubM F hxa₀R hpvR
      change vAddM F dim r (projM F hdim d v (vSubM F dim x a₀)) = vSubM F dim x a₀ at this
      rw [hr0] at this
      have h0add : vAddM F dim (vZeroM F dim) (projM F hdim d v (vSubM F dim x a₀)) =
          projM F hdim d v (vSubM F dim x a₀) :=
        funcM_ext (vAddM_isFunc F (vZeroM_isFunc F dim) hpvR) hpvR fun t ht => by
          rw [vAddM_app F (vZeroM_isFunc F dim) hpvR ht, vZeroM_app F ht]
          exact congrArg ElemM.val (zero_add (⟨projM F hdim d v (vSubM F dim x a₀) ⬝ₘ t,
            appM_mem hpvR ht⟩ : ElemM F))
      exact this.symm.trans h0add
    have h1 := vAddM_vSubM F hx ha₀R
    rw [hdiff] at h1
    refine (funcM_ext (vAddM_isFunc F hpvR ha₀R) (vAddM_isFunc F ha₀R hpvR)
      fun t ht => ?_).symm.trans h1 |>.symm
    rw [vAddM_app F hpvR ha₀R ht, vAddM_app F ha₀R hpvR ht]
    exact F.add_comm _ (appM_mem hpvR ht) _ (appM_mem ha₀R ht)
  -- 5. Assemble final tuple and prove the hyperplane property!
  refine ⟨m, u, d, v, a₀, hmω, hm_dim, hdω, hd_dim, hu, hv,
    fun j hj => ((hmemW _).mp (huW j hj)).1, fun i hi => ((hmemWp _).mp (hvWp i hi)).1,
    hdot_uv, ha₀K, hx_decomp, fun w b c hwK hbK hwx hc => ?_⟩
  have hwR := hKR_fn w hwK
  have hwW : w ∈ₘ W := (hmemW w).mpr ⟨hwK, hwx.symm ▸ hbK⟩
  have hw_eq : w = projM F hdim m u w := hu_span w hwW
  -- Since `w ∈ span(u)` and `v_i ⊥ u_j`, `w ⊥ v_i` for every `i ∈ d`!
  have hw_orth_v : ∀ i : N, i ∈ₘ d → dotM F dim (v ⬝ₘ i) w = F.zero := fun i hi => by
    have hvi := mem_funsM.mp (appM_mem hv.1 hi)
    have h1 : dotElem F hdim (projM F hdim m u w) (v ⬝ₘ i) (projM_isFunc F hdim hmω hu.1 hwR) hvi
      = 0 :=
      dotElem_linComb_orth_zero F hdim hmω (coeffVecM_isFunc F hdim hu.1 hwR) hu.1 hvi
        fun j hj => hdot_uv j hj i hi
    have h2 : dotElem F hdim w (v ⬝ₘ i) hwR hvi = 0 := by
      have : dotElem F hdim w (v ⬝ₘ i) hwR hvi = dotElem F hdim (projM F hdim m u w) (v ⬝ₘ i)
          (projM_isFunc F hdim hmω hu.1 hwR) hvi := by apply ElemM.ext; dsimp only [dotElem]; rw
            [← hw_eq]
      rw [this, h1]
    exact (congrArg ElemM.val (dotElem_comm F hdim hvi hwR)).trans (congrArg ElemM.val h2)
  have hlc_c := linCombM_isFunc_self F hdω hc hv.1
  have hw_a0 : dotElem F hdim w a₀ hwR ha₀R = dotElem F hdim w x hwR hx := by
    have h1 : dotElem F hdim w x hwR hx =
        dotElem F hdim (vAddM F dim a₀ (projM F hdim d v (vSubM F dim x a₀))) w
          (vAddM_isFunc F ha₀R hpvR) hwR := by
      rw [dotElem_comm F hdim hwR hx]; apply ElemM.ext; dsimp only [dotElem]; rw [← hx_decomp]
    rw [h1, dotElem_add_left F hdim ha₀R hpvR hwR]
    have h2 : dotElem F hdim (projM F hdim d v (vSubM F dim x a₀)) w hpvR hwR = 0 :=
      dotElem_linComb_orth_zero F hdim hdω (coeffVecM_isFunc F hdim hv.1 hxa₀R) hv.1 hwR hw_orth_v
    rw [h2, add_zero, dotElem_comm F hdim ha₀R hwR]
  have hres : dotElem F hdim w (vAddM F dim a₀ (linCombM F dim d c v)) hwR (vAddM_isFunc F ha₀R
    hlc_c) =
      dotElem F hdim w x hwR hx := by
    rw [dotElem_comm F hdim hwR _, dotElem_add_left F hdim ha₀R hlc_c hwR,
        dotElem_linComb_orth_zero F hdim hdω hc hv.1 hwR hw_orth_v, add_zero,
        dotElem_comm F hdim ha₀R hwR, hw_a0]
  exact (congrArg ElemM.val hres).trans hwx

end GramSchmidt

end Internal
end Erdos1127
