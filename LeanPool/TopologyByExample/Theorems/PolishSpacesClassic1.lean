/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Order.Prod.Lex.Basic
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.ClosedHalfPlane
public import LeanPool.TopologyByExample.Spaces.Earring
public import LeanPool.TopologyByExample.Spaces.HilbertCube
public import LeanPool.TopologyByExample.Spaces.IndecomposableExamples
public import LeanPool.TopologyByExample.Spaces.Plane
public import LeanPool.TopologyByExample.Spaces.PuncturedInterval
public import LeanPool.TopologyByExample.Spaces.RealPower
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.Torus
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples

/-!
# Polish-study evaluations for classic spaces (part 1)

This file establishes Polish-study properties for a first batch of classic Polish spaces:

* `Circle`: non-contractibility, countable dispersion set, covering dimension `≤ 1`, and
  countable dense homogeneity.
* `Circle × Circle` (torus): non-contractibility, topological group structure, failure of
  countable dispersion set and real-line embeddability, and finite dimensionality.
* `ℝ × ℝ` (plane) and `ℝ × Set.Ico (0 : ℝ) 1` (closed half-plane): contractibility, group
  structure, fixed-point failure, dispersion/embedding obstructions, and finite dimensionality
  of the plane.
* Simple real-line sums and products: `ℝ ⊕ Unit`, `ℝ × ℕ`, `ℝ ⊕ ℝ`, and `ℕ ⊕ unitInterval`.
* `TopologyByExample.HawaiianEarring`: non-contractibility, fixed-point failure, countable
  dispersion set, non-homogeneity, non-rigidity, and non-embeddability in `ℝ`.
* `ℕ → unitInterval` (Hilbert cube) and `ℕ → ℝ` (real power): contractibility, group structure,
  nowhere local compactness, dispersion/embedding obstructions, and non-rigidity.
* `TopologyByExample.DyadicSolenoid.Space`: topological group structure, failure of countable
  dispersion set, and non-embeddability in `ℝ`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function unitInterval
open scoped OnePoint

namespace TopologyByExample.PolishSpaces

/-! ### Private reusable helpers -/

/-- A space that retracts onto a non-contractible space is not contractible. -/
private theorem not_contractible_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x) (hnc : ¬ContractibleSpace X) :
    ¬ContractibleSpace Y := by
  intro _
  apply hnc
  rw [contractible_iff_id_nullhomotopic]
  have hY : (ContinuousMap.id Y).Nullhomotopic := id_nullhomotopic Y
  have hcomp : (r.comp ((ContinuousMap.id Y).comp i)).Nullhomotopic :=
    (hY.comp_left i).comp_right r
  have heq : r.comp ((ContinuousMap.id Y).comp i) = ContinuousMap.id X := by
    ext x
    exact hri x
  rwa [heq] at hcomp

/-- A space into which a non-real-embeddable space embeds does not embed into `ℝ`. -/
private theorem not_embeddableInRealLine_of_embedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f)
    (hX : ¬EmbeddableInRealLine X) : ¬EmbeddableInRealLine Y := fun ⟨g, hg⟩ ↦
  hX ⟨g ∘ f, hg.comp hf⟩

/-- The product of an uncountable space with a nontrivial connected space has no countable
dispersion set. -/
private theorem not_hasCountableDispersionSet_prod {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : ¬(univ : Set X).Countable) [PreconnectedSpace Y] [Nontrivial Y] :
    ¬HasCountableDispersionSet (X × Y) := by
  rintro ⟨D, hDc, hDtd⟩
  have hfstc : (Prod.fst '' D).Countable := hDc.image Prod.fst
  have hex : ∃ x : X, x ∉ Prod.fst '' D := by
    by_contra h
    push Not at h
    exact hX (hfstc.mono fun x _ ↦ h x)
  obtain ⟨x, hx⟩ := hex
  let S : Set (X × Y) := {x} ×ˢ (univ : Set Y)
  have hSsub : S ⊆ Dᶜ := by
    rintro ⟨a, b⟩ ⟨ha, _⟩ hmem
    have hax : a = x := ha
    exact hx ⟨(a, b), hmem, hax⟩
  have hSconn : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_univ
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne Y
  have heq := hDtd S hSsub hSconn (show (x, y₁) ∈ S from ⟨rfl, trivial⟩)
    (show (x, y₂) ∈ S from ⟨rfl, trivial⟩)
  exact hy (congrArg Prod.snd heq)

/-- Any preconnected subset of `ℝ` disjoint from `ℚ` is a subsingleton. -/
private theorem subsingleton_of_isPreconnected_disjoint_rat {s : Set ℝ}
    (hs : IsPreconnected s) (hdisj : ∀ q : ℚ, (q : ℝ) ∉ s) : s.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact hdisj q (hs.ordConnected.out ha hb ⟨hq1.le, hq2.le⟩)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact hdisj q (hs.ordConnected.out hb ha ⟨hq1.le, hq2.le⟩)

/-- Helper: covering dimension of a product of two compact spaces is at most
`(n₁ + 1) * (n₂ + 1) - 1`. -/
private theorem coveringDimLe_prod_of_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] {n₁ n₂ : ℕ}
    (hX : CoveringDimLe X n₁) (hY : CoveringDimLe Y n₂) :
    CoveringDimLe (X × Y) ((n₁ + 1) * (n₂ + 1) - 1) := by
  classical
  intro m U hUo hUcov
  -- Step 1: for each x ∈ X, find an open neighborhood A x and a finite open cover of Y whose
  -- products with A x refine U.
  have hslice : ∀ x : X, ∃ (A : Set X) (r : ℕ) (B : Fin r → Set Y) (c : Fin r → Fin m),
      IsOpen A ∧ x ∈ A ∧ (∀ j, IsOpen (B j)) ∧ (⋃ j, B j) = univ ∧
      (∀ j, A ×ˢ B j ⊆ U (c j)) := by
    intro x
    have hpt : ∀ y : Y, ∃ (i : Fin m) (Ax : Set X) (By : Set Y),
        IsOpen Ax ∧ IsOpen By ∧ x ∈ Ax ∧ y ∈ By ∧ Ax ×ˢ By ⊆ U i := by
      intro y
      have hmem : (x, y) ∈ ⋃ i, U i := hUcov ▸ trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      obtain ⟨Ax, By, hAxo, hByo, hxA, hyB, hsub⟩ := isOpen_prod_iff.1 (hUo i) x y hi
      exact ⟨i, Ax, By, hAxo, hByo, hxA, hyB, hsub⟩
    choose idx Ax By hAxo hByo hxA hyB hsub using hpt
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover By hByo
      (fun y _ ↦ mem_iUnion.2 ⟨y, hyB y⟩)
    let e : Fin t.card ≃ t := t.equivFin.symm
    refine ⟨⋂ y ∈ t, Ax y, t.card, fun j ↦ By (e j).val, fun j ↦ idx (e j).val,
      isOpen_biInter_finset fun y _ ↦ hAxo y, mem_iInter₂.2 fun y _ ↦ hxA y,
      fun j ↦ hByo (e j).val, ?_, ?_⟩
    · ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      have hy : y ∈ ⋃ w ∈ t, By w := ht (mem_univ y)
      obtain ⟨w, hwt, hyw⟩ := mem_iUnion₂.1 hy
      exact ⟨e.symm ⟨w, hwt⟩, by simpa using hyw⟩
    · intro j ⟨a, b⟩ ⟨ha, hb⟩
      exact hsub (e j).val ⟨mem_iInter₂.1 ha (e j).val (e j).property, hb⟩
  choose Ax r Bslice cslice hAxo hxA hBo hBcov hABsub using hslice
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Ax hAxo
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxA x⟩)
  let eX : Fin s.card ≃ s := s.equivFin.symm
  let P : Fin s.card → Set X := fun a ↦ Ax (eX a).val
  have hPo : ∀ a, IsOpen (P a) := fun a ↦ hAxo (eX a).val
  have hPcov : (⋃ a, P a) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, P]
    obtain ⟨w, hws, hxw⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨eX.symm ⟨w, hws⟩, by simpa using hxw⟩
  -- Step 2: form the common finite open refinement Q on Y indexed by Π a : Fin s.card, Fin (r ..)
  let ιY := ∀ a : Fin s.card, Fin (r (eX a).val)
  let eY : Fin (Fintype.card ιY) ≃ ιY := (Fintype.equivFin ιY).symm
  let Q : Fin (Fintype.card ιY) → Set Y := fun b ↦
    ⋂ a : Fin s.card, Bslice (eX a).val (eY b a)
  have hQo : ∀ b, IsOpen (Q b) := fun b ↦ isOpen_iInter_of_finite fun a ↦ hBo _ _
  have hQcov : (⋃ b, Q b) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true, Q, mem_iInter]
    have hch : ∀ a : Fin s.card, ∃ j : Fin (r (eX a).val), y ∈ Bslice (eX a).val j := fun a ↦
      mem_iUnion.1 ((hBcov (eX a).val) ▸ mem_univ y)
    choose f hf using hch
    exact ⟨eY.symm f, fun a ↦ by simpa using hf a⟩
  -- Step 3: shrink P and Q separately using hX and hY.
  obtain ⟨P', hP'o, hP'sub, hP'cov, hP'ord⟩ := hX s.card P hPo hPcov
  obtain ⟨Q', hQ'o, hQ'sub, hQ'cov, hQ'ord⟩ := hY (Fintype.card ιY) Q hQo hQcov
  let color : Fin s.card → Fin (Fintype.card ιY) → Fin m :=
    fun a b ↦ cslice (eX a).val (eY b a)
  let V : Fin m → Set (X × Y) := fun i ↦
    ⋃ (a : Fin s.card) (b : Fin (Fintype.card ιY)) (_ : color a b = i), P' a ×ˢ Q' b
  refine ⟨V, fun i ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
    (hP'o a).prod (hQ'o b), ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨a, b, rfl, hp1, hp2⟩ := by simpa only [V, mem_iUnion, exists_prop] using hp
    have hpa : p.1 ∈ P a := hP'sub a hp1
    have hqb : p.2 ∈ Bslice (eX a).val (eY b a) := mem_iInter.1 (hQ'sub b hp2) a
    exact hABsub (eX a).val (eY b a) ⟨hpa, hqb⟩
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, V, exists_prop]
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hP'cov ▸ mem_univ x)
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hQ'cov ▸ mem_univ y)
    exact ⟨color a b, a, b, rfl, ha, hb⟩
  · intro ⟨x, y⟩
    have hsub : {i : Fin m | (x, y) ∈ V i} ⊆
        (fun p : Fin s.card × Fin (Fintype.card ιY) ↦ color p.1 p.2) ''
          ({a : Fin s.card | x ∈ P' a} ×ˢ {b : Fin (Fintype.card ιY) | y ∈ Q' b}) := by
      intro i hi
      obtain ⟨a, b, rfl, ha, hb⟩ := by simpa only [V, mem_iUnion, exists_prop] using hi
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have hcard : ({a : Fin s.card | x ∈ P' a} ×ˢ {b : Fin (Fintype.card ιY) | y ∈ Q' b}).ncard ≤
        (n₁ + 1) * (n₂ + 1) := by
      rw [ncard_prod]
      exact Nat.mul_le_mul (hP'ord x) (hQ'ord y)
    have hpos : 1 ≤ (n₁ + 1) * (n₂ + 1) := Nat.mul_pos (Nat.succ_pos n₁) (Nat.succ_pos n₂)
    calc {i : Fin m | (x, y) ∈ V i}.ncard
        ≤ _ := ncard_le_ncard hsub (toFinite _)
      _ ≤ _ := ncard_image_le (toFinite _)
      _ ≤ (n₁ + 1) * (n₂ + 1) := hcard
      _ = ((n₁ + 1) * (n₂ + 1) - 1) + 1 := (Nat.sub_add_cancel hpos).symm

/-- Helper: uniform overlapping open grid on `[-R, R]` covering `[-R, R]` with order at most `2`
and step `< η`. -/
private theorem uniform_grid_Icc {m : ℕ} (Uℝ : Fin m → Set ℝ) (hUℝo : ∀ i, IsOpen (Uℝ i))
    {R : ℝ} (hRpos : 0 < R) (hUℝcov : Icc (-R) R ⊆ ⋃ i, Uℝ i) :
    ∃ (N : ℕ) (step : ℝ) (J : Fin (N + 1) → Set ℝ) (c : Fin (N + 1) → Fin m),
      0 < step ∧ step < 1 / 2 ∧ ((N : ℝ) + 1) * step = 2 * R ∧
      (∀ k, J k = Ioo (-R + (k.val : ℝ) * step - step / 4)
        (-R + ((k.val : ℝ) + 1) * step + step / 4)) ∧
      (∀ k, J k ⊆ Uℝ (c k)) ∧
      (∀ t ∈ Icc (-R) R, ∃ k : Fin (N + 1), t ∈ J k) ∧
      (∀ t : ℝ, {k : Fin (N + 1) | t ∈ J k}.ncard ≤ 2) := by
  classical
  obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUℝo hUℝcov
  let η : ℝ := min (δ / 3) (1 / 2)
  have hηpos : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < η / (2 * R) by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let step : ℝ := (2 * R) / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  have hmul : ((N : ℝ) + 1) * step = 2 * R := mul_div_cancel₀ _ hNpos.ne'
  have hstep_lt : step < η := by
    have h2R : (2 * R) ≠ 0 := by linarith
    calc step = (1 / ((N : ℝ) + 1)) * (2 * R) := by dsimp [step]; ring
      _ < (η / (2 * R)) * (2 * R) := mul_lt_mul_of_pos_right hN (by linarith)
      _ = η := div_mul_cancel₀ η h2R
  have hstep_δ : step < δ / 3 := hstep_lt.trans_le (min_le_left _ _)
  have hstep_half : step < 1 / 2 := hstep_lt.trans_le (min_le_right _ _)
  let J : Fin (N + 1) → Set ℝ := fun k ↦
    Ioo (-R + (k.val : ℝ) * step - step / 4) (-R + ((k.val : ℝ) + 1) * step + step / 4)
  have hJsubU : ∀ k : Fin (N + 1), ∃ i : Fin m, J k ⊆ Uℝ i := by
    intro k
    let mid : ℝ := -R + ((k.val : ℝ) + 1 / 2) * step
    have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hmid_mem : mid ∈ Icc (-R) R := by constructor <;> dsimp [mid] <;> nlinarith
    obtain ⟨i, hi⟩ := hLeb mid hmid_mem
    refine ⟨i, fun t ht ↦ hi ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [J, mem_Ioo] at ht
    dsimp [mid]
    constructor <;> linarith [ht.1, ht.2, hstep_δ]
  choose c hc using hJsubU
  refine ⟨N, step, J, c, hstep_pos, hstep_half, hmul, fun _ ↦ rfl, hc, ?_, ?_⟩
  · intro t ht
    let u : ℝ := (t + R) / (2 * R)
    have hu0 : 0 ≤ u := div_nonneg (by linarith [ht.1]) (by linarith)
    have h2R : 2 * R ≠ 0 := by linarith
    have hut : t + R = u * (2 * R) := by dsimp [u]; rw [div_mul_cancel₀ _ h2R]
    let k0 : ℕ := min N (Nat.floor (u * ((N : ℝ) + 1)))
    refine ⟨⟨k0, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
    simp only [J, mem_Ioo]
    by_cases hle : Nat.floor (u * ((N : ℝ) + 1)) ≤ N
    · have hk0eq : k0 = Nat.floor (u * ((N : ℝ) + 1)) := min_eq_right hle
      have hfl1 : (k0 : ℝ) ≤ u * ((N : ℝ) + 1) := hk0eq ▸ Nat.floor_le (by positivity)
      have hfl2 : u * ((N : ℝ) + 1) < (k0 : ℝ) + 1 := hk0eq ▸ Nat.lt_floor_add_one _
      have h1 : (k0 : ℝ) * step ≤ t + R := by
        calc (k0 : ℝ) * step ≤ (u * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = u * (((N : ℝ) + 1) * step) := by ring
          _ = t + R := by rw [hmul, hut]
      have h2 : t + R < ((k0 : ℝ) + 1) * step := by
        calc t + R = u * (((N : ℝ) + 1) * step) := by rw [hmul, hut]
          _ = (u * ((N : ℝ) + 1)) * step := by ring
          _ < ((k0 : ℝ) + 1) * step := mul_lt_mul_of_pos_right hfl2 hstep_pos
      constructor <;> linarith
    · have hgt : N < Nat.floor (u * ((N : ℝ) + 1)) := not_le.1 hle
      have hk0eq : k0 = N := min_eq_left hgt.le
      have hfl1 : (N : ℝ) ≤ u * ((N : ℝ) + 1) :=
        le_trans (by exact_mod_cast hgt.le) (Nat.floor_le (by positivity))
      have h1 : (N : ℝ) * step ≤ t + R := by
        calc (N : ℝ) * step ≤ (u * ((N : ℝ) + 1)) * step :=
              mul_le_mul_of_nonneg_right hfl1 hstep_pos.le
          _ = u * (((N : ℝ) + 1) * step) := by ring
          _ = t + R := by rw [hmul, hut]
      rw [hk0eq]
      constructor <;> linarith [ht.2, hmul]
  · intro t
    have hpair : ∀ k₁ k₂ : Fin (N + 1), t ∈ J k₁ → t ∈ J k₂ →
        (k₁.val : ℝ) < (k₂.val : ℝ) + 2 := by
      intro k₁ k₂ h1 h2
      simp only [J, mem_Ioo] at h1 h2
      have hdiff : ((k₁.val : ℝ) - (k₂.val : ℝ) - 3 / 2) * step < 0 := by linarith
      nlinarith
    by_cases hne : ({k : Fin (N + 1) | t ∈ J k}).Nonempty
    · have hfin : ({k : Fin (N + 1) | t ∈ J k}).Finite := toFinite _
      let S : Finset (Fin (N + 1)) := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hne
      let kmin := S.min' hSne
      have hkmin : t ∈ J kmin := hfin.mem_toFinset.1 (S.min'_mem hSne)
      have hsub : {k : Fin (N + 1) | t ∈ J k} ⊆
          {kmin, ⟨min N (kmin.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩} := by
        intro k hk
        have hge : kmin.val ≤ k.val := S.min'_le k (hfin.mem_toFinset.2 hk)
        have hltN : k.val < kmin.val + 2 := by exact_mod_cast hpair k kmin hk hkmin
        rcases (show k.val = kmin.val ∨ k.val = kmin.val + 1 by omega) with heq | heq
        · exact Or.inl (Fin.ext heq)
        · refine Or.inr (Fin.ext ?_)
          change k.val = min N (kmin.val + 1)
          have hkN : k.val ≤ N := Nat.lt_succ_iff.1 k.isLt
          omega
      exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
    · rw [not_nonempty_iff_eq_empty.1 hne, ncard_empty]
      exact Nat.zero_le 2

/-- Covering dimension of `OnePoint ℝ` is at most `1` (neighbourhood of `∞` plus a uniform grid
on a large compact interval `[-R, R]`). -/
private theorem onePoint_real_dimAtMostOne : DimAtMostOneSpace (OnePoint ℝ) := by
  classical
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  have hinf : (∞ : OnePoint ℝ) ∈ ⋃ i, U i := hUcov ▸ trivial
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hinf
  have hKcmp : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' U i₀)ᶜ :=
    (OnePoint.isOpen_iff_of_mem' hi₀).1 (hUo i₀) |>.1
  obtain ⟨M, hM⟩ := hKcmp.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 M + 2
  have hRgt : 2 < R := by dsimp [R]; linarith [le_max_left (1 : ℝ) M]
  have hRpos : 0 < R := by linarith
  have hMlt : M < R - 1 := by dsimp [R]; linarith [le_max_right (1 : ℝ) M]
  have hU₀_tail : ∀ t : ℝ, t < -R + 1 ∨ R - 1 < t → (t : OnePoint ℝ) ∈ U i₀ := by
    intro t ht
    by_contra hnot
    have hmem : t ∈ Metric.closedBall (0 : ℝ) M := hM hnot
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    rcases ht with h1 | h2 <;> linarith
  let Uℝ : Fin m → Set ℝ := fun i ↦ ((↑) : ℝ → OnePoint ℝ) ⁻¹' U i
  have hUℝo : ∀ i, IsOpen (Uℝ i) := fun i ↦ (hUo i).preimage OnePoint.continuous_coe
  have hUℝcov : Icc (-R) R ⊆ ⋃ i, Uℝ i := fun t _ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcov ▸ mem_univ (t : OnePoint ℝ))
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨N, step, J, c, hstep_pos, hstep_half, hmul, hJdef, hc, hJcov, hJcard⟩ :=
    uniform_grid_Icc Uℝ hUℝo hRpos hUℝcov
  let W₀ : Set (OnePoint ℝ) := (((↑) : ℝ → OnePoint ℝ) '' Icc (-R + step / 8) (R - step / 8))ᶜ
  have hW₀o : IsOpen W₀ := OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_Icc, isCompact_Icc⟩
  have hW₀sub : W₀ ⊆ U i₀ := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact hi₀
    | coe t =>
      have ht : t ∉ Icc (-R + step / 8) (R - step / 8) := fun hmem ↦ hx ⟨t, hmem, rfl⟩
      simp only [mem_Icc, not_and_or, not_le] at ht
      apply hU₀_tail t
      rcases ht with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  let V : Fin m → Set (OnePoint ℝ) := fun i ↦
    (if i = i₀ then W₀ else ∅) ∪
      ⋃ (k : Fin (N + 1)) (_ : c k = i), ((↑) : ℝ → OnePoint ℝ) '' J k
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : IsOpen (if i = i₀ then W₀ else ∅) := by by_cases h : i = i₀ <;> simp [h, hW₀o]
    exact h1.union (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
      OnePoint.isOpen_image_coe.2 (hJdef k ▸ isOpen_Ioo))
  · intro i x hx
    rcases hx with hxW | hxJ
    · by_cases h : i = i₀
      · subst h; exact hW₀sub (by simpa using hxW)
      · simp [h] at hxW
    · obtain ⟨k, rfl, t, ht, rfl⟩ := by simpa only [mem_iUnion, exists_prop] using hxJ
      exact hc k ht
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true, V]
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨i₀, Or.inl ?_⟩
      simp only [↓reduceIte, W₀, mem_compl_iff]
      exact OnePoint.infty_notMem_image_coe
    | coe t =>
      by_cases ht : t ∈ Icc (-R) R
      · obtain ⟨k, hk⟩ := hJcov t ht
        exact ⟨c k, Or.inr (mem_iUnion₂.2 ⟨k, rfl, t, hk, rfl⟩)⟩
      · refine ⟨i₀, Or.inl ?_⟩
        simp only [↓reduceIte, W₀, mem_compl_iff, mem_image, OnePoint.coe_eq_coe, exists_eq_right]
        intro hmem
        exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro x
    induction x using OnePoint.rec with
    | infty =>
      have hsub : {i : Fin m | (∞ : OnePoint ℝ) ∈ V i} ⊆ {i₀} := by
        intro i hi
        rcases hi with hW | hJ
        · by_cases h : i = i₀
          · exact h
          · simp [h] at hW
        · obtain ⟨_, _, _, _, hEq⟩ := by simpa only [mem_iUnion, exists_prop] using hJ
          exact (OnePoint.coe_ne_infty _ hEq).elim
      exact (ncard_le_ncard hsub (toFinite _)).trans (by simp)
    | coe t =>
      by_cases htW : (t : OnePoint ℝ) ∈ W₀
      · have ht_out : t < -R + step / 8 ∨ R - step / 8 < t := by
          have hnot : t ∉ Icc (-R + step / 8) (R - step / 8) := fun hmem ↦ htW ⟨t, hmem, rfl⟩
          simpa only [mem_Icc, not_and_or, not_le] using hnot
        rcases ht_out with htL | htR
        · have hsub : {i : Fin m | (t : OnePoint ℝ) ∈ V i} ⊆ {i₀, c ⟨0, Nat.succ_pos N⟩} := by
            intro i hi
            rcases hi with hW | hJ
            · by_cases h : i = i₀
              · exact Or.inl h
              · simp [h] at hW
            · obtain ⟨k, rfl, u, hu, hEq⟩ := by simpa only [mem_iUnion, exists_prop] using hJ
              have hut : u = t := OnePoint.coe_injective hEq
              subst hut
              have hk0 : k = ⟨0, Nat.succ_pos N⟩ := by
                apply Fin.ext
                by_contra hne0
                have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
                have : step ≤ (k.val : ℝ) * step := by nlinarith
                rw [hJdef k] at hu
                linarith [hu.1]
              exact Or.inr (congrArg c hk0)
          exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
        · have hsub : {i : Fin m | (t : OnePoint ℝ) ∈ V i} ⊆ {i₀, c ⟨N, Nat.lt_succ_self N⟩} := by
            intro i hi
            rcases hi with hW | hJ
            · by_cases h : i = i₀
              · exact Or.inl h
              · simp [h] at hW
            · obtain ⟨k, rfl, u, hu, hEq⟩ := by simpa only [mem_iUnion, exists_prop] using hJ
              have hut : u = t := OnePoint.coe_injective hEq
              subst hut
              have hkN : k = ⟨N, Nat.lt_succ_self N⟩ := by
                apply Fin.ext
                by_contra hneN
                have hklt : k.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 k.isLt) hneN
                have hk1 : ((k.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hklt
                have : ((k.val : ℝ) + 1) * step ≤ (N : ℝ) * step := by nlinarith
                have hNstep : (N : ℝ) * step = 2 * R - step := by linarith
                rw [hJdef k] at hu
                linarith [hu.2]
              exact Or.inr (congrArg c hkN)
          exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
      · have hsubV : {i : Fin m | (t : OnePoint ℝ) ∈ V i} ⊆ c '' {k : Fin (N + 1) | t ∈ J k} := by
          intro i hi
          rcases hi with hW | hJ
          · by_cases h : i = i₀
            · subst h; exact (htW (by simpa using hW)).elim
            · simp [h] at hW
          · obtain ⟨k, rfl, u, hu, hEq⟩ := by simpa only [mem_iUnion, exists_prop] using hJ
            exact ⟨k, OnePoint.coe_injective hEq ▸ hu, rfl⟩
        exact (ncard_le_ncard hsubV (toFinite _)).trans ((ncard_image_le (toFinite _)).trans
          (hJcard t))

/-! ### 1. The Circle (`Circle`) -/

/-- The circle is not contractible (its fundamental group is `ℤ`, not trivial). -/
theorem circle_not_contractible : ¬ContractibleSpace Circle := by
  intro _
  obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int 1
  have h01 : e.symm (Multiplicative.ofAdd (0 : ℤ)) = e.symm (Multiplicative.ofAdd (1 : ℤ)) :=
    Subsingleton.elim _ _
  have hmul : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) := e.symm.injective h01
  exact zero_ne_one (Multiplicative.ofAdd.injective hmul)

/-- The circle has a countable dispersion set (the point at infinity together with the rationals
under the one-point compactification homeomorphism `OnePoint ℝ ≃ₜ Circle`). -/
theorem circle_hasCountableDispersionSet : HasCountableDispersionSet Circle := by
  obtain ⟨e⟩ := Circle.nonempty_onePoint_real_homeomorph
  let D : Set Circle := insert (e ∞) (e '' (((↑) : ℝ → OnePoint ℝ) '' range ((↑) : ℚ → ℝ)))
  refine ⟨D, (((countable_range ((↑) : ℚ → ℝ)).image _).image _).insert _, ?_⟩
  intro s hs hsc
  let t : Set ℝ := ((↑) : ℝ → OnePoint ℝ) ⁻¹' (e.symm '' s)
  have himg : ((↑) : ℝ → OnePoint ℝ) '' t = e.symm '' s := by
    ext z
    simp only [mem_image, t, mem_preimage]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · rintro ⟨w, hw, rfl⟩
      have hne : e.symm w ≠ ∞ := fun hinf ↦
        hs hw (Or.inl (by simpa [hinf] using (e.apply_symm_apply w).symm))
      obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.1 hne
      exact ⟨r, ⟨w, hw, hr.symm⟩, hr⟩
  have htc : IsPreconnected t := by
    have hemb : Topology.IsInducing ((↑) : ℝ → OnePoint ℝ) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
    rw [← hemb.isPreconnected_image, himg]
    exact hsc.image e.symm e.symm.continuous.continuousOn
  have hdisj : ∀ q : ℚ, (q : ℝ) ∉ t := by
    intro q hq
    obtain ⟨w, hw, heq⟩ := hq
    have hwD : w ∈ D := Or.inr ⟨(q : ℝ), ⟨(q : ℝ), ⟨q, rfl⟩, rfl⟩, by
      simpa [heq] using e.apply_symm_apply w⟩
    exact hs hw hwD
  have htsub : t.Subsingleton := subsingleton_of_isPreconnected_disjoint_rat htc hdisj
  intro x hx y hy
  have hx' : e.symm x ∈ ((↑) : ℝ → OnePoint ℝ) '' t := himg.symm ▸ ⟨x, hx, rfl⟩
  have hy' : e.symm y ∈ ((↑) : ℝ → OnePoint ℝ) '' t := himg.symm ▸ ⟨y, hy, rfl⟩
  obtain ⟨rx, hrx, hrx_eq⟩ := hx'
  obtain ⟨ry, hry, hry_eq⟩ := hy'
  have hr : rx = ry := htsub hrx hry
  exact e.symm.injective (hrx_eq.symm.trans ((congrArg _ hr).trans hry_eq))

/-- The circle has covering dimension at most `1`. -/
theorem circle_dimAtMostOne : DimAtMostOneSpace Circle := by
  obtain ⟨e⟩ := Circle.nonempty_onePoint_real_homeomorph
  have _ : DimAtMostOneSpace (OnePoint ℝ) := onePoint_real_dimAtMostOne
  exact (Homeomorph.dimAtMostOneSpace_iff e).1 inferInstance

/-- The circle is countable dense homogeneous (send a chosen point of each countable dense subset
to `∞` under `OnePoint ℝ ≃ₜ Circle`, apply CDH of `ℝ`, and extend across `∞`). -/
theorem circle_countableDenseHomogeneous : CountableDenseHomogeneousSpace Circle := by
  obtain ⟨e₀⟩ := Circle.nonempty_onePoint_real_homeomorph
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := hD₁d.nonempty_iff.2 ⟨1⟩
  obtain ⟨p₂, hp₂⟩ := hD₂d.nonempty_iff.2 ⟨1⟩
  let q₀ : Circle := e₀ ∞
  let e₁ : OnePoint ℝ ≃ₜ Circle := e₀.trans (Homeomorph.mulLeft (p₁ * q₀⁻¹))
  let e₂ : OnePoint ℝ ≃ₜ Circle := e₀.trans (Homeomorph.mulLeft (p₂ * q₀⁻¹))
  have he₁_inf : e₁ ∞ = p₁ := by simp [e₁, q₀]
  have he₂_inf : e₂ ∞ = p₂ := by simp [e₂, q₀]
  let f₁ : ℝ → Circle := fun r ↦ e₁ r
  let f₂ : ℝ → Circle := fun r ↦ e₂ r
  have hf₁_open : Topology.IsOpenEmbedding f₁ :=
    e₁.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hf₂_open : Topology.IsOpenEmbedding f₂ :=
    e₂.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let E₁ : Set ℝ := f₁ ⁻¹' D₁
  let E₂ : Set ℝ := f₂ ⁻¹' D₂
  have hE₁c : E₁.Countable := hD₁c.preimage hf₁_open.injective
  have hE₂c : E₂.Countable := hD₂c.preimage hf₂_open.injective
  have hE₁d : Dense E₁ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨r, hr⟩
    obtain ⟨z, ⟨u, hu, rfl⟩, hzD⟩ :=
      hD₁d.inter_open_nonempty (f₁ '' U) (hf₁_open.isOpenMap U hUo) ⟨f₁ r, r, hr, rfl⟩
    exact ⟨u, hu, hzD⟩
  have hE₂d : Dense E₂ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨r, hr⟩
    obtain ⟨z, ⟨u, hu, rfl⟩, hzD⟩ :=
      hD₂d.inter_open_nonempty (f₂ '' U) (hf₂_open.isOpenMap U hUo) ⟨f₂ r, r, hr, rfl⟩
    exact ⟨u, hu, hzD⟩
  obtain ⟨h, hh⟩ := realLine_countableDenseHomogeneous.out E₁ E₂ hE₁c hE₁d hE₂c hE₂d
  let H : Circle ≃ₜ Circle := e₁.symm.trans (h.onePointCongr.trans e₂)
  refine ⟨H, ?_⟩
  ext z
  simp only [mem_image, H, Homeomorph.trans_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases hw' : e₁.symm w using OnePoint.rec with
    | infty =>
      simp only [Homeomorph.onePointCongr_apply, OnePoint.map_infty, he₂_inf]
      exact hp₂
    | coe r =>
      have hrE₁ : r ∈ E₁ := by
        change e₁ r ∈ D₁
        rw [← hw', e₁.apply_symm_apply]
        exact hw
      have hhrE₂ : h r ∈ E₂ := hh ▸ ⟨r, hrE₁, rfl⟩
      simpa [E₂, f₂] using hhrE₂
  · intro hz
    cases hz' : e₂.symm z using OnePoint.rec with
    | infty =>
      refine ⟨p₁, hp₁, ?_⟩
      have hzeq : z = p₂ := by
        have := congrArg e₂ hz'
        simpa [he₂_inf] using this
      rw [← he₁_inf, e₁.symm_apply_apply]
      simpa [he₂_inf] using hzeq.symm
    | coe s =>
      have hsE₂ : s ∈ E₂ := by
        change e₂ s ∈ D₂
        rw [← hz', e₂.apply_symm_apply]
        exact hz
      have hhs : s ∈ h '' E₁ := hh.symm ▸ hsE₂
      obtain ⟨r, hrE₁, rfl⟩ := hhs
      refine ⟨e₁ r, hrE₁, ?_⟩
      rw [e₁.symm_apply_apply]
      have := congrArg e₂ hz'
      simpa using this.symm

/-! ### 2. The Torus (`Circle × Circle`) -/

/-- The torus is not contractible (it retracts onto `Circle`). -/
theorem torus_not_contractible : ¬ContractibleSpace (Circle × Circle) :=
  not_contractible_of_retract
    ⟨fun z : Circle ↦ (z, (1 : Circle)), continuous_id.prodMk continuous_const⟩
    ⟨Prod.fst, continuous_fst⟩
    (fun _ ↦ rfl)
    circle_not_contractible

/-- The torus admits a topological group structure. -/
theorem torus_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure (Circle × Circle) :=
  ⟨inferInstance, inferInstance⟩

/-- The circle is uncountable. -/
private theorem circle_not_countable : ¬(univ : Set Circle).Countable := by
  intro hc
  obtain ⟨e⟩ := Circle.nonempty_onePoint_real_homeomorph
  have hR : (univ : Set ℝ).Countable := by
    have hpre := hc.preimage (e.injective.comp OnePoint.coe_injective)
    simpa [preimage_univ] using hpre
  exact RealLine.not_countable hR

/-- The torus has no countable dispersion set. -/
theorem torus_not_hasCountableDispersionSet : ¬HasCountableDispersionSet (Circle × Circle) := by
  have _ : Nontrivial Circle := Circle.nontrivial
  exact not_hasCountableDispersionSet_prod circle_not_countable

/-- The torus does not embed into `ℝ`. -/
theorem torus_not_embeddableInRealLine : ¬EmbeddableInRealLine (Circle × Circle) := fun _ ↦
  torus_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-- The torus is finite-dimensional (`CoveringDimLe (Circle × Circle) 3`). -/
theorem torus_finiteDimensional : FiniteDimensionalSpace (Circle × Circle) :=
  ⟨3, coveringDimLe_prod_of_compact circle_dimAtMostOne.out circle_dimAtMostOne.out⟩

/-! ### 3. The Plane (`ℝ × ℝ`) and Closed Half-Plane (`ℝ × Set.Ico (0 : ℝ) 1`) -/

/-- The Euclidean plane is contractible. -/
theorem plane_contractible : ContractibleSpace (ℝ × ℝ) := inferInstance

/-- The Euclidean plane admits a topological group structure. -/
theorem plane_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure (ℝ × ℝ) :=
  admitsTopologicalGroupStructure_of_addGroup

/-- The Euclidean plane has no countable dispersion set. -/
theorem plane_not_hasCountableDispersionSet : ¬HasCountableDispersionSet (ℝ × ℝ) :=
  not_hasCountableDispersionSet_prod RealLine.not_countable

/-- The Euclidean plane does not embed into `ℝ`. -/
theorem plane_not_embeddableInRealLine : ¬EmbeddableInRealLine (ℝ × ℝ) := fun _ ↦
  plane_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-- Helper: every compact interval `[a, b]` with `a < b` is homeomorphic to `unitInterval`. -/
private def homeomorphIccUnitInterval {a b : ℝ} (hab : a < b) : Icc a b ≃ₜ I where
  toFun x := ⟨(x.val - a) / (b - a),
    div_nonneg (sub_nonneg.2 x.property.1) (sub_pos.2 hab).le,
    (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right x.property.2 a)⟩
  invFun t := ⟨a + (b - a) * t.val,
    by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  left_inv x := Subtype.ext (by have h : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [h]; ring)
  right_inv t := Subtype.ext (by have h : b - a ≠ 0 := (sub_pos.2 hab).ne'; field_simp [h]; ring)
  continuous_toFun := ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _
  continuous_invFun :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

/-- Helper: the two staggered families of compact intervals covering `ℝ`. -/
private def planeTileClosed (a : Bool) (k : ℤ) : Set ℝ :=
  if a then Icc ((2 * k : ℝ) + 3 / 4) ((2 * k : ℝ) + 9 / 4)
  else Icc ((2 * k : ℝ) - 1 / 4) ((2 * k : ℝ) + 5 / 4)

/-- Helper: the open interiors of the staggered tiles on `ℝ`. -/
private def planeTileOpen (a : Bool) (k : ℤ) : Set ℝ :=
  if a then Ioo ((2 * k : ℝ) + 3 / 4) ((2 * k : ℝ) + 9 / 4)
  else Ioo ((2 * k : ℝ) - 1 / 4) ((2 * k : ℝ) + 5 / 4)

private theorem planeTileOpen_isOpen (a : Bool) (k : ℤ) : IsOpen (planeTileOpen a k) := by
  cases a <;> simp [planeTileOpen, isOpen_Ioo]

private theorem planeTileOpen_subset_closed (a : Bool) (k : ℤ) :
    planeTileOpen a k ⊆ planeTileClosed a k := by
  cases a <;> simp [planeTileOpen, planeTileClosed, Ioo_subset_Icc_self]

private theorem planeTileOpen_uniq (a : Bool) {k₁ k₂ : ℤ} {x : ℝ}
    (h1 : x ∈ planeTileOpen a k₁) (h2 : x ∈ planeTileOpen a k₂) : k₁ = k₂ := by
  cases a
  · simp only [planeTileOpen, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at h1 h2
    have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  · simp only [planeTileOpen, ↓reduceIte, mem_Ioo] at h1 h2
    have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega

private theorem planeTileOpen_cover (x : ℝ) : ∃ (a : Bool) (k : ℤ), x ∈ planeTileOpen a k := by
  let n : ℤ := Int.floor x
  have hn1 : (n : ℝ) ≤ x := Int.floor_le x
  have hn2 : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨false, k, ?_⟩
    have hcast : (n : ℝ) = 2 * (k : ℝ) := by
      have : (n : ℝ) = ((k + k : ℤ) : ℝ) := congrArg Int.cast hk
      push_cast at this
      linarith
    simp only [planeTileOpen, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    constructor <;> linarith
  · refine ⟨true, k, ?_⟩
    have hcast : (n : ℝ) = 2 * (k : ℝ) + 1 := by
      have : (n : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := congrArg Int.cast hk
      push_cast at this
      linarith
    simp only [planeTileOpen, ↓reduceIte, mem_Ioo]
    constructor <;> linarith

private theorem planeTileClosed_homeomorph (a : Bool) (k : ℤ) :
    Nonempty (planeTileClosed a k ≃ₜ I) := by
  cases a
  · exact ⟨homeomorphIccUnitInterval (by linarith)⟩
  · exact ⟨homeomorphIccUnitInterval (by linarith)⟩

/-- The Euclidean plane is finite-dimensional (`CoveringDimLe (ℝ × ℝ) 15` via a four-color
staggered grid of compact squares). -/
theorem plane_finiteDimensional : FiniteDimensionalSpace (ℝ × ℝ) := by
  classical
  have hsq : CoveringDimLe (I × I) 3 :=
    coveringDimLe_prod_of_compact unitInterval_dimAtMostOne.out unitInterval_dimAtMostOne.out
  refine ⟨15, fun m U hUo hUcov ↦ ?_⟩
  have htile : ∀ (a b : Bool) (k l : ℤ), ∃ W : Fin m → Set (ℝ × ℝ),
      (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i ∩ (planeTileOpen a k ×ˢ planeTileOpen b l)) ∧
      (⋃ i, W i) = planeTileOpen a k ×ˢ planeTileOpen b l ∧
      ∀ p : ℝ × ℝ, {i : Fin m | p ∈ W i}.ncard ≤ 4 := by
    intro a b k l
    obtain ⟨ea⟩ := planeTileClosed_homeomorph a k
    obtain ⟨eb⟩ := planeTileClosed_homeomorph b l
    let K : Set (ℝ × ℝ) := planeTileClosed a k ×ˢ planeTileClosed b l
    let O : Set (ℝ × ℝ) := planeTileOpen a k ×ˢ planeTileOpen b l
    have hOK : O ⊆ K :=
      prod_mono (planeTileOpen_subset_closed a k) (planeTileOpen_subset_closed b l)
    have hOo : IsOpen O := (planeTileOpen_isOpen a k).prod (planeTileOpen_isOpen b l)
    let eK : K ≃ₜ I × I := (Homeomorph.Set.prod _ _).trans (ea.prodCongr eb)
    have hKdim : CoveringDimLe K 3 := Homeomorph.coveringDimLe_of_homeomorph eK.symm hsq
    let UK : Fin m → Set K := fun i ↦ Subtype.val ⁻¹' U i
    have hUKo : ∀ i, IsOpen (UK i) := fun i ↦ (hUo i).preimage continuous_subtype_val
    have hUKcov : (⋃ i, UK i) = univ := by
      ext p
      simp only [mem_iUnion, mem_univ, iff_true, UK, mem_preimage]
      exact mem_iUnion.1 (hUcov ▸ mem_univ p.val)
    obtain ⟨VK, hVKo, hVKsub, hVKcov, hVKord⟩ := hKdim m UK hUKo hUKcov
    let W : Fin m → Set (ℝ × ℝ) := fun i ↦ (Subtype.val '' VK i) ∩ O
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨G, hGo, hGpre⟩ := isOpen_induced_iff.1 (hVKo i)
      have hWeq : W i = G ∩ O := by
        ext p
        simp only [W, mem_inter_iff, mem_image]
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hpO⟩
          have hqG : q ∈ Subtype.val ⁻¹' G := hGpre.symm ▸ hq
          exact ⟨hqG, hpO⟩
        · rintro ⟨hpG, hpO⟩
          exact ⟨⟨⟨p, hOK hpO⟩, hGpre ▸ hpG, rfl⟩, hpO⟩
      rw [hWeq]
      exact hGo.inter hOo
    · intro i p ⟨⟨q, hq, hqp⟩, hpO⟩
      exact ⟨hqp ▸ hVKsub i hq, hpO⟩
    · ext p
      simp only [mem_iUnion, W, mem_inter_iff, mem_image]
      constructor
      · rintro ⟨_, _, hpO⟩; exact hpO
      · intro hpO
        have hmem : (⟨p, hOK hpO⟩ : K) ∈ ⋃ i, VK i := hVKcov ▸ trivial
        obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact ⟨i, ⟨⟨p, hOK hpO⟩, hi, rfl⟩, hpO⟩
    · intro p
      by_cases hpO : p ∈ O
      · have hsub : {i : Fin m | p ∈ W i} ⊆ {i : Fin m | (⟨p, hOK hpO⟩ : K) ∈ VK i} := by
          intro i ⟨⟨q, hq, hqp⟩, _⟩
          have hqeq : q = ⟨p, hOK hpO⟩ := Subtype.ext hqp
          exact hqeq ▸ hq
        exact (ncard_le_ncard hsub (toFinite _)).trans (hVKord ⟨p, hOK hpO⟩)
      · have hemp : {i : Fin m | p ∈ W i} = ∅ := by
          ext i
          simp only [mem_ofPred_eq, W, mem_inter_iff, mem_empty_iff_false, iff_false]
          exact fun h ↦ hpO h.2
        rw [hemp, ncard_empty]
        exact Nat.zero_le 4
  choose W hWo hWsub hWcov hWord using htile
  let V : Fin m → Set (ℝ × ℝ) := fun i ↦ ⋃ (a : Bool) (b : Bool) (k : ℤ) (l : ℤ), W a b k l i
  refine ⟨V, fun i ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun k ↦
    isOpen_iUnion fun l ↦ hWo a b k l i, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨a, b, k, l, hmem⟩ := by simpa only [V, mem_iUnion] using hp
    exact (hWsub a b k l i hmem).1
  · ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true, V]
    obtain ⟨a, k, hx⟩ := planeTileOpen_cover x
    obtain ⟨b, l, hy⟩ := planeTileOpen_cover y
    have hmem : (x, y) ∈ ⋃ i, W a b k l i := (hWcov a b k l).symm ▸ ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact ⟨i, a, b, k, l, hi⟩
  · intro ⟨x, y⟩
    let Sab : Bool × Bool → Set (Fin m) := fun ab ↦
      {i : Fin m | ∃ (k l : ℤ), (x, y) ∈ W ab.1 ab.2 k l i}
    have hSab_card : ∀ ab : Bool × Bool, (Sab ab).ncard ≤ 4 := by
      rintro ⟨a, b⟩
      by_cases hex : ∃ (k l : ℤ), (x, y) ∈ planeTileOpen a k ×ˢ planeTileOpen b l
      · obtain ⟨k₀, l₀, hx₀, hy₀⟩ := hex
        have hsub : Sab (a, b) ⊆ {i : Fin m | (x, y) ∈ W a b k₀ l₀ i} := by
          intro i ⟨k, l, hi⟩
          have hxy := (hWsub a b k l i hi).2
          have hkeq : k = k₀ := planeTileOpen_uniq a hxy.1 hx₀
          have hleq : l = l₀ := planeTileOpen_uniq b hxy.2 hy₀
          subst hkeq hleq
          exact hi
        exact (ncard_le_ncard hsub (toFinite _)).trans (hWord a b k₀ l₀ (x, y))
      · have hemp : Sab (a, b) = ∅ := by
          ext i
          simp only [Sab, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨k, l, hi⟩
          exact hex ⟨k, l, (hWsub a b k l i hi).2⟩
        rw [hemp, ncard_empty]
        exact Nat.zero_le 4
    have hVsub : {i : Fin m | (x, y) ∈ V i} ⊆
        Sab (false, false) ∪ Sab (false, true) ∪ (Sab (true, false) ∪ Sab (true, true)) := by
      intro i hi
      obtain ⟨a, b, k, l, hmem⟩ := by simpa only [V, mem_iUnion] using hi
      cases a <;> cases b
      · exact Or.inl (Or.inl ⟨k, l, hmem⟩)
      · exact Or.inl (Or.inr ⟨k, l, hmem⟩)
      · exact Or.inr (Or.inl ⟨k, l, hmem⟩)
      · exact Or.inr (Or.inr ⟨k, l, hmem⟩)
    calc {i : Fin m | (x, y) ∈ V i}.ncard
        ≤ (Sab (false, false) ∪ Sab (false, true) ∪
            (Sab (true, false) ∪ Sab (true, true))).ncard := ncard_le_ncard hVsub (toFinite _)
      _ ≤ (Sab (false, false) ∪ Sab (false, true)).ncard +
            (Sab (true, false) ∪ Sab (true, true)).ncard := ncard_union_le _ _
      _ ≤ ((Sab (false, false)).ncard + (Sab (false, true)).ncard) +
            ((Sab (true, false)).ncard + (Sab (true, true)).ncard) :=
          Nat.add_le_add (ncard_union_le _ _) (ncard_union_le _ _)
      _ ≤ (4 + 4) + (4 + 4) := by
          have h1 := hSab_card (false, false)
          have h2 := hSab_card (false, true)
          have h3 := hSab_card (true, false)
          have h4 := hSab_card (true, true)
          omega

/-- The closed half-plane `ℝ × [0, 1)` is contractible. -/
theorem closedHalfPlane_contractible : ContractibleSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  have _ : ContractibleSpace (Set.Ico (0 : ℝ) 1) :=
    (convex_Ico (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Ico.2 zero_lt_one⟩
  infer_instance

/-- The closed half-plane does not have the fixed-point property (`(x, y) ↦ (x + 1, y)`). -/
theorem closedHalfPlane_not_fixedPointProperty :
    ¬FixedPointProperty (ℝ × Set.Ico (0 : ℝ) 1) := fun ⟨h⟩ ↦ by
  obtain ⟨⟨x, y⟩, hxy⟩ := h (fun p ↦ (p.1 + 1, p.2))
    ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hx : x + 1 = x := congrArg Prod.fst hxy
  linarith

/-- The closed half-plane has no countable dispersion set. -/
theorem closedHalfPlane_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet (ℝ × Set.Ico (0 : ℝ) 1) := by
  have _ : PreconnectedSpace (Set.Ico (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
  have _ : Nontrivial (Set.Ico (0 : ℝ) 1) :=
    ⟨⟨⟨0, le_rfl, zero_lt_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩⟩
  exact not_hasCountableDispersionSet_prod RealLine.not_countable

/-- The closed half-plane does not embed into `ℝ`. -/
theorem closedHalfPlane_not_embeddableInRealLine :
    ¬EmbeddableInRealLine (ℝ × Set.Ico (0 : ℝ) 1) := fun _ ↦
  closedHalfPlane_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-! ### 4. Simple real-line sums and products -/

/-- Helper: `ℝ ⊕ Unit` cannot be homeomorphic to any linearly ordered topological space. -/
private theorem realLinePlusPoint_not_homeomorph_orderTopology {X : Type*} [TopologicalSpace X]
    [LinearOrder X] [OrderTopology X] (e : ℝ ⊕ Unit ≃ₜ X) : False := by
  let f : ℝ → X := fun x ↦ e (Sum.inl x)
  have hf_cont : Continuous f := e.continuous.comp continuous_inl
  have hf_inj : Injective f := e.injective.comp Sum.inl_injective
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hΔconv : Convex ℝ Δ := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 a b ha hb hab
    have h1' : x₁ < y₁ := h1
    have h2' : x₂ < y₂ := h2
    change a * x₁ + b * x₂ < a * y₁ + b * y₂
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; simpa using h2'
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hΔconn : IsPreconnected Δ := hΔconv.isPreconnected
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | f p.1 < f p.2}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | f p.2 < f p.1}
  have hAo : IsOpen A := isOpen_lt (hf_cont.comp continuous_fst) (hf_cont.comp continuous_snd)
  have hBo : IsOpen B := isOpen_lt (hf_cont.comp continuous_snd) (hf_cont.comp continuous_fst)
  have hcov : Δ ⊆ A ∪ B := fun ⟨x, y⟩ hxy ↦
    lt_or_gt_of_ne (fun heq ↦ ne_of_lt hxy (hf_inj heq))
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2
  have hmono_or_anti : StrictMono f ∨ StrictAnti f := by
    by_cases hA : (Δ ∩ A).Nonempty
    · by_cases hB : (Δ ∩ B).Nonempty
      · obtain ⟨p, _, hpA, hpB⟩ := hΔconn A B hAo hBo hcov hA hB
        exact (Set.disjoint_left.1 hdisj hpA hpB).elim
      · left
        intro x y hxy
        rcases hcov (show (x, y) ∈ Δ from hxy) with h | h
        · exact h
        · exact (hB ⟨(x, y), hxy, h⟩).elim
    · right
      intro x y hxy
      rcases hcov (show (x, y) ∈ Δ from hxy) with h | h
      · exact (hA ⟨(x, y), hxy, h⟩).elim
      · exact h
  have hno_min : ∀ x : ℝ, ∃ y : ℝ, f y < f x := fun x ↦ by
    rcases hmono_or_anti with hm | ha
    · exact ⟨x - 1, hm (by linarith)⟩
    · exact ⟨x + 1, ha (by linarith)⟩
  have hno_max : ∀ x : ℝ, ∃ y : ℝ, f x < f y := fun x ↦ by
    rcases hmono_or_anti with hm | ha
    · exact ⟨x + 1, hm (by linarith)⟩
    · exact ⟨x - 1, ha (by linarith)⟩
  let p : X := e (Sum.inr ())
  have hfp_ne : ∀ x : ℝ, f x ≠ p := fun x h ↦ Sum.inl_ne_inr (e.injective h)
  have hSord : (range f).OrdConnected := (isPreconnected_range hf_cont).ordConnected
  have hp_side : (∀ x : ℝ, p < f x) ∨ (∀ x : ℝ, f x < p) := by
    by_cases hlt : ∃ x : ℝ, f x < p
    · right
      intro y
      rcases lt_trichotomy (f y) p with h | h | h
      · exact h
      · exact (hfp_ne y h).elim
      · obtain ⟨x, hx⟩ := hlt
        obtain ⟨z, hz⟩ := hSord.out ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨hx.le, h.le⟩
        exact (hfp_ne z hz).elim
    · left
      push Not at hlt
      intro x
      exact lt_of_le_of_ne (hlt x) (Ne.symm (hfp_ne x))
  have hopen_p : IsOpen ({p} : Set X) := by
    have heq : ({p} : Set X) = e '' range Sum.inr := by
      ext z
      simp only [mem_singleton_iff, mem_image, mem_range, p]
      constructor
      · rintro rfl; exact ⟨Sum.inr (), ⟨(), rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; cases u; rfl
    rw [heq]
    exact e.isOpenMap _ isOpen_range_inr
  have hp_nhds : ({p} : Set X) ∈ 𝓝 p := hopen_p.mem_nhds rfl
  rcases hp_side with hbelow | habove
  · have hbot : IsBot p := fun z ↦ by
      have hz := e.apply_symm_apply z
      cases hez : e.symm z with
      | inl x =>
        have : z = f x := by rw [← hz, hez]
        exact this ▸ (hbelow x).le
      | inr u =>
        cases u
        have : z = p := by rw [← hz, hez]
        exact this ▸ le_rfl
    have hbas : (𝓝 p).HasBasis (fun b : X ↦ b ∈ Ioi p) Iio := by
      rw [nhds_eq_order]
      have htop1 : (⨅ b ∈ Iio p, 𝓟 (Ioi b)) = ⊤ :=
        iInf_eq_top.2 fun b ↦ iInf_eq_top.2 fun hbp ↦ (not_lt_of_ge (hbot b) hbp).elim
      rw [htop1, top_inf_eq]
      exact Filter.hasBasis_biInf_principal
        (fun b₁ hb₁ b₂ hb₂ ↦ ⟨min b₁ b₂, lt_min hb₁ hb₂, Iio_subset_Iio (min_le_left _ _),
          Iio_subset_Iio (min_le_right _ _)⟩)
        ⟨f 0, hbelow 0⟩
    obtain ⟨b, hpb, hbsub⟩ := hbas.mem_iff.1 hp_nhds
    have hb := e.apply_symm_apply b
    cases heb : e.symm b with
    | inr u =>
      cases u
      have hbp : b = p := by rw [← hb, heb]
      exact lt_irrefl p (hbp ▸ hpb)
    | inl x =>
      have hbx : b = f x := by rw [← hb, heb]
      obtain ⟨y, hy⟩ := hno_min x
      exact hfp_ne y (hbsub (hbx ▸ hy))
  · have htop : IsTop p := fun z ↦ by
      have hz := e.apply_symm_apply z
      cases hez : e.symm z with
      | inl x =>
        have : z = f x := by rw [← hz, hez]
        exact this ▸ (habove x).le
      | inr u =>
        cases u
        have : z = p := by rw [← hz, hez]
        exact this ▸ le_rfl
    have hbas : (𝓝 p).HasBasis (fun a : X ↦ a ∈ Iio p) Ioi := by
      rw [nhds_eq_order]
      have htop2 : (⨅ a ∈ Ioi p, 𝓟 (Iio a)) = ⊤ :=
        iInf_eq_top.2 fun a ↦ iInf_eq_top.2 fun hpa ↦ (not_lt_of_ge (htop a) hpa).elim
      rw [htop2, inf_top_eq]
      exact Filter.hasBasis_biInf_principal
        (fun a₁ ha₁ a₂ ha₂ ↦ ⟨max a₁ a₂, max_lt ha₁ ha₂, Ioi_subset_Ioi (le_max_left _ _),
          Ioi_subset_Ioi (le_max_right _ _)⟩)
        ⟨f 0, habove 0⟩
    obtain ⟨a, hap, hasub⟩ := hbas.mem_iff.1 hp_nhds
    have ha := e.apply_symm_apply a
    cases hea : e.symm a with
    | inr u =>
      cases u
      have hap' : a = p := by rw [← ha, hea]
      exact lt_irrefl p (hap' ▸ hap)
    | inl x =>
      have hax : a = f x := by rw [← ha, hea]
      obtain ⟨y, hy⟩ := hno_max x
      exact hfp_ne y (hasub (hax ▸ hy))

/-- Opaque carrier wrapper for transferring an arbitrary `LinearOrder` without colliding with
existing global `Preorder` instances on products and sums. -/
private def OrderCarrier (α : Type*) : Type _ := α

/-- `ℝ ⊕ Unit` is not linearly orderable: in any compatible linear order, `Sum.inl` is strictly
monotone or antitone, so `range Sum.inl` has no extrema and `Sum.inr ()` cannot be isolated. -/
theorem realLinePlusPoint_not_linearlyOrderable :
    ¬∃ o : LinearOrder (ℝ ⊕ Unit), @OrderTopology (ℝ ⊕ Unit) _ o.toPreorder := by
  rintro ⟨o, ho⟩
  let _ : TopologicalSpace (OrderCarrier (ℝ ⊕ Unit)) :=
    inferInstanceAs (TopologicalSpace (ℝ ⊕ Unit))
  let _ : LinearOrder (OrderCarrier (ℝ ⊕ Unit)) := o
  have _ : OrderTopology (OrderCarrier (ℝ ⊕ Unit)) := ho
  let e : ℝ ⊕ Unit ≃ₜ OrderCarrier (ℝ ⊕ Unit) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  exact realLinePlusPoint_not_homeomorph_orderTopology e

/-- Helper: build a compatible `LinearOrder` and `OrderTopology` on `X` from an injection into a
linearly ordered type `Y` whose order rays are open and form a neighborhood basis for `X`. -/
private theorem linearlyOrderable_of_inj {X Y : Type*} [tX : TopologicalSpace X]
    [LinearOrder Y] (φ : X → Y) (hφ : Injective φ)
    (hray : ∀ q : X, IsOpen (φ ⁻¹' Ioi (φ q)) ∧ IsOpen (φ ⁻¹' Iio (φ q)))
    (hnbd : ∀ U : Set X, IsOpen U → ∀ x ∈ U,
      (∃ a b : X, φ a < φ x ∧ φ x < φ b ∧ ∀ w, φ a < φ w → φ w < φ b → w ∈ U) ∨
      (∃ b : X, φ x < φ b ∧ ∀ w, φ w < φ b → w ∈ U) ∨
      (∃ a : X, φ a < φ x ∧ ∀ w, φ a < φ w → w ∈ U)) :
    ∃ o : LinearOrder X, @OrderTopology X tX o.toPreorder := by
  let o : LinearOrder X := LinearOrder.lift' φ hφ
  let _ : LinearOrder X := o
  have htop_eq : tX = Preorder.topology X := by
    apply le_antisymm
    · rw [Preorder.topology]
      refine le_generateFrom ?_
      rintro s ⟨q, rfl | rfl⟩
      · exact (hray q).1
      · exact (hray q).2
    · intro U hUo
      let _ : TopologicalSpace X := Preorder.topology X
      have _ : OrderTopology X := ⟨rfl⟩
      rw [isOpen_iff_forall_mem_open]
      intro x hxU
      rcases hnbd U hUo x hxU with ⟨a, b, hax, hxb, hsub⟩ | ⟨b, hxb, hsub⟩ | ⟨a, hax, hsub⟩
      · refine ⟨Ioo a b, fun w ⟨h1, h2⟩ ↦ hsub w h1 h2, isOpen_Ioo, hax, hxb⟩
      · refine ⟨Iio b, fun w h2 ↦ hsub w h2, isOpen_Iio, hxb⟩
      · refine ⟨Ioi a, fun w h1 ↦ hsub w h1, isOpen_Ioi, hax⟩
  exact ⟨o, @OrderTopology.mk X tX o.toPreorder htop_eq⟩

/-- `ℝ × ℕ` is linearly orderable (lexicographic order on `ℕ ×ₗ ℝ`). -/
theorem realLineTimesNat_linearlyOrderable :
    ∃ o : LinearOrder (ℝ × ℕ), @OrderTopology (ℝ × ℕ) _ o.toPreorder := by
  let φ : ℝ × ℕ → ℕ ×ₗ ℝ := fun p ↦ toLex (p.2, p.1)
  have hφ : Injective φ := fun ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ h ↦ by
    have h' : (n₁, x₁) = (n₂, x₂) := by
      simpa [φ] using congrArg ofLex h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  refine linearlyOrderable_of_inj φ hφ ?_ ?_
  · intro q
    constructor
    · have heq : φ ⁻¹' Ioi (φ q) = (univ ×ˢ {k : ℕ | q.2 < k}) ∪ (Ioi q.1 ×ˢ {q.2}) := by
        ext ⟨x, n⟩
        simp only [mem_preimage, mem_Ioi, φ, Prod.Lex.lt_iff, mem_union, mem_prod, mem_univ,
          true_and, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ h.imp id (fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩),
          fun h ↦ h.imp id (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩)⟩
      rw [heq]
      exact (isOpen_univ.prod (isOpen_discrete _)).union (isOpen_Ioi.prod (isOpen_discrete _))
    · have heq : φ ⁻¹' Iio (φ q) = (univ ×ˢ {k : ℕ | k < q.2}) ∪ (Iio q.1 ×ˢ {q.2}) := by
        ext ⟨x, n⟩
        simp only [mem_preimage, mem_Iio, φ, Prod.Lex.lt_iff, mem_union, mem_prod, mem_univ,
          true_and, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ h.imp id (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩),
          fun h ↦ h.imp id (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)⟩
      rw [heq]
      exact (isOpen_univ.prod (isOpen_discrete _)).union (isOpen_Iio.prod (isOpen_discrete _))
  · intro U hUo ⟨x, n⟩ hxn
    obtain ⟨A, B, hAo, _, hxA, hnB, hAB⟩ := isOpen_prod_iff.1 hUo x n hxn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hAo x hxA
    refine Or.inl ⟨(x - ε, n), (x + ε, n), ?_, ?_, ?_⟩
    · simp [φ, Prod.Lex.lt_iff, hε]
    · simp [φ, Prod.Lex.lt_iff, hε]
    · rintro ⟨y, k⟩ h1 h2
      simp only [φ, Prod.Lex.lt_iff, ofLex_toLex] at h1 h2
      have hkn : k = n := by
        rcases h1 with h1 | ⟨h1, _⟩
        · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
        · exact h1.symm
      subst hkn
      have hy1 : x - ε < y := (h1.resolve_left (lt_irrefl k)).2
      have hy2 : y < x + ε := (h2.resolve_left (lt_irrefl k)).2
      exact hAB ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        hnB⟩

/-- `ℝ × ℕ` embeds into `ℝ` (each copy `ℝ × {n}` maps homeomorphically onto `(n, n + 1)`). -/
theorem realLineTimesNat_embeddableInRealLine : EmbeddableInRealLine (ℝ × ℕ) := by
  let f : ℝ × ℕ → ℝ := fun p ↦ (p.2 : ℝ) + 1 / 2 + p.1 / (2 * (1 + |p.1|))
  have hf_cont : Continuous f := by
    have hnat : Continuous (fun p : ℝ × ℕ ↦ (p.2 : ℝ)) :=
      continuous_of_discreteTopology.comp continuous_snd
    exact (hnat.add continuous_const).add
      (continuous_fst.div (continuous_const.mul (continuous_const.add
        (continuous_abs.comp continuous_fst))) (fun p ↦ by positivity))
  have hsquash : ∀ x : ℝ, -1 / 2 < x / (2 * (1 + |x|)) ∧ x / (2 * (1 + |x|)) < 1 / 2 := fun x ↦ by
    have hpos : 0 < 2 * (1 + |x|) := by positivity
    constructor
    · rw [lt_div_iff₀ hpos]; linarith [neg_abs_le x]
    · rw [div_lt_iff₀ hpos]; linarith [le_abs_self x]
  have hf_bounds : ∀ p : ℝ × ℕ, (p.2 : ℝ) < f p ∧ f p < (p.2 : ℝ) + 1 := fun p ↦ by
    have hs := hsquash p.1
    dsimp [f]
    constructor <;> linarith
  have hinv_eq : ∀ (n : ℕ) (x : ℝ),
      let u := 2 * (f (x, n) - (n : ℝ)) - 1
      u / (1 - |u|) = x := fun n x ↦ by
    have hpos : 0 < 1 + |x| := by positivity
    have hu : 2 * (f (x, n) - (n : ℝ)) - 1 = x / (1 + |x|) := by
      dsimp [f]; field_simp [hpos.ne']; ring
    dsimp only
    rw [hu, abs_div, abs_of_pos hpos]
    have h1 : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp [hpos.ne']; ring
    rw [h1]
    field_simp [hpos.ne']
  have hf_inj : Injective f := by
    rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ h
    have hb1 := hf_bounds (x₁, n₁)
    have hb2 := hf_bounds (x₂, n₂)
    have hn1 : n₁ < n₂ + 1 := by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
    have hn2 : n₂ < n₁ + 1 := by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
    have hneq : n₁ = n₂ := by omega
    subst hneq
    have hx := (hinv_eq n₁ x₁).symm.trans ((congrArg (fun y ↦
      let u := 2 * (y - (n₁ : ℝ)) - 1; u / (1 - |u|)) h).trans (hinv_eq n₁ x₂))
    exact Prod.ext hx rfl
  have hf_open : IsOpenMap f := by
    intro U hUo
    let g : ℕ → ℝ → ℝ × ℕ := fun n y ↦
      let u := 2 * (y - (n : ℝ)) - 1
      (u / (1 - |u|), n)
    have heq : f '' U = ⋃ n : ℕ, Ioo (n : ℝ) ((n : ℝ) + 1) ∩ g n ⁻¹' U := by
      ext y
      simp only [mem_image, mem_iUnion, mem_inter_iff, mem_Ioo, mem_preimage]
      constructor
      · rintro ⟨⟨x, n⟩, hxU, rfl⟩
        refine ⟨n, hf_bounds (x, n), ?_⟩
        simpa [g, hinv_eq n x] using hxU
      · rintro ⟨n, ⟨hy1, hy2⟩, hgU⟩
        refine ⟨g n y, hgU, ?_⟩
        dsimp [g, f]
        set u : ℝ := 2 * (y - (n : ℝ)) - 1
        have hu1 : -1 < u := by dsimp [u]; linarith
        have hu2 : u < 1 := by dsimp [u]; linarith
        have h1pos : 0 < 1 - |u| := by rw [sub_pos, abs_lt]; exact ⟨hu1, hu2⟩
        rw [abs_div, abs_of_pos h1pos]
        have hden : 1 + |u| / (1 - |u|) = 1 / (1 - |u|) := by field_simp [h1pos.ne']; ring
        rw [hden]
        have hfrac : (u / (1 - |u|)) / (2 * (1 / (1 - |u|))) = u / 2 := by
          field_simp [h1pos.ne']
        rw [hfrac]
        dsimp [u]
        ring
    rw [heq]
    refine isOpen_iUnion fun n ↦ ?_
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyIoo, hyU⟩
    have hg_cont : ContinuousAt (g n) y := by
      have hu1 : -1 < 2 * (y - (n : ℝ)) - 1 := by linarith [hyIoo.1]
      have hu2 : 2 * (y - (n : ℝ)) - 1 < 1 := by linarith [hyIoo.2]
      have hne : 1 - |2 * (y - (n : ℝ)) - 1| ≠ 0 :=
        ne_of_gt (by rw [sub_pos, abs_lt]; exact ⟨hu1, hu2⟩)
      have hu_cont : Continuous (fun z : ℝ ↦ 2 * (z - (n : ℝ)) - 1) := by fun_prop
      have h1 : ContinuousAt (fun z : ℝ ↦
          (2 * (z - (n : ℝ)) - 1) / (1 - |2 * (z - (n : ℝ)) - 1|)) y :=
        hu_cont.continuousAt.div
          (continuous_const.sub (continuous_abs.comp hu_cont)).continuousAt hne
      exact h1.prodMk continuous_const.continuousAt
    exact inter_mem (isOpen_Ioo.mem_nhds hyIoo) (hg_cont.preimage_mem_nhds (hUo.mem_nhds hyU))
  exact ⟨f, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj
    hf_open).isEmbedding⟩

/-- `ℝ × ℕ` admits a topological group structure (via `ℝ × ℤ`). -/
theorem realLineTimesNat_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure (ℝ × ℕ) := by
  let eZ : ℤ ≃ₜ ℕ :=
    { toEquiv := Equiv.intEquivNat
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e : ℝ × ℤ ≃ₜ ℝ × ℕ := (Homeomorph.refl ℝ).prodCongr eZ
  have hRZ : AdmitsTopologicalGroupStructure (ℝ × ℤ) := admitsTopologicalGroupStructure_of_addGroup
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).1 hRZ

/-- `ℝ × ℕ` is countable dense homogeneous (apply CDH of `ℝ` on each component `ℝ × {n}`). -/
theorem realLineTimesNat_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace (ℝ × ℕ) := by
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  have hcomp : ∀ n : ℕ, ∃ h : ℝ ≃ₜ ℝ,
      h '' {x : ℝ | (x, n) ∈ D₁} = {x : ℝ | (x, n) ∈ D₂} := by
    intro n
    let A₁ : Set ℝ := {x : ℝ | (x, n) ∈ D₁}
    let A₂ : Set ℝ := {x : ℝ | (x, n) ∈ D₂}
    have hA₁c : A₁.Countable := hD₁c.preimage (fun a b h ↦ congrArg Prod.fst h)
    have hA₂c : A₂.Countable := hD₂c.preimage (fun a b h ↦ congrArg Prod.fst h)
    have hA₁d : Dense A₁ := by
      rw [dense_iff_inter_open]
      intro U hUo ⟨x, hx⟩
      obtain ⟨⟨y, k⟩, ⟨hyU, hkn⟩, hyD⟩ := hD₁d.inter_open_nonempty (U ×ˢ {n})
        (hUo.prod (isOpen_discrete _)) ⟨(x, n), hx, rfl⟩
      have hkeq : k = n := hkn
      subst hkeq
      exact ⟨y, hyU, hyD⟩
    have hA₂d : Dense A₂ := by
      rw [dense_iff_inter_open]
      intro U hUo ⟨x, hx⟩
      obtain ⟨⟨y, k⟩, ⟨hyU, hkn⟩, hyD⟩ := hD₂d.inter_open_nonempty (U ×ˢ {n})
        (hUo.prod (isOpen_discrete _)) ⟨(x, n), hx, rfl⟩
      have hkeq : k = n := hkn
      subst hkeq
      exact ⟨y, hyU, hyD⟩
    exact realLine_countableDenseHomogeneous.out A₁ A₂ hA₁c hA₁d hA₂c hA₂d
  choose h hh using hcomp
  let H : ℝ × ℕ ≃ₜ ℝ × ℕ :=
    { toFun := fun p ↦ (h p.2 p.1, p.2)
      invFun := fun p ↦ ((h p.2).symm p.1, p.2)
      left_inv := fun ⟨x, n⟩ ↦ by simp
      right_inv := fun ⟨x, n⟩ ↦ by simp
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨x, n⟩
        have heq : (fun p : ℝ × ℕ ↦ (h p.2 p.1, p.2)) =ᶠ[𝓝 (x, n)]
            (fun p : ℝ × ℕ ↦ (h n p.1, n)) := by
          filter_upwards [(isOpen_univ.prod (isOpen_discrete {n})).mem_nhds ⟨trivial, rfl⟩]
            with p hp
          have hpn : p.2 = n := hp.2
          simp [hpn]
        exact (((h n).continuous.comp continuous_fst).prodMk continuous_const).continuousAt.congr
          heq.symm
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨x, n⟩
        have heq : (fun p : ℝ × ℕ ↦ ((h p.2).symm p.1, p.2)) =ᶠ[𝓝 (x, n)]
            (fun p : ℝ × ℕ ↦ ((h n).symm p.1, n)) := by
          filter_upwards [(isOpen_univ.prod (isOpen_discrete {n})).mem_nhds ⟨trivial, rfl⟩]
            with p hp
          have hpn : p.2 = n := hp.2
          simp [hpn]
        exact (((h n).symm.continuous.comp continuous_fst).prodMk
          continuous_const).continuousAt.congr heq.symm }
  refine ⟨H, ?_⟩
  ext ⟨y, n⟩
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x, k⟩, hxk, hEq⟩
    change (h k x, k) = (y, n) at hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact (hh k ▸ ⟨x, hxk, rfl⟩ : h k x ∈ {z : ℝ | (z, k) ∈ D₂})
  · intro hyn
    have hy' : y ∈ h n '' {x : ℝ | (x, n) ∈ D₁} := (hh n).symm ▸ hyn
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨(x, n), hx, rfl⟩

/-- `ℝ ⊕ ℝ` is linearly orderable (lexicographic order via `Bool ×ₗ ℝ`). -/
theorem puncturedOpenInterval_linearlyOrderable :
    ∃ o : LinearOrder (ℝ ⊕ ℝ), @OrderTopology (ℝ ⊕ ℝ) _ o.toPreorder := by
  let φ : ℝ ⊕ ℝ → Bool ×ₗ ℝ := fun x ↦ match x with
    | Sum.inl a => toLex (false, a)
    | Sum.inr b => toLex (true, b)
  have hφ : Injective φ := fun x y h ↦ by
    cases x <;> cases y
    · exact congrArg Sum.inl (congrArg Prod.snd (congrArg ofLex h))
    · exact (Bool.false_ne_true (congrArg Prod.fst (congrArg ofLex h))).elim
    · exact (Bool.false_ne_true (congrArg Prod.fst (congrArg ofLex h)).symm).elim
    · exact congrArg Sum.inr (congrArg Prod.snd (congrArg ofLex h))
  refine linearlyOrderable_of_inj φ hφ ?_ ?_
  · intro q
    constructor
    · cases q with
      | inl a =>
        have heq : φ ⁻¹' Ioi (φ (Sum.inl a)) = (Sum.inl '' Ioi a) ∪ range Sum.inr := by
          ext z
          cases z with
          | inl x => simp [φ, Prod.Lex.lt_iff]
          | inr y => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact (Topology.IsOpenEmbedding.inl.isOpenMap _ isOpen_Ioi).union isOpen_range_inr
      | inr b =>
        have heq : φ ⁻¹' Ioi (φ (Sum.inr b)) = Sum.inr '' Ioi b := by
          ext z
          cases z with
          | inl x => simp [φ, Prod.Lex.lt_iff]
          | inr y => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact Topology.IsOpenEmbedding.inr.isOpenMap _ isOpen_Ioi
    · cases q with
      | inl a =>
        have heq : φ ⁻¹' Iio (φ (Sum.inl a)) = Sum.inl '' Iio a := by
          ext z
          cases z with
          | inl x => simp [φ, Prod.Lex.lt_iff]
          | inr y => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact Topology.IsOpenEmbedding.inl.isOpenMap _ isOpen_Iio
      | inr b =>
        have heq : φ ⁻¹' Iio (φ (Sum.inr b)) = range Sum.inl ∪ (Sum.inr '' Iio b) := by
          ext z
          cases z with
          | inl x => simp [φ, Prod.Lex.lt_iff]
          | inr y => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact isOpen_range_inl.union (Topology.IsOpenEmbedding.inr.isOpenMap _ isOpen_Iio)
  · intro U hUo z hzU
    cases z with
    | inl x =>
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_sum_iff.1 hUo).1 x hzU
      refine Or.inl ⟨Sum.inl (x - ε), Sum.inl (x + ε), by simp [φ, Prod.Lex.lt_iff, hε],
        by simp [φ, Prod.Lex.lt_iff, hε], fun w h1 h2 ↦ ?_⟩
      cases w with
      | inl y =>
        simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or] at h1 h2
        exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      | inr y =>
        simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, Bool.true_eq_false, false_and, or_false] at h2
        exact ((by decide : ¬(true < false)) h2).elim
    | inr x =>
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_sum_iff.1 hUo).2 x hzU
      refine Or.inl ⟨Sum.inr (x - ε), Sum.inr (x + ε), by simp [φ, Prod.Lex.lt_iff, hε],
        by simp [φ, Prod.Lex.lt_iff, hε], fun w h1 h2 ↦ ?_⟩
      cases w with
      | inl y =>
        simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, Bool.true_eq_false, false_and, or_false] at h1
        exact ((by decide : ¬(true < false)) h1).elim
      | inr y =>
        simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or] at h1 h2
        exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)

/-- `ℝ ⊕ ℝ` admits a topological group structure (via `Bool × ℝ`). -/
theorem puncturedOpenInterval_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure (ℝ ⊕ ℝ) := by
  let e : Bool × ℝ ≃ₜ ℝ ⊕ ℝ :=
    { toFun := fun p ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2
      invFun := fun z ↦ match z with | Sum.inl x => (false, x) | Sum.inr x => (true, x)
      left_inv := fun ⟨b, x⟩ ↦ by cases b <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨b, x⟩
        cases b
        · have heq : (fun p : Bool × ℝ ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2) =ᶠ[𝓝 (false, x)]
              (fun p : Bool × ℝ ↦ Sum.inl p.2) := by
            filter_upwards [((isOpen_discrete {false}).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩]
              with p hp
            have hpb : p.1 = false := hp.1
            simp [hpb]
          exact (continuous_inl.comp continuous_snd).continuousAt.congr heq.symm
        · have heq : (fun p : Bool × ℝ ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2) =ᶠ[𝓝 (true, x)]
              (fun p : Bool × ℝ ↦ Sum.inr p.2) := by
            filter_upwards [((isOpen_discrete {true}).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩]
              with p hp
            have hpb : p.1 = true := hp.1
            simp [hpb]
          exact (continuous_inr.comp continuous_snd).continuousAt.congr heq.symm
      continuous_invFun := continuous_sum_dom.2
        ⟨continuous_const.prodMk continuous_id, continuous_const.prodMk continuous_id⟩ }
  obtain ⟨gB, hgB⟩ := bool_admitsTopologicalGroupStructure.out
  obtain ⟨gR, hgR⟩ := realLine_admitsTopologicalGroupStructure.out
  let _ : Group Bool := gB
  have _ : IsTopologicalGroup Bool := hgB
  let _ : Group ℝ := gR
  have _ : IsTopologicalGroup ℝ := hgR
  have hBR : AdmitsTopologicalGroupStructure (Bool × ℝ) := ⟨inferInstance, inferInstance⟩
  exact (Homeomorph.admitsTopologicalGroupStructure_iff e).1 hBR

/-- `ℝ ⊕ ℝ` is countable dense homogeneous (apply CDH of `ℝ` on each summand). -/
theorem puncturedOpenInterval_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace (ℝ ⊕ ℝ) := by
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  have hdense_inl : ∀ {D : Set (ℝ ⊕ ℝ)}, Dense D → Dense (Sum.inl ⁻¹' D) := fun hDd ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hx⟩
    obtain ⟨z, ⟨u, hu, rfl⟩, hzD⟩ := hDd.inter_open_nonempty (Sum.inl '' U)
      (Topology.IsOpenEmbedding.inl.isOpenMap U hUo) ⟨Sum.inl x, x, hx, rfl⟩
    exact ⟨u, hu, hzD⟩
  have hdense_inr : ∀ {D : Set (ℝ ⊕ ℝ)}, Dense D → Dense (Sum.inr ⁻¹' D) := fun hDd ↦ by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hx⟩
    obtain ⟨z, ⟨u, hu, rfl⟩, hzD⟩ := hDd.inter_open_nonempty (Sum.inr '' U)
      (Topology.IsOpenEmbedding.inr.isOpenMap U hUo) ⟨Sum.inr x, x, hx, rfl⟩
    exact ⟨u, hu, hzD⟩
  obtain ⟨hL, hhL⟩ := realLine_countableDenseHomogeneous.out (Sum.inl ⁻¹' D₁) (Sum.inl ⁻¹' D₂)
    (hD₁c.preimage Sum.inl_injective) (hdense_inl hD₁d)
    (hD₂c.preimage Sum.inl_injective) (hdense_inl hD₂d)
  obtain ⟨hR, hhR⟩ := realLine_countableDenseHomogeneous.out (Sum.inr ⁻¹' D₁) (Sum.inr ⁻¹' D₂)
    (hD₁c.preimage Sum.inr_injective) (hdense_inr hD₁d)
    (hD₂c.preimage Sum.inr_injective) (hdense_inr hD₂d)
  refine ⟨hL.sumCongr hR, ?_⟩
  ext z
  cases z with
  | inl y =>
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, hEq⟩
      cases w with
      | inl x =>
        change Sum.inl (hL x) = Sum.inl y at hEq
        have hxy : hL x = y := Sum.inl.inj hEq
        have hmem : hL x ∈ Sum.inl ⁻¹' D₂ := hhL ▸ ⟨x, hw, rfl⟩
        exact hxy ▸ hmem
      | inr x =>
        change Sum.inr (hR x) = Sum.inl y at hEq
        exact (Sum.inr_ne_inl hEq).elim
    · intro hy
      have hy' : y ∈ hL '' (Sum.inl ⁻¹' D₁) := hhL.symm ▸ (show y ∈ Sum.inl ⁻¹' D₂ from hy)
      obtain ⟨x, hx, rfl⟩ := hy'
      exact ⟨Sum.inl x, hx, rfl⟩
  | inr y =>
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, hEq⟩
      cases w with
      | inl x =>
        change Sum.inl (hL x) = Sum.inr y at hEq
        exact (Sum.inl_ne_inr hEq).elim
      | inr x =>
        change Sum.inr (hR x) = Sum.inr y at hEq
        have hxy : hR x = y := Sum.inr.inj hEq
        have hmem : hR x ∈ Sum.inr ⁻¹' D₂ := hhR ▸ ⟨x, hw, rfl⟩
        exact hxy ▸ hmem
    · intro hy
      have hy' : y ∈ hR '' (Sum.inr ⁻¹' D₁) := hhR.symm ▸ (show y ∈ Sum.inr ⁻¹' D₂ from hy)
      obtain ⟨x, hx, rfl⟩ := hy'
      exact ⟨Sum.inr x, hx, rfl⟩

/-- `ℕ ⊕ unitInterval` is linearly orderable (place `unitInterval` strictly below `ℕ`). -/
theorem reciprocalSeqAndInterval_linearlyOrderable :
    ∃ o : LinearOrder (ℕ ⊕ I), @OrderTopology (ℕ ⊕ I) _ o.toPreorder := by
  let φ : ℕ ⊕ I → Bool ×ₗ ℝ := fun z ↦ match z with
    | Sum.inr t => toLex (false, (t : ℝ))
    | Sum.inl n => toLex (true, (n : ℝ))
  have hφ : Injective φ := fun x y h ↦ by
    cases x with
    | inl n =>
      cases y with
      | inl m =>
        have h' : (n : ℝ) = (m : ℝ) := congrArg Prod.snd (congrArg ofLex h)
        exact congrArg Sum.inl (by exact_mod_cast h')
      | inr u => exact (Bool.false_ne_true (congrArg Prod.fst (congrArg ofLex h)).symm).elim
    | inr t =>
      cases y with
      | inl m => exact (Bool.false_ne_true (congrArg Prod.fst (congrArg ofLex h))).elim
      | inr u => exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (congrArg ofLex h)))
  refine linearlyOrderable_of_inj φ hφ ?_ ?_
  · intro q
    constructor
    · cases q with
      | inr t =>
        have heq : φ ⁻¹' Ioi (φ (Sum.inr t)) = (Sum.inr '' Ioi t) ∪ range Sum.inl := by
          ext z
          cases z with
          | inl n => simp [φ, Prod.Lex.lt_iff]
          | inr u => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact (Topology.IsOpenEmbedding.inr.isOpenMap _ isOpen_Ioi).union isOpen_range_inl
      | inl n =>
        have heq : φ ⁻¹' Ioi (φ (Sum.inl n)) = Sum.inl '' Ioi n := by
          ext z
          cases z with
          | inl m => simp [φ, Prod.Lex.lt_iff]
          | inr u => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact Topology.IsOpenEmbedding.inl.isOpenMap _ (isOpen_discrete _)
    · cases q with
      | inr t =>
        have heq : φ ⁻¹' Iio (φ (Sum.inr t)) = Sum.inr '' Iio t := by
          ext z
          cases z with
          | inl n => simp [φ, Prod.Lex.lt_iff]
          | inr u => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact Topology.IsOpenEmbedding.inr.isOpenMap _ isOpen_Iio
      | inl n =>
        have heq : φ ⁻¹' Iio (φ (Sum.inl n)) = range Sum.inr ∪ (Sum.inl '' Iio n) := by
          ext z
          cases z with
          | inl m => simp [φ, Prod.Lex.lt_iff]
          | inr u => simp [φ, Prod.Lex.lt_iff]
        rw [heq]
        exact isOpen_range_inr.union (Topology.IsOpenEmbedding.inl.isOpenMap _ (isOpen_discrete _))
  · intro U hUo z hzU
    cases z with
    | inl n =>
      rcases n with _ | k
      · refine Or.inl ⟨Sum.inr 1, Sum.inl 1, by simp [φ, Prod.Lex.lt_iff],
          by simp [φ, Prod.Lex.lt_iff], fun w h1 h2 ↦ ?_⟩
        cases w with
        | inr u =>
          simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or] at h1
          have h1' : (1 : ℝ) < (u : ℝ) := h1
          linarith [u.property.2]
        | inl m =>
          simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or,
            Nat.cast_lt] at h2
          have hm0 : m = 0 := by omega
          subst hm0
          exact hzU
      · refine Or.inl ⟨Sum.inl k, Sum.inl (k + 2), by simp [φ, Prod.Lex.lt_iff],
          by simp [φ, Prod.Lex.lt_iff], fun w h1 h2 ↦ ?_⟩
        cases w with
        | inr u =>
          simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, Bool.true_eq_false, false_and, or_false] at h1
          exact ((by decide : ¬(true < false)) h1).elim
        | inl m =>
          simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or,
            Nat.cast_lt] at h1 h2
          have hm : m = k + 1 := by omega
          subst hm
          exact hzU
    | inr t =>
      obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hUo).2
      have htW : (t : ℝ) ∈ W := by
        have : t ∈ Subtype.val ⁻¹' W := hWpre.symm ▸ hzU
        exact this
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (t : ℝ) htW
      have hsubI : ∀ u : I, |(u : ℝ) - (t : ℝ)| < ε → Sum.inr u ∈ U := fun u hu ↦ by
        have huW : u ∈ Subtype.val ⁻¹' W :=
          hball (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
        have huU : u ∈ Sum.inr ⁻¹' U := hWpre ▸ huW
        exact huU
      let hi : ℕ ⊕ I :=
        if h : (t : ℝ) + ε ≤ 1 then Sum.inr ⟨(t : ℝ) + ε, by linarith [t.property.1], h⟩
        else Sum.inl 0
      have hthi : φ (Sum.inr t) < φ hi := by
        dsimp [hi]
        split_ifs with h <;> simp [φ, Prod.Lex.lt_iff, hε]
      by_cases hlo : 0 ≤ (t : ℝ) - ε
      · let lo : ℕ ⊕ I := Sum.inr ⟨(t : ℝ) - ε, hlo, by linarith [t.property.2]⟩
        refine Or.inl ⟨lo, hi, by simp [lo, φ, Prod.Lex.lt_iff, hε], hthi, fun w h1 h2 ↦ ?_⟩
        cases w with
        | inl n =>
          dsimp [hi] at h2
          split_ifs at h2 with h
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, Bool.true_eq_false, false_and,
              or_false] at h2
            exact ((by decide : ¬(true < false)) h2).elim
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or,
              Nat.cast_lt] at h2
            omega
        | inr u =>
          apply hsubI u
          rw [abs_lt]
          simp only [lo, φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and,
            false_or] at h1
          dsimp [hi] at h2
          split_ifs at h2 with h
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and,
              false_or] at h2
            constructor <;> linarith
          · constructor <;> linarith [u.property.2]
      · refine Or.inr (Or.inl ⟨hi, hthi, fun w h2 ↦ ?_⟩)
        cases w with
        | inl n =>
          dsimp [hi] at h2
          split_ifs at h2 with h
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, Bool.true_eq_false, false_and,
              or_false] at h2
            exact ((by decide : ¬(true < false)) h2).elim
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and, false_or,
              Nat.cast_lt] at h2
            omega
        | inr u =>
          apply hsubI u
          rw [abs_lt]
          dsimp [hi] at h2
          split_ifs at h2 with h
          · simp only [φ, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, true_and,
              false_or] at h2
            constructor <;> linarith [u.property.1]
          · constructor <;> linarith [u.property.1, u.property.2]

/-! ### 5. The Hawaiian Earring (`TopologyByExample.HawaiianEarring`) -/

/-- Helper: inclusion of `Circle` onto the 0-th circle of `HawaiianEarring` (sending `-1` to
the origin). -/
private def earringIncl : C(Circle, HawaiianEarring) where
  toFun z := ⟨(1 + (z : ℂ).re, (z : ℂ).im), mem_iUnion.2 ⟨0, by
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hn
    simp only [Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_zero, zero_add, div_one]
    nlinarith⟩⟩
  continuous_toFun :=
    ((continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)).subtype_mk _

/-- Helper: retraction of `HawaiianEarring` onto `Circle` (collapsing circles `n ≥ 1` to `-1`). -/
private def earringRetractFun (p : HawaiianEarring) : Circle := by
  classical
  exact if h : p.val ∈ Earring.circle 0 then
    ⟨⟨p.val.1 - 1, p.val.2⟩, by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_zero, zero_add, div_one,
        one_pow] at h
      rw [h, Real.sqrt_one]⟩
  else -1

private theorem earringRetract_eq_neg_one_of_zero {p : HawaiianEarring}
    (hp : p.val = (0, 0)) : earringRetractFun p = -1 := by
  have hmem : p.val ∈ Earring.circle 0 := hp ▸ Earring.zero_mem_circle 0
  simp only [earringRetractFun, hmem, ↓reduceDIte]
  apply Subtype.ext
  apply Complex.ext <;> simp [hp]

private theorem earring_circle0_ne_zero_isOpen :
    IsOpen {p : HawaiianEarring | p.val ∈ Earring.circle 0 ∧ p.val ≠ (0, 0)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp0, hpne⟩
  have hinv_cont : ContinuousAt (fun q : ℝ × ℝ ↦ (Earring.inversion q).1) p.val :=
    continuous_fst.continuousAt.comp (Earring.continuousAt_inversion hpne)
  have hinv_val : (Earring.inversion p.val).1 = 1 / 2 := by
    simpa using Earring.inversion_fst hp0 hpne
  have hnhds : {q : ℝ × ℝ | q ≠ (0, 0)} ∩ {q : ℝ × ℝ | (Earring.inversion q).1 < 3 / 4} ∈
      𝓝 p.val :=
    inter_mem (isOpen_ne.mem_nhds hpne)
      (hinv_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds
        (show (Earring.inversion p.val).1 < 3 / 4 by linarith)))
  refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hnhds) ?_
  rintro q ⟨hqne, hqlt⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 q.property
  have hqinv : (Earring.inversion q.val).1 = ((n : ℝ) + 1) / 2 := Earring.inversion_fst hn hqne
  have hqlt' : (Earring.inversion q.val).1 < 3 / 4 := hqlt
  have hn0 : n = 0 := by
    have : (n : ℝ) < 1 := by linarith
    have : n < 1 := by exact_mod_cast this
    omega
  subst hn0
  exact ⟨hn, hqne⟩

/-- Helper: build `earringRetract : C(HawaiianEarring, Circle)` via the pasting lemma on the two
closed sets `{p | p.val ∈ circle 0}` and `{p | p.val ∈ circle 0 ∧ p.val ≠ (0, 0)}ᶜ`. -/
private def earringRetract : C(HawaiianEarring, Circle) :=
  ⟨earringRetractFun, by
    let A : Set HawaiianEarring := {p | p.val ∈ Earring.circle 0}
    let B : Set HawaiianEarring := {p | p.val ∈ Earring.circle 0 ∧ p.val ≠ (0, 0)}ᶜ
    have hAc : IsClosed A := by
      have hc0 : IsClosed (Earring.circle 0) :=
        isClosed_eq (by unfold Earring.radius; fun_prop) continuous_const
      exact hc0.preimage continuous_subtype_val
    have hBc : IsClosed B := earring_circle0_ne_zero_isOpen.isClosed_compl
    have hcov : A ∪ B = univ := by
      ext p
      simp only [mem_union, mem_univ, iff_true, A, B, mem_compl_iff, mem_ofPred_eq]
      tauto
    have hcontA : ContinuousOn earringRetractFun A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun q : A ↦ ((earringRetractFun q.val : Circle) : ℂ)) := by
        have heq : (fun q : A ↦ ((earringRetractFun q.val : Circle) : ℂ)) =
            (fun q : A ↦ Complex.equivRealProdCLM.symm (q.val.val.1 - 1, q.val.val.2)) := by
          ext q
          have hmem : q.val.val ∈ Earring.circle 0 := q.property
          simp only [earringRetractFun, hmem, ↓reduceDIte]
          apply Complex.ext <;> simp
        rw [heq]
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
            continuous_const).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
      exact hval.subtype_mk _
    have hcontB : ContinuousOn earringRetractFun B := by
      have hconst : EqOn earringRetractFun (fun _ ↦ (-1 : Circle)) B := by
        intro p hp
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not] at hp
        rcases hp with hnot | hp0
        · simp [earringRetractFun, hnot]
        · exact earringRetract_eq_neg_one_of_zero hp0
      exact continuousOn_const.congr hconst
    have hcontU : ContinuousOn earringRetractFun (A ∪ B) :=
      hcontA.union_of_isClosed hcontB hAc hBc
    rwa [hcov, continuousOn_univ] at hcontU⟩

private theorem earringRetract_incl (z : Circle) : earringRetract (earringIncl z) = z := by
  have hmem : (earringIncl z).val ∈ Earring.circle 0 := by
    change (1 + (z : ℂ).re, (z : ℂ).im) ∈ Earring.circle 0
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hn
    simp only [Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_zero, zero_add, div_one]
    nlinarith
  change earringRetractFun (earringIncl z) = z
  simp only [earringRetractFun, hmem, ↓reduceDIte]
  apply Subtype.ext
  apply Complex.ext
  · change (1 + (z : ℂ).re) - 1 = (z : ℂ).re; ring
  · rfl

/-- The Hawaiian earring is not contractible (it retracts onto its 0-th circle `≃ₜ Circle`). -/
theorem hawaiianEarring_not_contractible : ¬ContractibleSpace HawaiianEarring :=
  not_contractible_of_retract earringIncl earringRetract earringRetract_incl circle_not_contractible

/-- The Hawaiian earring does not have the fixed-point property (retract onto the 0-th circle and
apply the antipodal map). -/
theorem hawaiianEarring_not_fixedPointProperty : ¬FixedPointProperty HawaiianEarring := fun ⟨h⟩ ↦ by
  let f : HawaiianEarring → HawaiianEarring := fun p ↦ earringIncl (-(earringRetract p))
  have hf : Continuous f :=
    earringIncl.continuous.comp (continuous_neg.comp earringRetract.continuous)
  obtain ⟨p, hp⟩ := h f hf
  have hfp := congrArg earringRetract hp
  rw [earringRetract_incl] at hfp
  exact Circle.neg_ne_self (earringRetract p) hfp

/-- The Hawaiian earring has a countable dispersion set (the origin together with the points of
rational ordinate under inversion on each circle). -/
theorem hawaiianEarring_hasCountableDispersionSet : HasCountableDispersionSet HawaiianEarring := by
  let pts : ℕ → ℚ → HawaiianEarring := fun n q ↦
    ⟨Earring.lineMap n (q : ℝ), mem_iUnion.2 ⟨n, Earring.lineMap_mem_circle n q⟩⟩
  let D : Set HawaiianEarring :=
    insert HawaiianEarring.origin (⋃ n : ℕ, range (pts n))
  refine ⟨D, (countable_iUnion fun n ↦ countable_range (pts n)).insert _, ?_⟩
  intro s hs hsc x hx y hy
  have hne0 : ∀ p ∈ s, p.val ≠ (0, 0) := fun p hp h0 ↦
    hs hp (Or.inl (Subtype.ext h0))
  have hinv_cont : ContinuousOn (fun p : HawaiianEarring ↦ Earring.inversion p.val) s :=
    fun p hp ↦ ((Earring.continuousAt_inversion (hne0 p hp)).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hfst_conn : IsPreconnected ((fun p : HawaiianEarring ↦ (Earring.inversion p.val).1) '' s) :=
    hsc.image _ (continuous_fst.continuousOn.comp hinv_cont (mapsTo_image _ _))
  obtain ⟨nx, hnx⟩ := mem_iUnion.1 x.property
  obtain ⟨ny, hny⟩ := mem_iUnion.1 y.property
  have hnx_eq : (Earring.inversion x.val).1 = ((nx : ℝ) + 1) / 2 :=
    Earring.inversion_fst hnx (hne0 x hx)
  have hsame : ∀ p ∈ s, ∀ k : ℕ, p.val ∈ Earring.circle k → k = nx := by
    intro p hp k hk
    by_contra hne
    have hlt_case : ∀ a b : ℕ, a < b →
        (((a : ℝ) + 1) / 2 ∈ (fun w : HawaiianEarring ↦ (Earring.inversion w.val).1) '' s) →
        (((b : ℝ) + 1) / 2 ∈ (fun w : HawaiianEarring ↦ (Earring.inversion w.val).1) '' s) →
        False := by
      intro a b hab ha hb
      have habR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      have hmem : ((a : ℝ) + 3 / 2) / 2 ∈
          (fun w : HawaiianEarring ↦ (Earring.inversion w.val).1) '' s :=
        hfst_conn.ordConnected.out ha hb ⟨by linarith, by linarith⟩
      obtain ⟨z, hz, hzEq⟩ := hmem
      obtain ⟨m, hm⟩ := mem_iUnion.1 z.property
      have hEq : ((a : ℝ) + 3 / 2) / 2 = ((m : ℝ) + 1) / 2 :=
        hzEq.symm.trans (Earring.inversion_fst hm (hne0 z hz))
      have h1 : (2 * a + 3 : ℝ) = (2 * m + 2 : ℝ) := by linarith
      have h2 : 2 * a + 3 = 2 * m + 2 := by exact_mod_cast h1
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_case k nx hlt ⟨p, hp, Earring.inversion_fst hk (hne0 p hp)⟩ ⟨x, hx, hnx_eq⟩
    · exact hlt_case nx k hlt ⟨x, hx, hnx_eq⟩ ⟨p, hp, Earring.inversion_fst hk (hne0 p hp)⟩
  have hn_eq : ny = nx := hsame y hy ny hny
  subst hn_eq
  have hsnd_conn : IsPreconnected ((fun p : HawaiianEarring ↦ (Earring.inversion p.val).2) '' s) :=
    hsc.image _ (continuous_snd.continuousOn.comp hinv_cont (mapsTo_image _ _))
  have hsnd_no_rat : ∀ q : ℚ, (q : ℝ) ∉
      (fun p : HawaiianEarring ↦ (Earring.inversion p.val).2) '' s := by
    rintro q ⟨p, hp, hpq⟩
    dsimp only at hpq
    obtain ⟨k, hk⟩ := mem_iUnion.1 p.property
    have hpk : k = ny := hsame p hp k hk
    subst hpk
    have hp_eq : p = pts k q := Subtype.ext (by
      rw [Earring.eq_lineMap hk (hne0 p hp), hpq])
    exact hs hp (Or.inr (mem_iUnion.2 ⟨k, q, hp_eq.symm⟩))
  have hsnd_eq : (Earring.inversion x.val).2 = (Earring.inversion y.val).2 :=
    subsingleton_of_isPreconnected_disjoint_rat hsnd_conn hsnd_no_rat
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact Subtype.ext ((Earring.eq_lineMap hnx (hne0 x hx)).trans
    ((congrArg (Earring.lineMap ny) hsnd_eq).trans (Earring.eq_lineMap hny (hne0 y hy)).symm))

/-- The Hawaiian earring is not homogeneous (deleting `(2, 0)` leaves a connected space, while
deleting the origin disconnects it). -/
theorem hawaiianEarring_not_homogeneous : ¬HomogeneousSpace HawaiianEarring := by
  intro ⟨h⟩
  let p₀ : HawaiianEarring := ⟨(2, 0), mem_iUnion.2 ⟨0, by
    simp only [Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_zero, zero_add, div_one]
    norm_num⟩⟩
  obtain ⟨e, he⟩ := h p₀ HawaiianEarring.origin
  have hcompl_eq : ({p₀}ᶜ : Set HawaiianEarring) =
      Subtype.val ⁻¹' (Earring.earring ∩ {q : ℝ × ℝ | q.1 < 2}) := by
    ext q
    simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, mem_inter_iff, mem_ofPred_eq,
      q.property, true_and]
    constructor
    · intro hne
      obtain ⟨n, hn⟩ := mem_iUnion.1 q.property
      have hx := Earring.fst_mem_Icc hn
      have hr := Earring.radius_le_one n
      have hle : q.val.1 ≤ 2 := by linarith [hx.2]
      refine lt_of_le_of_ne hle fun h2 ↦ hne (Subtype.ext ?_)
      have hrad : Earring.radius n = 1 := by linarith [hx.2]
      have hcirc := hn
      simp only [Earring.circle, mem_ofPred_eq, hrad, h2] at hcirc
      have hy0 : q.val.2 = 0 := by nlinarith
      exact Prod.ext h2 hy0
    · intro hlt hEq
      have h2 : q.val.1 = 2 := congrArg (fun z : HawaiianEarring ↦ z.val.1) hEq
      linarith
  have hconn_p₀ : IsPreconnected ({p₀}ᶜ : Set HawaiianEarring) := by
    rw [hcompl_eq]
    exact ((Earring.isPathConnected_inter_lt (δ := 2) (by norm_num)).preimage_coe
      inter_subset_left).isConnected.isPreconnected
  have hconn_origin : IsPreconnected ({HawaiianEarring.origin}ᶜ : Set HawaiianEarring) := by
    have himg : e '' ({p₀}ᶜ : Set HawaiianEarring) = {HawaiianEarring.origin}ᶜ := by
      ext z
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩ hEq
        exact hw (e.injective (hEq.trans he.symm))
      · intro hz
        exact ⟨e.symm z, fun hw ↦ hz (by rw [← he, ← hw, e.apply_symm_apply]), e.apply_symm_apply z⟩
    rw [← himg]
    exact hconn_p₀.image e e.continuous.continuousOn
  let U : Set HawaiianEarring := {q | q.val ∈ Earring.circle 0 ∧ q.val ≠ (0, 0)}
  let V : Set HawaiianEarring := {q | q.val ∉ Earring.circle 0}
  have hUo : IsOpen U := earring_circle0_ne_zero_isOpen
  have hVo : IsOpen V := by
    have hc0 : IsClosed (Earring.circle 0) :=
      isClosed_eq (by unfold Earring.radius; fun_prop) continuous_const
    exact (hc0.preimage continuous_subtype_val).isOpen_compl
  have hcov : ({HawaiianEarring.origin}ᶜ : Set HawaiianEarring) ⊆ U ∪ V := fun q hq ↦ by
    by_cases h0 : q.val ∈ Earring.circle 0
    · exact Or.inl ⟨h0, fun hEq ↦ hq (Subtype.ext hEq)⟩
    · exact Or.inr h0
  let p₁ : HawaiianEarring := ⟨(1, 0), mem_iUnion.2 ⟨1, by
    simp only [Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_one]
    norm_num⟩⟩
  have hp₀U : p₀ ∈ ({HawaiianEarring.origin}ᶜ : Set HawaiianEarring) ∩ U :=
    ⟨fun hEq ↦ by have := congrArg (fun z : HawaiianEarring ↦ z.val.1) hEq; norm_num [p₀,
      HawaiianEarring.origin] at this,
     ⟨by simp only [p₀, Earring.circle, Earring.radius, mem_ofPred_eq, Nat.cast_zero, zero_add,
       div_one]; norm_num, fun hEq ↦ by norm_num [p₀] at hEq⟩⟩
  have hp₁V : p₁ ∈ ({HawaiianEarring.origin}ᶜ : Set HawaiianEarring) ∩ V :=
    ⟨fun hEq ↦ by have := congrArg (fun z : HawaiianEarring ↦ z.val.1) hEq; norm_num [p₁,
      HawaiianEarring.origin] at this,
     by simp [V, p₁, Earring.circle, Earring.radius]⟩
  obtain ⟨z, _, hzU, hzV⟩ := hconn_origin U V hUo hVo hcov ⟨p₀, hp₀U⟩ ⟨p₁, hp₁V⟩
  exact hzV hzU.1

/-- The Hawaiian earring is not rigid (vertical reflection `(x, y) ↦ (x, -y)` is a nontrivial
autohomeomorphism). -/
theorem hawaiianEarring_not_rigid : ¬RigidSpace HawaiianEarring := by
  intro ⟨hrig⟩
  have hrefl_mem : ∀ p : HawaiianEarring, (p.val.1, -p.val.2) ∈ Earring.earring := fun p ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 p.property
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [Earring.circle, mem_ofPred_eq, neg_sq] at hn ⊢
    exact hn
  let refl : HawaiianEarring ≃ₜ HawaiianEarring :=
    { toFun := fun p ↦ ⟨(p.val.1, -p.val.2), hrefl_mem p⟩
      invFun := fun p ↦ ⟨(p.val.1, -p.val.2), hrefl_mem p⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (neg_neg _))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (neg_neg _))
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _ }
  let q : HawaiianEarring := ⟨(1, 1), mem_iUnion.2 ⟨0, by simp [Earring.circle, Earring.radius]⟩⟩
  have hfix : refl q = q := by rw [hrig refl]; rfl
  have h2 : (-1 : ℝ) = 1 := congrArg (fun p : HawaiianEarring ↦ p.val.2) hfix
  norm_num at h2

/-- The Hawaiian earring does not embed into `ℝ` (it contains a copy of `Circle`). -/
theorem hawaiianEarring_not_embeddableInRealLine : ¬EmbeddableInRealLine HawaiianEarring := by
  have hinj : Injective earringIncl := fun z₁ z₂ h ↦ by
    have h1 := congrArg earringRetract h
    rwa [earringRetract_incl, earringRetract_incl] at h1
  exact not_embeddableInRealLine_of_embedding
    (earringIncl.continuous.isClosedEmbedding hinj).isEmbedding
    circle_not_embeddableInRealLine

/-! ### 6. The Hilbert Cube (`ℕ → unitInterval`) and Real Power (`ℕ → ℝ`) -/

/-- The Hilbert cube `ℕ → unitInterval` is contractible (straight-line homotopy to `0`). -/
theorem hilbertCube_contractible : ContractibleSpace (ℕ → I) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ ↦ 0, ⟨⟨⟨fun p n ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 n : ℝ),
      mul_nonneg (sub_nonneg.2 p.1.property.2) (p.2 n).property.1,
      (mul_le_mul (by linarith [p.1.property.1]) (p.2 n).property.2
        (p.2 n).property.1 zero_le_one).trans (by norm_num)⟩,
    continuous_pi fun n ↦ (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))).subtype_mk _)⟩,
    fun f ↦ by ext n; simp, fun f ↦ by ext n; simp⟩⟩⟩

/-- `unitInterval` is uncountable. -/
private theorem unitInterval_not_countable : ¬(univ : Set I).Countable := by
  intro hc
  let f : ℝ → I := fun x ↦ ⟨1 / 2 + x / (2 * (1 + |x|)),
    by
      have hpos : 0 < 2 * (1 + |x|) := by positivity
      have h1 : -1 / 2 < x / (2 * (1 + |x|)) := by rw [lt_div_iff₀ hpos]; linarith [neg_abs_le x]
      linarith,
    by
      have hpos : 0 < 2 * (1 + |x|) := by positivity
      have h2 : x / (2 * (1 + |x|)) < 1 / 2 := by rw [div_lt_iff₀ hpos]; linarith [le_abs_self x]
      linarith⟩
  have hf : Injective f := fun x₁ x₂ h ↦ by
    have hv : x₁ / (2 * (1 + |x₁|)) = x₂ / (2 * (1 + |x₂|)) := by
      have := congrArg Subtype.val h
      dsimp [f] at this
      linarith
    have hq : x₁ / (1 + |x₁|) = x₂ / (1 + |x₂|) := by
      have ha : x₁ / (2 * (1 + |x₁|)) = (x₁ / (1 + |x₁|)) / 2 := by
        rw [mul_comm, div_mul_eq_div_div]
      have hb : x₂ / (2 * (1 + |x₂|)) = (x₂ / (1 + |x₂|)) / 2 := by
        rw [mul_comm, div_mul_eq_div_div]
      linarith
    have hinveq : ∀ x : ℝ, (x / (1 + |x|)) / (1 - |x / (1 + |x|)|) = x := fun x ↦ by
      have hp : 0 < 1 + |x| := by positivity
      rw [abs_div, abs_of_pos hp]
      have hd : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp [hp.ne']; ring
      rw [hd]
      field_simp [hp.ne']
    rw [← hinveq x₁, ← hinveq x₂, hq]
  have hR : (univ : Set ℝ).Countable := by
    have hpre := hc.preimage hf
    simpa [preimage_univ] using hpre
  exact RealLine.not_countable hR

/-- The Hilbert cube `ℕ → unitInterval` has no countable dispersion set. -/
theorem hilbertCube_not_hasCountableDispersionSet : ¬HasCountableDispersionSet (ℕ → I) := by
  rintro ⟨D, hDc, hDtd⟩
  have h0c : ((fun f : ℕ → I ↦ f 0) '' D).Countable := hDc.image _
  have hex : ∃ a : I, a ∉ (fun f : ℕ → I ↦ f 0) '' D := by
    by_contra h
    push Not at h
    exact unitInterval_not_countable (h0c.mono fun a _ ↦ h a)
  obtain ⟨a, ha⟩ := hex
  let γ : I → (ℕ → I) := fun t n ↦ if n = 0 then a else t
  have hγ_cont : Continuous γ := continuous_pi fun n ↦ by
    by_cases hn : n = 0
    · simpa [γ, hn] using continuous_const
    · simp only [γ, hn, ↓reduceIte]
      exact continuous_id
  have hsub : range γ ⊆ Dᶜ := by
    rintro _ ⟨t, rfl⟩ hmem
    exact ha ⟨γ t, hmem, by simp [γ]⟩
  have hconn : IsPreconnected (range γ) := isPreconnected_range hγ_cont
  have h01 : γ 0 = γ 1 := hDtd (range γ) hsub hconn ⟨0, rfl⟩ ⟨1, rfl⟩
  have := congrFun h01 1
  simp [γ] at this

/-- The Hilbert cube `ℕ → unitInterval` does not embed into `ℝ`. -/
theorem hilbertCube_not_embeddableInRealLine : ¬EmbeddableInRealLine (ℕ → I) := fun _ ↦
  hilbertCube_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-- The Hilbert cube `ℕ → unitInterval` is not rigid (swapping coordinates `0` and `1`). -/
theorem hilbertCube_not_rigid : ¬RigidSpace (ℕ → I) := by
  intro ⟨hrig⟩
  let sw : (ℕ → I) ≃ₜ (ℕ → I) :=
    { toFun := fun f n ↦ f (Equiv.swap 0 1 n)
      invFun := fun f n ↦ f (Equiv.swap 0 1 n)
      left_inv := fun f ↦ by ext n; simp
      right_inv := fun f ↦ by ext n; simp
      continuous_toFun := continuous_pi fun n ↦ continuous_apply (Equiv.swap 0 1 n)
      continuous_invFun := continuous_pi fun n ↦ continuous_apply (Equiv.swap 0 1 n) }
  let f₀ : ℕ → I := fun n ↦ if n = 0 then 1 else 0
  have hfix : sw f₀ = f₀ := by rw [hrig sw]; rfl
  have h0 := congrFun hfix 0
  simp [sw, f₀] at h0

/-- The real power `ℕ → ℝ` is contractible. -/
theorem realPower_contractible : ContractibleSpace (ℕ → ℝ) := inferInstance

/-- The real power `ℕ → ℝ` admits a topological group structure. -/
theorem realPower_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure (ℕ → ℝ) :=
  admitsTopologicalGroupStructure_of_addGroup

/-- The real power `ℕ → ℝ` is nowhere locally compact (every open neighbourhood of a point is
unrestricted in cofinitely many coordinates, so no compact set has nonempty interior). -/
theorem realPower_nowhereLocallyCompact : NowhereLocallyCompactSpace (ℕ → ℝ) := by
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  rintro f ⟨K, hKnhds, hKcmp⟩
  rw [nhds_pi, Filter.mem_pi'] at hKnhds
  obtain ⟨s, t, ht, hsub⟩ := hKnhds
  let n : ℕ := s.sup id + 1
  have hns : n ∉ s := fun hmem ↦ by
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  have hsurj : (fun g : ℕ → ℝ ↦ g n) '' K = univ := by
    ext r
    simp only [mem_image, mem_univ, iff_true]
    let g : ℕ → ℝ := fun k ↦ if k = n then r else f k
    refine ⟨g, hsub fun k hk ↦ ?_, by simp [g]⟩
    have hkn : k ≠ n := fun hEq ↦ hns (hEq ▸ hk)
    simpa [g, hkn] using mem_of_mem_nhds (ht k)
  have hcmpR : IsCompact (univ : Set ℝ) := hsurj ▸ hKcmp.image (continuous_apply n)
  exact RealLine.not_compactSpace (isCompact_univ_iff.1 hcmpR)

/-- The real power `ℕ → ℝ` has no countable dispersion set. -/
theorem realPower_not_hasCountableDispersionSet : ¬HasCountableDispersionSet (ℕ → ℝ) := by
  rintro ⟨D, hDc, hDtd⟩
  have h0c : ((fun f : ℕ → ℝ ↦ f 0) '' D).Countable := hDc.image _
  have hex : ∃ a : ℝ, a ∉ (fun f : ℕ → ℝ ↦ f 0) '' D := by
    by_contra h
    push Not at h
    exact RealLine.not_countable (h0c.mono fun a _ ↦ h a)
  obtain ⟨a, ha⟩ := hex
  let γ : ℝ → (ℕ → ℝ) := fun t n ↦ if n = 0 then a else t
  have hγ_cont : Continuous γ := continuous_pi fun n ↦ by
    by_cases hn : n = 0
    · simpa [γ, hn] using continuous_const
    · simp only [γ, hn, ↓reduceIte]
      exact continuous_id
  have hsub : range γ ⊆ Dᶜ := by
    rintro _ ⟨t, rfl⟩ hmem
    exact ha ⟨γ t, hmem, by simp [γ]⟩
  have hconn : IsPreconnected (range γ) := isPreconnected_range hγ_cont
  have h01 : γ 0 = γ 1 := hDtd (range γ) hsub hconn ⟨0, rfl⟩ ⟨1, rfl⟩
  have := congrFun h01 1
  simp [γ] at this

/-- The real power `ℕ → ℝ` does not embed into `ℝ`. -/
theorem realPower_not_embeddableInRealLine : ¬EmbeddableInRealLine (ℕ → ℝ) := fun _ ↦
  realPower_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-! ### 7. The Dyadic Solenoid (`TopologyByExample.DyadicSolenoid.Space`) -/

/-- The dyadic solenoid admits a topological group structure (it is a subgroup of `ℕ → Circle`). -/
theorem dyadicSolenoid_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure DyadicSolenoid.Space :=
  ⟨inferInstance, inferInstance⟩

/-- Helper: recursive angle sequence for elements in the 0-th fiber of the dyadic solenoid. -/
private def solenoidFiberAngle (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (solenoidFiberAngle b n + if b n then 2 * Real.pi else 0) / 2

/-- Helper: map `ℕ → Bool` injectively into the 0-th fiber `{g | g.val 0 = 1}` of the solenoid. -/
private def solenoidFiberElem (b : ℕ → Bool) : DyadicSolenoid.Space :=
  ⟨fun n ↦ Circle.exp (solenoidFiberAngle b n), fun n ↦ by
    change Circle.exp (solenoidFiberAngle b (n + 1)) ^ 2 =
      Circle.exp (solenoidFiberAngle b n)
    rw [← Circle.exp_natCast_mul]
    simp only [Nat.cast_ofNat, solenoidFiberAngle]
    have hmul : 2 * ((solenoidFiberAngle b n + if b n then 2 * Real.pi else 0) / 2) =
        solenoidFiberAngle b n + if b n then 2 * Real.pi else 0 := by ring
    rw [hmul, Circle.exp_add]
    cases b n <;> simp [Circle.exp_two_pi]⟩

private theorem solenoidFiberElem_zero (b : ℕ → Bool) : (solenoidFiberElem b).val 0 = 1 := by
  simp [solenoidFiberElem, solenoidFiberAngle]

private theorem solenoidFiberElem_injective : Injective solenoidFiberElem := by
  classical
  intro b₁ b₂ hEq
  by_contra hne
  have hex : ∃ n : ℕ, b₁ n ≠ b₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : b₁ m ≠ b₂ m := Nat.find_spec hex
  have hagree : ∀ k ≤ m, solenoidFiberAngle b₁ k = solenoidFiberAngle b₂ k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      have hjlt : j < m := Nat.lt_of_succ_le hk
      have hbj : b₁ j = b₂ j := by
        by_contra hne'
        exact Nat.find_min hex hjlt hne'
      simp [solenoidFiberAngle, ih hjlt.le, hbj]
  have hm_ang := hagree m le_rfl
  have hcoord : (solenoidFiberElem b₁).val (m + 1) = (solenoidFiberElem b₂).val (m + 1) :=
    congrArg (fun z : DyadicSolenoid.Space ↦ z.val (m + 1)) hEq
  simp only [solenoidFiberElem, solenoidFiberAngle, hm_ang] at hcoord
  cases hb1 : b₁ m <;> cases hb2 : b₂ m
  · exact hm_ne (hb1.trans hb2.symm)
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, add_zero] at hcoord
    have hsplit : (solenoidFiberAngle b₂ m + 2 * Real.pi) / 2 =
        solenoidFiberAngle b₂ m / 2 + Real.pi := by ring
    rw [hsplit, Circle.exp_add] at hcoord
    have h1 : Circle.exp Real.pi = 1 :=
      mul_left_cancel (by simpa using hcoord.symm :
        Circle.exp (solenoidFiberAngle b₂ m / 2) * Circle.exp Real.pi =
          Circle.exp (solenoidFiberAngle b₂ m / 2) * 1)
    exact Circle.exp_pi_ne_one h1
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, add_zero] at hcoord
    have hsplit : (solenoidFiberAngle b₂ m + 2 * Real.pi) / 2 =
        solenoidFiberAngle b₂ m / 2 + Real.pi := by ring
    rw [hsplit, Circle.exp_add] at hcoord
    have h1 : Circle.exp Real.pi = 1 :=
      mul_left_cancel (by simpa using hcoord :
        Circle.exp (solenoidFiberAngle b₂ m / 2) * Circle.exp Real.pi =
          Circle.exp (solenoidFiberAngle b₂ m / 2) * 1)
    exact Circle.exp_pi_ne_one h1
  · exact hm_ne (hb1.trans hb2.symm)

/-- Cantor's diagonal argument: `ℕ → Bool` is uncountable. -/
private theorem natToBool_not_countable : ¬(univ : Set (ℕ → Bool)).Countable := by
  intro hc
  have _ : Countable (ℕ → Bool) := Set.countable_univ_iff.1 hc
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n ↦ !(e n n)
  obtain ⟨k, hk⟩ := he d
  have hkk := congrFun hk k
  cases h : e k k <;> simp [d, h] at hkk

/-- The dyadic solenoid has no countable dispersion set (its 0-th fiber yields uncountably many
pairwise disjoint translated arcs). -/
theorem dyadicSolenoid_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet DyadicSolenoid.Space := by
  classical
  rintro ⟨D, hDc, hDtd⟩
  -- For any b₁, b₂ : ℕ → Bool and t₁, t₂ : I, fiber(b₁) * arc(t₁) = fiber(b₂) * arc(t₂) implies
  -- b₁ = b₂ (compare 0-th coordinates where fiber(b) is 1 and arc is injective on [0, 1]).
  have hdisj : ∀ (b₁ b₂ : ℕ → Bool) (t₁ t₂ : I),
      solenoidFiberElem b₁ * DyadicSolenoid.arcMap t₁ =
        solenoidFiberElem b₂ * DyadicSolenoid.arcMap t₂ → b₁ = b₂ := by
    intro b₁ b₂ t₁ t₂ hEq
    have h0 : (solenoidFiberElem b₁ * DyadicSolenoid.arcMap t₁).val 0 =
        (solenoidFiberElem b₂ * DyadicSolenoid.arcMap t₂).val 0 :=
      congrArg (fun z : DyadicSolenoid.Space ↦ z.val 0) hEq
    have hmul0 : ∀ (g h : DyadicSolenoid.Space), (g * h).val 0 = g.val 0 * h.val 0 := fun _ _ ↦ rfl
    rw [hmul0, hmul0, solenoidFiberElem_zero, solenoidFiberElem_zero, one_mul, one_mul] at h0
    have ht : t₁ = t₂ := by
      apply Subtype.ext
      apply Circle.exp_injOn_Icc (a := 0) (b := 1)
        (by linarith [Real.two_le_pi]) t₁.property t₂.property
      have h0' : Circle.exp ((t₁ : ℝ) / (2 : ℝ) ^ 0) = Circle.exp ((t₂ : ℝ) / (2 : ℝ) ^ 0) := h0
      simpa using h0'
    subst ht
    exact solenoidFiberElem_injective (mul_right_cancel hEq)
  let bad : Set (ℕ → Bool) :=
    {b : ℕ → Bool | ∃ t : I, solenoidFiberElem b * DyadicSolenoid.arcMap t ∈ D}
  have hbad_c : bad.Countable := by
    let pick : bad → D := fun b ↦
      ⟨solenoidFiberElem b.val * DyadicSolenoid.arcMap b.property.choose, b.property.choose_spec⟩
    have hpick_inj : Injective pick := fun b₁ b₂ h ↦ Subtype.ext <|
      hdisj b₁.val b₂.val b₁.property.choose b₂.property.choose (congrArg Subtype.val h)
    have _ : Countable D := hDc.to_subtype
    have _ : Countable bad := Function.Injective.countable hpick_inj
    exact Set.to_countable bad
  have hex : ∃ b : ℕ → Bool, b ∉ bad := by
    by_contra h
    push Not at h
    exact natToBool_not_countable (hbad_c.mono fun b _ ↦ h b)
  obtain ⟨b, hb⟩ := hex
  let γ : I → DyadicSolenoid.Space := fun t ↦ solenoidFiberElem b * DyadicSolenoid.arcMap t
  have hγ_cont : Continuous γ := continuous_const.mul DyadicSolenoid.arcMap.continuous
  have hsub : range γ ⊆ Dᶜ := by
    rintro _ ⟨t, rfl⟩ hmem
    exact hb ⟨t, hmem⟩
  have hconn : IsPreconnected (range γ) := isPreconnected_range hγ_cont
  have h01 : γ 0 = γ 1 := hDtd (range γ) hsub hconn ⟨0, rfl⟩ ⟨1, rfl⟩
  exact zero_ne_one (DyadicSolenoid.injective_arcMap (mul_left_cancel h01))

/-- The dyadic solenoid does not embed into `ℝ`. -/
theorem dyadicSolenoid_not_embeddableInRealLine :
    ¬EmbeddableInRealLine DyadicSolenoid.Space := fun _ ↦
  dyadicSolenoid_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

end TopologyByExample.PolishSpaces
