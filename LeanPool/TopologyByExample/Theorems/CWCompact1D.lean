/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
public import LeanPool.TopologyByExample.Spaces.CWStar
public import LeanPool.TopologyByExample.Spaces.CWWedgeLandmarks
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexOperators
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties

/-!
# Classification theorems for compact 1-dimensional CW-complexes (finite graphs)

This file establishes the structure and classification theorems for compact CW-complexes of
covering dimension at most `1` (finite multigraphs) across arbitrary universes:

1. **Finite multigraph representation**: every compact CW-complex `X : Type u` with
   `DimAtMostOneSpace X` is homeomorphic to the geometric realization `G.Space` of a finite
   multigraph `G : FinGraph`.
2. **Finitely many homeomorphism orbits** (`cw_compact_dimAtMostOne_finitelyManyOrbits`): every
   compact 1-dimensional CW-complex has finitely many homeomorphism orbits, since every open
   1-cell is a single orbit under endpoint-fixing interval stretches.
3. **Homotopy classification as a finite bouquet of circles**
   (`cw_compact_connected_dimAtMostOne_homotopyEquiv_bouquet`): every nonempty compact connected
   1-dimensional CW-complex is homotopy equivalent to `Bouquet (Fin r)` (with `r = |E| - |V| + 1`),
   yielding immediate corollaries for asphericity (`cw_compact_connected_dimAtMostOne_aspherical`),
   torsion-free fundamental group (`cw_compact_connected_dimAtMostOne_torsionFreeFundamentalGroup`),
   contractibility from `H₁ = 0` (`cw_compact_connected_dimAtMostOne_trivialH1_contractible`), and
   `χ = 0` (`cw_compact_connected_dimAtMostOne_eulerZero_abelianPi1`,
   `cw_compact_connected_dimAtMostOne_eulerZero_not_simplyConnected`).
4. **Fixed-point property dichotomy**: a compact connected 1-dimensional CW-complex has the
   fixed-point property if and only if it is contractible (a finite tree)
   (`cw_compact_connected_dimAtMostOne_contractible_fixedPointProperty`,
   `cw_compact_connected_dimAtMostOne_not_contractible_not_fixedPointProperty`).
5. **Homogeneity classification**
   (`cw_compact_connected_dimAtMostOne_homogeneous_homeomorph_circle`): every non-subsingleton
   compact connected homogeneous 1-dimensional CW-complex is 2-regular and hence homeomorphic to
   `Circle`, yielding topological group structure, vanishing Euler characteristic, and
   non-simple-connectedness.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology Metric
open scoped unitInterval

namespace TopologyByExample.CWComplexes

universe u v

/-! ### Part 1: Homotopy-equivalence invariance and finite bouquet lemmas -/

section HomotopyEquivInvariance

/-- A homotopy `H : h₁ ≃ h₂` conjugates the induced action on loops by the trace path
`t ↦ H (t, x)`: the loop `h₁ ∘ γ` conjugated by the trace path is homotopic rel endpoints to
`h₂ ∘ γ`. -/
lemma path_homotopy_of_map_homotopy {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {h₁ h₂ : C(X, Y)} (H : h₁.Homotopy h₂) {x : X} (γ : Path x x) :
    Path.Homotopic
      ((⟨⟨fun s ↦ H (s, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero x, H.apply_one x⟩ : Path (h₁ x) (h₂ x)).symm.trans
        ((γ.map h₁.continuous).trans
          ⟨⟨fun s ↦ H (s, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
            H.apply_zero x, H.apply_one x⟩))
      (γ.map h₂.continuous) := by
  let trace : Path (h₁ x) (h₂ x) :=
    ⟨⟨fun s ↦ H (s, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩
  let s₀ : I → ℝ := fun t ↦
    if t.val ≤ 1 / 2 then 1 - 2 * t.val
    else if t.val ≤ 3 / 4 then 0
    else 4 * t.val - 3
  let r₀ : I → ℝ := fun t ↦
    if t.val ≤ 1 / 2 then 0
    else if t.val ≤ 3 / 4 then 4 * t.val - 2
    else 1
  have hs₀_cont : Continuous s₀ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_subtype_val continuous_const fun t ht ↦ ?_
    · refine Continuous.if_le continuous_const (by fun_prop) continuous_subtype_val continuous_const
        fun t ht ↦ by linarith
    · have hle : t.val ≤ 3 / 4 := by linarith
      simp [hle]; linarith
  have hr₀_cont : Continuous r₀ := by
    refine Continuous.if_le continuous_const ?_ continuous_subtype_val continuous_const
      fun t ht ↦ ?_
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_subtype_val continuous_const
        fun t ht ↦ by linarith
    · have hle : t.val ≤ 3 / 4 := by linarith
      simp [hle]; linarith
  have hs₀_mem : ∀ t : I, s₀ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    dsimp [s₀]; split_ifs <;> constructor <;> linarith [t.property.1, t.property.2]
  have hr₀_mem : ∀ t : I, r₀ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    dsimp [r₀]; split_ifs <;> constructor <;> linarith [t.property.1, t.property.2]
  let sMap : I × I → I := fun p ↦
    ⟨(1 - p.1.val) * s₀ p.2 + p.1.val,
      ⟨by nlinarith [p.1.property.1, p.1.property.2, (hs₀_mem p.2).1],
       by nlinarith [p.1.property.1, p.1.property.2, (hs₀_mem p.2).2]⟩⟩
  let rMap : I × I → I := fun p ↦
    ⟨(1 - p.1.val) * r₀ p.2 + p.1.val * p.2.val,
      ⟨by nlinarith [p.1.property.1, p.1.property.2, (hr₀_mem p.2).1, p.2.property.1],
       by nlinarith [p.1.property.1, p.1.property.2, (hr₀_mem p.2).2, p.2.property.2]⟩⟩
  have hsMap_cont : Continuous sMap :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hs₀_cont.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)) _
  have hrMap_cont : Continuous rMap :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hr₀_cont.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))) _
  refine ⟨{
    toContinuousMap := ⟨fun p ↦ H (sMap p, γ (rMap p)),
      H.continuous.comp (hsMap_cont.prodMk (γ.continuous.comp hrMap_cont))⟩
    map_zero_left := fun t ↦ by
      change H (sMap (0, t), γ (rMap (0, t))) =
        (trace.symm.trans ((γ.map h₁.continuous).trans trace)) t
      simp only [Path.trans_apply, Path.symm_apply]
      by_cases ht1 : (t : ℝ) ≤ 1 / 2
      · rw [dite_eq_left ht1]
        have hs0 : sMap (0, t) = unitInterval.symm (⟨2 * t.val, by linarith [t.property.1],
            by linarith⟩ : I) := by
          ext; dsimp only [sMap, s₀, unitInterval.symm]; rw [ite_eq_left ht1]; simp
        have hr0 : rMap (0, t) = 0 := by
          ext; dsimp only [rMap, r₀]; rw [ite_eq_left ht1]; simp
        rw [hs0, hr0, γ.source]; rfl
      · rw [dite_eq_right ht1]
        by_cases ht2 : t.val ≤ 3 / 4
        · have hle2 : 2 * t.val - 1 ≤ 1 / 2 := by linarith
          rw [dite_eq_left hle2]
          have hs0 : sMap (0, t) = 0 := by
            ext; dsimp only [sMap, s₀]; rw [ite_eq_right ht1, ite_eq_left ht2]; simp
          have hr0 : rMap (0, t) = ⟨2 * (2 * t.val - 1), by linarith, by linarith⟩ := by
            ext; dsimp only [rMap, r₀]; rw [ite_eq_right ht1, ite_eq_left ht2]; simp; ring
          rw [hs0, hr0, H.apply_zero]; rfl
        · have hgt2 : ¬(2 * t.val - 1 ≤ 1 / 2) := by linarith
          rw [dite_eq_right hgt2]
          have hs0 : sMap (0, t) =
              ⟨2 * (2 * t.val - 1) - 1, by linarith, by linarith [t.property.2]⟩ := by
            ext; dsimp only [sMap, s₀]; rw [ite_eq_right ht1, ite_eq_right ht2]; simp; ring
          have hr0 : rMap (0, t) = 1 := by
            ext; dsimp only [rMap, r₀]; rw [ite_eq_right ht1, ite_eq_right ht2]; simp
          rw [hs0, hr0, γ.target]; rfl
    map_one_left := fun t ↦ by
      have hs1 : sMap (1, t) = 1 := by ext; simp [sMap]
      have hr1 : rMap (1, t) = t := by ext; simp [rMap]
      change H (sMap (1, t), γ (rMap (1, t))) = h₂ (γ t)
      rw [hs1, hr1, H.apply_one]
    prop' := fun u t ht ↦ by
      rcases ht with rfl | rfl
      · have hs0 : sMap (u, 0) = 1 := by ext; simp [sMap, s₀]
        have hr0 : rMap (u, 0) = 0 := by ext; simp [rMap, r₀]
        change H (sMap (u, 0), γ (rMap (u, 0))) = _
        rw [hs0, hr0, γ.source, H.apply_one]
        exact (trace.symm.trans ((γ.map h₁.continuous).trans trace)).source.symm
      · have hs1 : sMap (u, 1) = 1 := by ext; simp [sMap, s₀]; norm_num
        have hr1 : rMap (u, 1) = 1 := by ext; simp [rMap, r₀]; norm_num
        change H (sMap (u, 1), γ (rMap (u, 1))) = _
        rw [hs1, hr1, γ.target, H.apply_one]
        exact (trace.symm.trans ((γ.map h₁.continuous).trans trace)).target.symm
  }⟩

/-- A homotopy equivalence induces an isomorphism of fundamental groups across arbitrary
universes. -/
def homotopyEquivFundamentalGroupMulEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let fMap : FundamentalGroup X x →* FundamentalGroup Y (e x) :=
    FundamentalGroup.mapOfEq e.toFun rfl
  refine MulEquiv.ofBijective fMap ⟨?_, ?_⟩
  · obtain ⟨H⟩ := e.left_inv
    let trace : Path (e.invFun (e x)) x :=
      ⟨⟨fun s ↦ H (s, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero x, H.apply_one x⟩
    have hconj : ∀ a : FundamentalGroup X x,
        (FundamentalGroup.fundamentalGroupMulEquivOfPath trace)
          (FundamentalGroup.mapOfEq e.invFun rfl (fMap a)) = a := by
      intro ⟨q⟩
      refine Quotient.inductionOn q fun γ ↦ ?_
      have h1 : FundamentalGroup.mapOfEq e.invFun rfl (fMap (End.of ⟦γ⟧)) =
          End.of ⟦γ.map (e.invFun.comp e.toFun).continuous⟧ := by
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        apply congrArg End.of; apply Quotient.sound
        exact ⟨(Path.Homotopy.refl _).cast (by ext t; rfl) rfl⟩
      rw [h1]
      apply congrArg End.of
      have hquot : (⟦trace.symm.trans ((γ.map (e.invFun.comp e.toFun).continuous).trans trace)⟧ :
          Path.Homotopic.Quotient x x) = ⟦γ.map (ContinuousMap.id X).continuous⟧ :=
        Quotient.sound (path_homotopy_of_map_homotopy H γ)
      have hid : γ.map (ContinuousMap.id X).continuous = γ := by ext t; rfl
      rw [hid] at hquot
      exact hquot
    intro a b hab
    have h := congrArg (fun z ↦ (FundamentalGroup.fundamentalGroupMulEquivOfPath trace)
      (FundamentalGroup.mapOfEq e.invFun rfl z)) hab
    rwa [hconj a, hconj b] at h
  · obtain ⟨K⟩ := e.right_inv
    let y : Y := e x
    let traceY : Path (e (e.invFun y)) y :=
      ⟨⟨fun s ↦ K (s, y), K.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        K.apply_zero y, K.apply_one y⟩
    obtain ⟨H⟩ := e.left_inv
    let traceX : Path (e.invFun y) x :=
      ⟨⟨fun s ↦ H (s, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero x, H.apply_one x⟩
    let φX : FundamentalGroup X (e.invFun y) ≃* FundamentalGroup X x :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath traceX
    let φY : FundamentalGroup Y (e (e.invFun y)) ≃* FundamentalGroup Y y :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath traceY
    have hfg : ∀ b : FundamentalGroup Y y,
        φY (FundamentalGroup.mapOfEq e.toFun rfl
          (FundamentalGroup.mapOfEq e.invFun rfl b)) = b := by
      intro ⟨q⟩
      refine Quotient.inductionOn q fun γ ↦ ?_
      have h1 : FundamentalGroup.mapOfEq e.toFun rfl
          (FundamentalGroup.mapOfEq e.invFun rfl (End.of ⟦γ⟧)) =
          End.of ⟦γ.map (e.toFun.comp e.invFun).continuous⟧ := by
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        apply congrArg End.of; apply Quotient.sound
        exact ⟨(Path.Homotopy.refl _).cast (by ext t; rfl) rfl⟩
      rw [h1]
      apply congrArg End.of
      have hquot : (⟦traceY.symm.trans ((γ.map (e.toFun.comp e.invFun).continuous).trans traceY)⟧ :
          Path.Homotopic.Quotient y y) = ⟦γ.map (ContinuousMap.id Y).continuous⟧ :=
        Quotient.sound (path_homotopy_of_map_homotopy K γ)
      have hid : γ.map (ContinuousMap.id Y).continuous = γ := by ext t; rfl
      rw [hid] at hquot
      exact hquot
    let fTrace : Path (e (e.invFun y)) y := traceX.map e.toFun.continuous
    let ψY : FundamentalGroup Y (e (e.invFun y)) ≃* FundamentalGroup Y y :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath fTrace
    have hnat : ∀ a : FundamentalGroup X (e.invFun y),
        fMap (φX a) = ψY (FundamentalGroup.mapOfEq e.toFun rfl a) := by
      intro ⟨q⟩
      refine Quotient.inductionOn q fun γ ↦ ?_
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      apply congrArg End.of
      apply Quotient.sound
      refine ⟨(Path.Homotopy.refl _).cast rfl ?_⟩
      ext t
      change e.toFun ((traceX.symm.trans (γ.trans traceX)) t) =
        (fTrace.symm.trans ((γ.map e.toFun.continuous).trans fTrace)) t
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    intro b
    let b' : FundamentalGroup Y (e (e.invFun y)) := ψY.symm b
    let b'' : FundamentalGroup Y y := φY b'
    refine ⟨φX (FundamentalGroup.mapOfEq e.invFun rfl b''), ?_⟩
    rw [hnat]
    have hinv : FundamentalGroup.mapOfEq e.toFun rfl
        (FundamentalGroup.mapOfEq e.invFun rfl b'') = b' :=
      φY.injective (hfg b'')
    rw [hinv, ψY.apply_symm_apply]

/-- `TorsionFreeFundamentalGroupSpace` is transported backwards along a homotopy equivalence. -/
theorem torsionFreeFundamentalGroupSpace_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    [hY : TorsionFreeFundamentalGroupSpace Y] : TorsionFreeFundamentalGroupSpace X := by
  refine ⟨fun x g n hn hgn ↦ ?_⟩
  let φ := homotopyEquivFundamentalGroupMulEquiv e x
  apply φ.injective
  rw [map_one]
  exact hY.out (e x) (φ g) n hn (by rw [← map_pow, hgn, map_one])

/-- `TorsionFreeFundamentalGroupSpace` is invariant under homotopy equivalence. -/
theorem torsionFreeFundamentalGroupSpace_iff_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    TorsionFreeFundamentalGroupSpace X ↔ TorsionFreeFundamentalGroupSpace Y :=
  ⟨fun _ ↦ torsionFreeFundamentalGroupSpace_of_homotopyEquiv e.symm,
   fun _ ↦ torsionFreeFundamentalGroupSpace_of_homotopyEquiv e⟩

/-- `AbelianFundamentalGroupSpace` is transported backwards along a homotopy equivalence. -/
theorem abelianFundamentalGroupSpace_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    [hY : AbelianFundamentalGroupSpace Y] : AbelianFundamentalGroupSpace X := by
  refine ⟨fun x a b ↦ ?_⟩
  let φ := homotopyEquivFundamentalGroupMulEquiv e x
  apply φ.injective
  rw [map_mul, map_mul]
  exact hY.out (e x) (φ a) (φ b)

/-- `AbelianFundamentalGroupSpace` is invariant under homotopy equivalence. -/
theorem abelianFundamentalGroupSpace_iff_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    AbelianFundamentalGroupSpace X ↔ AbelianFundamentalGroupSpace Y :=
  ⟨fun _ ↦ abelianFundamentalGroupSpace_of_homotopyEquiv e.symm,
   fun _ ↦ abelianFundamentalGroupSpace_of_homotopyEquiv e⟩

/-- `ContractibleSpace` is transported backwards along a homotopy equivalence. -/
theorem contractibleSpace_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    [ContractibleSpace Y] : ContractibleSpace X := by
  obtain ⟨b₀, ⟨H⟩⟩ := id_nullhomotopic Y
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨Hleft⟩ := e.left_inv
  refine ⟨e.invFun b₀, ⟨Hleft.symm.trans {
    toContinuousMap := ⟨fun p ↦ e.invFun (H (p.1, e.toFun p.2)), by fun_prop⟩
    map_zero_left := fun a ↦ by simp
    map_one_left := fun a ↦ by simp
  }⟩⟩

/-- `ContractibleSpace` is invariant under homotopy equivalence across arbitrary universes. -/
theorem contractibleSpace_iff_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    ContractibleSpace X ↔ ContractibleSpace Y :=
  ⟨fun _ ↦ contractibleSpace_of_homotopyEquiv e.symm,
   fun _ ↦ contractibleSpace_of_homotopyEquiv e⟩

/-- Local copy of cube boundary distance for `asphericalSpace_of_homotopyEquiv`. -/
private def cubeDist {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i ↦ min (u i : ℝ) (1 - (u i : ℝ)))

private lemma continuous_cubeDist {n : ℕ} (hn : 1 ≤ n) : Continuous (cubeDist hn) := by
  have hgen : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun u : Fin n → I ↦ s.inf' hs fun i ↦ min (u i : ℝ) (1 - (u i : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a t ha ih =>
      intro _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using (continuous_subtype_val.comp (continuous_apply a)).min
          (continuous_const.sub (continuous_subtype_val.comp (continuous_apply a)))
      · simp only [Finset.inf'_insert ht]
        exact ((continuous_subtype_val.comp (continuous_apply a)).min
          (continuous_const.sub (continuous_subtype_val.comp (continuous_apply a)))).min (ih ht)
  exact hgen Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma cubeDist_nonneg {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) : 0 ≤ cubeDist hn u :=
  Finset.le_inf' _ _ fun i _ ↦ le_min (u i).property.1 (sub_nonneg.2 (u i).property.2)

private lemma cubeDist_le_half {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) : cubeDist hn u ≤ 1 / 2 := by
  have h0 : cubeDist hn u ≤ min (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ)) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  linarith [min_le_left (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ)),
    min_le_right (u ⟨0, by omega⟩ : ℝ) (1 - (u ⟨0, by omega⟩ : ℝ))]

private lemma cubeDist_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (u : Fin n → I) :
    cubeDist hn u = 0 ↔ u ∈ Cube.boundary (Fin n) := by
  constructor
  · intro h0
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ min (u j : ℝ) (1 - (u j : ℝ)))
    have hi' : cubeDist hn u = min (u i : ℝ) (1 - (u i : ℝ)) := hi
    rw [h0] at hi'
    rcases min_eq_iff.mp hi'.symm with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨i, Or.inl (Subtype.ext h1)⟩
    · exact ⟨i, Or.inr (Subtype.ext (show (u i : ℝ) = 1 by linarith))⟩
  · rintro ⟨i, hi⟩
    apply le_antisymm _ (cubeDist_nonneg hn u)
    calc cubeDist hn u ≤ min (u i : ℝ) (1 - (u i : ℝ)) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ = 0 := by rcases hi with hi | hi <;> simp [hi]

private def cubeShrink (n : ℕ) (p : I × (Fin n → I)) (i : Fin n) : I :=
  if (p.1 : ℝ) < 1 then
    ⟨max 0 (min 1 (((p.2 i : ℝ) - (p.1 : ℝ) / 2) / (1 - (p.1 : ℝ)))),
     ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  else p.2 i

private lemma continuousOn_cubeShrink (n : ℕ) :
    ContinuousOn (cubeShrink n) {p : I × (Fin n → I) | (p.1 : ℝ) < 1} := by
  let O : Set (I × (Fin n → I)) := {p | (p.1 : ℝ) < 1}
  refine continuousOn_pi.mpr fun i ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hdiv : Continuous (fun p : O ↦
      ((p.val.2 i : ℝ) - (p.val.1 : ℝ) / 2) / (1 - (p.val.1 : ℝ))) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ sub_ne_zero.mpr (ne_of_gt p.property))
  refine ((continuous_const (y := (0 : ℝ))).max
    ((continuous_const (y := (1 : ℝ))).min hdiv)).congr fun p ↦ ?_
  change max 0 (min 1 (((p.val.2 i : ℝ) - (p.val.1 : ℝ) / 2) / (1 - (p.val.1 : ℝ)))) =
    (cubeShrink n p.val i : ℝ)
  have hp : (p.val.1 : ℝ) < 1 := p.property
  simp only [cubeShrink, hp, ↓reduceIte]

private lemma cubeShrink_zero (n : ℕ) (u : Fin n → I) : cubeShrink n (0, u) = u := by
  ext i; simp [cubeShrink, (u i).property.1, (u i).property.2]

private lemma cubeShrink_mem_boundary {n : ℕ} (hn : 1 ≤ n) {p : I × (Fin n → I)}
    (hpO : (p.1 : ℝ) < 1) (heq : (p.1 : ℝ) = 2 * cubeDist hn p.2) :
    cubeShrink n p ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j ↦ min (p.2 j : ℝ) (1 - (p.2 j : ℝ)))
  have hi' : cubeDist hn p.2 = min (p.2 i : ℝ) (1 - (p.2 i : ℝ)) := hi
  refine ⟨i, ?_⟩
  have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr hpO
  rcases min_eq_iff.mp hi'.symm with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left; ext
    change (cubeShrink n p i : ℝ) = 0
    have hnum : (p.2 i : ℝ) - (p.1 : ℝ) / 2 = 0 := by linarith
    dsimp only [cubeShrink]
    simp only [hpO, ↓reduceIte, hnum, zero_div]
    norm_num
  · right; ext
    change (cubeShrink n p i : ℝ) = 1
    have hnum : (p.2 i : ℝ) - (p.1 : ℝ) / 2 = 1 - (p.1 : ℝ) := by linarith
    dsimp only [cubeShrink]
    simp only [hpO, ↓reduceIte, hnum, div_self (ne_of_gt hpos)]
    norm_num

/-- Cube-collar rescaling helper: if a map `G : I × (Fin n → I) → X` starts at a loop `α`, ends at
a constant `γ 1`, and equals `γ s` along the boundary `Cube.boundary (Fin n)`, then `α` is
homotopic rel boundary to the radial loop `u ↦ γ (min 1 (2 * cubeDist u))`. -/
private lemma genLoop_homotopic_radial_of_collar {X : Type u} [TopologicalSpace X]
    {n : ℕ} (hn1 : 1 ≤ n) {x : X} (α : GenLoop (Fin n) X x)
    (γ : I → X) (hγ_cont : Continuous γ) (hγ_zero : γ 0 = x)
    (G : I × (Fin n → I) → X) (hG_cont : Continuous G)
    (hG_zero : ∀ u, G (0, u) = α.val u) (hG_one : ∀ u, G (1, u) = γ 1)
    (hG_bd : ∀ (s : I) (u : Fin n → I), u ∈ Cube.boundary (Fin n) → G (s, u) = γ s) :
    GenLoop.Homotopic α
      ⟨⟨fun u ↦ γ ⟨min 1 (2 * cubeDist hn1 u),
          ⟨le_min zero_le_one (by linarith [cubeDist_nonneg hn1 u]), min_le_left _ _⟩⟩,
        hγ_cont.comp (Continuous.subtype_mk
          (continuous_const.min (continuous_const.mul (continuous_cubeDist hn1))) _)⟩,
       fun u hu ↦ by
         have hd0 : cubeDist hn1 u = 0 := (cubeDist_eq_zero_iff hn1 u).mpr hu
         have h0 : (⟨min 1 (2 * cubeDist hn1 u),
             ⟨le_min zero_le_one (by linarith [cubeDist_nonneg hn1 u]),
              min_le_left _ _⟩⟩ : I) = 0 := by
           ext; simp [hd0]
         change γ ⟨min 1 (2 * cubeDist hn1 u), _⟩ = x
         rw [h0, hγ_zero]⟩ := by
  let d : (Fin n → I) → ℝ := cubeDist hn1
  have hd_cont : Continuous d := continuous_cubeDist hn1
  have hd_nonneg : ∀ u, 0 ≤ d u := cubeDist_nonneg hn1
  have hd_le_half : ∀ u, d u ≤ 1 / 2 := cubeDist_le_half hn1
  have hd_zero_iff : ∀ u, d u = 0 ↔ u ∈ Cube.boundary (Fin n) := cubeDist_eq_zero_iff hn1
  let K : I × (Fin n → I) → X := fun p ↦
    if (p.1 : ℝ) ≤ 2 * d p.2 then G (p.1, cubeShrink n p)
    else γ ⟨min 1 (2 * d p.2), ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]),
      min_le_left _ _⟩⟩
  have hK_cont : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, u₀⟩
    by_cases ht1 : (t₀ : ℝ) = 1
    · by_cases hd1 : 2 * d u₀ < 1
      · have hev : K =ᶠ[𝓝 (t₀, u₀)] fun p ↦ γ ⟨min 1 (2 * d p.2),
            ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩ := by
          have hopen : IsOpen {p : I × (Fin n → I) | 2 * d p.2 < (p.1 : ℝ)} :=
            isOpen_lt (continuous_const.mul (hd_cont.comp continuous_snd))
              (continuous_subtype_val.comp continuous_fst)
          filter_upwards [hopen.mem_nhds (by simpa [ht1] using hd1)] with p hp
          simp only [K, ite_eq_right_iff]
          exact fun hle ↦ absurd hle (not_le.mpr hp)
        refine ContinuousAt.congr ?_ hev.symm
        exact (hγ_cont.comp (Continuous.subtype_mk
          (continuous_const.min (continuous_const.mul (hd_cont.comp continuous_snd)))
          _)).continuousAt
      · have hd_eq : 2 * d u₀ = 1 := le_antisymm (by linarith [hd_le_half u₀]) (not_lt.mp hd1)
        have ht_eq : t₀ = 1 := Subtype.ext ht1
        have hval : K (t₀, u₀) = γ 1 := by
          have hle : ((1 : I) : ℝ) ≤ 2 * d u₀ := by rw [Set.Icc.coe_one]; linarith
          simp only [K, ht_eq, hle, ↓reduceIte, hG_one]
        rw [ContinuousAt, hval, _root_.tendsto_nhds]
        intro U hUo hxU
        have hpre : IsOpen (G ⁻¹' U) := hUo.preimage hG_cont
        have hslice : ({(1 : I)} ×ˢ (Set.univ : Set (Fin n → I))) ⊆ G ⁻¹' U := by
          rintro ⟨t, w⟩ ⟨ht, _⟩
          rw [Set.mem_singleton_iff] at ht; subst ht
          simpa [Set.mem_preimage, hG_one] using hxU
        obtain ⟨V, _, hVo, _, h1V, hunivW, hVW⟩ :=
          generalized_tube_lemma isCompact_singleton isCompact_univ hpre hslice
        have h1mem : (1 : I) ∈ V := h1V (Set.mem_singleton 1)
        have hγ_open : IsOpen (γ ⁻¹' U) := hUo.preimage hγ_cont
        have h2mem : (⟨min 1 (2 * d u₀), ⟨le_min zero_le_one (by linarith [hd_nonneg u₀]),
            min_le_left _ _⟩⟩ : I) ∈ γ ⁻¹' U := by
          convert (show (1 : I) ∈ γ ⁻¹' U from hxU); simp [hd_eq]
        have hnhds1 : {p : I × (Fin n → I) | p.1 ∈ V} ∈ 𝓝 (t₀, u₀) :=
          (hVo.preimage continuous_fst).mem_nhds (by simpa [ht_eq] using h1mem)
        have hnhds2 : {p : I × (Fin n → I) | (⟨min 1 (2 * d p.2),
            ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩ : I) ∈
            γ ⁻¹' U} ∈ 𝓝 (t₀, u₀) :=
          (hγ_open.preimage (Continuous.subtype_mk (continuous_const.min
            (continuous_const.mul (hd_cont.comp continuous_snd))) _)).mem_nhds h2mem
        filter_upwards [Filter.inter_mem hnhds1 hnhds2] with p ⟨hp1, hp2⟩
        change K p ∈ U
        simp only [K]
        split_ifs
        · exact hVW ⟨hp1, hunivW (Set.mem_univ _)⟩
        · exact hp2
    · have htlt : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.property.2 ht1
      let O : Set (I × (Fin n → I)) := {p | (p.1 : ℝ) < 1}
      have hOo : IsOpen O :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      have h1_cont : ContinuousOn (fun p ↦ G (p.1, cubeShrink n p)) O :=
        hG_cont.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_cubeShrink n))
      have h2_cont : ContinuousOn (fun p ↦ γ ⟨min 1 (2 * d p.2),
          ⟨le_min zero_le_one (by linarith [hd_nonneg p.2]), min_le_left _ _⟩⟩) O :=
        (hγ_cont.comp (Continuous.subtype_mk (continuous_const.min
          (continuous_const.mul (hd_cont.comp continuous_snd))) _)).continuousOn
      have hK_on : ContinuousOn K O := by
        refine ContinuousOn.if ?_ (h1_cont.mono inter_subset_left)
          (h2_cont.mono inter_subset_left)
        intro p ⟨hpO, hfront⟩
        have heq : (p.1 : ℝ) = 2 * d p.2 := by
          have h1 : (p.1 : ℝ) ≤ 2 * d p.2 := by
            have hcl : p ∈ closure {q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2} := hfront.1
            have hclosed : IsClosed {q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2} :=
              isClosed_le (continuous_subtype_val.comp continuous_fst)
                (continuous_const.mul (hd_cont.comp continuous_snd))
            rwa [hclosed.closure_eq] at hcl
          have h2 : 2 * d p.2 ≤ (p.1 : ℝ) := by
            have hcl : p ∈ closure ({q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2}ᶜ) := by
              rw [closure_compl]; exact hfront.2
            have hsub : ({q : I × (Fin n → I) | (q.1 : ℝ) ≤ 2 * d q.2}ᶜ) ⊆
                {q : I × (Fin n → I) | 2 * d q.2 ≤ (q.1 : ℝ)} := by
              intro q hq
              change ¬((q.1 : ℝ) ≤ 2 * d q.2) at hq
              exact le_of_lt (not_le.mp hq)
            have hclosed : IsClosed {q : I × (Fin n → I) | 2 * d q.2 ≤ (q.1 : ℝ)} :=
              isClosed_le (continuous_const.mul (hd_cont.comp continuous_snd))
                (continuous_subtype_val.comp continuous_fst)
            exact hclosed.closure_subset_iff.mpr hsub hcl
          exact le_antisymm h1 h2
        have hbd : cubeShrink n p ∈ Cube.boundary (Fin n) := cubeShrink_mem_boundary hn1 hpO heq
        rw [hG_bd p.1 (cubeShrink n p) hbd]
        congr 1; ext; simp [← heq, p.1.property.2]
      exact hK_on.continuousAt (hOo.mem_nhds htlt)
  refine ⟨{
    toContinuousMap := ⟨K, hK_cont⟩
    map_zero_left := fun u ↦ by
      simp only [K, Set.Icc.coe_zero]
      have h0 : (0 : ℝ) ≤ 2 * d u := by linarith [hd_nonneg u]
      simp only [h0, ↓reduceIte, cubeShrink_zero, hG_zero]
    map_one_left := fun u ↦ by
      simp only [K, Set.Icc.coe_one]
      by_cases h : (1 : ℝ) ≤ 2 * d u
      · simp only [h, ↓reduceIte, hG_one]
        have h1 : (⟨min 1 (2 * d u), ⟨le_min zero_le_one (by linarith [hd_nonneg u]),
            min_le_left _ _⟩⟩ : I) = 1 := by ext; simp [min_eq_left h]
        change γ 1 = γ ⟨min 1 (2 * d u), _⟩
        rw [h1]
      · simp only [h, ↓reduceIte]; rfl
    prop' := fun t u hu ↦ by
      have hd0 : d u = 0 := (hd_zero_iff u).mpr hu
      change K (t, u) = α.val u
      rw [α.property u hu]
      simp only [K, hd0, mul_zero]
      by_cases ht0 : (t : ℝ) ≤ 0
      · simp only [ht0, ↓reduceIte]
        have ht : t = 0 := Subtype.ext (le_antisymm ht0 t.property.1)
        subst ht
        rw [cubeShrink_zero, hG_zero, α.property u hu]
      · simp only [ht0, ↓reduceIte]
        have h0 : (⟨min 1 (0 : ℝ), ⟨le_min zero_le_one le_rfl, min_le_left _ _⟩⟩ : I) = 0 := by
          ext; simp
        change γ ⟨min 1 (0 : ℝ), _⟩ = x
        rw [h0, hγ_zero]
  }⟩

/-- `AsphericalSpace` is preserved backwards along any homotopy equivalence across arbitrary
universes (using cube-collar rescaling to adjust the free basepoint homotopy). -/
theorem asphericalSpace_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) [hY : AsphericalSpace Y] : AsphericalSpace X := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨H⟩ := e.left_inv
  have hn1 : 1 ≤ n := by omega
  let γ : I → X := fun s ↦
    if s.val ≤ 1 / 2 then H (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * s.val), x)
    else e.invFun (e x)
  have hγ_cont : Continuous γ := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const
      fun s hs ↦ ?_
    · exact H.continuous.comp
        ((continuous_projIcc.comp (continuous_const.sub
          (continuous_const.mul continuous_subtype_val))).prodMk continuous_const)
    · have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * s.val) = 0 := by
        apply Subtype.ext
        change (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * s.val) : ℝ) = 0
        rw [show 1 - 2 * s.val = 0 by linarith, Set.projIcc_left zero_le_one]
      rw [h0, H.apply_zero]; rfl
  have hγ_zero : γ 0 = x := by
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [γ, hle, ↓reduceIte]
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1 := by
      apply Subtype.ext
      change (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) : ℝ) = 1
      rw [show 1 - 2 * ((0 : I) : ℝ) = 1 by norm_num, Set.projIcc_right zero_le_one]
    rw [h1, H.apply_one]; rfl
  have hγ_one : γ 1 = e.invFun (e x) := by
    have hnot : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    simp only [γ, hnot, ↓reduceIte]
  have hnull : ∀ α : GenLoop (Fin n) X x, GenLoop.Homotopic α _ := fun α ↦ by
    let fα : GenLoop (Fin n) Y (e x) :=
      ⟨e.toFun.comp α.val, fun u hu ↦ by simp [α.property u hu]⟩
    let cY : GenLoop (Fin n) Y (e x) := ⟨ContinuousMap.const _ (e x), fun _ _ ↦ rfl⟩
    have hhomY : GenLoop.Homotopic fα cY :=
      Quotient.exact ((hY.out (e x) n hn).elim (⟦fα⟧ : HomotopyGroup.Pi n Y (e x)) ⟦cY⟧)
    obtain ⟨KY⟩ := hhomY
    let G : I × (Fin n → I) → X := fun p ↦
      if p.1.val ≤ 1 / 2 then
        H (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * p.1.val), α.val p.2)
      else
        e.invFun (KY (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1.val - 1), p.2))
    have hG_cont : Continuous G := by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const
        fun p hp ↦ ?_
      · exact H.continuous.comp
          ((continuous_projIcc.comp (continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
            (α.val.continuous.comp continuous_snd))
      · exact e.invFun.continuous.comp (KY.continuous.comp
          ((continuous_projIcc.comp ((continuous_const.mul
            (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            continuous_snd))
      · have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * p.1.val) = 0 := by
          apply Subtype.ext
          change (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * p.1.val) : ℝ) = 0
          rw [show 1 - 2 * p.1.val = 0 by linarith, Set.projIcc_left zero_le_one]
        have h0' : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1.val - 1) = 0 := by
          apply Subtype.ext
          change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1.val - 1) : ℝ) = 0
          rw [show 2 * p.1.val - 1 = 0 by linarith, Set.projIcc_left zero_le_one]
        rw [h0, h0', H.apply_zero, KY.apply_zero]; rfl
    refine genLoop_homotopic_radial_of_collar hn1 α γ hγ_cont hγ_zero G hG_cont ?_ ?_ ?_
    · intro u
      have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [G, hle, ↓reduceIte]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1 := by
        apply Subtype.ext
        change (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) : ℝ) = 1
        rw [show 1 - 2 * ((0 : I) : ℝ) = 1 by norm_num, Set.projIcc_right zero_le_one]
      rw [h1, H.apply_one]; rfl
    · intro u
      have hnot : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
      simp only [G, hnot, ↓reduceIte, hγ_one]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
        apply Subtype.ext
        change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) : ℝ) = 1
        rw [show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, Set.projIcc_right zero_le_one]
      rw [h1, KY.apply_one]; rfl
    · intro s u hu
      dsimp only [G, γ]
      split_ifs with hs
      · rw [α.property u hu]
      · have hKY : KY (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s.val - 1), u) = fα.val u :=
          KY.prop' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * s.val - 1)) u hu
        change e.invFun (KY _) = e.invFun (e x)
        rw [hKY]
        change e.invFun (e (α.val u)) = e.invFun (e x)
        rw [α.property u hu]
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ Quotient.sound ((hnull f₁).trans (hnull f₂).symm)

/-- `AsphericalSpace` is invariant under homotopy equivalence across arbitrary universes. -/
theorem asphericalSpace_iff_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    AsphericalSpace X ↔ AsphericalSpace Y :=
  ⟨fun _ ↦ asphericalSpace_of_homotopyEquiv e.symm, fun _ ↦ asphericalSpace_of_homotopyEquiv e⟩

/-- Reindexing a `Bouquet` along an equivalence `ι ≃ ι'` yields a homeomorphism. -/
def bouquetCongr {ι : Type u} {ι' : Type v} (e : ι ≃ ι') : Bouquet ι ≃ₜ Bouquet ι' where
  toFun
    | Bouquet.center => Bouquet.center
    | Bouquet.pt i r => Bouquet.pt (e i) r
  invFun
    | Bouquet.center => Bouquet.center
    | Bouquet.pt j r => Bouquet.pt (e.symm j) r
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  continuous_toFun := by
    rw [Bouquet.continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match Bouquet.petal i t with
        | Bouquet.center => Bouquet.center
        | Bouquet.pt k r => Bouquet.pt (e k) r) = Bouquet.petal (e i) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [Bouquet.petal_of_mem_Ioo i ht.1 ht.2, Bouquet.petal_of_mem_Ioo (e i) ht.1 ht.2]
      · rw [Bouquet.petal_of_not_mem_Ioo i ht, Bouquet.petal_of_not_mem_Ioo (e i) ht]
    change Continuous (fun t : I ↦ match Bouquet.petal i t with
        | Bouquet.center => Bouquet.center
        | Bouquet.pt k r => Bouquet.pt (e k) r)
    rw [hfun]
    exact Bouquet.continuous_petal (e i)
  continuous_invFun := by
    rw [Bouquet.continuous_iff]
    intro j
    have hfun : (fun t : I ↦ match Bouquet.petal j t with
        | Bouquet.center => Bouquet.center
        | Bouquet.pt k r => Bouquet.pt (e.symm k) r) = Bouquet.petal (e.symm j) := by
      funext t
      by_cases ht : 0 < t.val ∧ t.val < 1
      · rw [Bouquet.petal_of_mem_Ioo j ht.1 ht.2, Bouquet.petal_of_mem_Ioo (e.symm j) ht.1 ht.2]
      · rw [Bouquet.petal_of_not_mem_Ioo j ht, Bouquet.petal_of_not_mem_Ioo (e.symm j) ht]
    change Continuous (fun t : I ↦ match Bouquet.petal j t with
        | Bouquet.center => Bouquet.center
        | Bouquet.pt k r => Bouquet.pt (e.symm k) r)
    rw [hfun]
    exact Bouquet.continuous_petal (e.symm j)

/-- `Bouquet (Fin 0)` is a nonempty subsingleton and hence contractible. -/
theorem bouquet_fin_zero_contractible : ContractibleSpace (Bouquet (Fin 0)) := by
  have : Subsingleton (Bouquet (Fin 0)) := ⟨fun a b ↦ by
    cases a with
    | center => cases b with | center => rfl | pt i _ => exact Fin.elim0 i
    | pt i _ => exact Fin.elim0 i⟩
  have : Nonempty (Bouquet (Fin 0)) := ⟨Bouquet.center⟩
  exact nonempty_subsingleton_contractible

/-- `Bouquet (Fin 1)` is homeomorphic to `Circle`. -/
def bouquetFinOneHomeomorphCircle : Bouquet (Fin 1) ≃ₜ Circle where
  toFun := Bouquet.retractCircle (0 : Fin 1)
  invFun := Bouquet.petalCircle (0 : Fin 1)
  left_inv x := by
    cases x with
    | center =>
      change Bouquet.petalCircle (0 : Fin 1) 1 = Bouquet.center
      have h0 : (1 : Circle) = Bouquet.unitToCircle 0 := by simp [Bouquet.unitToCircle]
      rw [h0, Bouquet.petalCircle_unitToCircle, Bouquet.petal_zero]
    | pt i r =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change Bouquet.petalCircle (0 : Fin 1) (Bouquet.retractCircle 0 (Bouquet.pt 0 r)) =
        Bouquet.pt 0 r
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hpt : Bouquet.pt (0 : Fin 1) r = Bouquet.petal (0 : Fin 1) rI :=
        (Bouquet.petal_of_mem_Ioo (0 : Fin 1) (t := rI) r.property.1 r.property.2).symm
      rw [hpt, Bouquet.retractCircle_petal_self]
      exact Bouquet.petalCircle_unitToCircle (0 : Fin 1) rI
  right_inv z := Bouquet.retractCircle_petalCircle_self 0 z
  continuous_toFun := Bouquet.continuous_retractCircle 0
  continuous_invFun := Bouquet.continuous_petalCircle 0

/-- For any `r : ℕ`, the first rational Betti number of `Bouquet (Fin r)` is at least `r`
(via the `r` linearly independent petal classes detected by `retractCircle`). -/
private lemma bouquet_fin_le_finrank_rat_one (r : ℕ)
    [Module.Finite ℚ (SingularHomology ℚ (Bouquet (Fin r)) 1)] :
    r ≤ Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) 1) := by
  let eC := (singularHomologyCircleEquiv ℚ).2.1
  let c : SingularHomology ℚ Circle 1 := eC.symm 1
  let incl (i : Fin r) : C(Circle, Bouquet (Fin r)) :=
    ⟨Bouquet.petalCircle i, Bouquet.continuous_petalCircle i⟩
  let retr (i : Fin r) : C(Bouquet (Fin r), Circle) :=
    ⟨Bouquet.retractCircle i, Bouquet.continuous_retractCircle i⟩
  let v (i : Fin r) : SingularHomology ℚ (Bouquet (Fin r)) 1 :=
    singularHomologyMap ℚ (incl i) 1 c
  let φ (i : Fin r) : SingularHomology ℚ (Bouquet (Fin r)) 1 →ₗ[ℚ] ℚ :=
    eC.toLinearMap.comp (singularHomologyMap ℚ (retr i) 1).hom
  have hφ_self : ∀ i : Fin r, φ i (v i) = 1 := fun i ↦ by
    have hcomp : (retr i).comp (incl i) = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z ↦ Bouquet.retractCircle_petalCircle_self i z
    have hmap : singularHomologyMap ℚ (incl i) 1 ≫ singularHomologyMap ℚ (retr i) 1 =
        𝟙 (SingularHomology ℚ Circle 1) := by
      rw [← singularHomologyMap_comp, hcomp, singularHomologyMap_id]
    have h1 := congrArg (fun f : SingularHomology ℚ Circle 1 ⟶ _ ↦ f c) hmap
    change eC ((singularHomologyMap ℚ (incl i) 1 ≫ singularHomologyMap ℚ (retr i) 1) c) = 1
    rw [h1]
    exact eC.apply_symm_apply 1
  have hφ_ne : ∀ i j : Fin r, j ≠ i → φ i (v j) = 0 := fun i j hji ↦ by
    let p : C(Circle, PUnit) := ContinuousMap.const Circle PUnit.unit
    let q : C(PUnit, Circle) := ContinuousMap.const PUnit (1 : Circle)
    have hfac : (retr i).comp (incl j) = q.comp p :=
      ContinuousMap.ext fun z ↦ Bouquet.retractCircle_petalCircle_ne hji z
    have hmap : singularHomologyMap ℚ (incl j) 1 ≫ singularHomologyMap ℚ (retr i) 1 =
        singularHomologyMap ℚ p 1 ≫ singularHomologyMap ℚ q 1 := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hfac]
    have hsub : Subsingleton (SingularHomology ℚ PUnit 1) :=
      totallyDisconnected_singularHomology_subsingleton ℚ le_rfl
    have hp0 : singularHomologyMap ℚ p 1 c = 0 := Subsingleton.elim _ _
    change eC ((singularHomologyMap ℚ (incl j) 1 ≫ singularHomologyMap ℚ (retr i) 1) c) = 0
    rw [hmap]
    change eC (singularHomologyMap ℚ q 1 (singularHomologyMap ℚ p 1 c)) = 0
    rw [hp0, map_zero, map_zero]
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h0 := congrArg (φ i) hsum
    rw [map_sum, map_zero] at h0
    have hterm : ∑ j ∈ s, φ i (g j • v j) = g i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, hφ_self, smul_eq_mul, mul_one]
      · intro j _ hji; rw [map_smul, hφ_ne i j hji, smul_zero]
      · intro hnot; exact (hnot hi).elim
    rwa [hterm] at h0
  simpa using hli.fintype_card_le_finrank

/-- If `Bouquet (Fin r)` has vanishing Euler characteristic, then `r = 1`. -/
theorem bouquet_fin_eulerCharacteristicZero_eq_one {r : ℕ}
    [hE : EulerCharacteristicZeroSpace (Bouquet (Fin r))] : r = 1 := by
  obtain ⟨N, hvan, hfin, hsum⟩ := hE.out
  have hdim0 : Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) 0) = 1 := by
    rw [(pathConnectedSingularHomologyZeroEquiv ℚ (X := Bouquet (Fin r))).finrank_eq]
    exact Module.finrank_self ℚ
  have hfin1 : Module.Finite ℚ (SingularHomology ℚ (Bouquet (Fin r)) 1) := hfin 1
  have hN2 : 2 ≤ N := by
    by_contra hlt
    rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
    · have hsub0 : Subsingleton (SingularHomology ℚ (Bouquet (Fin r)) 0) := hvan 0 le_rfl
      have h0 : Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) 0) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    · simp only [Finset.sum_range_one, pow_zero, one_mul, hdim0] at hsum
      norm_num at hsum
  have hsplit : ∑ n ∈ Finset.range N,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) n) : ℤ) =
      ∑ n ∈ Finset.range 2,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) n) : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hN2) fun n _ hn2 ↦ ?_
    have hge : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn2; exact hn2
    have : Subsingleton (SingularHomology ℚ (Bouquet (Fin r)) n) :=
      Bouquet.singularHomology_ge_two_subsingleton ℚ hge
    simp [Module.finrank_zero_of_subsingleton]
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, hdim0] at hsum
  have hdim1 : Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin r)) 1) = 1 := by omega
  have hrle : r ≤ 1 := hdim1 ▸ bouquet_fin_le_finrank_rat_one r
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · exfalso
    have : ContractibleSpace (Bouquet (Fin 0)) := bouquet_fin_zero_contractible
    have : Subsingleton (SingularHomology ℚ (Bouquet (Fin 0)) 1) :=
      contractible_singularHomology_subsingleton ℚ le_rfl
    have h0 : Module.finrank ℚ (SingularHomology ℚ (Bouquet (Fin 0)) 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  · rfl

end HomotopyEquivInvariance

/-! ### Part 2: Finite multigraphs and their geometric realizations -/

/-- A finite directed multigraph (with self-loops and parallel edges permitted). -/
structure FinGraph where
  /-- Finite vertex type. -/
  V : Type
  /-- Finite edge type. -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [decEqV : DecidableEq V]
  [decEqE : DecidableEq E]
  /-- Source endpoint of each edge. -/
  src : E → V
  /-- Target endpoint of each edge. -/
  tgt : E → V

attribute [instance] FinGraph.fintypeV FinGraph.fintypeE FinGraph.decEqV FinGraph.decEqE

namespace FinGraph

/-- The geometric realization of a finite multigraph `G`: vertices `vtx v` and open edge points
`edgePt e r` (`r ∈ (0, 1)`). -/
inductive Space (G : FinGraph) : Type
  | vtx (v : G.V) : Space G
  | edgePt (e : G.E) (r : Ioo (0 : ℝ) 1) : Space G

variable {G : FinGraph}

/-- The characteristic edge map `I → G.Space`, sending `0 ↦ vtx (src e)`, `1 ↦ vtx (tgt e)`, and
`t ∈ (0, 1)` to `edgePt e t`. -/
def edge (G : FinGraph) (e : G.E) (t : I) : G.Space :=
  if h0 : t.val = 0 then Space.vtx (G.src e)
  else if h1 : t.val = 1 then Space.vtx (G.tgt e)
  else Space.edgePt e ⟨t.val, lt_of_le_of_ne t.property.1 (Ne.symm h0),
    lt_of_le_of_ne t.property.2 h1⟩

@[simp]
lemma edge_zero (e : G.E) : G.edge e 0 = Space.vtx (G.src e) := by
  simp [edge]

@[simp]
lemma edge_one (e : G.E) : G.edge e 1 = Space.vtx (G.tgt e) := by
  simp [edge]

lemma edge_of_mem_Ioo (e : G.E) {t : I} (h0 : 0 < t.val) (h1 : t.val < 1) :
    G.edge e t = Space.edgePt e ⟨t.val, h0, h1⟩ := by
  simp [edge, h0.ne', h1.ne]

/-- Case split on `t : I`: either `t = 0`, `t = 1`, or `0 < t.val ∧ t.val < 1`. -/
lemma unitInterval_cases (t : I) : t = 0 ∨ t = 1 ∨ (0 < t.val ∧ t.val < 1) := by
  by_cases h0 : t.val = 0
  · exact Or.inl (Subtype.ext h0)
  · by_cases h1 : t.val = 1
    · exact Or.inr (Or.inl (Subtype.ext h1))
    · exact Or.inr (Or.inr ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
        lt_of_le_of_ne t.property.2 h1⟩)

/-- The CW (weak) topology on `G.Space`, coinduced by all characteristic edge maps. When `G.E` is
empty, this is the discrete topology on `G.V`. -/
instance instTopologicalSpace (G : FinGraph) : TopologicalSpace G.Space :=
  ⨆ e : G.E, TopologicalSpace.coinduced (G.edge e) inferInstance

lemma isOpen_iff (U : Set G.Space) :
    IsOpen U ↔ ∀ e : G.E, IsOpen (G.edge e ⁻¹' U) := by
  simp [isOpen_iSup_iff, isOpen_coinduced]

lemma isClosed_iff (F : Set G.Space) :
    IsClosed F ↔ ∀ e : G.E, IsClosed (G.edge e ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

lemma continuous_edge (e : G.E) : Continuous (G.edge e) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_iff U).mp hU e

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : G.Space → Z) :
    Continuous f ↔ ∀ e : G.E, Continuous (f ∘ G.edge e) := by
  constructor
  · intro hf e; exact hf.comp (continuous_edge e)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro e
    exact (hf e).isOpen_preimage U hU

/-- The open edge `{edgePt e r | r ∈ (0, 1)}`. -/
def openEdge (G : FinGraph) (e : G.E) : Set G.Space :=
  {x | ∃ r, x = Space.edgePt e r}

lemma isOpen_openEdge (e : G.E) : IsOpen (G.openEdge e) := by
  rw [isOpen_iff]
  intro e'
  by_cases h : e' = e
  · subst h
    have heq : G.edge e' ⁻¹' G.openEdge e' = {t : I | 0 < t.val ∧ t.val < 1} := by
      ext t
      simp only [mem_preimage, openEdge, mem_ofPred_eq]
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · simp
      · simp
      · rw [edge_of_mem_Ioo e' h0 h1]
        exact ⟨fun _ ↦ ⟨h0, h1⟩, fun _ ↦ ⟨⟨t.val, h0, h1⟩, rfl⟩⟩
    rw [heq]
    exact (isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)
  · have heq : G.edge e' ⁻¹' G.openEdge e = ∅ := by
      ext t
      simp only [mem_preimage, openEdge, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro r hr
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [edge_zero] at hr; exact nomatch hr
      · rw [edge_one] at hr; exact nomatch hr
      · rw [edge_of_mem_Ioo e' h0 h1] at hr
        exact h (Space.edgePt.inj hr).1
    rw [heq]; exact isOpen_empty

/-- An open subinterval `{edgePt e r | a < r < b}` inside open edge `e`. -/
def openEdgeInterval (G : FinGraph) (e : G.E) (a b : ℝ) : Set G.Space :=
  {x | ∃ r : Ioo (0 : ℝ) 1, a < r.val ∧ r.val < b ∧ x = Space.edgePt e r}

lemma isOpen_openEdgeInterval (e : G.E) (a b : ℝ) :
    IsOpen (G.openEdgeInterval e a b) := by
  rw [isOpen_iff]
  intro e'
  by_cases h : e' = e
  · subst h
    have heq : G.edge e' ⁻¹' G.openEdgeInterval e' a b =
        {t : I | (0 < t.val ∧ t.val < 1) ∧ a < t.val ∧ t.val < b} := by
      ext t
      simp only [mem_preimage, openEdgeInterval, mem_ofPred_eq]
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · simp
      · simp
      · rw [edge_of_mem_Ioo e' h0 h1]
        constructor
        · rintro ⟨r, ha, hb, hr⟩
          have hval : t.val = r.val := congrArg Subtype.val (Space.edgePt.inj hr).2
          exact ⟨⟨h0, h1⟩, hval ▸ ha, hval ▸ hb⟩
        · rintro ⟨_, ha, hb⟩
          exact ⟨⟨t.val, h0, h1⟩, ha, hb, rfl⟩
    rw [heq]
    exact ((isOpen_Ioi.preimage continuous_subtype_val).inter
      (isOpen_Iio.preimage continuous_subtype_val)).inter
      ((isOpen_Ioi.preimage continuous_subtype_val).inter
        (isOpen_Iio.preimage continuous_subtype_val))
  · have heq : G.edge e' ⁻¹' G.openEdgeInterval e a b = ∅ := by
      ext t
      simp only [mem_preimage, openEdgeInterval, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨r, _, _, hr⟩
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [edge_zero] at hr; exact nomatch hr
      · rw [edge_one] at hr; exact nomatch hr
      · rw [edge_of_mem_Ioo e' h0 h1] at hr
        exact h (Space.edgePt.inj hr).1
    rw [heq]; exact isOpen_empty

/-- Star neighbourhood around vertex `v` of radius `δ > 0`. -/
def starNbhd (G : FinGraph) (v : G.V) (δ : ℝ) : Set G.Space :=
  {x | match x with
    | Space.vtx u => u = v
    | Space.edgePt e r => (G.src e = v ∧ r.val < δ) ∨ (G.tgt e = v ∧ 1 - δ < r.val)}

lemma isOpen_starNbhd (v : G.V) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsOpen (G.starNbhd v δ) := by
  rw [isOpen_iff]
  intro e
  have heq : G.edge e ⁻¹' G.starNbhd v δ =
      (if G.src e = v then {t : I | t.val < δ} else ∅) ∪
      (if G.tgt e = v then {t : I | 1 - δ < t.val} else ∅) := by
    ext t
    simp only [mem_preimage, starNbhd, mem_union, mem_ofPred_eq]
    rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
    · rw [edge_zero]
      constructor
      · intro hs; left; simp [hs, hδ0]
      · rintro (h | h)
        · split_ifs at h with hs
          · exact hs
          · exact False.elim h
        · split_ifs at h with ht
          · simp at h; linarith
          · exact False.elim h
    · rw [edge_one]
      constructor
      · intro ht; right; simp [ht]; linarith
      · rintro (h | h)
        · split_ifs at h with hs
          · simp at h; linarith
          · exact False.elim h
        · split_ifs at h with ht
          · exact ht
          · exact False.elim h
    · rw [edge_of_mem_Ioo e h0 h1]
      constructor
      · rintro (⟨hs, hr⟩ | ⟨ht, hr⟩)
        · left; simp [hs, hr]
        · right; simp [ht, hr]
      · rintro (h | h)
        · split_ifs at h with hs
          · exact Or.inl ⟨hs, h⟩
          · exact False.elim h
        · split_ifs at h with ht
          · exact Or.inr ⟨ht, h⟩
          · exact False.elim h
  rw [heq]
  refine IsOpen.union ?_ ?_
  · split_ifs
    · exact isOpen_Iio.preimage continuous_subtype_val
    · exact isOpen_empty
  · split_ifs
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_empty

/-- `G.Space` is compact (finite union of vertices and compact edge images). -/
instance instCompactSpace (G : FinGraph) : CompactSpace G.Space := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set G.Space) =
      (⋃ v : G.V, ({Space.vtx v} : Set G.Space)) ∪ (⋃ e : G.E, range (G.edge e)) := by
    ext x
    simp only [mem_univ, mem_union, mem_iUnion, mem_singleton_iff, mem_range, true_iff]
    cases x with
    | vtx v => exact Or.inl ⟨v, rfl⟩
    | edgePt e r =>
      exact Or.inr ⟨e, ⟨r.val, r.property.1.le, r.property.2.le⟩,
        edge_of_mem_Ioo e r.property.1 r.property.2⟩
  rw [huniv]
  exact (isCompact_iUnion fun _ ↦ isCompact_singleton).union
    (isCompact_iUnion fun e ↦ isCompact_range (continuous_edge e))

/-- `G.Space` is Hausdorff (`T2Space`). -/
instance instT2Space (G : FinGraph) : T2Space G.Space := by
  refine ⟨fun x y hne ↦ ?_⟩
  cases x with
  | vtx u =>
    cases y with
    | vtx v =>
      have huv : u ≠ v := fun h ↦ hne (congrArg Space.vtx h)
      refine ⟨G.starNbhd u (1 / 3), G.starNbhd v (1 / 3),
        isOpen_starNbhd u (by norm_num) (by norm_num),
        isOpen_starNbhd v (by norm_num) (by norm_num), rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hzu hzv
      cases z with
      | vtx w => exact huv (hzu.symm.trans hzv)
      | edgePt e r =>
        rcases hzu with ⟨hs1, hr1⟩ | ⟨ht1, hr1⟩ <;> rcases hzv with ⟨hs2, hr2⟩ | ⟨ht2, hr2⟩
        · exact huv (hs1.symm.trans hs2)
        · linarith
        · linarith
        · exact huv (ht1.symm.trans ht2)
    | edgePt e r =>
      let δ : ℝ := min (r.val / 2) ((1 - r.val) / 2)
      have hδ0 : 0 < δ := lt_min (by linarith [r.property.1]) (by linarith [r.property.2])
      have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (by linarith [r.property.2])
      have hδ_lt_r : δ < r.val := lt_of_le_of_lt (min_le_left _ _) (by linarith [r.property.1])
      have hδ_lt_1r : δ < 1 - r.val :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [r.property.2])
      refine ⟨G.starNbhd u δ, G.openEdgeInterval e δ (1 - δ),
        isOpen_starNbhd u hδ0 hδ1, isOpen_openEdgeInterval e δ (1 - δ), rfl,
        ⟨r, hδ_lt_r, by linarith, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ hzu ⟨s, hs1, hs2, rfl⟩
      rcases hzu with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> linarith
  | edgePt e r =>
    cases y with
    | vtx v =>
      let δ : ℝ := min (r.val / 2) ((1 - r.val) / 2)
      have hδ0 : 0 < δ := lt_min (by linarith [r.property.1]) (by linarith [r.property.2])
      have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (by linarith [r.property.2])
      have hδ_lt_r : δ < r.val := lt_of_le_of_lt (min_le_left _ _) (by linarith [r.property.1])
      have hδ_lt_1r : δ < 1 - r.val :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [r.property.2])
      refine ⟨G.openEdgeInterval e δ (1 - δ), G.starNbhd v δ,
        isOpen_openEdgeInterval e δ (1 - δ), isOpen_starNbhd v hδ0 hδ1,
        ⟨r, hδ_lt_r, by linarith, rfl⟩, rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs1, hs2, rfl⟩ hzv
      rcases hzv with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> linarith
    | edgePt e' s =>
      by_cases hee' : e = e'
      · subst hee'
        have hrs : r.val ≠ s.val := fun h ↦ hne (congrArg (Space.edgePt e) (Subtype.ext h))
        let m : ℝ := (r.val + s.val) / 2
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · refine ⟨G.openEdgeInterval e 0 m, G.openEdgeInterval e m 1,
            isOpen_openEdgeInterval e 0 m, isOpen_openEdgeInterval e m 1,
            ⟨r, r.property.1, by dsimp [m]; linarith, rfl⟩,
            ⟨s, by dsimp [m]; linarith, s.property.2, rfl⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨t₁, _, ht1, rfl⟩ ⟨t₂, ht2, _, hEq⟩
          have hval : t₁.val = t₂.val := congrArg Subtype.val (Space.edgePt.inj hEq).2
          linarith
        · refine ⟨G.openEdgeInterval e m 1, G.openEdgeInterval e 0 m,
            isOpen_openEdgeInterval e m 1, isOpen_openEdgeInterval e 0 m,
            ⟨r, by dsimp [m]; linarith, r.property.2, rfl⟩,
            ⟨s, s.property.1, by dsimp [m]; linarith, rfl⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨t₁, ht1, _, rfl⟩ ⟨t₂, _, ht2, hEq⟩
          have hval : t₁.val = t₂.val := congrArg Subtype.val (Space.edgePt.inj hEq).2
          linarith
      · refine ⟨G.openEdge e, G.openEdge e', isOpen_openEdge e, isOpen_openEdge e',
          ⟨r, rfl⟩, ⟨s, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨t₁, rfl⟩ ⟨t₂, hEq⟩
        exact hee' (Space.edgePt.inj hEq).1

/-- Continuity criterion for maps out of `I × G.Space` (using compactness of `G.V ⊕ (G.E × I)` and
Hausdorffness of `I × G.Space`). -/
lemma continuous_prod {Z : Type*} [TopologicalSpace Z] (H : I × G.Space → Z)
    (hv : ∀ v : G.V, Continuous (fun s : I ↦ H (s, Space.vtx v)))
    (he : ∀ e : G.E, Continuous (fun p : I × I ↦ H (p.1, G.edge e p.2))) :
    Continuous H := by
  let : TopologicalSpace G.V := ⊥
  let : TopologicalSpace G.E := ⊥
  have : DiscreteTopology G.V := ⟨rfl⟩
  have : DiscreteTopology G.E := ⟨rfl⟩
  let q : G.V ⊕ (G.E × I) → G.Space := Sum.elim Space.vtx (fun p ↦ G.edge p.1 p.2)
  have hq_cont : Continuous q := by
    refine Continuous.sumElim continuous_of_discreteTopology ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨e₀, t₀⟩
    refine ContinuousAt.congr (f := fun p : G.E × I ↦ G.edge e₀ p.2)
      ((continuous_edge e₀).comp continuous_snd).continuousAt ?_
    have hopen : IsOpen (({e₀} : Set G.E) ×ˢ (Set.univ : Set I)) :=
      (isOpen_discrete _).prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨e, t⟩ ⟨hEq, _⟩
    cases hEq; rfl
  have hq_surj : Surjective q := fun x ↦ by
    cases x with
    | vtx v => exact ⟨Sum.inl v, rfl⟩
    | edgePt e r =>
      exact ⟨Sum.inr (e, ⟨r.val, r.property.1.le, r.property.2.le⟩),
        edge_of_mem_Ioo e r.property.1 r.property.2⟩
  let pq : I × (G.V ⊕ (G.E × I)) → I × G.Space := Prod.map id q
  have hpq_cont : Continuous pq := continuous_id.prodMap hq_cont
  have hpq_surj : Surjective pq := Function.Surjective.prodMap surjective_id hq_surj
  have hpq_quot : IsQuotientMap pq :=
    hpq_cont.isClosedMap.isQuotientMap hpq_cont hpq_surj
  rw [hpq_quot.continuous_iff]
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  cases x₀ with
  | inl v₀ =>
    refine ContinuousAt.congr (f := fun p : I × (G.V ⊕ (G.E × I)) ↦ H (p.1, Space.vtx v₀))
      ((hv v₀).comp continuous_fst).continuousAt ?_
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ
        ((Sum.inl : G.V → G.V ⊕ (G.E × I)) '' ({v₀} : Set G.V))) :=
      isOpen_univ.prod ((Topology.IsOpenEmbedding.inl (X := G.V) (Y := G.E × I)).isOpenMap _
        (isOpen_discrete _))
    filter_upwards [hopen.mem_nhds ⟨trivial, v₀, rfl, rfl⟩] with ⟨s, x⟩ ⟨_, v, hvv, hx⟩
    dsimp only at hx
    subst hx; cases hvv; rfl
  | inr p₀ =>
    rcases p₀ with ⟨e₀, t₀⟩
    let projT : I × (G.V ⊕ (G.E × I)) → I := fun p ↦
      Sum.elim (fun _ : G.V ↦ (0 : I)) Prod.snd p.2
    have hproj_cont : Continuous projT :=
      (Continuous.sumElim continuous_const continuous_snd).comp continuous_snd
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ
        ((Sum.inr : G.E × I → G.V ⊕ (G.E × I)) '' (({e₀} : Set G.E) ×ˢ (Set.univ : Set I)))) :=
      isOpen_univ.prod ((Topology.IsOpenEmbedding.inr (X := G.V) (Y := G.E × I)).isOpenMap _
        ((isOpen_discrete _).prod isOpen_univ))
    have hmem : (s₀, (Sum.inr (e₀, t₀) : G.V ⊕ (G.E × I))) ∈
        (Set.univ : Set I) ×ˢ
          ((Sum.inr : G.E × I → G.V ⊕ (G.E × I)) '' (({e₀} : Set G.E) ×ˢ (Set.univ : Set I))) :=
      ⟨trivial, (e₀, t₀), ⟨rfl, trivial⟩, rfl⟩
    have hcont : Continuous (fun p : I × (G.V ⊕ (G.E × I)) ↦ H (p.1, G.edge e₀ (projT p))) :=
      (he e₀).comp (continuous_fst.prodMk hproj_cont)
    refine hcont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with ⟨s, x⟩ ⟨_, ⟨e, t⟩, ⟨hEq, _⟩, hx⟩
    dsimp only at hx
    subst hx; cases hEq; rfl

/-- Graph reachability between vertices using edges from a subset `S : Finset G.E`. -/
def GraphReach (G : FinGraph) (S : Finset G.E) : G.V → G.V → Prop :=
  Relation.ReflTransGen fun a b ↦
    ∃ e ∈ S, (G.src e = a ∧ G.tgt e = b) ∨ (G.src e = b ∧ G.tgt e = a)

lemma graphReach_symm {S : Finset G.E} {u v : G.V} (h : G.GraphReach S u v) :
    G.GraphReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, heS, h1 | h2⟩ := hstep
    · exact Relation.ReflTransGen.head ⟨e, heS, Or.inr h1⟩ ih
    · exact Relation.ReflTransGen.head ⟨e, heS, Or.inl h2⟩ ih

lemma graphReach_mono {S₁ S₂ : Finset G.E} (hsub : S₁ ⊆ S₂) {u v : G.V}
    (h : G.GraphReach S₁ u v) : G.GraphReach S₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, heS, hdir⟩ := hstep
    exact ih.tail ⟨e, hsub heS, hdir⟩

/-- A connected finite graph with at least two vertices has a non-loop edge. -/
lemma exists_nonloop_edge [PreconnectedSpace G.Space] (hv : Nontrivial G.V) :
    ∃ e : G.E, G.src e ≠ G.tgt e := by
  by_contra hno
  push Not at hno
  obtain ⟨v₀, v₁, hne⟩ := hv
  let U : Set G.Space := {x | match x with
    | Space.vtx v => v = v₀
    | Space.edgePt e _ => G.src e = v₀}
  let W : Set G.Space := {x | match x with
    | Space.vtx v => v ≠ v₀
    | Space.edgePt e _ => G.src e ≠ v₀}
  have hpre_eq : ∀ e : G.E,
      (G.src e = v₀ → G.edge e ⁻¹' U = Set.univ) ∧
      (G.src e ≠ v₀ → G.edge e ⁻¹' U = ∅) := fun e ↦ by
    constructor
    · intro hs
      have ht : G.tgt e = v₀ := (hno e).symm.trans hs
      refine eq_univ_of_forall fun t ↦ ?_
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [mem_preimage, edge_zero]; exact hs
      · rw [mem_preimage, edge_one]; exact ht
      · rw [mem_preimage, edge_of_mem_Ioo e h0 h1]; exact hs
    · intro hs
      have ht : G.tgt e ≠ v₀ := fun h ↦ hs ((hno e).trans h)
      refine eq_empty_of_forall_notMem fun t ↦ ?_
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [mem_preimage, edge_zero]; exact hs
      · rw [mem_preimage, edge_one]; exact ht
      · rw [mem_preimage, edge_of_mem_Ioo e h0 h1]; exact hs
  have hUo : IsOpen U := by
    rw [isOpen_iff]; intro e
    by_cases hs : G.src e = v₀
    · rw [(hpre_eq e).1 hs]; exact isOpen_univ
    · rw [(hpre_eq e).2 hs]; exact isOpen_empty
  have hWo : IsOpen W := by
    have hcomp : W = Uᶜ := by ext x; cases x <;> simp [U, W]
    rw [hcomp, isOpen_compl_iff, isClosed_iff]; intro e
    by_cases hs : G.src e = v₀
    · rw [(hpre_eq e).1 hs]; exact isClosed_univ
    · rw [(hpre_eq e).2 hs]; exact isClosed_empty
  have hcov : (Set.univ : Set G.Space) ⊆ U ∪ W := fun x _ ↦ by
    cases x <;> simp [U, W, em]
  have hneU : (Set.univ ∩ U).Nonempty := ⟨Space.vtx v₀, trivial, rfl⟩
  have hneW : (Set.univ ∩ W).Nonempty := ⟨Space.vtx v₁, trivial, hne.symm⟩
  obtain ⟨z, _, hzU, hzW⟩ := isPreconnected_univ U W hUo hWo hcov hneU hneW
  cases z <;> exact hzW hzU

/-- A connected finite multigraph space has all vertices mutually reachable. -/
lemma graphReach_of_preconnected [PreconnectedSpace G.Space] (u v : G.V) :
    G.GraphReach Finset.univ u v := by
  let U : Set G.Space := {x | match x with
    | Space.vtx w => G.GraphReach Finset.univ u w
    | Space.edgePt e _ => G.GraphReach Finset.univ u (G.src e)}
  have hpre_eq : ∀ e : G.E,
      (G.GraphReach Finset.univ u (G.src e) → G.edge e ⁻¹' U = Set.univ) ∧
      (¬G.GraphReach Finset.univ u (G.src e) → G.edge e ⁻¹' U = ∅) := fun e ↦ by
    have hstep : G.GraphReach Finset.univ u (G.src e) ↔ G.GraphReach Finset.univ u (G.tgt e) :=
      ⟨fun h ↦ h.tail ⟨e, Finset.mem_univ e, Or.inl ⟨rfl, rfl⟩⟩,
       fun h ↦ h.tail ⟨e, Finset.mem_univ e, Or.inr ⟨rfl, rfl⟩⟩⟩
    constructor
    · intro hr
      refine eq_univ_of_forall fun t ↦ ?_
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [mem_preimage, edge_zero]; exact hr
      · rw [mem_preimage, edge_one]; exact hstep.mp hr
      · rw [mem_preimage, edge_of_mem_Ioo e h0 h1]; exact hr
    · intro hnr
      refine eq_empty_of_forall_notMem fun t ↦ ?_
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [mem_preimage, edge_zero]; exact hnr
      · rw [mem_preimage, edge_one]; exact mt hstep.mpr hnr
      · rw [mem_preimage, edge_of_mem_Ioo e h0 h1]; exact hnr
  have hUo : IsOpen U := by
    rw [isOpen_iff]; intro e
    by_cases hr : G.GraphReach Finset.univ u (G.src e)
    · rw [(hpre_eq e).1 hr]; exact isOpen_univ
    · rw [(hpre_eq e).2 hr]; exact isOpen_empty
  have hUc : IsClosed U := by
    rw [isClosed_iff]; intro e
    by_cases hr : G.GraphReach Finset.univ u (G.src e)
    · rw [(hpre_eq e).1 hr]; exact isClosed_univ
    · rw [(hpre_eq e).2 hr]; exact isClosed_empty
  have huniv : U = Set.univ :=
    IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨Space.vtx u, Relation.ReflTransGen.refl⟩
  have hv : Space.vtx v ∈ U := huniv ▸ Set.mem_univ _
  exact hv

/-- If `G` has a single vertex, `G.Space` is homeomorphic to `Bouquet G.E`. -/
def homeomorphBouquetOfSubsingletonV [Subsingleton G.V] [Nonempty G.V] :
    G.Space ≃ₜ Bouquet G.E where
  toFun
    | Space.vtx _ => Bouquet.center
    | Space.edgePt e r => Bouquet.pt e r
  invFun
    | Bouquet.center => Space.vtx (Classical.arbitrary G.V)
    | Bouquet.pt e r => Space.edgePt e r
  left_inv x := by
    cases x with
    | vtx v => exact congrArg Space.vtx (Subsingleton.elim _ _)
    | edgePt e r => rfl
  right_inv y := by cases y <;> rfl
  continuous_toFun := by
    rw [continuous_iff]
    intro e
    have hfun : (fun t : I ↦ match G.edge e t with
        | Space.vtx _ => Bouquet.center
        | Space.edgePt e' r => Bouquet.pt e' r) = Bouquet.petal e := by
      funext t
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [edge_zero, Bouquet.petal_zero]
      · rw [edge_one, Bouquet.petal_one]
      · rw [edge_of_mem_Ioo e h0 h1, Bouquet.petal_of_mem_Ioo e h0 h1]
    change Continuous (fun t : I ↦ match G.edge e t with
        | Space.vtx _ => Bouquet.center
        | Space.edgePt e' r => Bouquet.pt e' r)
    rw [hfun]
    exact Bouquet.continuous_petal e
  continuous_invFun := by
    rw [Bouquet.continuous_iff]
    intro e
    have hfun : (fun t : I ↦ match Bouquet.petal e t with
        | Bouquet.center => Space.vtx (Classical.arbitrary G.V)
        | Bouquet.pt e' r => Space.edgePt e' r) = G.edge e := by
      funext t
      rcases unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [Bouquet.petal_zero, edge_zero]; exact congrArg Space.vtx (Subsingleton.elim _ _)
      · rw [Bouquet.petal_one, edge_one]; exact congrArg Space.vtx (Subsingleton.elim _ _)
      · rw [Bouquet.petal_of_mem_Ioo e h0 h1, edge_of_mem_Ioo e h0 h1]
    change Continuous (fun t : I ↦ match Bouquet.petal e t with
        | Bouquet.center => Space.vtx (Classical.arbitrary G.V)
        | Bouquet.pt e' r => Space.edgePt e' r)
    rw [hfun]
    exact continuous_edge e

end FinGraph

/-- **Finite multigraph representation:** every compact CW-complex `X : Type u` with covering
dimension at most `1` is homeomorphic to `G.Space` for some finite multigraph `G : FinGraph`. -/
theorem cw_compact_dimAtMostOne_exists_finGraph_homeomorph {X : Type u} [TopologicalSpace X]
    [hX : CWComplexSpace X] [CompactSpace X] [hDim : DimAtMostOneSpace X] :
    ∃ G : FinGraph, Nonempty (X ≃ₜ G.Space) := by
  classical
  have : T2Space X := hX.t2
  obtain ⟨hCW⟩ := hX.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  have hgt : ∀ m : ℕ, 1 < m → IsEmpty (hCW.cell m) := fun m hm ↦
    cw_coveringDimLe_isEmpty_cell_gt hDim.out hm
  have hfinAll : Finite (Σ n, hCW.cell n) :=
    Topology.CWComplex.finite_iff_finite_cells.mp cw_compact_finiteCells
  have hfin0 : Finite (hCW.cell 0) :=
    Finite.of_injective (fun v : hCW.cell 0 ↦ (⟨0, v⟩ : Σ n, hCW.cell n))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  have hfin1 : Finite (hCW.cell 1) :=
    Finite.of_injective (fun e : hCW.cell 1 ↦ (⟨1, e⟩ : Σ n, hCW.cell n))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
  let : Fintype (hCW.cell 0) := Fintype.ofFinite _
  let : Fintype (hCW.cell 1) := Fintype.ofFinite _
  let e0 : hCW.cell 0 ≃ Fin (Fintype.card (hCW.cell 0)) := Fintype.equivFin (hCW.cell 0)
  let e1 : hCW.cell 1 ≃ Fin (Fintype.card (hCW.cell 1)) := Fintype.equivFin (hCW.cell 1)
  let pt0 (v : hCW.cell 0) : X := hCW.map 0 v 0
  have hpt0_mem : ∀ v : hCW.cell 0, pt0 v ∈ cwOpenCell 0 v := fun v ↦
    ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hpt0_closed_eq : ∀ v : hCW.cell 0, cwClosedCell 0 v = {pt0 v} := fun v ↦ by
    ext x
    simp only [cwClosedCell, Topology.RelCWComplex.closedCell, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨w, _, rfl⟩; exact congrArg (hCW.map 0 v) (Subsingleton.elim w 0)
    · rintro rfl; exact ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hpt0_inj : Injective pt0 := fun v₁ v₂ h ↦ by
    by_contra hne
    have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ (⟨0, v₁⟩ : Σ n, hCW.cell n))
      (Set.mem_univ (⟨0, v₂⟩ : Σ n, hCW.cell n))
      (fun heq ↦ hne (eq_of_heq (Sigma.mk.inj heq).2))
    exact Set.disjoint_left.mp hdisj (hpt0_mem v₁) (h ▸ hpt0_mem v₂)
  have hbd_in_0 : ∀ (e : hCW.cell 1) (w : Fin 1 → ℝ), w ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 →
      ∃ v : hCW.cell 0, hCW.map 1 e w = pt0 v := fun e w hw ↦ by
    obtain ⟨J, hJ⟩ := Topology.CWComplex.mapsTo (C := (Set.univ : Set X)) 1 e
    have hm := hJ hw
    simp only [Set.mem_iUnion, exists_prop] at hm
    obtain ⟨m, hm1, v, _, hxv⟩ := hm
    have hm0 : m = 0 := by omega
    subst hm0
    have hxv' : hCW.map 1 e w ∈ cwClosedCell 0 v := hxv
    rw [hpt0_closed_eq v, mem_singleton_iff] at hxv'
    exact ⟨v, hxv'⟩
  have hneg1_sph : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]; simp
  have hpos1_sph : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]; simp
  choose src0 hsrc0 using fun e : hCW.cell 1 ↦ hbd_in_0 e (fun _ ↦ -1) hneg1_sph
  choose tgt0 htgt0 using fun e : hCW.cell 1 ↦ hbd_in_0 e (fun _ ↦ 1) hpos1_sph
  let G : FinGraph :=
    { V := Fin (Fintype.card (hCW.cell 0))
      E := Fin (Fintype.card (hCW.cell 1))
      src := fun i ↦ e0 (src0 (e1.symm i))
      tgt := fun i ↦ e0 (tgt0 (e1.symm i)) }
  let toBall (t : I) : Fin 1 → ℝ := fun _ ↦ 2 * t.val - 1
  have htoBall_cb : ∀ t : I, toBall t ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have htoBall_ball : ∀ r : Ioo (0 : ℝ) 1,
      toBall ⟨r.val, r.property.1.le, r.property.2.le⟩ ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := fun r ↦ by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro _; exact abs_lt.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  let Φ : G.Space → X
    | FinGraph.Space.vtx i => pt0 (e0.symm i)
    | FinGraph.Space.edgePt j r =>
      hCW.map 1 (e1.symm j) (toBall ⟨r.val, r.property.1.le, r.property.2.le⟩)
  have hΦ_edge : ∀ (j : G.E) (t : I), Φ (G.edge j t) = hCW.map 1 (e1.symm j) (toBall t) := by
    intro j t
    rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
    · rw [FinGraph.edge_zero]
      change pt0 (e0.symm (e0 (src0 (e1.symm j)))) =
        hCW.map 1 (e1.symm j) (fun _ ↦ 2 * (0 : ℝ) - 1)
      rw [e0.symm_apply_apply]
      have harg : (fun _ : Fin 1 ↦ 2 * (0 : ℝ) - 1) = (fun _ ↦ -1) := by ext _; ring
      rw [harg]
      exact (hsrc0 (e1.symm j)).symm
    · rw [FinGraph.edge_one]
      change pt0 (e0.symm (e0 (tgt0 (e1.symm j)))) = hCW.map 1 (e1.symm j) (fun _ ↦ 2 * (1 : ℝ) - 1)
      rw [e0.symm_apply_apply]
      have harg : (fun _ : Fin 1 ↦ 2 * (1 : ℝ) - 1) = (fun _ ↦ 1) := by ext _; norm_num
      rw [harg]
      exact (htgt0 (e1.symm j)).symm
    · rw [FinGraph.edge_of_mem_Ioo j h0 h1]
  have hΦ_cont : Continuous Φ := by
    rw [FinGraph.continuous_iff]
    intro j
    have hfun : Φ ∘ G.edge j = fun t : I ↦ hCW.map 1 (e1.symm j) (toBall t) :=
      funext (hΦ_edge j)
    rw [hfun]
    exact (hCW.continuousOn 1 (e1.symm j)).comp_continuous
      (continuous_pi fun _ ↦ (continuous_const.mul continuous_subtype_val).sub continuous_const)
      htoBall_cb
  have hΦ_inj : Injective Φ := by
    intro a b hab
    cases a with
    | vtx i₁ =>
      cases b with
      | vtx i₂ => exact congrArg FinGraph.Space.vtx (e0.symm.injective (hpt0_inj hab))
      | edgePt j₂ r₂ =>
        exfalso
        have hdisj := hCW.pairwiseDisjoint'
          (Set.mem_univ (⟨0, e0.symm i₁⟩ : Σ n, hCW.cell n))
          (Set.mem_univ (⟨1, e1.symm j₂⟩ : Σ n, hCW.cell n)) (by simp)
        have hmem1 : pt0 (e0.symm i₁) ∈ cwOpenCell 1 (e1.symm j₂) := by
          change Φ (FinGraph.Space.vtx i₁) ∈ cwOpenCell 1 (e1.symm j₂)
          rw [hab]
          exact ⟨toBall ⟨r₂.val, r₂.property.1.le, r₂.property.2.le⟩, htoBall_ball r₂, rfl⟩
        exact Set.disjoint_left.mp hdisj (hpt0_mem (e0.symm i₁)) hmem1
    | edgePt j₁ r₁ =>
      cases b with
      | vtx i₂ =>
        exfalso
        have hdisj := hCW.pairwiseDisjoint'
          (Set.mem_univ (⟨1, e1.symm j₁⟩ : Σ n, hCW.cell n))
          (Set.mem_univ (⟨0, e0.symm i₂⟩ : Σ n, hCW.cell n)) (by simp)
        have hmem0 : Φ (FinGraph.Space.edgePt j₁ r₁) ∈ cwOpenCell 0 (e0.symm i₂) := by
          rw [hab]; exact hpt0_mem (e0.symm i₂)
        exact Set.disjoint_left.mp hdisj
          ⟨toBall ⟨r₁.val, r₁.property.1.le, r₁.property.2.le⟩, htoBall_ball r₁, rfl⟩ hmem0
      | edgePt j₂ r₂ =>
        by_cases hj : j₁ = j₂
        · subst hj
          have h1 := (hCW.map 1 (e1.symm j₁)).injOn
            (hCW.source_eq 1 (e1.symm j₁) ▸ htoBall_ball r₁)
            (hCW.source_eq 1 (e1.symm j₁) ▸ htoBall_ball r₂) hab
          have hval : 2 * r₁.val - 1 = 2 * r₂.val - 1 := congrFun h1 0
          exact congrArg (FinGraph.Space.edgePt j₁) (Subtype.ext (by linarith))
        · exfalso
          have hne : (⟨1, e1.symm j₁⟩ : Σ n, hCW.cell n) ≠ ⟨1, e1.symm j₂⟩ := fun h ↦
            hj (e1.symm.injective (eq_of_heq (Sigma.mk.inj h).2))
          have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ _) (Set.mem_univ _) hne
          have hmem2 : Φ (FinGraph.Space.edgePt j₁ r₁) ∈ cwOpenCell 1 (e1.symm j₂) := by
            rw [hab]
            exact ⟨toBall ⟨r₂.val, r₂.property.1.le, r₂.property.2.le⟩, htoBall_ball r₂, rfl⟩
          exact Set.disjoint_left.mp hdisj
            ⟨toBall ⟨r₁.val, r₁.property.1.le, r₁.property.2.le⟩, htoBall_ball r₁, rfl⟩ hmem2
  have hΦ_surj : Surjective Φ := fun x ↦ by
    have hx : x ∈ ⋃ (n : ℕ) (c : hCW.cell n), cwOpenCell n c := by
      have hEq : (⋃ (n : ℕ) (c : hCW.cell n), cwOpenCell n c) = Set.univ :=
        Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
      rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, c, w, hw, rfl⟩ := hx
    match n with
    | 0 =>
      refine ⟨FinGraph.Space.vtx (e0 c), ?_⟩
      change pt0 (e0.symm (e0 c)) = hCW.map 0 c w
      rw [e0.symm_apply_apply]
      exact congrArg (hCW.map 0 c) (Subsingleton.elim 0 w)
    | 1 =>
      have hw0 : |w 0| < 1 := by
        have := Metric.mem_ball.mp hw
        rw [dist_zero_right] at this
        exact lt_of_le_of_lt (norm_le_pi_norm w 0) this
      rcases abs_lt.mp hw0 with ⟨h1, h2⟩
      let r : Ioo (0 : ℝ) 1 := ⟨(w 0 + 1) / 2, by linarith, by linarith⟩
      refine ⟨FinGraph.Space.edgePt (e1 c) r, ?_⟩
      change hCW.map 1 (e1.symm (e1 c)) (toBall ⟨r.val, r.property.1.le, r.property.2.le⟩) =
        hCW.map 1 c w
      rw [e1.symm_apply_apply]
      congr 1; ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp [toBall, r]; ring
    | m + 2 => exact (hgt (m + 2) (by omega)).elim c
  let eEquiv : G.Space ≃ X := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let hHomeo : G.Space ≃ₜ X := hΦ_cont.homeoOfEquivCompactToT2 (f := eEquiv)
  exact ⟨G, ⟨hHomeo.symm⟩⟩

/-! ### Part 3: Finitely many homeomorphism orbits -/

section FinitelyManyOrbits

private def stretchVal (r t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * r * t else r + 2 * (1 - r) * (t - 1 / 2)

private def stretchInvVal (r s : ℝ) : ℝ :=
  if s ≤ r then s / (2 * r) else 1 / 2 + (s - r) / (2 * (1 - r))

/-- Piecewise-linear homeomorphism of `I` fixing `0` and `1` and sending `1/2 ↦ r` (`0 < r < 1`).
-/
private def unitIntervalStretch (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : I ≃ₜ I where
  toFun t := ⟨stretchVal r t.val, by
    unfold stretchVal; split_ifs
    · nlinarith [t.property.1]
    · nlinarith [t.property.2], by
    unfold stretchVal; split_ifs
    · nlinarith [t.property.1]
    · nlinarith [t.property.2]⟩
  invFun s := ⟨stretchInvVal r s.val, by
    unfold stretchInvVal; split_ifs
    · exact div_nonneg s.property.1 (by linarith)
    · have : 0 ≤ (s.val - r) / (2 * (1 - r)) := div_nonneg (by linarith) (by linarith)
      linarith, by
    unfold stretchInvVal; split_ifs
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · have : (s.val - r) / (2 * (1 - r)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [s.property.2])
      linarith⟩
  left_inv t := by
    apply Subtype.ext
    change stretchInvVal r (stretchVal r t.val) = t.val
    unfold stretchVal stretchInvVal
    by_cases ht : t.val ≤ 1 / 2
    · simp only [ht, ↓reduceIte]
      have hle : 2 * r * t.val ≤ r := by nlinarith
      simp only [hle, ↓reduceIte]; field_simp
    · simp only [ht, ↓reduceIte]
      have hgt : ¬(r + 2 * (1 - r) * (t.val - 1 / 2) ≤ r) := by nlinarith
      simp only [hgt, ↓reduceIte]; field_simp; ring
  right_inv s := by
    apply Subtype.ext
    change stretchVal r (stretchInvVal r s.val) = s.val
    unfold stretchVal stretchInvVal
    by_cases hs : s.val ≤ r
    · simp only [hs, ↓reduceIte]
      have hle : s.val / (2 * r) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
      simp only [hle, ↓reduceIte]; field_simp
    · simp only [hs, ↓reduceIte]
      have hgt : ¬(1 / 2 + (s.val - r) / (2 * (1 - r)) ≤ 1 / 2) := by
        have : 0 < (s.val - r) / (2 * (1 - r)) := div_pos (by linarith) (by linarith)
        linarith
      simp only [hgt, ↓reduceIte]; field_simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold stretchVal
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      fun t ht ↦ by rw [ht]; ring
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold stretchInvVal
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      fun s hs ↦ by have hrne : r ≠ 0 := hr0.ne'; rw [hs]; field_simp; ring

/-- Autohomeomorphism of `G.Space` supported on a single open edge `e₀`, reparametrizing it by an
endpoint-fixing homeomorphism `φ : I ≃ₜ I`. -/
def FinGraph.edgeHomeo (G : FinGraph) (e₀ : G.E) (φ : I ≃ₜ I) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    G.Space ≃ₜ G.Space := by
  have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
  have h1' : φ.symm 1 = 1 := φ.symm_apply_eq.mpr h1.symm
  have hIoo : ∀ r : Ioo (0 : ℝ) 1,
      0 < (φ ⟨r.val, r.property.1.le, r.property.2.le⟩).val ∧
      (φ ⟨r.val, r.property.1.le, r.property.2.le⟩).val < 1 := fun r ↦ by
    let t : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
    have hne0 : φ t ≠ 0 := fun h ↦
      r.property.1.ne' (congrArg Subtype.val (φ.injective (h.trans h0.symm)))
    have hne1 : φ t ≠ 1 := fun h ↦
      r.property.2.ne (congrArg Subtype.val (φ.injective (h.trans h1.symm)))
    exact ⟨lt_of_le_of_ne (φ t).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h)),
      lt_of_le_of_ne (φ t).property.2 (fun h ↦ hne1 (Subtype.ext h))⟩
  have hIoo' : ∀ r : Ioo (0 : ℝ) 1,
      0 < (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩).val ∧
      (φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩).val < 1 := fun r ↦ by
    let t : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
    have hne0 : φ.symm t ≠ 0 := fun h ↦
      r.property.1.ne' (congrArg Subtype.val (φ.symm.injective (h.trans h0'.symm)))
    have hne1 : φ.symm t ≠ 1 := fun h ↦
      r.property.2.ne (congrArg Subtype.val (φ.symm.injective (h.trans h1'.symm)))
    exact ⟨lt_of_le_of_ne (φ.symm t).property.1 (Ne.symm fun h ↦ hne0 (Subtype.ext h)),
      lt_of_le_of_ne (φ.symm t).property.2 (fun h ↦ hne1 (Subtype.ext h))⟩
  let toF : G.Space → G.Space
    | FinGraph.Space.vtx v => FinGraph.Space.vtx v
    | FinGraph.Space.edgePt e r =>
      if e = e₀ then FinGraph.Space.edgePt e ⟨(φ ⟨r.val, r.property.1.le, r.property.2.le⟩).val,
        (hIoo r).1, (hIoo r).2⟩
      else FinGraph.Space.edgePt e r
  let invF : G.Space → G.Space
    | FinGraph.Space.vtx v => FinGraph.Space.vtx v
    | FinGraph.Space.edgePt e r =>
      if e = e₀ then
        FinGraph.Space.edgePt e ⟨(φ.symm ⟨r.val, r.property.1.le, r.property.2.le⟩).val,
          (hIoo' r).1, (hIoo' r).2⟩
      else FinGraph.Space.edgePt e r
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        cases x with
        | vtx v => rfl
        | edgePt e r =>
          dsimp only [toF]
          by_cases he : e = e₀
          · subst he
            rw [ite_eq_left rfl]
            dsimp only [invF]; rw [ite_eq_left rfl]
            apply congrArg (FinGraph.Space.edgePt e)
            apply Subtype.ext
            let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
            have hη : (⟨(φ rI).val, (hIoo r).1.le, (hIoo r).2.le⟩ : I) = φ rI := Subtype.ext rfl
            change (φ.symm ⟨(φ rI).val, (hIoo r).1.le, (hIoo r).2.le⟩).val = r.val
            rw [hη, φ.symm_apply_apply]
          · rw [ite_eq_right he]; dsimp only [invF]; rw [ite_eq_right he]
      right_inv := fun x ↦ by
        cases x with
        | vtx v => rfl
        | edgePt e r =>
          dsimp only [invF]
          by_cases he : e = e₀
          · subst he
            rw [ite_eq_left rfl]
            dsimp only [toF]; rw [ite_eq_left rfl]
            apply congrArg (FinGraph.Space.edgePt e)
            apply Subtype.ext
            let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
            have hη : (⟨(φ.symm rI).val, (hIoo' r).1.le, (hIoo' r).2.le⟩ : I) = φ.symm rI :=
              Subtype.ext rfl
            change (φ ⟨(φ.symm rI).val, (hIoo' r).1.le, (hIoo' r).2.le⟩).val = r.val
            rw [hη, φ.apply_symm_apply]
          · rw [ite_eq_right he]; dsimp only [toF]; rw [ite_eq_right he]
      continuous_toFun := by
        rw [FinGraph.continuous_iff]
        intro e
        by_cases he : e = e₀
        · subst he
          have hfun : toF ∘ G.edge e = fun t : I ↦ G.edge e (φ t) := by
            funext t
            rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨hpos, hlt1⟩
            · simp [toF, h0]
            · simp [toF, h1]
            · dsimp only [Function.comp_apply]
              rw [FinGraph.edge_of_mem_Ioo e hpos hlt1]
              dsimp only [toF]; rw [ite_eq_left rfl]
              have hφ := hIoo ⟨t.val, hpos, hlt1⟩
              exact (FinGraph.edge_of_mem_Ioo e hφ.1 hφ.2).symm
          rw [hfun]; exact (FinGraph.continuous_edge e).comp φ.continuous
        · have hfun : toF ∘ G.edge e = G.edge e := by
            funext t
            rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨hpos, hlt1⟩
            · simp [toF]
            · simp [toF]
            · dsimp only [Function.comp_apply]
              rw [FinGraph.edge_of_mem_Ioo e hpos hlt1]
              simp [toF, he]
          rw [hfun]; exact FinGraph.continuous_edge e
      continuous_invFun := by
        rw [FinGraph.continuous_iff]
        intro e
        by_cases he : e = e₀
        · subst he
          have hfun : invF ∘ G.edge e = fun t : I ↦ G.edge e (φ.symm t) := by
            funext t
            rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨hpos, hlt1⟩
            · simp [invF, h0']
            · simp [invF, h1']
            · dsimp only [Function.comp_apply]
              rw [FinGraph.edge_of_mem_Ioo e hpos hlt1]
              dsimp only [invF]; rw [ite_eq_left rfl]
              have hφ := hIoo' ⟨t.val, hpos, hlt1⟩
              exact (FinGraph.edge_of_mem_Ioo e hφ.1 hφ.2).symm
          rw [hfun]; exact (FinGraph.continuous_edge e).comp φ.symm.continuous
        · have hfun : invF ∘ G.edge e = G.edge e := by
            funext t
            rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨hpos, hlt1⟩
            · simp [invF]
            · simp [invF]
            · dsimp only [Function.comp_apply]
              rw [FinGraph.edge_of_mem_Ioo e hpos hlt1]
              simp [invF, he]
          rw [hfun]; exact FinGraph.continuous_edge e }

/-- Every finite multigraph realization has finitely many homeomorphism orbits. -/
theorem FinGraph.finitelyManyOrbitsSpace (G : FinGraph) : FinitelyManyOrbitsSpace G.Space := by
  let S : Set G.Space :=
    (range FinGraph.Space.vtx) ∪
    (range fun e : G.E ↦ FinGraph.Space.edgePt e ⟨1 / 2, by norm_num, by norm_num⟩)
  refine finitelyManyOrbitsSpace_iff_exists_finite_set.mpr
    ⟨S, (finite_range _).union (finite_range _), fun x ↦ ?_⟩
  cases x with
  | vtx v => exact ⟨FinGraph.Space.vtx v, Or.inl ⟨v, rfl⟩, ⟨Homeomorph.refl _, rfl⟩⟩
  | edgePt e r =>
    let φ := unitIntervalStretch r.val r.property.1 r.property.2
    have h0 : φ 0 = 0 := Subtype.ext (by simp [φ, unitIntervalStretch, stretchVal])
    have h1 : φ 1 = 1 := Subtype.ext (by
      change stretchVal r.val 1 = 1
      unfold stretchVal
      rw [ite_eq_right (by norm_num)]
      ring)
    refine ⟨FinGraph.Space.edgePt e ⟨1 / 2, by norm_num, by norm_num⟩, Or.inr ⟨e, rfl⟩,
      ⟨G.edgeHomeo e φ h0 h1, ?_⟩⟩
    change (if e = e then FinGraph.Space.edgePt e _ else _) = FinGraph.Space.edgePt e r
    rw [ite_eq_left rfl]
    apply congrArg (FinGraph.Space.edgePt e)
    apply Subtype.ext
    change stretchVal r.val (1 / 2) = r.val
    simp [stretchVal]; ring

/-- **Theorem 1:** Every compact CW-complex of covering dimension at most `1` has finitely many
homeomorphism orbits. -/
theorem cw_compact_dimAtMostOne_finitelyManyOrbits {X : Type u} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X] :
    FinitelyManyOrbitsSpace X := by
  obtain ⟨G, ⟨e⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  exact (Homeomorph.finitelyManyOrbitsSpace_iff e).mpr G.finitelyManyOrbitsSpace

end FinitelyManyOrbits

/-! ### Part 4: Edge contraction, bouquet homotopy equivalence, and corollaries -/

section BouquetHomotopyEquiv

/-- Collapse a non-loop edge `e₀` of `G` (identifying `tgt e₀` with `src e₀` and deleting `e₀`). -/
abbrev FinGraph.contractEdge (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) : FinGraph where
  V := {v : G.V // v ≠ G.tgt e₀}
  E := {e : G.E // e ≠ e₀}
  src e :=
    if h : G.src e.val = G.tgt e₀ then ⟨G.src e₀, hne⟩ else ⟨G.src e.val, h⟩
  tgt e :=
    if h : G.tgt e.val = G.tgt e₀ then ⟨G.src e₀, hne⟩ else ⟨G.tgt e.val, h⟩

/-- Vertex quotient map `G.V → (G.contractEdge e₀ hne).V` sending `tgt e₀ ↦ src e₀`. -/
def FinGraph.contractVertex (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) (v : G.V) :
    (G.contractEdge e₀ hne).V :=
  if h : v = G.tgt e₀ then ⟨G.src e₀, hne⟩ else ⟨v, h⟩

/-- Linear clamp of `[1/3, 2/3]` onto `[0, 1]`: constant `0` on `[0, 1/3]`, linear on `[1/3, 2/3]`,
constant `1` on `[2/3, 1]`. -/
def clampThird (t : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t.val - 1)

lemma continuous_clampThird : Continuous clampThird :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

lemma clampThird_of_le {t : I} (ht : t.val ≤ 1 / 3) : clampThird t = 0 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t.val - 1) : ℝ) = 0
  rw [Set.projIcc_of_le_left zero_le_one (by linarith)]

lemma clampThird_of_ge {t : I} (ht : 2 / 3 ≤ t.val) : clampThird t = 1 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t.val - 1) : ℝ) = 1
  rw [Set.projIcc_of_right_le zero_le_one (by linarith)]

/-- Three-piece deformation along edge `e` used in the edge-contraction homotopy equivalence. -/
def FinGraph.deformEdge (G : FinGraph) (e₀ e : G.E) (s t : I) : G.Space :=
  if t.val ≤ 1 / 3 then
    if G.src e = G.tgt e₀ then
      G.edge e₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (s.val + (1 - s.val) * (3 * t.val)))
    else FinGraph.Space.vtx (G.src e)
  else if t.val ≤ 2 / 3 then
    G.edge e (clampThird t)
  else
    if G.tgt e = G.tgt e₀ then
      G.edge e₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (s.val + (1 - s.val) * (3 * (1 - t.val))))
    else FinGraph.Space.vtx (G.tgt e)

private lemma projIcc_zero_one_one : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
  Subtype.ext (congrArg Subtype.val (Set.projIcc_right zero_le_one))

lemma FinGraph.continuous_deformEdge (G : FinGraph) (e₀ e : G.E) :
    Continuous (fun p : I × I ↦ G.deformEdge e₀ e p.1 p.2) := by
  unfold FinGraph.deformEdge
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
    fun p hp ↦ ?_
  · split_ifs
    · exact (FinGraph.continuous_edge e₀).comp (continuous_projIcc.comp (by fun_prop))
    · exact continuous_const
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
      fun p hp ↦ ?_
    · exact (FinGraph.continuous_edge e).comp (continuous_clampThird.comp continuous_snd)
    · split_ifs
      · exact (FinGraph.continuous_edge e₀).comp (continuous_projIcc.comp (by fun_prop))
      · exact continuous_const
    · have hc : clampThird p.2 = 1 := clampThird_of_ge (by linarith)
      rw [hc, FinGraph.edge_one]
      split_ifs with ht
      · have h1 : p.1.val + (1 - p.1.val) * (3 * (1 - p.2.val)) = 1 := by rw [hp]; ring
        rw [h1, projIcc_zero_one_one, FinGraph.edge_one, ht]
      · rfl
  · have hle2 : p.2.val ≤ 2 / 3 := by linarith
    rw [ite_eq_left hle2]
    have hc : clampThird p.2 = 0 := clampThird_of_le (by linarith)
    rw [hc, FinGraph.edge_zero]
    split_ifs with hs
    · have h1 : p.1.val + (1 - p.1.val) * (3 * p.2.val) = 1 := by rw [hp]; ring
      rw [h1, projIcc_zero_one_one, FinGraph.edge_one, hs]
    · rfl

lemma FinGraph.deformEdge_zero_t (G : FinGraph) (e₀ e : G.E) (s : I) :
    G.deformEdge e₀ e s 0 =
      if G.src e = G.tgt e₀ then G.edge e₀ s else FinGraph.Space.vtx (G.src e) := by
  have hle : ((0 : I) : ℝ) ≤ 1 / 3 := by norm_num
  dsimp only [FinGraph.deformEdge]
  rw [ite_eq_left hle]
  simp only [Set.Icc.coe_zero, mul_zero, add_zero]
  split_ifs
  · rw [Set.projIcc_of_mem zero_le_one s.property]
  · rfl

lemma FinGraph.deformEdge_one_t (G : FinGraph) (e₀ e : G.E) (s : I) :
    G.deformEdge e₀ e s 1 =
      if G.tgt e = G.tgt e₀ then G.edge e₀ s else FinGraph.Space.vtx (G.tgt e) := by
  have h1 : ¬(((1 : I) : ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬(((1 : I) : ℝ) ≤ 2 / 3) := by norm_num
  dsimp only [FinGraph.deformEdge]
  rw [ite_eq_right h1, ite_eq_right h2]
  simp only [Set.Icc.coe_one, sub_self, mul_zero, add_zero]
  split_ifs
  · rw [Set.projIcc_of_mem zero_le_one s.property]
  · rfl

lemma FinGraph.deformEdge_one_s (G : FinGraph) (e₀ e : G.E) (t : I) :
    G.deformEdge e₀ e 1 t = G.edge e (clampThird t) := by
  dsimp only [FinGraph.deformEdge]
  by_cases h1 : t.val ≤ 1 / 3
  · rw [ite_eq_left h1, clampThird_of_le h1, FinGraph.edge_zero]
    split_ifs with hs
    · have hval : ((1 : I) : ℝ) + (1 - (1 : I)) * (3 * t.val) = 1 := by simp
      rw [hval, projIcc_zero_one_one, FinGraph.edge_one, hs]
    · rfl
  · rw [ite_eq_right h1]
    by_cases h2 : t.val ≤ 2 / 3
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, clampThird_of_ge (not_le.mp h2).le, FinGraph.edge_one]
      split_ifs with ht
      · have hval : ((1 : I) : ℝ) + (1 - (1 : I)) * (3 * (1 - t.val)) = 1 := by simp
        rw [hval, projIcc_zero_one_one, FinGraph.edge_one, ht]
      · rfl

/-- Linear interpolation from `clampThird` (at `s = 0`) to `id` (at `s = 1`), fixing `0` and `1`.
-/
def linClamp (s t : I) : I :=
  ⟨(1 - s.val) * (clampThird t).val + s.val * t.val,
    ⟨by nlinarith [s.property.1, s.property.2, (clampThird t).property.1, t.property.1],
     by nlinarith [s.property.1, s.property.2, (clampThird t).property.2, t.property.2]⟩⟩

lemma continuous_linClamp : Continuous (fun p : I × I ↦ linClamp p.1 p.2) :=
  Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_clampThird.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))) _

lemma linClamp_zero_t (s : I) : linClamp s 0 = 0 := by
  ext; simp [linClamp, clampThird_of_le (show ((0 : I) : ℝ) ≤ 1 / 3 by norm_num)]

lemma linClamp_one_t (s : I) : linClamp s 1 = 1 := by
  ext; simp [linClamp, clampThird_of_ge (show (2 / 3 : ℝ) ≤ (1 : I) by norm_num)]

/-- Forward quotient map `G.Space → (G.contractEdge e₀ hne).Space` collapsing `e₀`. -/
def FinGraph.contractEdgeToFun (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) :
    G.Space → (G.contractEdge e₀ hne).Space
  | FinGraph.Space.vtx v => FinGraph.Space.vtx (G.contractVertex e₀ hne v)
  | FinGraph.Space.edgePt e r =>
    if h : e = e₀ then FinGraph.Space.vtx ⟨G.src e₀, hne⟩
    else FinGraph.Space.edgePt ⟨e, h⟩ r

lemma FinGraph.contractEdgeToFun_edge_self (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀)
    (t : I) : G.contractEdgeToFun e₀ hne (G.edge e₀ t) =
      FinGraph.Space.vtx (G := G.contractEdge e₀ hne) ⟨G.src e₀, hne⟩ := by
  rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
  · rw [FinGraph.edge_zero]
    change FinGraph.Space.vtx (G.contractVertex e₀ hne (G.src e₀)) = _
    dsimp only [FinGraph.contractVertex]; rw [dite_eq_right hne]
  · rw [FinGraph.edge_one]
    change FinGraph.Space.vtx (G.contractVertex e₀ hne (G.tgt e₀)) = _
    dsimp only [FinGraph.contractVertex]; rw [dite_eq_left rfl]
  · rw [FinGraph.edge_of_mem_Ioo e₀ h0 h1]; simp [FinGraph.contractEdgeToFun]

lemma FinGraph.contractEdgeToFun_edge_ne (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀)
    {e : G.E} (he : e ≠ e₀) (t : I) :
    G.contractEdgeToFun e₀ hne (G.edge e t) = (G.contractEdge e₀ hne).edge ⟨e, he⟩ t := by
  rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
  · rw [FinGraph.edge_zero, FinGraph.edge_zero]; rfl
  · rw [FinGraph.edge_one, FinGraph.edge_one]; rfl
  · rw [FinGraph.edge_of_mem_Ioo (G := G) e h0 h1,
      FinGraph.edge_of_mem_Ioo (G := G.contractEdge e₀ hne) ⟨e, he⟩ h0 h1]
    simp [FinGraph.contractEdgeToFun, he]

lemma FinGraph.continuous_contractEdgeToFun (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) :
    Continuous (G.contractEdgeToFun e₀ hne) := by
  rw [FinGraph.continuous_iff]
  intro e
  by_cases he : e = e₀
  · subst he
    have hfun : G.contractEdgeToFun e hne ∘ G.edge e =
        fun _ ↦ FinGraph.Space.vtx (G := G.contractEdge e hne) ⟨G.src e, hne⟩ :=
      funext (G.contractEdgeToFun_edge_self e hne)
    rw [hfun]; exact continuous_const
  · have hfun : G.contractEdgeToFun e₀ hne ∘ G.edge e = (G.contractEdge e₀ hne).edge ⟨e, he⟩ :=
      funext (G.contractEdgeToFun_edge_ne e₀ hne he)
    rw [hfun]; exact FinGraph.continuous_edge (G := G.contractEdge e₀ hne) ⟨e, he⟩

/-- Backward map `(G.contractEdge e₀ hne).Space → G.Space` stretching edges incident to `tgt e₀`
along `e₀`. -/
def FinGraph.contractEdgeInvFun (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) :
    (G.contractEdge e₀ hne).Space → G.Space
  | FinGraph.Space.vtx v' => FinGraph.Space.vtx v'.val
  | FinGraph.Space.edgePt e' r => G.deformEdge e₀ e'.val 0 ⟨r.val, r.property.1.le, r.property.2.le⟩

lemma FinGraph.continuous_contractEdgeInvFun (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) :
    Continuous (G.contractEdgeInvFun e₀ hne) := by
  rw [FinGraph.continuous_iff]
  intro e'
  have hfun : G.contractEdgeInvFun e₀ hne ∘ (G.contractEdge e₀ hne).edge e' =
      fun t : I ↦ G.deformEdge e₀ e'.val 0 t := by
    funext t
    rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
    · dsimp only [Function.comp_apply]
      rw [FinGraph.edge_zero, G.deformEdge_zero_t]
      change FinGraph.Space.vtx ((G.contractEdge e₀ hne).src e').val = _
      dsimp only [FinGraph.contractEdge]
      split_ifs <;> simp
    · dsimp only [Function.comp_apply]
      rw [FinGraph.edge_one, G.deformEdge_one_t]
      change FinGraph.Space.vtx ((G.contractEdge e₀ hne).tgt e').val = _
      dsimp only [FinGraph.contractEdge]
      split_ifs <;> simp
    · dsimp only [Function.comp_apply]
      rw [FinGraph.edge_of_mem_Ioo e' h0 h1]; rfl
  rw [hfun]
  exact (G.continuous_deformEdge e₀ e'.val).comp (continuous_const.prodMk continuous_id)

/-- Collapsing a non-loop edge `e₀` of `G` induces a homotopy equivalence
`G.Space ≃ₕ (G.contractEdge e₀ hne).Space`. -/
def FinGraph.contractEdgeHomotopyEquiv (G : FinGraph) (e₀ : G.E) (hne : G.src e₀ ≠ G.tgt e₀) :
    ContinuousMap.HomotopyEquiv G.Space (G.contractEdge e₀ hne).Space := by
  let G' : FinGraph := G.contractEdge e₀ hne
  let fFun := G.contractEdgeToFun e₀ hne
  let gFun := G.contractEdgeInvFun e₀ hne
  let HrightFun : I × G'.Space → G'.Space := fun p ↦
    match p.2 with
    | FinGraph.Space.vtx v' => FinGraph.Space.vtx v'
    | FinGraph.Space.edgePt e' r =>
      G'.edge e' (linClamp p.1 ⟨r.val, r.property.1.le, r.property.2.le⟩)
  have hHright_cont : Continuous HrightFun :=
    FinGraph.continuous_prod HrightFun (fun _ ↦ continuous_const) fun e' ↦ by
      have hfun : (fun p : I × I ↦ HrightFun (p.1, G'.edge e' p.2)) =
          fun p ↦ G'.edge e' (linClamp p.1 p.2) := by
        funext ⟨s, t⟩
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · simp [HrightFun, linClamp_zero_t]
        · simp [HrightFun, linClamp_one_t]
        · rw [FinGraph.edge_of_mem_Ioo e' h0 h1]
      rw [hfun]; exact (FinGraph.continuous_edge e').comp continuous_linClamp
  have hfg_eq : ∀ y : G'.Space, fFun (gFun y) = HrightFun (0, y) := fun y ↦ by
    cases y with
    | vtx v' =>
      change FinGraph.Space.vtx (G.contractVertex e₀ hne v'.val) = FinGraph.Space.vtx v'
      simp [FinGraph.contractVertex, v'.property]
    | edgePt e' r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hlin0 : linClamp 0 rI = clampThird rI := by ext; simp [linClamp]
      change fFun (G.deformEdge e₀ e'.val 0 rI) = G'.edge e' (linClamp 0 rI)
      rw [hlin0]
      dsimp only [FinGraph.deformEdge]
      by_cases h1 : rI.val ≤ 1 / 3
      · rw [ite_eq_left h1, clampThird_of_le h1, FinGraph.edge_zero]
        split_ifs with hs
        · dsimp only [fFun]; rw [G.contractEdgeToFun_edge_self e₀ hne]
          simp [G', FinGraph.contractEdge, hs]
        · change FinGraph.Space.vtx (G.contractVertex e₀ hne (G.src e'.val)) =
            FinGraph.Space.vtx (G'.src e')
          simp [FinGraph.contractVertex, G', FinGraph.contractEdge, hs]
      · rw [ite_eq_right h1]
        by_cases h2 : rI.val ≤ 2 / 3
        · rw [ite_eq_left h2]; dsimp only [fFun]
          rw [G.contractEdgeToFun_edge_ne e₀ hne e'.property]
        · rw [ite_eq_right h2, clampThird_of_ge (not_le.mp h2).le, FinGraph.edge_one]
          split_ifs with ht
          · dsimp only [fFun]; rw [G.contractEdgeToFun_edge_self e₀ hne]
            simp [G', FinGraph.contractEdge, ht]
          · change FinGraph.Space.vtx (G.contractVertex e₀ hne (G.tgt e'.val)) =
              FinGraph.Space.vtx (G'.tgt e')
            simp [FinGraph.contractVertex, G', FinGraph.contractEdge, ht]
  let Hleft1Fun : I × G.Space → G.Space := fun p ↦
    match p.2 with
    | FinGraph.Space.vtx v => if v = G.tgt e₀ then G.edge e₀ p.1 else FinGraph.Space.vtx v
    | FinGraph.Space.edgePt e r =>
      if e = e₀ then
        G.edge e₀ ⟨p.1.val * r.val, mul_nonneg p.1.property.1 r.property.1.le,
          mul_le_one_of_nonneg p.1.property.2 r.property.1.le r.property.2.le⟩
      else G.deformEdge e₀ e p.1 ⟨r.val, r.property.1.le, r.property.2.le⟩
  have hHleft1_cont : Continuous Hleft1Fun :=
    FinGraph.continuous_prod Hleft1Fun
      (fun v ↦ by
        dsimp only [Hleft1Fun]
        split_ifs
        · exact FinGraph.continuous_edge e₀
        · exact continuous_const)
      fun e ↦ by
        have hfun : (fun p : I × I ↦ Hleft1Fun (p.1, G.edge e p.2)) =
            fun p ↦ if e = e₀ then
              G.edge e₀ ⟨p.1.val * p.2.val, mul_nonneg p.1.property.1 p.2.property.1,
                mul_le_one_of_nonneg p.1.property.2 p.2.property.1 p.2.property.2⟩
            else G.deformEdge e₀ e p.1 p.2 := by
          funext ⟨s, t⟩
          rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
          · rw [FinGraph.edge_zero]; dsimp only [Hleft1Fun]
            by_cases he : e = e₀
            · subst he; simp [hne]
            · rw [ite_eq_right he, G.deformEdge_zero_t]
          · rw [FinGraph.edge_one]; dsimp only [Hleft1Fun]
            by_cases he : e = e₀
            · subst he; simp
            · rw [ite_eq_right he, G.deformEdge_one_t]
          · rw [FinGraph.edge_of_mem_Ioo e h0 h1]
        rw [hfun]
        split_ifs
        · exact (FinGraph.continuous_edge e₀).comp
            (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp continuous_snd)) _)
        · exact G.continuous_deformEdge e₀ e
  let Hleft2Fun : I × G.Space → G.Space := fun p ↦
    match p.2 with
    | FinGraph.Space.vtx v => FinGraph.Space.vtx v
    | FinGraph.Space.edgePt e r =>
      if e = e₀ then FinGraph.Space.edgePt e r
      else G.edge e (linClamp p.1 ⟨r.val, r.property.1.le, r.property.2.le⟩)
  have hHleft2_cont : Continuous Hleft2Fun :=
    FinGraph.continuous_prod Hleft2Fun (fun _ ↦ continuous_const) fun e ↦ by
      have hfun : (fun p : I × I ↦ Hleft2Fun (p.1, G.edge e p.2)) =
          fun p ↦ if e = e₀ then G.edge e p.2 else G.edge e (linClamp p.1 p.2) := by
        funext ⟨s, t⟩
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · simp [Hleft2Fun, linClamp_zero_t]
        · simp [Hleft2Fun, linClamp_one_t]
        · rw [FinGraph.edge_of_mem_Ioo e h0 h1]
      rw [hfun]
      split_ifs
      · exact (FinGraph.continuous_edge e).comp continuous_snd
      · exact (FinGraph.continuous_edge e).comp continuous_linClamp
  let midMap : C(G.Space, G.Space) :=
    ⟨fun x ↦ Hleft1Fun (1, x), hHleft1_cont.comp (continuous_const.prodMk continuous_id)⟩
  let H1 : (⟨gFun, G.continuous_contractEdgeInvFun e₀ hne⟩ : C(G'.Space, G.Space)).comp
      ⟨fFun, G.continuous_contractEdgeToFun e₀ hne⟩ |>.Homotopy midMap :=
    { toContinuousMap := ⟨Hleft1Fun, hHleft1_cont⟩
      map_zero_left := fun x ↦ by
        cases x with
        | vtx v =>
          change (if v = G.tgt e₀ then G.edge e₀ 0 else FinGraph.Space.vtx v) =
            FinGraph.Space.vtx (G.contractVertex e₀ hne v).val
          dsimp only [FinGraph.contractVertex]
          split_ifs <;> simp
        | edgePt e r =>
          dsimp only [Hleft1Fun, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          by_cases he : e = e₀
          · subst he; simp [fFun, gFun, FinGraph.contractEdgeToFun, FinGraph.contractEdgeInvFun]
          · simp [fFun, gFun, FinGraph.contractEdgeToFun, FinGraph.contractEdgeInvFun, he]
      map_one_left := fun _ ↦ rfl }
  let H2 : midMap.Homotopy (ContinuousMap.id G.Space) :=
    { toContinuousMap := ⟨Hleft2Fun, hHleft2_cont⟩
      map_zero_left := fun x ↦ by
        cases x with
        | vtx v =>
          change FinGraph.Space.vtx v =
            if v = G.tgt e₀ then G.edge e₀ 1 else FinGraph.Space.vtx v
          split_ifs with hv
          · subst hv; simp
          · rfl
        | edgePt e r =>
          let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
          have hlin0 : linClamp 0 rI = clampThird rI := by ext; simp [linClamp]
          change (if e = e₀ then FinGraph.Space.edgePt e r else G.edge e (linClamp 0 rI)) =
            (if e = e₀ then G.edge e₀ ⟨((1 : I) : ℝ) * r.val, _⟩ else G.deformEdge e₀ e 1 rI)
          split_ifs with he
          · subst he
            have h1 : (⟨((1 : I) : ℝ) * r.val, mul_nonneg (1 : I).property.1 r.property.1.le,
                mul_le_one_of_nonneg (1 : I).property.2 r.property.1.le
                  r.property.2.le⟩ : I) = rI := by
              ext; simp [rI]
            rw [h1, FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2]
          · rw [hlin0, G.deformEdge_one_s]
      map_one_left := fun x ↦ by
        cases x with
        | vtx v => rfl
        | edgePt e r =>
          let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
          have hlin1 : linClamp 1 rI = rI := by ext; simp [linClamp]
          change (if e = e₀ then FinGraph.Space.edgePt e r else G.edge e (linClamp 1 rI)) =
            FinGraph.Space.edgePt e r
          split_ifs
          · rfl
          · rw [hlin1, FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2] }
  exact
    { toFun := ⟨fFun, G.continuous_contractEdgeToFun e₀ hne⟩
      invFun := ⟨gFun, G.continuous_contractEdgeInvFun e₀ hne⟩
      left_inv := ⟨H1.trans H2⟩
      right_inv := ⟨{
        toContinuousMap := ⟨HrightFun, hHright_cont⟩
        map_zero_left := fun y ↦ (hfg_eq y).symm
        map_one_left := fun y ↦ by
          cases y with
          | vtx v' => rfl
          | edgePt e' r =>
            let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
            have hlin1 : linClamp 1 rI = rI := by ext; simp [linClamp]
            change G'.edge e' (linClamp 1 rI) = FinGraph.Space.edgePt e' r
            rw [hlin1, FinGraph.edge_of_mem_Ioo e' r.property.1 r.property.2]
      }⟩ }

/-- Every nonempty connected finite multigraph `G` satisfies `|V| ≤ |E| + 1` and its geometric
realization is homotopy equivalent to `Bouquet (Fin (|E| + 1 - |V|))`. -/
theorem FinGraph.homotopyEquiv_bouquet_card :
    ∀ n : ℕ, ∀ G : FinGraph, Fintype.card G.V = n →
      [PreconnectedSpace G.Space] → [Nonempty G.V] →
      Fintype.card G.V ≤ Fintype.card G.E + 1 ∧
        Nonempty (ContinuousMap.HomotopyEquiv G.Space
          (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V)))) := by
  intro n
  induction n with
  | zero =>
    intro G hcard _ hne
    exfalso
    exact (Fintype.card_pos (α := G.V)).ne' hcard
  | succ k ih =>
    intro G hcard hconn hne
    by_cases hk : k = 0
    · subst hk
      have hsub : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨by omega, ?_⟩
      have hr : Fintype.card G.E + 1 - Fintype.card G.V = Fintype.card G.E := by omega
      let eB : G.Space ≃ₜ Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V)) :=
        G.homeomorphBouquetOfSubsingletonV.trans
          (bouquetCongr ((Fintype.equivFin G.E).trans (finCongr hr.symm)))
      exact ⟨eB.toHomotopyEquiv⟩
    · have hnt : Nontrivial G.V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨e₀, hne0⟩ := G.exists_nonloop_edge hnt
      let G' : FinGraph := G.contractEdge e₀ hne0
      let hEq := G.contractEdgeHomotopyEquiv e₀ hne0
      have hcardV' : Fintype.card G'.V = k := by
        change Fintype.card {v : G.V // v ≠ G.tgt e₀} = k
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hcardE' : Fintype.card G'.E = Fintype.card G.E - 1 := by
        change Fintype.card {e : G.E // e ≠ e₀} = Fintype.card G.E - 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hEpos : 1 ≤ Fintype.card G.E := Fintype.card_pos_iff.mpr ⟨e₀⟩
      have hneV' : Nonempty G'.V := ⟨⟨G.src e₀, hne0⟩⟩
      have hsurj : Surjective hEq.toFun := fun y ↦ by
        cases y with
        | vtx v' =>
          refine ⟨FinGraph.Space.vtx v'.val, ?_⟩
          change FinGraph.Space.vtx (G.contractVertex e₀ hne0 v'.val) = FinGraph.Space.vtx v'
          simp [FinGraph.contractVertex, v'.property]
        | edgePt e' r =>
          refine ⟨FinGraph.Space.edgePt e'.val r, ?_⟩
          change (if h : e'.val = e₀ then _ else FinGraph.Space.edgePt (⟨e'.val, h⟩ : G'.E) r) =
            FinGraph.Space.edgePt e' r
          simp [e'.property]
      have hconn' : PreconnectedSpace G'.Space :=
        ⟨by
          rw [← hsurj.range_eq, ← Set.image_univ]
          exact isPreconnected_univ.image _ hEq.toFun.continuous.continuousOn⟩
      obtain ⟨hle', ⟨hB'⟩⟩ := ih G' hcardV'
      have hle : Fintype.card G.V ≤ Fintype.card G.E + 1 := by omega
      have hreq : Fintype.card G'.E + 1 - Fintype.card G'.V =
          Fintype.card G.E + 1 - Fintype.card G.V := by omega
      refine ⟨hle, ⟨hEq.trans (hB'.trans (bouquetCongr (finCongr hreq)).toHomotopyEquiv)⟩⟩

/-- **Theorem 2:** Every nonempty compact connected CW-complex of covering dimension at most `1` is
homotopy equivalent to a finite bouquet of circles `Bouquet (Fin r)`. -/
theorem cw_compact_connected_dimAtMostOne_homotopyEquiv_bouquet {X : Type u} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X] [PreconnectedSpace X] [Nonempty X] :
    ∃ r : ℕ, Nonempty (ContinuousMap.HomotopyEquiv X (Bouquet (Fin r))) := by
  obtain ⟨G, ⟨e⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← e.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ e.continuous.continuousOn⟩
  have hneV : Nonempty G.V := by
    cases e (Classical.arbitrary X) with
    | vtx v => exact ⟨v⟩
    | edgePt e _ => exact ⟨G.src e⟩
  obtain ⟨_, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
  exact ⟨Fintype.card G.E + 1 - Fintype.card G.V, ⟨e.toHomotopyEquiv.trans hB⟩⟩

/-- Every compact connected 1-dimensional CW-complex is aspherical (`π_n = 0` for all `n ≥ 2`). -/
theorem cw_compact_connected_dimAtMostOne_aspherical {X : Type u} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X] [PreconnectedSpace X] :
    AsphericalSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨r, ⟨e⟩⟩ := cw_compact_connected_dimAtMostOne_homotopyEquiv_bouquet (X := X)
    have : AsphericalSpace (Bouquet (Fin r)) := Bouquet.asphericalSpace
    exact asphericalSpace_of_homotopyEquiv e
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact subsingleton_aspherical

/-- Every compact connected 1-dimensional CW-complex has torsion-free fundamental group. -/
theorem cw_compact_connected_dimAtMostOne_torsionFreeFundamentalGroup {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] : TorsionFreeFundamentalGroupSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨r, ⟨e⟩⟩ := cw_compact_connected_dimAtMostOne_homotopyEquiv_bouquet (X := X)
    have : TorsionFreeFundamentalGroupSpace (Bouquet (Fin r)) :=
      Bouquet.torsionFreeFundamentalGroupSpace
    exact torsionFreeFundamentalGroupSpace_of_homotopyEquiv e
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact subsingleton_torsionFreeFundamentalGroup

/-- Every non-subsingleton compact connected 1-dimensional CW-complex with `H₁(X; ℤ) = 0` is
contractible. -/
theorem cw_compact_connected_dimAtMostOne_trivialH1_contractible {X : Type u} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X] [PreconnectedSpace X]
    [TrivialFirstHomologySpace X] (hns : ¬Subsingleton X) : ContractibleSpace X := by
  have hne : Nonempty X := by
    by_contra hemp
    have : IsEmpty X := not_nonempty_iff.mp hemp
    exact hns inferInstance
  obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← eG.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
  have hneV : Nonempty G.V := by
    cases eG (Classical.arbitrary X) with
    | vtx v => exact ⟨v⟩
    | edgePt e _ => exact ⟨G.src e⟩
  obtain ⟨_, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
  have htrivG : TrivialFirstHomologySpace G.Space :=
    (Homeomorph.trivialFirstHomologySpace_iff eG).mp inferInstance
  have htrivB : TrivialFirstHomologySpace
      (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) :=
    (trivialFirstHomologySpace_iff_of_homotopyEquiv hB).mp htrivG
  have hr0 : Fintype.card G.E + 1 - Fintype.card G.V = 0 := by
    by_contra hne0
    have : Nonempty (Fin (Fintype.card G.E + 1 - Fintype.card G.V)) :=
      ⟨⟨0, Nat.pos_of_ne_zero hne0⟩⟩
    exact Bouquet.not_trivialFirstHomologySpace htrivB
  have hcntB : ContractibleSpace (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) := by
    rw [hr0]; exact bouquet_fin_zero_contractible
  exact (Homeomorph.contractibleSpace_iff eG).mpr (contractibleSpace_of_homotopyEquiv hB)

/-- Every compact connected 1-dimensional CW-complex with vanishing Euler characteristic has
abelian fundamental group. -/
theorem cw_compact_connected_dimAtMostOne_eulerZero_abelianPi1 {X : Type u} [TopologicalSpace X]
    [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X] [PreconnectedSpace X]
    [EulerCharacteristicZeroSpace X] : AbelianFundamentalGroupSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
    have hconn : PreconnectedSpace G.Space :=
      ⟨by
        rw [← eG.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
    have hneV : Nonempty G.V := by
      cases eG (Classical.arbitrary X) with
      | vtx v => exact ⟨v⟩
      | edgePt e _ => exact ⟨G.src e⟩
    obtain ⟨_, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
    have heulG : EulerCharacteristicZeroSpace G.Space :=
      (Homeomorph.eulerCharacteristicZeroSpace_iff eG).mp inferInstance
    have heulB : EulerCharacteristicZeroSpace
        (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) :=
      (eulerCharacteristicZeroSpace_iff_of_homotopyEquiv hB).mp heulG
    have hr1 : Fintype.card G.E + 1 - Fintype.card G.V = 1 :=
      @bouquet_fin_eulerCharacteristicZero_eq_one _ heulB
    have : AdmitsTopologicalGroupStructure Circle := ⟨⟨inferInstance, inferInstance⟩⟩
    have : AdmitsHSpaceStructure Circle :=
      admitsTopologicalGroupStructure_admitsHSpaceStructure (X := Circle)
    have habC : AbelianFundamentalGroupSpace Circle :=
      pathConnected_admitsHSpaceStructure_abelianFundamentalGroup (X := Circle)
    have hab1 : AbelianFundamentalGroupSpace (Bouquet (Fin 1)) :=
      (Homeomorph.abelianFundamentalGroupSpace_iff bouquetFinOneHomeomorphCircle).mpr habC
    have : AbelianFundamentalGroupSpace
        (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) := by
      rw [hr1]; exact hab1
    exact abelianFundamentalGroupSpace_of_homotopyEquiv (eG.toHomotopyEquiv.trans hB)
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact subsingleton_abelianFundamentalGroup

/-- No compact connected 1-dimensional CW-complex with vanishing Euler characteristic is simply
connected. -/
theorem cw_compact_connected_dimAtMostOne_eulerZero_not_simplyConnected {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [EulerCharacteristicZeroSpace X] : ¬SimplyConnectedSpace X := by
  intro hSC
  have hne : Nonempty X := inferInstance
  obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← eG.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
  have hneV : Nonempty G.V := by
    cases eG (Classical.arbitrary X) with
    | vtx v => exact ⟨v⟩
    | edgePt e _ => exact ⟨G.src e⟩
  obtain ⟨_, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
  have heulG : EulerCharacteristicZeroSpace G.Space :=
    (Homeomorph.eulerCharacteristicZeroSpace_iff eG).mp inferInstance
  have heulB : EulerCharacteristicZeroSpace
      (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) :=
    (eulerCharacteristicZeroSpace_iff_of_homotopyEquiv hB).mp heulG
  have hr1 : Fintype.card G.E + 1 - Fintype.card G.V = 1 :=
    @bouquet_fin_eulerCharacteristicZero_eq_one _ heulB
  have hSCB : SimplyConnectedSpace (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) :=
    (eG.toHomotopyEquiv.trans hB).simplyConnectedSpace_iff.mp hSC
  have : Nonempty (Fin (Fintype.card G.E + 1 - Fintype.card G.V)) := ⟨⟨0, by omega⟩⟩
  exact Bouquet.not_simplyConnectedSpace hSCB

end BouquetHomotopyEquiv

/-! ### Part 5: Fixed-point property dichotomy for finite connected graphs -/

section FixedPointDichotomy

/-- Every nonempty connected finite multigraph admits a spanning tree of `|V| - 1` edges. -/
lemma FinGraph.exists_spanning_tree :
    ∀ n : ℕ, ∀ G : FinGraph, Fintype.card G.V = n →
      [PreconnectedSpace G.Space] → [Nonempty G.V] →
      ∃ T : Finset G.E, T.card + 1 = Fintype.card G.V ∧
        ∀ u v : G.V, G.GraphReach T u v := by
  intro n
  induction n with
  | zero =>
    intro G hcard _ _
    exfalso
    exact (Fintype.card_pos (α := G.V)).ne' hcard
  | succ k ih =>
    intro G hcard hconn hne
    by_cases hk : k = 0
    · subst hk
      have hsub : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨∅, by simp [hcard], fun u v ↦ ?_⟩
      rw [Subsingleton.elim u v]
      exact Relation.ReflTransGen.refl
    · have hnt : Nontrivial G.V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨e₀, hne0⟩ := G.exists_nonloop_edge hnt
      let G' : FinGraph := G.contractEdge e₀ hne0
      have hcardV' : Fintype.card G'.V = k := by
        change Fintype.card {v : G.V // v ≠ G.tgt e₀} = k
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hneV' : Nonempty G'.V := ⟨⟨G.src e₀, hne0⟩⟩
      let hEq := G.contractEdgeHomotopyEquiv e₀ hne0
      have hsurj : Surjective hEq.toFun := fun y ↦ by
        cases y with
        | vtx v' =>
          refine ⟨FinGraph.Space.vtx v'.val, ?_⟩
          change FinGraph.Space.vtx (G.contractVertex e₀ hne0 v'.val) = FinGraph.Space.vtx v'
          simp [FinGraph.contractVertex, v'.property]
        | edgePt e' r =>
          refine ⟨FinGraph.Space.edgePt e'.val r, ?_⟩
          change (if h : e'.val = e₀ then _
            else FinGraph.Space.edgePt (⟨e'.val, h⟩ : G'.E) r) = FinGraph.Space.edgePt e' r
          simp [e'.property]
      have hconn' : PreconnectedSpace G'.Space :=
        ⟨by
          rw [← hsurj.range_eq, ← Set.image_univ]
          exact isPreconnected_univ.image _ hEq.toFun.continuous.continuousOn⟩
      obtain ⟨T', hT'card, hT'reach⟩ := ih G' hcardV'
      let T : Finset G.E := insert e₀ (T'.image Subtype.val)
      have he₀_notMem : e₀ ∉ T'.image Subtype.val := by
        intro hmem
        obtain ⟨e', _, heq⟩ := Finset.mem_image.mp hmem
        exact e'.property heq
      have hTcard : T.card + 1 = Fintype.card G.V := by
        rw [Finset.card_insert_of_notMem he₀_notMem,
          Finset.card_image_of_injective T' Subtype.val_injective]
        omega
      have he₀T : e₀ ∈ T := Finset.mem_insert_self e₀ _
      have hreach_e₀ : G.GraphReach T (G.src e₀) (G.tgt e₀) :=
        Relation.ReflTransGen.single ⟨e₀, he₀T, Or.inl ⟨rfl, rfl⟩⟩
      have hreach_qV : ∀ v : G.V, G.GraphReach T v (G.contractVertex e₀ hne0 v).val := fun v ↦ by
        dsimp only [FinGraph.contractVertex]
        split_ifs with hv
        · subst hv; exact G.graphReach_symm hreach_e₀
        · exact Relation.ReflTransGen.refl
      have hlift : ∀ a' b' : G'.V, G'.GraphReach T' a' b' → G.GraphReach T a'.val b'.val := by
        intro a' b' hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih' =>
          obtain ⟨e', he'T', hdir⟩ := hstep
          have he'T : e'.val ∈ T :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e', he'T', rfl⟩)
          have hsrc_reach : G.GraphReach T (G'.src e').val (G.src e'.val) :=
            G.graphReach_symm (hreach_qV (G.src e'.val))
          have htgt_reach : G.GraphReach T (G.tgt e'.val) (G'.tgt e').val :=
            hreach_qV (G.tgt e'.val)
          have hstepG : G.GraphReach T (G'.src e').val (G'.tgt e').val :=
            hsrc_reach.trans ((Relation.ReflTransGen.single
              ⟨e'.val, he'T, Or.inl ⟨rfl, rfl⟩⟩).trans htgt_reach)
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih'.trans hstepG
          · exact ih'.trans (G.graphReach_symm hstepG)
      refine ⟨T, hTcard, fun u v ↦ ?_⟩
      exact (hreach_qV u).trans
        ((hlift _ _ (hT'reach (G.contractVertex e₀ hne0 u) (G.contractVertex e₀ hne0 v))).trans
          (G.graphReach_symm (hreach_qV v)))

/-- Graph reachability using edges outside `e₀` gives a continuous path avoiding `openEdge e₀`. -/
lemma FinGraph.exists_path_avoiding_of_graphReach {G : FinGraph} {S : Finset G.E} {e₀ : G.E}
    (he₀ : e₀ ∉ S) {u v : G.V} (h : G.GraphReach S u v) :
    ∃ γ : Path (FinGraph.Space.vtx u) (FinGraph.Space.vtx v),
      ∀ t : I, γ t ∉ G.openEdge e₀ := by
  induction h with
  | refl =>
    refine ⟨Path.refl (FinGraph.Space.vtx u), fun _ hmem ↦ ?_⟩
    rcases hmem with ⟨_, hr⟩
    exact nomatch hr
  | tail _ hstep ih =>
    obtain ⟨γ, hγ⟩ := ih
    obtain ⟨e, heS, hdir⟩ := hstep
    have hene : e ≠ e₀ := fun heq ↦ he₀ (heq ▸ heS)
    have hedge_avoid : ∀ t : I, G.edge e t ∉ G.openEdge e₀ := fun t ⟨r, hr⟩ ↦ by
      rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · rw [FinGraph.edge_zero] at hr; exact nomatch hr
      · rw [FinGraph.edge_one] at hr; exact nomatch hr
      · rw [FinGraph.edge_of_mem_Ioo e h0 h1] at hr
        exact hene (FinGraph.Space.edgePt.inj hr).1
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let p : Path (FinGraph.Space.vtx (G.src e)) (FinGraph.Space.vtx (G.tgt e)) :=
        ⟨⟨G.edge e, FinGraph.continuous_edge e⟩, FinGraph.edge_zero e, FinGraph.edge_one e⟩
      refine ⟨γ.trans p, fun t ↦ ?_⟩
      rw [Path.trans_apply]
      split_ifs
      · exact hγ _
      · exact hedge_avoid _
    · let p : Path (FinGraph.Space.vtx (G.tgt e)) (FinGraph.Space.vtx (G.src e)) :=
        (⟨⟨G.edge e, FinGraph.continuous_edge e⟩, FinGraph.edge_zero e, FinGraph.edge_one e⟩ :
          Path _ _).symm
      refine ⟨γ.trans p, fun t ↦ ?_⟩
      rw [Path.trans_apply]
      split_ifs
      · exact hγ _
      · exact hedge_avoid _

/-- If a connected finite multigraph satisfies `|V| ≤ |E|`, then `G.Space` does not have the
fixed-point property (a cycle through a non-tree edge gives a continuous fixed-point-free self-map).
-/
theorem FinGraph.not_fixedPointProperty_of_card_le (G : FinGraph)
    [PreconnectedSpace G.Space] [Nonempty G.V] (hle : Fintype.card G.V ≤ Fintype.card G.E) :
    ¬FixedPointProperty G.Space := by
  obtain ⟨T, hTcard, hTreach⟩ := FinGraph.exists_spanning_tree (Fintype.card G.V) G rfl
  have hlt : T.card < (Finset.univ : Finset G.E).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨e₀, _, he₀T⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨γ, hγ⟩ := G.exists_path_avoiding_of_graphReach he₀T (hTreach (G.tgt e₀) (G.src e₀))
  -- Map `p : G.Space → Circle` wrapping `e₀` around `Circle` and collapsing everything else to `1`.
  let p : G.Space → Circle
    | FinGraph.Space.vtx _ => 1
    | FinGraph.Space.edgePt e r => if e = e₀ then Circle.exp (2 * Real.pi * r.val) else 1
  have hp_edge_self : ∀ t : I, p (G.edge e₀ t) = Bouquet.unitToCircle t := fun t ↦ by
    rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
    · simp [p, Bouquet.unitToCircle]
    · simp only [FinGraph.edge_one, p, Bouquet.unitToCircle, Set.Icc.coe_one, mul_one]
      have hper : Circle.exp (0 + 2 * Real.pi) = Circle.exp 0 := Circle.periodic_exp 0
      rw [zero_add, Circle.exp_zero] at hper
      exact hper.symm
    · rw [FinGraph.edge_of_mem_Ioo e₀ h0 h1]; simp [p, Bouquet.unitToCircle]
  have hp_cont : Continuous p := by
    rw [FinGraph.continuous_iff]
    intro e
    by_cases he : e = e₀
    · subst he
      have hfun : p ∘ G.edge e = Bouquet.unitToCircle := funext hp_edge_self
      rw [hfun]; exact Bouquet.continuous_unitToCircle
    · have hfun : p ∘ G.edge e = fun _ ↦ 1 := by
        funext t
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · simp [p]
        · simp [p]
        · dsimp only [Function.comp_apply]
          rw [FinGraph.edge_of_mem_Ioo e h0 h1]; simp [p, he]
      rw [hfun]; exact continuous_const
  -- Loop `ψ₀ : I → G.Space` starting & ending at midpoint `m` of `e₀`, avoiding `edgePt e₀ t`!
  let ψ₀ : I → G.Space := fun t ↦
    if t.val ≤ 1 / 4 then
      G.edge e₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 2 * t.val))
    else if t.val ≤ 3 / 4 then
      γ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t.val - 1 / 2))
    else
      G.edge e₀ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t.val - 3 / 2))
  have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 :=
    Subtype.ext (congrArg Subtype.val (Set.projIcc_left zero_le_one))
  have hψ₀_cont : Continuous ψ₀ := by
    unfold ψ₀
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const fun t ht ↦ ?_
    · exact (FinGraph.continuous_edge e₀).comp (continuous_projIcc.comp (by fun_prop))
    · refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const fun t ht ↦ ?_
      · exact γ.continuous.comp (continuous_projIcc.comp (by fun_prop))
      · exact (FinGraph.continuous_edge e₀).comp (continuous_projIcc.comp (by fun_prop))
      · have h1 : 2 * t.val - 1 / 2 = 1 := by linarith
        have h2 : 2 * t.val - 3 / 2 = 0 := by linarith
        rw [h1, h2, projIcc_zero_one_one, hproj0, γ.target, FinGraph.edge_zero]
    · have hle : t.val ≤ 3 / 4 := by linarith
      rw [ite_eq_left hle]
      have h1 : 1 / 2 + 2 * t.val = 1 := by linarith
      have h2 : 2 * t.val - 1 / 2 = 0 := by linarith
      rw [h1, h2, projIcc_zero_one_one, hproj0, FinGraph.edge_one, γ.source]
  let m : G.Space := FinGraph.Space.edgePt e₀ ⟨1 / 2, by norm_num, by norm_num⟩
  have hψ₀_zero : ψ₀ 0 = m := by
    dsimp only [ψ₀]
    rw [ite_eq_left (show ((0 : I) : ℝ) ≤ 1 / 4 by norm_num)]
    have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hval : 1 / 2 + 2 * ((0 : I) : ℝ) = 1 / 2 := by norm_num
    rw [hval, Set.projIcc_of_mem zero_le_one hmem]
    exact FinGraph.edge_of_mem_Ioo e₀ (by norm_num) (by norm_num)
  have hψ₀_one : ψ₀ 1 = m := by
    dsimp only [ψ₀]
    rw [ite_eq_right (show ¬(((1 : I) : ℝ) ≤ 1 / 4) by norm_num),
      ite_eq_right (show ¬(((1 : I) : ℝ) ≤ 3 / 4) by norm_num)]
    have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hval : 2 * ((1 : I) : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    rw [hval, Set.projIcc_of_mem zero_le_one hmem]
    exact FinGraph.edge_of_mem_Ioo e₀ (by norm_num) (by norm_num)
  -- Descend `ψ₀` along the quotient map `Bouquet.unitToCircle : I → Circle`.
  let ψ : Circle → G.Space := fun z ↦ ψ₀ (Bouquet.surjective_unitToCircle z).choose
  have hψ_unit : ∀ t : I, ψ (Bouquet.unitToCircle t) = ψ₀ t := fun t ↦ by
    have hspec := (Bouquet.surjective_unitToCircle (Bouquet.unitToCircle t)).choose_spec
    rcases Bouquet.unitToCircle_eq_iff.mp hspec with heq | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact congrArg ψ₀ heq
    · dsimp only [ψ]; rw [h0, h1, hψ₀_zero, hψ₀_one]
    · dsimp only [ψ]; rw [h1, h0, hψ₀_one, hψ₀_zero]
  have hψ_cont : Continuous ψ := by
    rw [Bouquet.isQuotientMap_unitToCircle.continuous_iff]
    have hfun : ψ ∘ Bouquet.unitToCircle = ψ₀ := funext hψ_unit
    rw [hfun]; exact hψ₀_cont
  intro hfpp
  obtain ⟨x, hx⟩ := hfpp.out (ψ ∘ p) (hψ_cont.comp hp_cont)
  cases x with
  | vtx v =>
    have h1 : p (FinGraph.Space.vtx v) = Bouquet.unitToCircle 0 := by simp [p, Bouquet.unitToCircle]
    change ψ (p (FinGraph.Space.vtx v)) = FinGraph.Space.vtx v at hx
    rw [h1, hψ_unit, hψ₀_zero] at hx
    exact nomatch hx
  | edgePt e r =>
    by_cases he : e = e₀
    · subst he
      let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
      have hp_eq : p (FinGraph.Space.edgePt e r) = Bouquet.unitToCircle rI := by
        simp [p, Bouquet.unitToCircle, rI]
      change ψ (p (FinGraph.Space.edgePt e r)) = FinGraph.Space.edgePt e r at hx
      rw [hp_eq, hψ_unit] at hx
      dsimp only [ψ₀] at hx
      by_cases h1 : rI.val ≤ 1 / 4
      · rw [ite_eq_left h1] at hx
        have hmem : 1 / 2 + 2 * rI.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [r.property.1], by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one hmem] at hx
        rcases eq_or_lt_of_le (show 1 / 2 + 2 * rI.val ≤ 1 by linarith) with hEq1 | hlt1
        · have ht1 : (⟨1 / 2 + 2 * rI.val, hmem⟩ : I) = 1 := Subtype.ext hEq1
          rw [ht1, FinGraph.edge_one] at hx
          exact nomatch hx
        · rw [FinGraph.edge_of_mem_Ioo e (by linarith [r.property.1]) hlt1] at hx
          have hval : 1 / 2 + 2 * r.val = r.val :=
            congrArg Subtype.val (FinGraph.Space.edgePt.inj hx).2
          linarith [r.property.1]
      · rw [ite_eq_right h1] at hx
        by_cases h2 : rI.val ≤ 3 / 4
        · rw [ite_eq_left h2] at hx
          exact hγ _ (by rw [hx]; exact ⟨r, rfl⟩)
        · rw [ite_eq_right h2] at hx
          have hmem : 2 * rI.val - 3 / 2 ∈ Icc (0 : ℝ) 1 :=
            ⟨by linarith, by linarith [r.property.2]⟩
          rw [Set.projIcc_of_mem zero_le_one hmem] at hx
          rw [FinGraph.edge_of_mem_Ioo e (by linarith) (by linarith [r.property.2])] at hx
          have hval : 2 * r.val - 3 / 2 = r.val :=
            congrArg Subtype.val (FinGraph.Space.edgePt.inj hx).2
          linarith [r.property.2]
    · have h1 : p (FinGraph.Space.edgePt e r) = Bouquet.unitToCircle 0 := by
        simp [p, he, Bouquet.unitToCircle]
      change ψ (p (FinGraph.Space.edgePt e r)) = FinGraph.Space.edgePt e r at hx
      rw [h1, hψ_unit, hψ₀_zero] at hx
      exact he (FinGraph.Space.edgePt.inj hx).1.symm

/-- Degree of a vertex `v` in a finite multigraph `G` (counting half-edges: a self-loop contributes
`2`). -/
def FinGraph.deg (G : FinGraph) (v : G.V) : ℕ :=
  (Finset.univ.filter fun e : G.E ↦ G.src e = v).card +
  (Finset.univ.filter fun e : G.E ↦ G.tgt e = v).card

/-- Handshaking lemma: the sum of vertex degrees equals `2 * |E|`. -/
lemma FinGraph.sum_deg_eq_two_mul_card_edges (G : FinGraph) :
    ∑ v : G.V, G.deg v = 2 * Fintype.card G.E := by
  unfold FinGraph.deg
  rw [Finset.sum_add_distrib]
  have h1 : ∑ v : G.V, (Finset.univ.filter fun e : G.E ↦ G.src e = v).card = Fintype.card G.E := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := G.src)]
    simp [Finset.card_univ]
  have h2 : ∑ v : G.V, (Finset.univ.filter fun e : G.E ↦ G.tgt e = v).card = Fintype.card G.E := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := G.tgt)]
    simp [Finset.card_univ]
  omega

/-- Every vertex in a connected multigraph with at least two vertices has degree at least `1`. -/
lemma FinGraph.one_le_deg_of_preconnected (G : FinGraph) [PreconnectedSpace G.Space]
    (hv : Nontrivial G.V) (v : G.V) : 1 ≤ G.deg v := by
  obtain ⟨w, hwne⟩ := exists_ne v
  have hreach := G.graphReach_of_preconnected v w
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hwne rfl).elim
  | head hstep _ _ =>
    obtain ⟨e, _, ⟨hs, _⟩ | ⟨_, ht⟩⟩ := hstep
    · unfold FinGraph.deg
      have : 1 ≤ (Finset.univ.filter fun e' : G.E ↦ G.src e' = v).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩⟩
      omega
    · unfold FinGraph.deg
      have : 1 ≤ (Finset.univ.filter fun e' : G.E ↦ G.tgt e' = v).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht⟩⟩
      omega

/-- Every finite tree with at least one edge has a leaf vertex of degree `1`. -/
lemma FinGraph.exists_leaf_of_tree (G : FinGraph) [PreconnectedSpace G.Space]
    (htree : Fintype.card G.E + 1 = Fintype.card G.V) (hE : 1 ≤ Fintype.card G.E) :
    ∃ u : G.V, G.deg u = 1 := by
  have hnt : Nontrivial G.V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hno
  push Not at hno
  have hge2 : ∀ v : G.V, 2 ≤ G.deg v := fun v ↦ by
    have h1 := G.one_le_deg_of_preconnected hnt v
    have hne1 := hno v
    omega
  have hsum : 2 * Fintype.card G.V ≤ ∑ v : G.V, G.deg v := by
    calc 2 * Fintype.card G.V = ∑ _v : G.V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : G.V, G.deg v := Finset.sum_le_sum fun v _ ↦ hge2 v
  rw [G.sum_deg_eq_two_mul_card_edges] at hsum
  omega

/-- A leaf vertex `u` (`deg u = 1`) has a unique incident edge `e₀`, which is not a self-loop, and
no other edge touches `u`. -/
lemma FinGraph.leaf_unique_edge (G : FinGraph) {u : G.V} (hdeg : G.deg u = 1) :
    ∃ e₀ : G.E, ((G.src e₀ = u ∧ G.tgt e₀ ≠ u) ∨ (G.tgt e₀ = u ∧ G.src e₀ ≠ u)) ∧
      ∀ e : G.E, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u := by
  unfold FinGraph.deg at hdeg
  rcases (show ((Finset.univ.filter fun e : G.E ↦ G.src e = u).card = 1 ∧
      (Finset.univ.filter fun e : G.E ↦ G.tgt e = u).card = 0) ∨
      ((Finset.univ.filter fun e : G.E ↦ G.src e = u).card = 0 ∧
      (Finset.univ.filter fun e : G.E ↦ G.tgt e = u).card = 1) by omega) with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have hsrc : G.src e₀ = u := by
      have hm : e₀ ∈ Finset.univ.filter fun e : G.E ↦ G.src e = u := by
        rw [he₀]; exact Finset.mem_singleton_self e₀
      exact (Finset.mem_filter.mp hm).2
    have hno_tgt : ∀ e : G.E, G.tgt e ≠ u := fun e ht ↦ by
      have hne_tgt : (Finset.univ.filter fun e' : G.E ↦ G.tgt e' = u).Nonempty :=
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht⟩⟩
      exact (Finset.card_pos.mpr hne_tgt).ne' h0
    refine ⟨e₀, Or.inl ⟨hsrc, hno_tgt e₀⟩, fun e hene ↦ ⟨fun hs ↦ ?_, hno_tgt e⟩⟩
    have hm : e ∈ ({e₀} : Finset G.E) := by
      rw [← he₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩
    exact hene (Finset.mem_singleton.mp hm)
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have htgt : G.tgt e₀ = u := by
      have hm : e₀ ∈ Finset.univ.filter fun e : G.E ↦ G.tgt e = u := by
        rw [he₀]; exact Finset.mem_singleton_self e₀
      exact (Finset.mem_filter.mp hm).2
    have hno_src : ∀ e : G.E, G.src e ≠ u := fun e hs ↦ by
      have hne_src : (Finset.univ.filter fun e' : G.E ↦ G.src e' = u).Nonempty :=
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩⟩
      exact (Finset.card_pos.mpr hne_src).ne' h0
    refine ⟨e₀, Or.inr ⟨htgt, hno_src e₀⟩, fun e hene ↦ ⟨hno_src e, fun ht ↦ ?_⟩⟩
    have hm : e ∈ ({e₀} : Finset G.E) := by
      rw [← he₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht⟩
    exact hene (Finset.mem_singleton.mp hm)

/-- The finite multigraph obtained by deleting a leaf vertex `u` and its unique edge `e₀`. -/
abbrev FinGraph.pruneLeaf (G : FinGraph) {u : G.V} {e₀ : G.E}
    (hother : ∀ e : G.E, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u) : FinGraph :=
  { V := {v : G.V // v ≠ u}
    E := {e : G.E // e ≠ e₀}
    src := fun e ↦ ⟨G.src e.val, (hother e.val e.property).1⟩
    tgt := fun e ↦ ⟨G.tgt e.val, (hother e.val e.property).2⟩ }

/-- Retraction `G.Space → (G.pruneLeaf hother).Space` collapsing the leaf edge `e₀` and vertex `u`
to the neighbour `w` of `u`. -/
def FinGraph.pruneLeafRetract (G : FinGraph) {u : G.V} {e₀ : G.E}
    (hdir : (G.src e₀ = u ∧ G.tgt e₀ ≠ u) ∨ (G.tgt e₀ = u ∧ G.src e₀ ≠ u))
    (hother : ∀ e : G.E, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u) :
    G.Space → (G.pruneLeaf hother).Space
  | FinGraph.Space.vtx v =>
    if h : v = u then
      FinGraph.Space.vtx ⟨if G.tgt e₀ = u then G.src e₀ else G.tgt e₀, by
        rcases hdir with ⟨_, ht⟩ | ⟨ht, hs⟩
        · rw [ite_eq_right ht]; exact ht
        · rw [ite_eq_left ht]; exact hs⟩
    else FinGraph.Space.vtx ⟨v, h⟩
  | FinGraph.Space.edgePt e r =>
    if h : e = e₀ then
      FinGraph.Space.vtx ⟨if G.tgt e₀ = u then G.src e₀ else G.tgt e₀, by
        rcases hdir with ⟨_, ht⟩ | ⟨ht, hs⟩
        · rw [ite_eq_right ht]; exact ht
        · rw [ite_eq_left ht]; exact hs⟩
    else FinGraph.Space.edgePt ⟨e, h⟩ r

lemma FinGraph.continuous_pruneLeafRetract (G : FinGraph) {u : G.V} {e₀ : G.E}
    (hdir : (G.src e₀ = u ∧ G.tgt e₀ ≠ u) ∨ (G.tgt e₀ = u ∧ G.src e₀ ≠ u))
    (hother : ∀ e : G.E, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u) :
    Continuous (G.pruneLeafRetract hdir hother) := by
  let G' := G.pruneLeaf hother
  let w' : G'.V := ⟨if G.tgt e₀ = u then G.src e₀ else G.tgt e₀, by
    rcases hdir with ⟨_, ht⟩ | ⟨ht, hs⟩
    · rw [ite_eq_right ht]; exact ht
    · rw [ite_eq_left ht]; exact hs⟩
  rw [FinGraph.continuous_iff]
  intro e
  by_cases he : e = e₀
  · subst he
    have hfun : G.pruneLeafRetract hdir hother ∘ G.edge e = fun _ ↦ FinGraph.Space.vtx w' := by
      funext t
      rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · dsimp only [Function.comp_apply]; rw [FinGraph.edge_zero]
        dsimp only [FinGraph.pruneLeafRetract]
        rcases hdir with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [dite_eq_left hs]
        · rw [dite_eq_right hs]
          apply congrArg FinGraph.Space.vtx; apply Subtype.ext
          dsimp only [w']; rw [ite_eq_left ht]
      · dsimp only [Function.comp_apply]; rw [FinGraph.edge_one]
        dsimp only [FinGraph.pruneLeafRetract]
        rcases hdir with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [dite_eq_right ht]
          apply congrArg FinGraph.Space.vtx; apply Subtype.ext
          dsimp only [w']; rw [ite_eq_right ht]
        · rw [dite_eq_left ht]
      · dsimp only [Function.comp_apply]; rw [FinGraph.edge_of_mem_Ioo e h0 h1]
        simp [FinGraph.pruneLeafRetract, w']
    rw [hfun]; exact continuous_const
  · have hfun : G.pruneLeafRetract hdir hother ∘ G.edge e = G'.edge (⟨e, he⟩ : G'.E) := by
      funext t
      rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · dsimp only [Function.comp_apply]; rw [FinGraph.edge_zero, FinGraph.edge_zero]
        dsimp only [FinGraph.pruneLeafRetract]; rw [dite_eq_right (hother e he).1]
      · dsimp only [Function.comp_apply]; rw [FinGraph.edge_one, FinGraph.edge_one]
        dsimp only [FinGraph.pruneLeafRetract]; rw [dite_eq_right (hother e he).2]
      · dsimp only [Function.comp_apply]
        rw [FinGraph.edge_of_mem_Ioo e h0 h1,
          FinGraph.edge_of_mem_Ioo (G := G') (⟨e, he⟩ : G'.E) h0 h1]
        simp [FinGraph.pruneLeafRetract, he]
    rw [hfun]; exact FinGraph.continuous_edge (G := G') ⟨e, he⟩

/-- Inductive step for the tree fixed-point property: pruning a leaf `(u, e₀)` reduces
`FixedPointProperty G.Space` to `FixedPointProperty (G.pruneLeaf hother).Space`. -/
lemma FinGraph.fixedPointProperty_of_leaf_prune (G : FinGraph) {u : G.V} {e₀ : G.E}
    (hdir : (G.src e₀ = u ∧ G.tgt e₀ ≠ u) ∨ (G.tgt e₀ = u ∧ G.src e₀ ≠ u))
    (hother : ∀ e : G.E, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
    (hFPP' : FixedPointProperty (G.pruneLeaf hother).Space) :
    FixedPointProperty G.Space := by
  let G' := G.pruneLeaf hother
  let w : G.V := if G.tgt e₀ = u then G.src e₀ else G.tgt e₀
  have hwu : w ≠ u := by
    dsimp only [w]
    rcases hdir with ⟨_, ht⟩ | ⟨ht, hs⟩
    · rw [ite_eq_right ht]; exact ht
    · rw [ite_eq_left ht]; exact hs
  let w' : G'.V := ⟨w, hwu⟩
  let α : I → G.Space := fun t ↦
    if G.tgt e₀ = u then G.edge e₀ t else G.edge e₀ (unitInterval.symm t)
  have hα_cont : Continuous α := by
    dsimp only [α]; split_ifs
    · exact FinGraph.continuous_edge e₀
    · exact (FinGraph.continuous_edge e₀).comp unitInterval.continuous_symm
  have hα_zero : α 0 = FinGraph.Space.vtx w := by
    dsimp only [α, w]
    rcases hdir with ⟨_, ht⟩ | ⟨ht, _⟩
    · rw [ite_eq_right ht, ite_eq_right ht, unitInterval.symm_zero, FinGraph.edge_one]
    · rw [ite_eq_left ht, ite_eq_left ht, FinGraph.edge_zero]
  have hα_one : α 1 = FinGraph.Space.vtx u := by
    dsimp only [α]
    rcases hdir with ⟨hs, ht⟩ | ⟨ht, _⟩
    · rw [ite_eq_right ht, unitInterval.symm_one, FinGraph.edge_zero, hs]
    · rw [ite_eq_left ht, FinGraph.edge_one, ht]
  let ρ : G.Space → G'.Space := G.pruneLeafRetract hdir hother
  have hρ_cont : Continuous ρ := G.continuous_pruneLeafRetract hdir hother
  let ι : G'.Space → G.Space
    | FinGraph.Space.vtx v' => FinGraph.Space.vtx v'.val
    | FinGraph.Space.edgePt e' r => FinGraph.Space.edgePt e'.val r
  have hι_cont : Continuous ι := by
    rw [FinGraph.continuous_iff]
    intro e'
    have hfun : ι ∘ G'.edge e' = G.edge e'.val := by
      funext t
      rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
      · simp [ι, G']
      · simp [ι, G']
      · dsimp only [Function.comp_apply]
        rw [FinGraph.edge_of_mem_Ioo e' h0 h1, FinGraph.edge_of_mem_Ioo e'.val h0 h1]
    rw [hfun]; exact FinGraph.continuous_edge e'.val
  let π : G.Space → I
    | FinGraph.Space.vtx v => if v = u then 1 else 0
    | FinGraph.Space.edgePt e r =>
      if e = e₀ then
        if G.tgt e₀ = u then ⟨r.val, r.property.1.le, r.property.2.le⟩
        else unitInterval.symm ⟨r.val, r.property.1.le, r.property.2.le⟩
      else 0
  have hπ_cont : Continuous π := by
    rw [FinGraph.continuous_iff]
    intro e
    by_cases he : e = e₀
    · subst he
      by_cases htu : G.tgt e = u
      · have hsu : G.src e ≠ u := by
          rcases hdir with ⟨_, hnt⟩ | ⟨_, hns⟩
          · exact (hnt htu).elim
          · exact hns
        have hfun : π ∘ G.edge e = id := by
          funext t
          rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
          · simp [π, hsu]
          · simp [π, htu]
          · dsimp only [Function.comp_apply, id_eq]
            rw [FinGraph.edge_of_mem_Ioo e h0 h1]; simp [π, htu]
        rw [hfun]; exact continuous_id
      · have hsu : G.src e = u := by
          rcases hdir with ⟨hs, _⟩ | ⟨ht, _⟩
          · exact hs
          · exact (htu ht).elim
        have hfun : π ∘ G.edge e = unitInterval.symm := by
          funext t
          rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
          · simp [π, hsu]
          · simp [π, htu]
          · dsimp only [Function.comp_apply]
            rw [FinGraph.edge_of_mem_Ioo e h0 h1]; simp [π, htu]
        rw [hfun]; exact unitInterval.continuous_symm
    · have hfun : π ∘ G.edge e = fun _ ↦ 0 := by
        funext t
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · simp [π, (hother e he).1]
        · simp [π, (hother e he).2]
        · dsimp only [Function.comp_apply]
          rw [FinGraph.edge_of_mem_Ioo e h0 h1]; simp [π, he]
      rw [hfun]; exact continuous_const
  have hαπ : ∀ x : G.Space, 0 < (π x).val → α (π x) = x := fun x hpos ↦ by
    cases x with
    | vtx v =>
      dsimp only [π] at hpos ⊢
      by_cases hv : v = u
      · subst hv; rw [ite_eq_left rfl, hα_one]
      · rw [ite_eq_right hv] at hpos; simp at hpos
    | edgePt e r =>
      dsimp only [π] at hpos ⊢
      by_cases he : e = e₀
      · subst he
        rw [ite_eq_left rfl]
        by_cases htu : G.tgt e = u
        · rw [ite_eq_left htu]; dsimp only [α]; rw [ite_eq_left htu]
          exact FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2
        · rw [ite_eq_right htu]; dsimp only [α]; rw [ite_eq_right htu, unitInterval.symm_symm]
          exact FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2
      · rw [ite_eq_right he] at hpos; simp at hpos
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hFPP'.out (ρ ∘ f ∘ ι) (hρ_cont.comp (hf.comp hι_cont))
  change ρ (f (ι y₀)) = y₀ at hy₀
  by_cases hpos : 0 < (π (f (ι y₀))).val
  · have hyw : y₀ = FinGraph.Space.vtx w' := by
      rw [← hy₀]
      cases hfx : f (ι y₀) with
      | vtx v =>
        rw [hfx] at hpos; dsimp only [π] at hpos
        by_cases hv : v = u
        · simp [ρ, FinGraph.pruneLeafRetract, hv, w', w]
        · rw [ite_eq_right hv] at hpos; simp at hpos
      | edgePt e r =>
        rw [hfx] at hpos; dsimp only [π] at hpos
        by_cases he : e = e₀
        · simp [ρ, FinGraph.pruneLeafRetract, he, w', w]
        · rw [ite_eq_right he] at hpos; simp at hpos
    have hιy₀ : ι y₀ = α 0 := by rw [hyw, hα_zero]
    rw [hιy₀] at hpos
    let g : I → I := fun t ↦ π (f (α t))
    have hg_cont : Continuous g := hπ_cont.comp (hf.comp hα_cont)
    have hdiff_cont : Continuous (fun t : I ↦ (g t : ℝ) - (t : ℝ)) :=
      (continuous_subtype_val.comp hg_cont).sub continuous_subtype_val
    have h0le : (0 : ℝ) ≤ (g 0 : ℝ) - ((0 : I) : ℝ) := by
      simp only [Set.Icc.coe_zero, sub_zero, g]; exact hpos.le
    have h1le : (g 1 : ℝ) - ((1 : I) : ℝ) ≤ 0 := by
      rw [Set.Icc.coe_one]; linarith [(g 1).property.2]
    obtain ⟨t₀, _, ht₀⟩ :=
      intermediate_value_Icc' (zero_le_one' I) hdiff_cont.continuousOn ⟨h1le, h0le⟩
    have hgt₀ : g t₀ = t₀ := Subtype.ext (sub_eq_zero.mp ht₀)
    have ht₀_pos : 0 < t₀.val := by
      by_contra hle0
      have ht0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle0) t₀.property.1)
      subst ht0
      have : (g 0 : ℝ) = 0 := congrArg Subtype.val hgt₀
      linarith
    refine ⟨α t₀, ?_⟩
    have hpos' : 0 < (π (f (α t₀))).val := by
      change 0 < (g t₀).val; rw [hgt₀]; exact ht₀_pos
    have hfx := hαπ (f (α t₀)) hpos'
    change α (g t₀) = f (α t₀) at hfx
    rw [hgt₀] at hfx
    exact hfx.symm
  · refine ⟨ι y₀, ?_⟩
    have hιρ : ι (ρ (f (ι y₀))) = f (ι y₀) := by
      cases hfx : f (ι y₀) with
      | vtx v =>
        rw [hfx] at hpos; dsimp only [π] at hpos
        have hv : v ≠ u := fun h ↦ hpos (by simp [h])
        simp [ρ, FinGraph.pruneLeafRetract, ι, hv]
      | edgePt e r =>
        rw [hfx] at hpos; dsimp only [π] at hpos
        have he : e ≠ e₀ := fun h ↦ by
          subst h; apply hpos; rw [ite_eq_left rfl]
          split_ifs
          · exact r.property.1
          · exact sub_pos.mpr r.property.2
        simp [ρ, FinGraph.pruneLeafRetract, ι, he]
    rw [← hιρ, hy₀]

/-- Every finite tree (connected multigraph with `|E| + 1 = |V|`) has the fixed-point property,
proved by induction on `|E|` using leaf deletion and the intermediate value theorem. -/
theorem FinGraph.fixedPointProperty_of_tree :
    ∀ n : ℕ, ∀ G : FinGraph, Fintype.card G.E = n →
      [PreconnectedSpace G.Space] → Fintype.card G.E + 1 = Fintype.card G.V →
      FixedPointProperty G.Space := by
  intro n
  induction n with
  | zero =>
    intro G hE _ htree
    have hneV : Nonempty G.V := Fintype.card_pos_iff.mp (by omega)
    have hsubV : Subsingleton G.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hE0 : IsEmpty G.E := Fintype.card_eq_zero_iff.mp hE
    have hsubS : Subsingleton G.Space := ⟨fun a b ↦ by
      cases a with
      | vtx u =>
        cases b with
        | vtx v => exact congrArg FinGraph.Space.vtx (Subsingleton.elim u v)
        | edgePt e _ => exact hE0.elim e
      | edgePt e _ => exact hE0.elim e⟩
    refine ⟨fun f _ ↦ ⟨FinGraph.Space.vtx (Classical.arbitrary G.V), Subsingleton.elim _ _⟩⟩
  | succ m ih =>
    intro G hE hconn htree
    obtain ⟨u, hdeg⟩ := G.exists_leaf_of_tree htree (by omega)
    obtain ⟨e₀, hdir, hother⟩ := G.leaf_unique_edge hdeg
    let G' := G.pruneLeaf hother
    have hρ_surj : Surjective (G.pruneLeafRetract hdir hother) := fun y ↦ by
      cases y with
      | vtx v' =>
        exact ⟨FinGraph.Space.vtx v'.val, by simp [FinGraph.pruneLeafRetract, v'.property]⟩
      | edgePt e' r =>
        exact ⟨FinGraph.Space.edgePt e'.val r, by simp [FinGraph.pruneLeafRetract, e'.property]⟩
    have hconn' : PreconnectedSpace G'.Space :=
      ⟨by
        rw [← hρ_surj.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image _ (G.continuous_pruneLeafRetract hdir hother).continuousOn⟩
    have hE' : Fintype.card G'.E = m := by
      change Fintype.card {e : G.E // e ≠ e₀} = m
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]; omega
    have hV' : Fintype.card G'.V = m + 1 := by
      change Fintype.card {v : G.V // v ≠ u} = m + 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    exact G.fixedPointProperty_of_leaf_prune hdir hother (ih G' hE' (by omega))

/-- **Theorem 3a:** A non-subsingleton compact connected 1-dimensional CW-complex that is not
contractible does not have the fixed-point property. -/
theorem cw_compact_connected_dimAtMostOne_not_contractible_not_fixedPointProperty {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] (hnc : ¬ContractibleSpace X) (hns : ¬Subsingleton X) :
    ¬FixedPointProperty X := by
  have hne : Nonempty X := by
    by_contra hemp
    have : IsEmpty X := not_nonempty_iff.mp hemp
    exact hns inferInstance
  obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← eG.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
  have hneV : Nonempty G.V := by
    cases eG (Classical.arbitrary X) with
    | vtx v => exact ⟨v⟩
    | edgePt e _ => exact ⟨G.src e⟩
  obtain ⟨hle, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
  have hcard_le : Fintype.card G.V ≤ Fintype.card G.E := by
    by_contra hlt
    have hr0 : Fintype.card G.E + 1 - Fintype.card G.V = 0 := by omega
    have : ContractibleSpace (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) := by
      rw [hr0]; exact bouquet_fin_zero_contractible
    exact hnc ((Homeomorph.contractibleSpace_iff eG).mpr (contractibleSpace_of_homotopyEquiv hB))
  intro hfpp
  exact G.not_fixedPointProperty_of_card_le hcard_le
    ((Homeomorph.fixedPointProperty_iff eG).mp hfpp)

/-- **Theorem 3b:** Every compact connected contractible 1-dimensional CW-complex (a finite tree)
has the fixed-point property. -/
theorem cw_compact_connected_dimAtMostOne_contractible_fixedPointProperty {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [ContractibleSpace X] : FixedPointProperty X := by
  have hne : Nonempty X := inferInstance
  obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← eG.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
  have hneV : Nonempty G.V := by
    cases eG (Classical.arbitrary X) with
    | vtx v => exact ⟨v⟩
    | edgePt e _ => exact ⟨G.src e⟩
  obtain ⟨hle, ⟨hB⟩⟩ := FinGraph.homotopyEquiv_bouquet_card (Fintype.card G.V) G rfl
  have hcntG : ContractibleSpace G.Space := (Homeomorph.contractibleSpace_iff eG).mp inferInstance
  have hcntB : ContractibleSpace (Bouquet (Fin (Fintype.card G.E + 1 - Fintype.card G.V))) :=
    contractibleSpace_of_homotopyEquiv hB.symm
  have hr0 : Fintype.card G.E + 1 - Fintype.card G.V = 0 := by
    by_contra hne0
    have : Nonempty (Fin (Fintype.card G.E + 1 - Fintype.card G.V)) :=
      ⟨⟨0, Nat.pos_of_ne_zero hne0⟩⟩
    exact Bouquet.not_contractibleSpace hcntB
  have htree : Fintype.card G.E + 1 = Fintype.card G.V := by omega
  exact (Homeomorph.fixedPointProperty_iff eG).mpr
    (FinGraph.fixedPointProperty_of_tree (Fintype.card G.E) G rfl htree)

end FixedPointDichotomy

/-! ### Part 6: Homogeneity classification for finite connected 1D CW-complexes -/

section HomogeneityClassification

/-- An open subinterval `(a, b) ⊆ (0, 1)` inside an open edge is connected. -/
lemma FinGraph.isConnected_openEdgeInterval {G : FinGraph} (e : G.E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsConnected (G.openEdgeInterval e a b) := by
  have himg : G.openEdgeInterval e a b =
      (fun x : ℝ ↦ G.edge e (Set.projIcc (0 : ℝ) 1 zero_le_one x)) '' Set.Ioo a b := by
    ext y
    constructor
    · rintro ⟨r, har, hrb, rfl⟩
      refine ⟨r.val, ⟨har, hrb⟩, ?_⟩
      have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2.le⟩
      dsimp only
      rw [Set.projIcc_of_mem zero_le_one hmem]
      exact FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      have hx0 : 0 < x := lt_of_le_of_lt ha hax
      have hx1 : x < 1 := lt_of_lt_of_le hxb hb
      dsimp only
      rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]
      refine ⟨⟨x, hx0, hx1⟩, hax, hxb, FinGraph.edge_of_mem_Ioo e hx0 hx1⟩
  rw [himg]
  exact (isConnected_Ioo hab).image _
    ((FinGraph.continuous_edge e).comp continuous_projIcc).continuousOn

/-- Every open neighbourhood of a vertex `v` in `G.Space` contains a small star neighbourhood
`G.starNbhd v δ` with `0 < δ < 1 / 2`. -/
lemma FinGraph.exists_starNbhd_subset {G : FinGraph} {v : G.V} {U : Set G.Space}
    (hU : IsOpen U) (hv : FinGraph.Space.vtx v ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ G.starNbhd v δ ⊆ U := by
  have hsrc : ∀ e : G.E, ∃ r : ℝ, 0 < r ∧ (G.src e = v →
      ∀ t : I, t.val < r → G.edge e t ∈ U) := fun e ↦ by
    by_cases hs : G.src e = v
    · have h0 : (0 : I) ∈ G.edge e ⁻¹' U := by
        change G.edge e 0 ∈ U; rw [FinGraph.edge_zero, hs]; exact hv
      obtain ⟨r, hr0, hball⟩ :=
        Metric.isOpen_iff.mp ((FinGraph.isOpen_iff U).mp hU e) (0 : I) h0
      refine ⟨r, hr0, fun _ t ht ↦ hball ?_⟩
      change dist (t.val : ℝ) (0 : ℝ) < r
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact ht
    · exact ⟨1, zero_lt_one, fun h ↦ (hs h).elim⟩
  have htgt : ∀ e : G.E, ∃ r : ℝ, 0 < r ∧ (G.tgt e = v →
      ∀ t : I, 1 - r < t.val → G.edge e t ∈ U) := fun e ↦ by
    by_cases ht : G.tgt e = v
    · have h1 : (1 : I) ∈ G.edge e ⁻¹' U := by
        change G.edge e 1 ∈ U; rw [FinGraph.edge_one, ht]; exact hv
      obtain ⟨r, hr0, hball⟩ :=
        Metric.isOpen_iff.mp ((FinGraph.isOpen_iff U).mp hU e) (1 : I) h1
      refine ⟨r, hr0, fun _ t hlt ↦ hball ?_⟩
      change dist (t.val : ℝ) (1 : ℝ) < r
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      linarith
    · exact ⟨1, zero_lt_one, fun h ↦ (ht h).elim⟩
  choose rS hrS0 hrS using hsrc
  choose rT hrT0 hrT using htgt
  let S : Finset ℝ := insert (1 / 3 : ℝ) (Finset.univ.image fun e : G.E ↦ min (rS e) (rT e))
  have hSne : S.Nonempty := ⟨1 / 3, Finset.mem_insert_self _ _⟩
  let δ : ℝ := S.min' hSne
  have hδ0 : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx'
      exact lt_min (hrS0 e) (hrT0 e)
  have hδle3 : δ ≤ 1 / 3 := Finset.min'_le S (1 / 3) (Finset.mem_insert_self _ _)
  refine ⟨δ, hδ0, by linarith, fun x hx ↦ ?_⟩
  cases x with
  | vtx u =>
    have hu : u = v := hx
    subst hu; exact hv
  | edgePt e r =>
    have hδe : δ ≤ min (rS e) (rT e) :=
      Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))
    let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
    have hedge : G.edge e rI = FinGraph.Space.edgePt e r :=
      FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2
    rw [← hedge]
    rcases hx with ⟨hs, hlt⟩ | ⟨ht, hlt⟩
    · exact hrS e hs rI (lt_of_lt_of_le hlt (le_trans hδe (min_le_left _ _)))
    · exact hrT e ht rI (by linarith [le_trans hδe (min_le_right _ _)])

/-- Every open neighbourhood of an interior edge point `edgePt e r` contains an open subinterval
`G.openEdgeInterval e (r - ε) (r + ε)` with `ε > 0` and `[r - ε, r + ε] ⊆ [0, 1]`. -/
lemma FinGraph.exists_openEdgeInterval_subset {G : FinGraph} {e : G.E} {r : Ioo (0 : ℝ) 1}
    {U : Set G.Space} (hU : IsOpen U) (hr : FinGraph.Space.edgePt e r ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ r.val - ε ∧ r.val + ε ≤ 1 ∧
      G.openEdgeInterval e (r.val - ε) (r.val + ε) ⊆ U := by
  let rI : I := ⟨r.val, r.property.1.le, r.property.2.le⟩
  have hmem : rI ∈ G.edge e ⁻¹' U := by
    change G.edge e rI ∈ U
    rw [FinGraph.edge_of_mem_Ioo e r.property.1 r.property.2]; exact hr
  obtain ⟨η, hη0, hball⟩ :=
    Metric.isOpen_iff.mp ((FinGraph.isOpen_iff U).mp hU e) rI hmem
  let ε : ℝ := min (η / 2) (min r.val (1 - r.val) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by
    have h1 : 0 < r.val := r.property.1
    have h2 : 0 < 1 - r.val := sub_pos.mpr r.property.2
    have h3 : 0 < min r.val (1 - r.val) := lt_min h1 h2
    linarith)
  have hε_r : ε ≤ r.val / 2 :=
    le_trans (min_le_right _ _) (by linarith [min_le_left r.val (1 - r.val)])
  have hε_1r : ε ≤ (1 - r.val) / 2 :=
    le_trans (min_le_right _ _) (by linarith [min_le_right r.val (1 - r.val)])
  have hε_η : ε ≤ η / 2 := min_le_left _ _
  refine ⟨ε, hε0, by linarith [r.property.1], by linarith [r.property.2], fun x hx ↦ ?_⟩
  rcases hx with ⟨s, hs1, hs2, rfl⟩
  let sI : I := ⟨s.val, s.property.1.le, s.property.2.le⟩
  have hs_ball : sI ∈ Metric.ball rI η := by
    change dist (s.val : ℝ) r.val < η
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hU' : G.edge e sI ∈ U := hball hs_ball
  rwa [FinGraph.edge_of_mem_Ioo e s.property.1 s.property.2] at hU'

/-- Local topological invariant: `x` has arbitrarily small open neighbourhoods `V` whose punctured
set `V \ {x}` is connected (characterizes degree-`1` endpoints in a finite graph). -/
def HasLocalConnectedPuncturedNbhd {Y : Type*} [TopologicalSpace Y] (x : Y) : Prop :=
  ∀ U : Set Y, IsOpen U → x ∈ U → ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V \ {x})

lemma HasLocalConnectedPuncturedNbhd.of_homeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (h : Y ≃ₜ Z) {x : Y} (hx : HasLocalConnectedPuncturedNbhd x) :
    HasLocalConnectedPuncturedNbhd (h x) := by
  intro U hU hxU
  obtain ⟨V, hV, hxV, hVU, hconn⟩ := hx (h ⁻¹' U) (hU.preimage h.continuous) hxU
  refine ⟨h '' V, h.isOpenMap V hV, ⟨x, hxV, rfl⟩, Set.image_subset_iff.mpr hVU, ?_⟩
  have hdiff : h '' V \ {h x} = h '' (V \ {x}) := by
    ext z
    constructor
    · rintro ⟨⟨y, hyV, rfl⟩, hne⟩
      exact ⟨y, ⟨hyV, fun hyx ↦ hne (congrArg h hyx)⟩, rfl⟩
    · rintro ⟨y, ⟨hyV, hyne⟩, rfl⟩
      exact ⟨⟨y, hyV, rfl⟩, fun heq ↦ hyne (h.injective heq)⟩
  rw [hdiff]
  exact hconn.image h h.continuous.continuousOn

/-- Local topological invariant: `x` has an open neighbourhood `U` inside which every smaller open
neighbourhood `V ∋ x` has `V \ {x}` partitioned into three nonempty pairwise disjoint open sets
(characterizes vertices of degree `≥ 3` in a finite graph). -/
def HasThreeWaySplit {Y : Type*} [TopologicalSpace Y] (x : Y) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
    ∀ V : Set Y, IsOpen V → x ∈ V → V ⊆ U →
      ∃ A B C : Set Y, IsOpen A ∧ IsOpen B ∧ IsOpen C ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        V \ {x} ⊆ A ∪ B ∪ C ∧
        ((V \ {x}) ∩ A).Nonempty ∧ ((V \ {x}) ∩ B).Nonempty ∧ ((V \ {x}) ∩ C).Nonempty

lemma HasThreeWaySplit.of_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (h : Y ≃ₜ Z) {x : Y} (hx : HasThreeWaySplit x) :
    HasThreeWaySplit (h x) := by
  obtain ⟨U, hU, hxU, hsplit⟩ := hx
  refine ⟨h '' U, h.isOpenMap U hU, ⟨x, hxU, rfl⟩, fun V hV hxV hVU ↦ ?_⟩
  have hsub : h ⁻¹' V ⊆ U := fun y hy ↦ by
    obtain ⟨u, huU, heq⟩ := hVU hy
    exact h.injective heq ▸ huU
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, hcov, hneA, hneB, hneC⟩ :=
    hsplit (h ⁻¹' V) (hV.preimage h.continuous) hxV hsub
  refine ⟨h '' A, h '' B, h '' C, h.isOpenMap A hA, h.isOpenMap B hB, h.isOpenMap C hC,
    hAB.image h.injective.injOn (Set.subset_univ _) (Set.subset_univ _),
    hAC.image h.injective.injOn (Set.subset_univ _) (Set.subset_univ _),
    hBC.image h.injective.injOn (Set.subset_univ _) (Set.subset_univ _),
    ?_, ?_, ?_, ?_⟩
  · intro z ⟨hzV, hzne⟩
    have hy : h.symm z ∈ h ⁻¹' V \ {x} :=
      ⟨by simpa using hzV, fun heq ↦ hzne (by
        have h1 : h.symm z = x := Set.mem_singleton_iff.mp heq
        have h2 : z = h x := by rw [← h.apply_symm_apply z, h1]
        exact Set.mem_singleton_iff.mpr h2)⟩
    rcases hcov hy with (h1 | h2) | h3
    · left; left; exact ⟨h.symm z, h1, h.apply_symm_apply z⟩
    · left; right; exact ⟨h.symm z, h2, h.apply_symm_apply z⟩
    · right; exact ⟨h.symm z, h3, h.apply_symm_apply z⟩
  · obtain ⟨y, ⟨hyV, hyne⟩, hyA⟩ := hneA
    exact ⟨h y, ⟨hyV, fun heq ↦ hyne (h.injective heq)⟩, ⟨y, hyA, rfl⟩⟩
  · obtain ⟨y, ⟨hyV, hyne⟩, hyB⟩ := hneB
    exact ⟨h y, ⟨hyV, fun heq ↦ hyne (h.injective heq)⟩, ⟨y, hyB, rfl⟩⟩
  · obtain ⟨y, ⟨hyV, hyne⟩, hyC⟩ := hneC
    exact ⟨h y, ⟨hyV, fun heq ↦ hyne (h.injective heq)⟩, ⟨y, hyC, rfl⟩⟩

/-- No interior edge point has a basis of connected punctured neighbourhoods. -/
lemma FinGraph.not_hasLocalConnectedPuncturedNbhd_edgePt {G : FinGraph} (e : G.E)
    (r : Ioo (0 : ℝ) 1) : ¬HasLocalConnectedPuncturedNbhd (FinGraph.Space.edgePt e r) := by
  intro hloc
  obtain ⟨V, hV, hrV, hVsub, hconn⟩ :=
    hloc (G.openEdge e) (FinGraph.isOpen_openEdge e) ⟨r, rfl⟩
  obtain ⟨ε, hε0, hlo, hhi, hIsub⟩ := G.exists_openEdgeInterval_subset hV hrV
  let A : Set G.Space := G.openEdgeInterval e 0 r.val
  let B : Set G.Space := G.openEdgeInterval e r.val 1
  have hA : IsOpen A := FinGraph.isOpen_openEdgeInterval e 0 r.val
  have hB : IsOpen B := FinGraph.isOpen_openEdgeInterval e r.val 1
  have hcov : V \ {FinGraph.Space.edgePt e r} ⊆ A ∪ B := by
    intro x ⟨hxV, hxne⟩
    obtain ⟨s, rfl⟩ := hVsub hxV
    have hsne : s.val ≠ r.val := fun heq ↦
      hxne (congrArg (FinGraph.Space.edgePt e) (Subtype.ext heq))
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · left; exact ⟨s, s.property.1, hlt, rfl⟩
    · right; exact ⟨s, hgt, s.property.2, rfl⟩
  have hneA : ((V \ {FinGraph.Space.edgePt e r}) ∩ A).Nonempty := by
    let s : Ioo (0 : ℝ) 1 := ⟨r.val - ε / 2, by linarith, by linarith [r.property.2]⟩
    refine ⟨FinGraph.Space.edgePt e s, ⟨hIsub ⟨s, by dsimp [s]; linarith, by dsimp [s]; linarith,
      rfl⟩, fun heq ↦ ?_⟩, ⟨s, s.property.1, by dsimp [s]; linarith, rfl⟩⟩
    have : s.val = r.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
    dsimp [s] at this; linarith
  have hneB : ((V \ {FinGraph.Space.edgePt e r}) ∩ B).Nonempty := by
    let s : Ioo (0 : ℝ) 1 := ⟨r.val + ε / 2, by linarith [r.property.1], by linarith⟩
    refine ⟨FinGraph.Space.edgePt e s, ⟨hIsub ⟨s, by dsimp [s]; linarith, by dsimp [s]; linarith,
      rfl⟩, fun heq ↦ ?_⟩, ⟨s, by dsimp [s]; linarith, s.property.2, rfl⟩⟩
    have : s.val = r.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
    dsimp [s] at this; linarith
  obtain ⟨x, _, hxA, hxB⟩ := hconn.isPreconnected A B hA hB hcov hneA hneB
  rcases hxA with ⟨s₁, _, hlt, rfl⟩
  rcases hxB with ⟨s₂, hgt, _, heq⟩
  have : s₁.val = s₂.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
  linarith

/-- Every degree-`1` vertex has a basis of connected punctured neighbourhoods. -/
lemma FinGraph.hasLocalConnectedPuncturedNbhd_vtx_of_deg_eq_one {G : FinGraph} {v : G.V}
    (hdeg : G.deg v = 1) : HasLocalConnectedPuncturedNbhd (FinGraph.Space.vtx v) := by
  obtain ⟨e₀, hdir, hother⟩ := G.leaf_unique_edge hdeg
  intro U hU hvU
  obtain ⟨δ, hδ0, hδ2, hsub⟩ := G.exists_starNbhd_subset hU hvU
  refine ⟨G.starNbhd v δ, FinGraph.isOpen_starNbhd v hδ0 (by linarith), rfl, hsub, ?_⟩
  rcases hdir with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · have heq : G.starNbhd v δ \ {FinGraph.Space.vtx v} = G.openEdgeInterval e₀ 0 δ := by
      ext x
      cases x with
      | vtx u =>
        simp only [Set.mem_sdiff, FinGraph.starNbhd, Set.mem_singleton_iff,
          FinGraph.openEdgeInterval, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl, hne⟩; exact (hne rfl).elim
        · rintro ⟨_, _, _, hr⟩; exact nomatch hr
      | edgePt e r =>
        simp only [Set.mem_sdiff, FinGraph.starNbhd, Set.mem_singleton_iff,
          FinGraph.openEdgeInterval, Set.mem_ofPred_eq, reduceCtorEq, not_false_eq_true, and_true]
        constructor
        · rintro (⟨hse, hlt⟩ | ⟨hte, _⟩)
          · have he : e = e₀ := by
              by_contra hne; exact (hother e hne).1 hse
            subst he; exact ⟨r, r.property.1, hlt, rfl⟩
          · have he : e = e₀ := by
              by_contra hne; exact (hother e hne).2 hte
            subst he; exact (ht hte).elim
        · rintro ⟨s, _, hlt, heq⟩
          obtain ⟨rfl, rfl⟩ := FinGraph.Space.edgePt.inj heq
          exact Or.inl ⟨hs, hlt⟩
    rw [heq]
    exact FinGraph.isConnected_openEdgeInterval e₀ le_rfl hδ0 (by linarith)
  · have heq : G.starNbhd v δ \ {FinGraph.Space.vtx v} = G.openEdgeInterval e₀ (1 - δ) 1 := by
      ext x
      cases x with
      | vtx u =>
        simp only [Set.mem_sdiff, FinGraph.starNbhd, Set.mem_singleton_iff,
          FinGraph.openEdgeInterval, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl, hne⟩; exact (hne rfl).elim
        · rintro ⟨_, _, _, hr⟩; exact nomatch hr
      | edgePt e r =>
        simp only [Set.mem_sdiff, FinGraph.starNbhd, Set.mem_singleton_iff,
          FinGraph.openEdgeInterval, Set.mem_ofPred_eq, reduceCtorEq, not_false_eq_true, and_true]
        constructor
        · rintro (⟨hse, _⟩ | ⟨hte, hlt⟩)
          · have he : e = e₀ := by
              by_contra hne; exact (hother e hne).1 hse
            subst he; exact (hs hse).elim
          · have he : e = e₀ := by
              by_contra hne; exact (hother e hne).2 hte
            subst he; exact ⟨r, hlt, r.property.2, rfl⟩
        · rintro ⟨s, hlt, _, heq⟩
          obtain ⟨rfl, rfl⟩ := FinGraph.Space.edgePt.inj heq
          exact Or.inr ⟨ht, hlt⟩
    rw [heq]
    exact FinGraph.isConnected_openEdgeInterval e₀ (by linarith) (by linarith) le_rfl

/-- Helper: a connected set covered by three pairwise disjoint open sets lies wholly inside one
of them. -/
lemma isConnected_subset_of_triple_open {Y : Type*} [TopologicalSpace Y] {K A B C : Set Y}
    (hK : IsConnected K) (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : K ⊆ A ∪ B ∪ C) : K ⊆ A ∨ K ⊆ B ∨ K ⊆ C := by
  have h1 : K ⊆ A ∨ K ⊆ B ∪ C := by
    by_contra h
    push Not at h
    rcases h with ⟨hnotA, hnotBC⟩
    have hneA : (K ∩ A).Nonempty := by
      obtain ⟨x, hxK, hxnotBC⟩ := Set.not_subset.mp hnotBC
      rcases hcov hxK with (hxA | hxB) | hxC
      · exact ⟨x, hxK, hxA⟩
      · exact (hxnotBC (Or.inl hxB)).elim
      · exact (hxnotBC (Or.inr hxC)).elim
    have hneBC : (K ∩ (B ∪ C)).Nonempty := by
      obtain ⟨x, hxK, hxnotA⟩ := Set.not_subset.mp hnotA
      rcases hcov hxK with (hxA | hxB) | hxC
      · exact (hxnotA hxA).elim
      · exact ⟨x, hxK, Or.inl hxB⟩
      · exact ⟨x, hxK, Or.inr hxC⟩
    have hcov' : K ⊆ A ∪ (B ∪ C) := by
      intro x hx
      rcases hcov hx with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨x, _, hxA, hxB | hxC⟩ := hK.isPreconnected A (B ∪ C) hA (hB.union hC) hcov' hneA hneBC
    · exact Set.disjoint_left.mp hAB hxA hxB
    · exact Set.disjoint_left.mp hAC hxA hxC
  rcases h1 with hKA | hKBC
  · exact Or.inl hKA
  · right
    by_contra h
    push Not at h
    rcases h with ⟨hnotB, hnotC⟩
    have hneB : (K ∩ B).Nonempty := by
      obtain ⟨x, hxK, hxnotC⟩ := Set.not_subset.mp hnotC
      rcases hKBC hxK with hxB | hxC
      · exact ⟨x, hxK, hxB⟩
      · exact (hxnotC hxC).elim
    have hneC : (K ∩ C).Nonempty := by
      obtain ⟨x, hxK, hxnotB⟩ := Set.not_subset.mp hnotB
      rcases hKBC hxK with hxB | hxC
      · exact (hxnotB hxB).elim
      · exact ⟨x, hxK, hxC⟩
    obtain ⟨x, _, hxB, hxC⟩ := hK.isPreconnected B C hB hC hKBC hneB hneC
    exact Set.disjoint_left.mp hBC hxB hxC

/-- No interior edge point admits a three-way punctured neighbourhood split. -/
lemma FinGraph.not_hasThreeWaySplit_edgePt {G : FinGraph} (e : G.E) (r : Ioo (0 : ℝ) 1) :
    ¬HasThreeWaySplit (FinGraph.Space.edgePt e r) := by
  rintro ⟨U, hU, hrU, hsplit⟩
  obtain ⟨ε, hε0, hlo, hhi, hVsub⟩ := G.exists_openEdgeInterval_subset hU hrU
  let V : Set G.Space := G.openEdgeInterval e (r.val - ε) (r.val + ε)
  have hV : IsOpen V := FinGraph.isOpen_openEdgeInterval e (r.val - ε) (r.val + ε)
  have hrV : FinGraph.Space.edgePt e r ∈ V := ⟨r, by linarith, by linarith, rfl⟩
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, hcov, hneA, hneB, hneC⟩ :=
    hsplit V hV hrV hVsub
  let L : Set G.Space := G.openEdgeInterval e (r.val - ε) r.val
  let R : Set G.Space := G.openEdgeInterval e r.val (r.val + ε)
  have hLconn : IsConnected L :=
    FinGraph.isConnected_openEdgeInterval e hlo (by linarith) r.property.2.le
  have hRconn : IsConnected R :=
    FinGraph.isConnected_openEdgeInterval e r.property.1.le (by linarith) hhi
  have hVdiff : V \ {FinGraph.Space.edgePt e r} = L ∪ R := by
    ext x
    constructor
    · rintro ⟨⟨s, hs1, hs2, rfl⟩, hne⟩
      have hsne : s.val ≠ r.val := fun heq ↦
        hne (congrArg (FinGraph.Space.edgePt e) (Subtype.ext heq))
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · exact Or.inl ⟨s, hs1, hlt, rfl⟩
      · exact Or.inr ⟨s, hgt, hs2, rfl⟩
    · rintro (⟨s, hs1, hs2, rfl⟩ | ⟨s, hs1, hs2, rfl⟩)
      · refine ⟨⟨s, hs1, by linarith, rfl⟩, fun heq ↦ ?_⟩
        have : s.val = r.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
        linarith
      · refine ⟨⟨s, by linarith, hs2, rfl⟩, fun heq ↦ ?_⟩
        have : s.val = r.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
        linarith
  have hLsub : L ⊆ A ∪ B ∪ C := fun x hx ↦ hcov (hVdiff.symm ▸ Or.inl hx)
  have hRsub : R ⊆ A ∪ B ∪ C := fun x hx ↦ hcov (hVdiff.symm ▸ Or.inr hx)
  have hL := isConnected_subset_of_triple_open hLconn hA hB hC hAB hAC hBC hLsub
  have hR := isConnected_subset_of_triple_open hRconn hA hB hC hAB hAC hBC hRsub
  rw [hVdiff] at hneA hneB hneC
  rcases hL with hLA | hLB | hLC <;> rcases hR with hRA | hRB | hRC
  · obtain ⟨x, hxL | hxR, hxB⟩ := hneB
    · exact Set.disjoint_left.mp hAB (hLA hxL) hxB
    · exact Set.disjoint_left.mp hAB (hRA hxR) hxB
  · obtain ⟨x, hxL | hxR, hxC⟩ := hneC
    · exact Set.disjoint_left.mp hAC (hLA hxL) hxC
    · exact Set.disjoint_left.mp hBC (hRB hxR) hxC
  · obtain ⟨x, hxL | hxR, hxB⟩ := hneB
    · exact Set.disjoint_left.mp hAB (hLA hxL) hxB
    · exact Set.disjoint_left.mp hBC hxB (hRC hxR)
  · obtain ⟨x, hxL | hxR, hxC⟩ := hneC
    · exact Set.disjoint_left.mp hBC (hLB hxL) hxC
    · exact Set.disjoint_left.mp hAC (hRA hxR) hxC
  · obtain ⟨x, hxL | hxR, hxA⟩ := hneA
    · exact Set.disjoint_left.mp hAB hxA (hLB hxL)
    · exact Set.disjoint_left.mp hAB hxA (hRB hxR)
  · obtain ⟨x, hxL | hxR, hxA⟩ := hneA
    · exact Set.disjoint_left.mp hAB hxA (hLB hxL)
    · exact Set.disjoint_left.mp hAC hxA (hRC hxR)
  · obtain ⟨x, hxL | hxR, hxB⟩ := hneB
    · exact Set.disjoint_left.mp hBC hxB (hLC hxL)
    · exact Set.disjoint_left.mp hAB (hRA hxR) hxB
  · obtain ⟨x, hxL | hxR, hxA⟩ := hneA
    · exact Set.disjoint_left.mp hAC hxA (hLC hxL)
    · exact Set.disjoint_left.mp hAB hxA (hRB hxR)
  · obtain ⟨x, hxL | hxR, hxA⟩ := hneA
    · exact Set.disjoint_left.mp hAC hxA (hLC hxL)
    · exact Set.disjoint_left.mp hAC hxA (hRC hxR)

/-- Origin vertex of a directed dart `(e, b)` (`src e` for `false`, `tgt e` for `true`). -/
def FinGraph.dartOrigin {G : FinGraph} (d : G.E × Bool) : G.V :=
  if d.2 = false then G.src d.1 else G.tgt d.1

/-- Destination vertex of a directed dart `(e, b)` (`tgt e` for `false`, `src e` for `true`). -/
def FinGraph.dartDest {G : FinGraph} (d : G.E × Bool) : G.V :=
  if d.2 = false then G.tgt d.1 else G.src d.1

/-- The number of darts originating at `v` equals `G.deg v`. -/
lemma FinGraph.card_dartOrigin_eq_deg (G : FinGraph) (v : G.V) :
    Fintype.card {d : G.E × Bool // G.dartOrigin d = v} = G.deg v := by
  let eEquiv : {d : G.E × Bool // G.dartOrigin d = v} ≃
      {e : G.E // G.src e = v} ⊕ {e : G.E // G.tgt e = v} :=
    { toFun := fun ⟨⟨e, b⟩, hb⟩ ↦ by
        cases b with
        | false => exact Sum.inl ⟨e, by simpa [FinGraph.dartOrigin] using hb⟩
        | true => exact Sum.inr ⟨e, by simpa [FinGraph.dartOrigin] using hb⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨e, hs⟩ => ⟨(e, false), by simpa [FinGraph.dartOrigin] using hs⟩
        | Sum.inr ⟨e, ht⟩ => ⟨(e, true), by simpa [FinGraph.dartOrigin] using ht⟩
      left_inv := fun ⟨⟨e, b⟩, _⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum]
  unfold FinGraph.deg
  simp only [Fintype.card_subtype]

/-- Every vertex of degree at least `3` admits a three-way punctured neighbourhood split. -/
lemma FinGraph.hasThreeWaySplit_vtx_of_three_le_deg {G : FinGraph} {v : G.V}
    (hdeg : 3 ≤ G.deg v) : HasThreeWaySplit (FinGraph.Space.vtx v) := by
  let H := {d : G.E × Bool // G.dartOrigin d = v}
  have hcard : 3 ≤ Fintype.card H := by
    rw [G.card_dartOrigin_eq_deg v]; exact hdeg
  let eqH : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let h₁ : H := eqH.symm ⟨0, by omega⟩
  let h₂ : H := eqH.symm ⟨1, by omega⟩
  let h₃ : H := eqH.symm ⟨2, by omega⟩
  have h12 : h₁ ≠ h₂ := fun heq ↦ by
    have := congrArg (fun x ↦ (eqH x).val) heq
    simp [h₁, h₂] at this
  have h13 : h₁ ≠ h₃ := fun heq ↦ by
    have := congrArg (fun x ↦ (eqH x).val) heq
    simp [h₁, h₃] at this
  have h23 : h₂ ≠ h₃ := fun heq ↦ by
    have := congrArg (fun x ↦ (eqH x).val) heq
    simp [h₂, h₃] at this
  let ray : H → Set G.Space := fun h ↦
    if h.val.2 = false then G.openEdgeInterval h.val.1 0 (1 / 3)
    else G.openEdgeInterval h.val.1 (2 / 3) 1
  have hray_open : ∀ h : H, IsOpen (ray h) := fun h ↦ by
    dsimp only [ray]; split_ifs <;> exact FinGraph.isOpen_openEdgeInterval _ _ _
  have hray_disj : ∀ a b : H, a ≠ b → Disjoint (ray a) (ray b) := fun a b hab ↦ by
    rw [Set.disjoint_left]
    intro x hxa hxb
    dsimp only [ray] at hxa hxb
    cases ha2 : a.val.2 <;> cases hb2 : b.val.2
    · rw [ha2] at hxa; rw [hb2] at hxb
      simp only [↓reduceIte] at hxa hxb
      rcases hxa with ⟨r₁, _, _, rfl⟩
      rcases hxb with ⟨r₂, _, _, heq⟩
      have he1 : a.val.1 = b.val.1 := (FinGraph.Space.edgePt.inj heq).1
      exact hab (Subtype.ext (Prod.ext he1 (ha2.trans hb2.symm)))
    · rw [ha2] at hxa; rw [hb2] at hxb
      simp only [↓reduceIte, Bool.true_eq_false] at hxa hxb
      rcases hxa with ⟨r₁, _, hlt, rfl⟩
      rcases hxb with ⟨r₂, hgt, _, heq⟩
      have : r₁.val = r₂.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
      linarith
    · rw [ha2] at hxa; rw [hb2] at hxb
      simp only [↓reduceIte, Bool.true_eq_false] at hxa hxb
      rcases hxa with ⟨r₁, hgt, _, rfl⟩
      rcases hxb with ⟨r₂, _, hlt, heq⟩
      have : r₁.val = r₂.val := congrArg Subtype.val (FinGraph.Space.edgePt.inj heq).2
      linarith
    · rw [ha2] at hxa; rw [hb2] at hxb
      simp only [Bool.true_eq_false, ↓reduceIte] at hxa hxb
      rcases hxa with ⟨r₁, _, _, rfl⟩
      rcases hxb with ⟨r₂, _, _, heq⟩
      have he1 : a.val.1 = b.val.1 := (FinGraph.Space.edgePt.inj heq).1
      exact hab (Subtype.ext (Prod.ext he1 (ha2.trans hb2.symm)))
  refine ⟨G.starNbhd v (1 / 3), FinGraph.isOpen_starNbhd v (by norm_num) (by norm_num), rfl,
    fun V hV hvV hVU ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ2, hδsub⟩ := G.exists_starNbhd_subset hV hvV
  let δ' : ℝ := min δ (1 / 4)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hδ'lt : δ' < 1 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmeet : ∀ h : H, ((V \ {FinGraph.Space.vtx v}) ∩ ray h).Nonempty := fun h ↦ by
    cases hb : h.val.2
    · have hs : G.src h.val.1 = v := by
        have hp := h.property; simp only [FinGraph.dartOrigin, hb, ↓reduceIte] at hp; exact hp
      let s : Ioo (0 : ℝ) 1 := ⟨δ' / 2, by linarith, by linarith⟩
      refine ⟨FinGraph.Space.edgePt h.val.1 s, ⟨hδsub (Or.inl ⟨hs, by dsimp [s]; linarith⟩),
        by simp⟩, ?_⟩
      dsimp only [ray]; rw [hb]; simp only [↓reduceIte]
      exact ⟨s, s.property.1, by dsimp [s]; linarith, rfl⟩
    · have ht : G.tgt h.val.1 = v := by
        have hp := h.property
        simp only [FinGraph.dartOrigin, hb, Bool.true_eq_false, ↓reduceIte] at hp; exact hp
      let s : Ioo (0 : ℝ) 1 := ⟨1 - δ' / 2, by linarith, by linarith⟩
      refine ⟨FinGraph.Space.edgePt h.val.1 s, ⟨hδsub (Or.inr ⟨ht, by dsimp [s]; linarith⟩),
        by simp⟩, ?_⟩
      dsimp only [ray]; rw [hb]; simp only [Bool.true_eq_false, ↓reduceIte]
      exact ⟨s, by dsimp [s]; linarith, s.property.2, rfl⟩
  let A : Set G.Space := ray h₁
  let B : Set G.Space := ray h₂
  let C : Set G.Space := ⋃ (h : H) (_ : h ≠ h₁ ∧ h ≠ h₂), ray h
  have hC_open : IsOpen C := isOpen_iUnion fun h ↦ isOpen_iUnion fun _ ↦ hray_open h
  have hAC : Disjoint A C := by
    rw [Set.disjoint_iUnion_right]
    intro h; rw [Set.disjoint_iUnion_right]
    rintro ⟨hh1, _⟩; exact hray_disj h₁ h hh1.symm
  have hBC : Disjoint B C := by
    rw [Set.disjoint_iUnion_right]
    intro h; rw [Set.disjoint_iUnion_right]
    rintro ⟨_, hh2⟩; exact hray_disj h₂ h hh2.symm
  have hcov : V \ {FinGraph.Space.vtx v} ⊆ A ∪ B ∪ C := by
    intro x ⟨hxV, hxne⟩
    have hxU : x ∈ G.starNbhd v (1 / 3) := hVU hxV
    cases x with
    | vtx u =>
      have hu : u = v := hxU
      subst hu; exact (hxne rfl).elim
    | edgePt e r =>
      have hex : ∃ h : H, FinGraph.Space.edgePt e r ∈ ray h := by
        rcases hxU with ⟨hs, hlt⟩ | ⟨ht, hlt⟩
        · refine ⟨⟨(e, false), by simp [FinGraph.dartOrigin, hs]⟩, ?_⟩
          dsimp only [ray]; simp only [↓reduceIte]
          exact ⟨r, r.property.1, hlt, rfl⟩
        · refine ⟨⟨(e, true), by simp [FinGraph.dartOrigin, ht]⟩, ?_⟩
          dsimp only [ray]; simp only [Bool.true_eq_false, ↓reduceIte]
          exact ⟨r, by linarith, r.property.2, rfl⟩
      obtain ⟨h, hxray⟩ := hex
      by_cases hh1 : h = h₁
      · subst hh1; left; left; exact hxray
      · by_cases hh2 : h = h₂
        · subst hh2; left; right; exact hxray
        · right; exact Set.mem_iUnion₂.mpr ⟨h, ⟨hh1, hh2⟩, hxray⟩
  refine ⟨A, B, C, hray_open h₁, hray_open h₂, hC_open, hray_disj h₁ h₂ h12, hAC, hBC, hcov,
    hmeet h₁, hmeet h₂, ?_⟩
  obtain ⟨x, hxV, hx3⟩ := hmeet h₃
  exact ⟨x, hxV, Set.mem_iUnion₂.mpr ⟨h₃, ⟨h13.symm, h23.symm⟩, hx3⟩⟩

/-- Every non-subsingleton connected homogeneous finite multigraph has at least one edge and is
`2`-regular (`deg v = 2` for every vertex `v`). -/
lemma FinGraph.deg_eq_two_of_homogeneous (G : FinGraph) [PreconnectedSpace G.Space]
    [HomogeneousSpace G.Space] (hns : ¬Subsingleton G.Space) :
    Nonempty G.E ∧ ∀ v : G.V, G.deg v = 2 := by
  have hneE : Nonempty G.E := by
    by_contra hemp
    have hE0 : IsEmpty G.E := not_nonempty_iff.mp hemp
    have hdiscr : ∀ x : G.Space, IsClopen ({x} : Set G.Space) := fun x ↦ by
      constructor
      · rw [FinGraph.isClosed_iff]; intro e; exact hE0.elim e
      · rw [FinGraph.isOpen_iff]; intro e; exact hE0.elim e
    apply hns
    refine ⟨fun a b ↦ ?_⟩
    rcases isClopen_iff.mp (hdiscr a) with h0 | huniv
    · exfalso; have : a ∈ (∅ : Set G.Space) := h0 ▸ Set.mem_singleton a; exact this
    · have : b ∈ ({a} : Set G.Space) := huniv ▸ Set.mem_univ b
      exact (Set.mem_singleton_iff.mp this).symm
  refine ⟨hneE, fun v ↦ ?_⟩
  let e₀ : G.E := Classical.arbitrary G.E
  let m : G.Space := FinGraph.Space.edgePt e₀ ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.out (FinGraph.Space.vtx v) m
  have hne0 : G.deg v ≠ 0 := by
    intro h0
    have hno : ∀ e : G.E, G.src e ≠ v ∧ G.tgt e ≠ v := fun e ↦ by
      unfold FinGraph.deg at h0
      constructor
      · intro hs
        have : 1 ≤ (Finset.univ.filter fun e' : G.E ↦ G.src e' = v).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩⟩
        omega
      · intro ht
        have : 1 ≤ (Finset.univ.filter fun e' : G.E ↦ G.tgt e' = v).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht⟩⟩
        omega
    have hopen : IsOpen ({FinGraph.Space.vtx v} : Set G.Space) := by
      rw [FinGraph.isOpen_iff]
      intro e
      have hem : G.edge e ⁻¹' {FinGraph.Space.vtx v} = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0', h1'⟩
        · rw [FinGraph.edge_zero]; intro h; exact (hno e).1 (FinGraph.Space.vtx.inj h)
        · rw [FinGraph.edge_one]; intro h; exact (hno e).2 (FinGraph.Space.vtx.inj h)
        · rw [FinGraph.edge_of_mem_Ioo e h0' h1']; exact fun h ↦ nomatch h
      rw [hem]; exact isOpen_empty
    have hclopen : IsClopen ({FinGraph.Space.vtx v} : Set G.Space) := ⟨isClosed_singleton, hopen⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have : FinGraph.Space.vtx v ∈ (∅ : Set G.Space) := hemp ▸ Set.mem_singleton _
      exact this
    · apply hns
      refine ⟨fun a b ↦ ?_⟩
      have ha : a = FinGraph.Space.vtx v := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ a)
      have hb : b = FinGraph.Space.vtx v := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ b)
      exact ha.trans hb.symm
  have hne1 : G.deg v ≠ 1 := by
    intro h1
    have hloc := (G.hasLocalConnectedPuncturedNbhd_vtx_of_deg_eq_one h1).of_homeomorph φ
    rw [hφ] at hloc
    exact G.not_hasLocalConnectedPuncturedNbhd_edgePt e₀ ⟨1 / 2, by norm_num, by norm_num⟩ hloc
  have hlt3 : ¬(3 ≤ G.deg v) := by
    intro h3
    have hsp := (G.hasThreeWaySplit_vtx_of_three_le_deg h3).of_homeomorph φ
    rw [hφ] at hsp
    exact G.not_hasThreeWaySplit_edgePt e₀ ⟨1 / 2, by norm_num, by norm_num⟩ hsp
  omega

/-- Reversing a directed dart `(e, b) ↦ (e, !b)`. -/
def FinGraph.dartRev (G : FinGraph) : Equiv.Perm (G.E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl

/-- On a `2`-regular finite multigraph, the unique fixed-point-free involution swapping the two
darts originating at each vertex. -/
lemma FinGraph.exists_dartTurn_of_two_regular (G : FinGraph) (hreg : ∀ v : G.V, G.deg v = 2) :
    ∃ turn : Equiv.Perm (G.E × Bool),
      (∀ d, G.dartOrigin (turn d) = G.dartOrigin d) ∧
      (∀ d, turn d ≠ d) ∧
      (∀ d, turn (turn d) = d) ∧
      (∀ d d', G.dartOrigin d' = G.dartOrigin d → d' = d ∨ d' = turn d) := by
  have hex : ∀ d : G.E × Bool, ∃ d' : G.E × Bool,
      d' ≠ d ∧ G.dartOrigin d' = G.dartOrigin d ∧
      ∀ d'' : G.E × Bool, G.dartOrigin d'' = G.dartOrigin d → d'' = d ∨ d'' = d' := fun d ↦ by
    let S : Finset (G.E × Bool) := Finset.univ.filter fun x ↦ G.dartOrigin x = G.dartOrigin d
    have hcardS : S.card = 2 := by
      have hc := G.card_dartOrigin_eq_deg (G.dartOrigin d)
      rw [hreg] at hc
      simpa only [S, Fintype.card_subtype] using hc
    have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩
    have hcard_erase : (S.erase d).card = 1 := by
      rw [Finset.card_erase_of_mem hdS, hcardS]
    obtain ⟨d', hd'eq⟩ := Finset.card_eq_one.mp hcard_erase
    have hd'mem : d' ∈ S.erase d := by rw [hd'eq]; exact Finset.mem_singleton_self d'
    have hd'ne : d' ≠ d := (Finset.mem_erase.mp hd'mem).1
    have hd'orig : G.dartOrigin d' = G.dartOrigin d :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp hd'mem).2).2
    refine ⟨d', hd'ne, hd'orig, fun d'' hd'' ↦ ?_⟩
    by_cases hEq : d'' = d
    · exact Or.inl hEq
    · right
      have hm : d'' ∈ S.erase d :=
        Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ d'', hd''⟩⟩
      rw [hd'eq] at hm
      exact Finset.mem_singleton.mp hm
  choose f hf_ne hf_orig hf_uniq using hex
  have hf_inv : ∀ d, f (f d) = d := fun d ↦ by
    rcases hf_uniq (f d) d (hf_orig d).symm with h1 | h2
    · exact (hf_ne d h1.symm).elim
    · exact h2.symm
  refine ⟨⟨f, f, hf_inv, hf_inv⟩, hf_orig, hf_ne, hf_inv, hf_uniq⟩

/-- No orbit of `rev.trans turn` contains both a dart `d` and its reverse `rev d` when `rev` and
`turn` are fixed-point-free involutions. -/
lemma perm_zpow_ne_invol {α : Type*} (rev turn : Equiv.Perm α)
    (hrev_inv : ∀ x, rev (rev x) = x) (hrev_ne : ∀ x, rev x ≠ x)
    (hturn_inv : ∀ x, turn (turn x) = x) (hturn_ne : ∀ x, turn x ≠ x) :
    ∀ (x : α) (k : ℤ), ((rev.trans turn) ^ k) x ≠ rev x := by
  let nxt : Equiv.Perm α := rev.trans turn
  have hnxt_symm : ∀ x, nxt.symm x = rev (turn x) := fun x ↦ by
    apply nxt.injective
    rw [Equiv.apply_symm_apply]
    change x = turn (rev (rev (turn x)))
    rw [hrev_inv, hturn_inv]
  have hconj1 : ∀ x, rev (nxt x) = nxt⁻¹ (rev x) := fun x ↦ by
    change rev (turn (rev x)) = nxt.symm (rev x)
    rw [hnxt_symm]
  have hconj_inv : ∀ x, rev (nxt⁻¹ x) = nxt (rev x) := fun x ↦ by
    have := congrArg rev (hconj1 (rev x))
    rw [hrev_inv, hrev_inv] at this
    exact this.symm
  have hconj_zpow : ∀ (k : ℤ) (x : α), rev ((nxt ^ k) x) = (nxt ^ (-k)) (rev x) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have h1 : (nxt ^ ((n : ℤ) + 1)) x = nxt ((nxt ^ (n : ℤ)) x) := by
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      have h2 : (nxt ^ (-((n : ℤ) + 1))) (rev x) = nxt⁻¹ ((nxt ^ (-(n : ℤ))) (rev x)) := by
        rw [show -((n : ℤ) + 1) = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
      rw [h1, hconj1, ih, ← h2]
    | pred n ih =>
      intro x
      have h1 : (nxt ^ (-(n : ℤ) - 1)) x = nxt⁻¹ ((nxt ^ (-(n : ℤ))) x) := by
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
      have h2 : (nxt ^ (-(-(n : ℤ) - 1))) (rev x) = nxt ((nxt ^ (-(-(n : ℤ)))) (rev x)) := by
        rw [show -(-(n : ℤ) - 1) = 1 + -(-(n : ℤ)) by omega, zpow_add, zpow_one,
          Equiv.Perm.mul_apply]
      rw [h1, hconj_inv, ih, ← h2]
  intro x k hk
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · let y := (nxt ^ m) x
    have hfix : rev y = y := by
      dsimp only [y]
      rw [hconj_zpow, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
        show -m + (m + m) = m by omega]
    exact hrev_ne y hfix
  · let y := (nxt ^ m) x
    have hfix : rev (nxt y) = y := by
      have hstep : nxt y = (nxt ^ (m + 1)) x := by
        dsimp only [y]; rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      rw [hstep, hconj_zpow, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
        show -(m + 1) + (2 * m + 1) = m by omega]
    have hturn_fix : turn (rev y) = rev y := by
      have := congrArg rev hfix
      rw [hrev_inv] at this
      exact this
    exact hturn_ne (rev y) hturn_fix

/-- Every connected `2`-regular finite multigraph with at least one edge is a single directed
cycle of `p ≥ 1` vertices and `p` edges. -/
lemma FinGraph.twoRegular_cycle_equiv (G : FinGraph) [PreconnectedSpace G.Space] [Nonempty G.E]
    (hreg : ∀ v : G.V, G.deg v = 2) :
    ∃ (p : ℕ) (hp : 0 < p) (eEquiv : Fin p ≃ G.E) (vEquiv : Fin p ≃ G.V) (dir : Fin p → Bool),
      ∀ k : Fin p,
        let k' : Fin p := ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩
        (dir k = false → G.src (eEquiv k) = vEquiv k ∧ G.tgt (eEquiv k) = vEquiv k') ∧
        (dir k = true → G.tgt (eEquiv k) = vEquiv k ∧ G.src (eEquiv k) = vEquiv k') := by
  obtain ⟨turn, hturn_orig, hturn_ne, hturn_inv, hturn_uniq⟩ :=
    G.exists_dartTurn_of_two_regular hreg
  let rev : Equiv.Perm (G.E × Bool) := G.dartRev
  have hrev_inv : ∀ d, rev (rev d) = d := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hrev_ne : ∀ d, rev d ≠ d := fun ⟨_, b⟩ h ↦ by
    have := congrArg Prod.snd h; cases b <;> simp [rev, FinGraph.dartRev] at this
  have hrev_orig : ∀ d, G.dartOrigin (rev d) = G.dartDest d := fun ⟨_, b⟩ ↦ by
    cases b <;> rfl
  let nxt : Equiv.Perm (G.E × Bool) := rev.trans turn
  have hnxt_apply : ∀ d, nxt d = turn (rev d) := fun _ ↦ rfl
  have hnxt_orig : ∀ d, G.dartOrigin (nxt d) = G.dartDest d := fun d ↦ by
    rw [hnxt_apply, hturn_orig, hrev_orig]
  have hnxt_symm : ∀ d, nxt.symm d = rev (turn d) := fun d ↦ by
    apply nxt.injective
    rw [Equiv.apply_symm_apply, hnxt_apply, hrev_inv, hturn_inv]
  have hno_rev : ∀ (d : G.E × Bool) (k : ℤ), (nxt ^ k) d ≠ rev d :=
    perm_zpow_ne_invol rev turn hrev_inv hrev_ne hturn_inv hturn_ne
  let d₀ : G.E × Bool := (Classical.arbitrary G.E, false)
  have hex_per : ∃ k : ℕ, 0 < k ∧ (nxt ^ (k : ℤ)) d₀ = d₀ := by
    refine ⟨orderOf nxt, orderOf_pos nxt, ?_⟩
    rw [zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let p : ℕ := Nat.find hex_per
  have hp_spec : 0 < p ∧ (nxt ^ (p : ℤ)) d₀ = d₀ := Nat.find_spec hex_per
  have hp_pos : 0 < p := hp_spec.1
  have hp_eq : (nxt ^ (p : ℤ)) d₀ = d₀ := hp_spec.2
  have hp_min : ∀ k : ℕ, 0 < k → k < p → (nxt ^ (k : ℤ)) d₀ ≠ d₀ := fun k hk0 hkp ↦
    fun heq ↦ Nat.find_min hex_per hkp ⟨hk0, heq⟩
  let seq : Fin p → G.E × Bool := fun k ↦ (nxt ^ (k.val : ℤ)) d₀
  have hseq_succ : ∀ k : Fin p,
      seq ⟨(k.val + 1) % p, Nat.mod_lt _ hp_pos⟩ = nxt (seq k) := fun k ↦ by
    dsimp only [seq]
    by_cases hlt : k.val + 1 < p
    · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one, add_comm, zpow_one_add,
        Equiv.Perm.mul_apply]
    · have heq : k.val + 1 = p := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero, zpow_zero, Equiv.Perm.one_apply]
      have h1 : nxt ((nxt ^ (k.val : ℤ)) d₀) = (nxt ^ (p : ℤ)) d₀ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
          show (1 : ℤ) + (k.val : ℤ) = (p : ℤ) by omega]
      rw [h1, hp_eq]
  have hseq_pred : ∀ k : Fin p,
      seq ⟨(k.val + p - 1) % p, Nat.mod_lt _ hp_pos⟩ = nxt.symm (seq k) := fun k ↦ by
    apply nxt.injective
    rw [Equiv.apply_symm_apply, ← hseq_succ]
    congr 1; apply Fin.ext; dsimp only
    have hk := k.isLt
    by_cases hk0 : k.val = 0
    · have h1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hk0, zero_add, h1, Nat.sub_add_cancel hp_pos, Nat.mod_self]
    · have h1 : (k.val + p - 1) % p = k.val - 1 := by
        have : k.val + p - 1 = (k.val - 1) + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
  have he_inj : Injective (fun k : Fin p ↦ (seq k).1) := by
    intro i j hij
    have hcases : seq i = seq j ∨ seq i = rev (seq j) := by
      cases hb1 : (seq i).2 <;> cases hb2 : (seq j).2
      · left; exact Prod.ext hij (hb1.trans hb2.symm)
      · right; exact Prod.ext hij (by simp [rev, FinGraph.dartRev, hb1, hb2])
      · right; exact Prod.ext hij (by simp [rev, FinGraph.dartRev, hb1, hb2])
      · left; exact Prod.ext hij (hb1.trans hb2.symm)
    rcases hcases with heq | hrev_eq
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · apply hp_min (j.val - i.val) (by omega) (by omega)
        have hstep : (nxt ^ ((j.val - i.val : ℕ) : ℤ)) d₀ =
            (nxt ^ (-(i.val : ℤ))) (seq j) := by
          dsimp only [seq]; rw [← Equiv.Perm.mul_apply, ← zpow_add,
            show -(i.val : ℤ) + (j.val : ℤ) = ((j.val - i.val : ℕ) : ℤ) by omega]
        rw [hstep, ← heq]; dsimp only [seq]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
      · apply hp_min (i.val - j.val) (by omega) (by omega)
        have hstep : (nxt ^ ((i.val - j.val : ℕ) : ℤ)) d₀ =
            (nxt ^ (-(j.val : ℤ))) (seq i) := by
          dsimp only [seq]; rw [← Equiv.Perm.mul_apply, ← zpow_add,
            show -(j.val : ℤ) + (i.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega]
        rw [hstep, heq]; dsimp only [seq]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    · exfalso
      apply hno_rev (seq j) ((i.val : ℤ) - (j.val : ℤ))
      dsimp only [seq]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      exact hrev_eq
  have hv_surj : Surjective (fun k : Fin p ↦ G.dartOrigin (seq k)) := by
    intro v
    have hreach := G.graphReach_of_preconnected (G.dartOrigin d₀) v
    have hinit : ∃ k : Fin p, G.dartOrigin (seq k) = G.dartOrigin d₀ :=
      ⟨⟨0, hp_pos⟩, by simp [seq]⟩
    induction hreach with
    | refl => exact hinit
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      dsimp only at hk
      obtain ⟨e, _, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := hstep
      · let d : G.E × Bool := (e, false)
        have hd_orig : G.dartOrigin d = G.dartOrigin (seq k) := by
          rw [hk]; simpa [d, FinGraph.dartOrigin] using hs
        rcases hturn_uniq (seq k) d hd_orig with hdeq | hdt
        · refine ⟨⟨(k.val + 1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          dsimp only; rw [hseq_succ, hnxt_orig, ← hdeq]; simpa [d, FinGraph.dartDest] using ht
        · refine ⟨⟨(k.val + p - 1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          dsimp only; rw [hseq_pred, hnxt_symm, ← hdt, hrev_orig]
          simpa [d, FinGraph.dartDest] using ht
      · let d : G.E × Bool := (e, true)
        have hd_orig : G.dartOrigin d = G.dartOrigin (seq k) := by
          rw [hk]; simpa [d, FinGraph.dartOrigin] using ht
        rcases hturn_uniq (seq k) d hd_orig with hdeq | hdt
        · refine ⟨⟨(k.val + 1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          dsimp only; rw [hseq_succ, hnxt_orig, ← hdeq]; simpa [d, FinGraph.dartDest] using hs
        · refine ⟨⟨(k.val + p - 1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          dsimp only; rw [hseq_pred, hnxt_symm, ← hdt, hrev_orig]
          simpa [d, FinGraph.dartDest] using hs
  have he_surj : Surjective (fun k : Fin p ↦ (seq k).1) := fun e ↦ by
    obtain ⟨k, hk⟩ := hv_surj (G.src e)
    dsimp only at hk
    let d : G.E × Bool := (e, false)
    have hd_orig : G.dartOrigin d = G.dartOrigin (seq k) := by rw [hk]; rfl
    rcases hturn_uniq (seq k) d hd_orig with hdeq | hdt
    · exact ⟨k, (congrArg Prod.fst hdeq).symm⟩
    · refine ⟨⟨(k.val + p - 1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
      dsimp only; rw [hseq_pred, hnxt_symm, ← hdt]; rfl
  let eEquiv : Fin p ≃ G.E := Equiv.ofBijective (fun k : Fin p ↦ (seq k).1) ⟨he_inj, he_surj⟩
  have hcardE : Fintype.card G.E = p := by
    rw [← Fintype.card_congr eEquiv, Fintype.card_fin]
  have hcardV : Fintype.card G.V = p := by
    have hsum := G.sum_deg_eq_two_mul_card_edges
    have h2V : ∑ v : G.V, G.deg v = 2 * Fintype.card G.V := by
      simp [hreg, mul_comm]
    omega
  have hv_bij : Bijective (fun k : Fin p ↦ G.dartOrigin (seq k)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hv_surj, by rw [Fintype.card_fin, hcardV]⟩
  let vEquiv : Fin p ≃ G.V := Equiv.ofBijective (fun k : Fin p ↦ G.dartOrigin (seq k)) hv_bij
  refine ⟨p, hp_pos, eEquiv, vEquiv, fun k ↦ (seq k).2, fun k ↦ ?_⟩
  have hek : eEquiv k = (seq k).1 := rfl
  have hk_orig : G.dartOrigin (seq k) = vEquiv k := rfl
  have hk_dest : G.dartDest (seq k) = vEquiv ⟨(k.val + 1) % p, Nat.mod_lt _ hp_pos⟩ := by
    change G.dartDest (seq k) = G.dartOrigin (seq ⟨(k.val + 1) % p, Nat.mod_lt _ hp_pos⟩)
    rw [hseq_succ, hnxt_orig]
  constructor
  · intro hf
    rw [hek]
    exact ⟨by simpa [FinGraph.dartOrigin, hf] using hk_orig,
      by simpa [FinGraph.dartDest, hf] using hk_dest⟩
  · intro ht
    rw [hek]
    exact ⟨by simpa [FinGraph.dartOrigin, ht] using hk_orig,
      by simpa [FinGraph.dartDest, ht] using hk_dest⟩

/-- Normalized angle coordinate `[0, 1)` on a `p`-cycle multigraph. -/
def FinGraph.cycleCoord (G : FinGraph) {p : ℕ} (eEquiv : Fin p ≃ G.E) (vEquiv : Fin p ≃ G.V)
    (dir : Fin p → Bool) : G.Space → ℝ
  | FinGraph.Space.vtx v => ((vEquiv.symm v).val : ℝ) / (p : ℝ)
  | FinGraph.Space.edgePt e r =>
    (((eEquiv.symm e).val : ℝ) +
      (if dir (eEquiv.symm e) = false then r.val else 1 - r.val)) / (p : ℝ)

lemma FinGraph.cycleCoord_nonneg (G : FinGraph) {p : ℕ} (hp : 0 < p) (eEquiv : Fin p ≃ G.E)
    (vEquiv : Fin p ≃ G.V) (dir : Fin p → Bool) (x : G.Space) :
    0 ≤ G.cycleCoord eEquiv vEquiv dir x := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  cases x with
  | vtx v => exact div_nonneg (Nat.cast_nonneg _) hpR.le
  | edgePt e r =>
    dsimp only [FinGraph.cycleCoord]
    refine div_nonneg (add_nonneg (Nat.cast_nonneg _) ?_) hpR.le
    split_ifs
    · exact r.property.1.le
    · linarith [r.property.2]

lemma FinGraph.cycleCoord_lt_one (G : FinGraph) {p : ℕ} (hp : 0 < p) (eEquiv : Fin p ≃ G.E)
    (vEquiv : Fin p ≃ G.V) (dir : Fin p → Bool) (x : G.Space) :
    G.cycleCoord eEquiv vEquiv dir x < 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  cases x with
  | vtx v =>
    dsimp only [FinGraph.cycleCoord]
    rw [div_lt_one hpR]
    exact Nat.cast_lt.mpr (vEquiv.symm v).isLt
  | edgePt e r =>
    dsimp only [FinGraph.cycleCoord]
    rw [div_lt_one hpR]
    have hk : ((eEquiv.symm e).val : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (eEquiv.symm e).isLt
    split_ifs
    · linarith [r.property.2]
    · linarith [r.property.1]

lemma FinGraph.cycleCoord_injective (G : FinGraph) {p : ℕ} (hp : 0 < p) (eEquiv : Fin p ≃ G.E)
    (vEquiv : Fin p ≃ G.V) (dir : Fin p → Bool) :
    Function.Injective (G.cycleCoord eEquiv vEquiv dir) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  intro x y hxy
  have hsc : (p : ℝ) * G.cycleCoord eEquiv vEquiv dir x =
      (p : ℝ) * G.cycleCoord eEquiv vEquiv dir y := congrArg (fun a ↦ (p : ℝ) * a) hxy
  cases x with
  | vtx u =>
    cases y with
    | vtx v =>
      dsimp only [FinGraph.cycleCoord] at hsc
      rw [mul_div_cancel₀ _ hpR.ne', mul_div_cancel₀ _ hpR.ne'] at hsc
      have hval : (vEquiv.symm u).val = (vEquiv.symm v).val := Nat.cast_injective hsc
      exact congrArg FinGraph.Space.vtx (vEquiv.symm.injective (Fin.ext hval))
    | edgePt e r =>
      dsimp only [FinGraph.cycleCoord] at hsc
      rw [mul_div_cancel₀ _ hpR.ne', mul_div_cancel₀ _ hpR.ne'] at hsc
      have hfrac0 : 0 < (if dir (eEquiv.symm e) = false then r.val else 1 - r.val) := by
        split_ifs
        · exact r.property.1
        · linarith [r.property.2]
      have hfrac1 : (if dir (eEquiv.symm e) = false then r.val else 1 - r.val) < 1 := by
        split_ifs
        · exact r.property.2
        · linarith [r.property.1]
      have hlt1 : (eEquiv.symm e).val < (vEquiv.symm u).val := by
        exact_mod_cast (show ((eEquiv.symm e).val : ℝ) < ((vEquiv.symm u).val : ℝ) by linarith)
      have hlt2 : (vEquiv.symm u).val < (eEquiv.symm e).val + 1 := by
        exact_mod_cast (show ((vEquiv.symm u).val : ℝ) < ((eEquiv.symm e).val : ℝ) + 1 by
          linarith)
      omega
  | edgePt e₁ r₁ =>
    cases y with
    | vtx v =>
      dsimp only [FinGraph.cycleCoord] at hsc
      rw [mul_div_cancel₀ _ hpR.ne', mul_div_cancel₀ _ hpR.ne'] at hsc
      have hfrac0 : 0 < (if dir (eEquiv.symm e₁) = false then r₁.val else 1 - r₁.val) := by
        split_ifs
        · exact r₁.property.1
        · linarith [r₁.property.2]
      have hfrac1 : (if dir (eEquiv.symm e₁) = false then r₁.val else 1 - r₁.val) < 1 := by
        split_ifs
        · exact r₁.property.2
        · linarith [r₁.property.1]
      have hlt1 : (eEquiv.symm e₁).val < (vEquiv.symm v).val := by
        exact_mod_cast (show ((eEquiv.symm e₁).val : ℝ) < ((vEquiv.symm v).val : ℝ) by linarith)
      have hlt2 : (vEquiv.symm v).val < (eEquiv.symm e₁).val + 1 := by
        exact_mod_cast (show ((vEquiv.symm v).val : ℝ) < ((eEquiv.symm e₁).val : ℝ) + 1 by
          linarith)
      omega
    | edgePt e₂ r₂ =>
      dsimp only [FinGraph.cycleCoord] at hsc
      rw [mul_div_cancel₀ _ hpR.ne', mul_div_cancel₀ _ hpR.ne'] at hsc
      have hf10 : 0 < (if dir (eEquiv.symm e₁) = false then r₁.val else 1 - r₁.val) := by
        split_ifs
        · exact r₁.property.1
        · linarith [r₁.property.2]
      have hf11 : (if dir (eEquiv.symm e₁) = false then r₁.val else 1 - r₁.val) < 1 := by
        split_ifs
        · exact r₁.property.2
        · linarith [r₁.property.1]
      have hf20 : 0 < (if dir (eEquiv.symm e₂) = false then r₂.val else 1 - r₂.val) := by
        split_ifs
        · exact r₂.property.1
        · linarith [r₂.property.2]
      have hf21 : (if dir (eEquiv.symm e₂) = false then r₂.val else 1 - r₂.val) < 1 := by
        split_ifs
        · exact r₂.property.2
        · linarith [r₂.property.1]
      have h12 : (eEquiv.symm e₁).val < (eEquiv.symm e₂).val + 1 := by
        exact_mod_cast (show ((eEquiv.symm e₁).val : ℝ) < ((eEquiv.symm e₂).val : ℝ) + 1 by
          linarith)
      have h21 : (eEquiv.symm e₂).val < (eEquiv.symm e₁).val + 1 := by
        exact_mod_cast (show ((eEquiv.symm e₂).val : ℝ) < ((eEquiv.symm e₁).val : ℝ) + 1 by
          linarith)
      have heq_e : e₁ = e₂ := eEquiv.symm.injective (Fin.ext (by omega))
      subst heq_e
      have hr_eq : r₁ = r₂ := by
        apply Subtype.ext
        split_ifs at hsc <;> linarith
      rw [hr_eq]

/-- Any finite multigraph admitting a directed `p`-cycle decomposition is homeomorphic to
`Circle`. -/
lemma FinGraph.homeomorphCircle_of_cycle_equiv (G : FinGraph) {p : ℕ} (hp : 0 < p)
    (eEquiv : Fin p ≃ G.E) (vEquiv : Fin p ≃ G.V) (dir : Fin p → Bool)
    (hcompat : ∀ k : Fin p,
      let k' : Fin p := ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩
      (dir k = false → G.src (eEquiv k) = vEquiv k ∧ G.tgt (eEquiv k) = vEquiv k') ∧
      (dir k = true → G.tgt (eEquiv k) = vEquiv k ∧ G.src (eEquiv k) = vEquiv k')) :
    Nonempty (G.Space ≃ₜ Circle) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let coordI (x : G.Space) : I :=
    ⟨G.cycleCoord eEquiv vEquiv dir x, G.cycleCoord_nonneg hp eEquiv vEquiv dir x,
      (G.cycleCoord_lt_one hp eEquiv vEquiv dir x).le⟩
  let Ψ : G.Space → Circle := fun x ↦ Bouquet.unitToCircle (coordI x)
  have hΨ_cont : Continuous Ψ := by
    rw [FinGraph.continuous_iff]
    intro e
    let k : Fin p := eEquiv.symm e
    have hek : e = eEquiv k := (eEquiv.apply_symm_apply e).symm
    let k' : Fin p := ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩
    have hexp_k' : Circle.exp (2 * Real.pi * ((k'.val : ℝ) / (p : ℝ))) =
        Circle.exp (2 * Real.pi * (((k.val : ℝ) + 1) / (p : ℝ))) := by
      by_cases hlt : k.val + 1 < p
      · have hval : k'.val = k.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hval, Nat.cast_add, Nat.cast_one]
      · have heq : k.val + 1 = p := by omega
        have hk'0 : k'.val = 0 := by dsimp [k']; rw [heq, Nat.mod_self]
        have h1 : ((k.val : ℝ) + 1) / (p : ℝ) = 1 := by
          have : (k.val : ℝ) + 1 = (p : ℝ) := by exact_mod_cast heq
          rw [this, div_self hpR.ne']
        rw [hk'0, Nat.cast_zero, zero_div, mul_zero, h1, mul_one]
        have hper := Circle.periodic_exp 0
        rw [zero_add] at hper
        exact hper.symm
    cases hdk : dir k
    · have hfun : Ψ ∘ G.edge e =
          fun t : I ↦ Circle.exp (2 * Real.pi * (((k.val : ℝ) + t.val) / (p : ℝ))) := by
        funext t
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_zero, hek, ((hcompat k).1 hdk).1]
          dsimp only [FinGraph.cycleCoord]
          rw [Equiv.symm_apply_apply]; simp
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_one, hek, ((hcompat k).1 hdk).2]
          dsimp only [FinGraph.cycleCoord]
          rw [Equiv.symm_apply_apply]; simpa using hexp_k'
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_of_mem_Ioo e h0 h1]
          dsimp only [FinGraph.cycleCoord]
          change Circle.exp (2 * Real.pi * (((k.val : ℝ) +
            (if dir k = false then t.val else 1 - t.val)) / (p : ℝ))) = _
          rw [hdk]; simp
      rw [hfun]; fun_prop
    · have hfun : Ψ ∘ G.edge e =
          fun t : I ↦ Circle.exp (2 * Real.pi * (((k.val : ℝ) + (1 - t.val)) / (p : ℝ))) := by
        funext t
        rcases FinGraph.unitInterval_cases t with rfl | rfl | ⟨h0, h1⟩
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_zero, hek, ((hcompat k).2 hdk).2]
          dsimp only [FinGraph.cycleCoord]
          rw [Equiv.symm_apply_apply]; simpa using hexp_k'
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_one, hek, ((hcompat k).2 hdk).1]
          dsimp only [FinGraph.cycleCoord]
          rw [Equiv.symm_apply_apply]; simp
        · dsimp only [Function.comp_apply, Ψ, Bouquet.unitToCircle, coordI]
          rw [FinGraph.edge_of_mem_Ioo e h0 h1]
          dsimp only [FinGraph.cycleCoord]
          change Circle.exp (2 * Real.pi * (((k.val : ℝ) +
            (if dir k = false then t.val else 1 - t.val)) / (p : ℝ))) = _
          rw [hdk]; simp
      rw [hfun]; fun_prop
  have hΨ_inj : Injective Ψ := by
    intro x y hxy
    have hci : coordI x = coordI y := by
      rcases Bouquet.unitToCircle_eq_iff.mp hxy with heq | ⟨_, h1⟩ | ⟨h1, _⟩
      · exact heq
      · exfalso; exact (G.cycleCoord_lt_one hp eEquiv vEquiv dir y).ne (congrArg Subtype.val h1)
      · exfalso; exact (G.cycleCoord_lt_one hp eEquiv vEquiv dir x).ne (congrArg Subtype.val h1)
    exact G.cycleCoord_injective hp eEquiv vEquiv dir (congrArg Subtype.val hci)
  have hΨ_surj : Surjective Ψ := fun z ↦ by
    obtain ⟨t, rfl⟩ := Bouquet.surjective_unitToCircle z
    by_cases ht1 : t = 1
    · subst ht1
      refine ⟨FinGraph.Space.vtx (vEquiv ⟨0, hp⟩), ?_⟩
      dsimp only [Ψ]
      have hc0 : coordI (FinGraph.Space.vtx (vEquiv ⟨0, hp⟩)) = 0 := by
        apply Subtype.ext; simp [coordI, FinGraph.cycleCoord]
      rw [hc0]
      exact Bouquet.unitToCircle_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have htlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))
      have hpt0 : 0 ≤ (p : ℝ) * t.val := mul_nonneg hpR.le t.property.1
      have hpt1 : (p : ℝ) * t.val < (p : ℝ) := by nlinarith
      let k : ℕ := ⌊(p : ℝ) * t.val⌋₊
      have hklt : k < p := (Nat.floor_lt hpt0).mpr hpt1
      have hkle : (k : ℝ) ≤ (p : ℝ) * t.val := Nat.floor_le hpt0
      have hlt_succ : (p : ℝ) * t.val < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      let kFin : Fin p := ⟨k, hklt⟩
      let s : ℝ := (p : ℝ) * t.val - (k : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.mpr hkle
      have hs1 : s < 1 := by dsimp [s]; linarith
      by_cases hsz : s = 0
      · refine ⟨FinGraph.Space.vtx (vEquiv kFin), congrArg Bouquet.unitToCircle (Subtype.ext ?_)⟩
        change ((vEquiv.symm (vEquiv kFin)).val : ℝ) / (p : ℝ) = t.val
        rw [Equiv.symm_apply_apply]
        have hkt : (k : ℝ) = (p : ℝ) * t.val := by dsimp [s] at hsz; linarith
        change (k : ℝ) / (p : ℝ) = t.val
        rw [hkt, mul_div_cancel_left₀ _ hpR.ne']
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
        let r : Ioo (0 : ℝ) 1 :=
          if dir kFin = false then ⟨s, hspos, hs1⟩ else ⟨1 - s, by linarith, by linarith⟩
        refine ⟨FinGraph.Space.edgePt (eEquiv kFin) r,
          congrArg Bouquet.unitToCircle (Subtype.ext ?_)⟩
        change (((eEquiv.symm (eEquiv kFin)).val : ℝ) +
          (if dir (eEquiv.symm (eEquiv kFin)) = false then r.val else 1 - r.val)) / (p : ℝ) = t.val
        rw [Equiv.symm_apply_apply]
        have hval : (if dir kFin = false then r.val else 1 - r.val) = s := by
          dsimp only [r]; split_ifs <;> ring
        rw [hval]
        change ((k : ℝ) + s) / (p : ℝ) = t.val
        have hks : (k : ℝ) + s = (p : ℝ) * t.val := by dsimp [s]; ring
        rw [hks, mul_div_cancel_left₀ _ hpR.ne']
  exact ⟨hΨ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩)⟩

/-- **Theorem 4:** Every non-subsingleton compact connected homogeneous 1-dimensional CW-complex
is homeomorphic to the circle `Circle`. -/
theorem cw_compact_connected_dimAtMostOne_homogeneous_homeomorph_circle {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [HomogeneousSpace X] (hns : ¬Subsingleton X) :
    Nonempty (X ≃ₜ Circle) := by
  obtain ⟨G, ⟨eG⟩⟩ := cw_compact_dimAtMostOne_exists_finGraph_homeomorph (X := X)
  have hconn : PreconnectedSpace G.Space :=
    ⟨by
      rw [← eG.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ eG.continuous.continuousOn⟩
  have hhom : HomogeneousSpace G.Space := (Homeomorph.homogeneousSpace_iff eG).mp inferInstance
  have hnsG : ¬Subsingleton G.Space := fun hsub ↦
    hns ⟨fun a b ↦ eG.injective (Subsingleton.elim (eG a) (eG b))⟩
  obtain ⟨hneE, hreg⟩ := G.deg_eq_two_of_homogeneous hnsG
  obtain ⟨p, hp, eEquiv, vEquiv, dir, hcompat⟩ := G.twoRegular_cycle_equiv hreg
  obtain ⟨eC⟩ := G.homeomorphCircle_of_cycle_equiv hp eEquiv vEquiv dir hcompat
  exact ⟨eG.trans eC⟩

/-- **Corollary 4a:** Every non-subsingleton compact connected homogeneous 1-dimensional
CW-complex admits a topological group structure (being homeomorphic to `Circle`). -/
theorem cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_admitsGroup {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [HomogeneousSpace X] (hns : ¬Subsingleton X) :
    AdmitsTopologicalGroupStructure X := by
  obtain ⟨eC⟩ := cw_compact_connected_dimAtMostOne_homogeneous_homeomorph_circle (X := X) hns
  have hC : AdmitsTopologicalGroupStructure Circle := ⟨⟨inferInstance, inferInstance⟩⟩
  exact (Homeomorph.admitsTopologicalGroupStructure_iff eC).mpr hC

/-- **Corollary 4b:** Every non-subsingleton compact connected homogeneous 1-dimensional
CW-complex has vanishing Euler characteristic. -/
theorem cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_eulerZero {X : Type u}
    [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [HomogeneousSpace X] (hns : ¬Subsingleton X) :
    EulerCharacteristicZeroSpace X := by
  obtain ⟨eC⟩ := cw_compact_connected_dimAtMostOne_homogeneous_homeomorph_circle (X := X) hns
  exact (Homeomorph.eulerCharacteristicZeroSpace_iff eC).mpr
    CWManifolds.circle_eulerCharacteristicZero

/-- **Corollary 4c:** No non-subsingleton compact connected homogeneous 1-dimensional CW-complex
is simply connected. -/
theorem cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_not_simplyConnected
    {X : Type u} [TopologicalSpace X] [CWComplexSpace X] [CompactSpace X] [DimAtMostOneSpace X]
    [PreconnectedSpace X] [HomogeneousSpace X] (hns : ¬Subsingleton X) :
    ¬SimplyConnectedSpace X := by
  obtain ⟨eC⟩ := cw_compact_connected_dimAtMostOne_homogeneous_homeomorph_circle (X := X) hns
  intro hSC
  exact CWManifolds.circle_not_simplyConnected ((Homeomorph.simplyConnectedSpace_iff eC).mp hSC)

end HomogeneityClassification

end TopologyByExample.CWComplexes
