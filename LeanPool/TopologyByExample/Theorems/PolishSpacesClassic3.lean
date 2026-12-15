/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanPool.TopologyByExample.Spaces.ArclessDecomposableProperties
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.CompleteMetricBiconnectedProfile
public import LeanPool.TopologyByExample.Spaces.DispersionDouble
public import LeanPool.TopologyByExample.Spaces.HyperbolicRegionProperties
public import LeanPool.TopologyByExample.Spaces.IndecomposableExamples
public import LeanPool.TopologyByExample.Spaces.IrrationalCoordinateProperties
public import LeanPool.TopologyByExample.Spaces.MetricFan
public import LeanPool.TopologyByExample.Spaces.RationalTangentDisc
public import LeanPool.TopologyByExample.Spaces.RealExtensions
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Polish study properties for classical and constructed spaces (part 3)

This file establishes the remaining Polish study properties (punctiformity, contractibility,
fixed-point property, local and nowhere-local compactness, isolated points, homogeneity,
countable dense homogeneity, rigidity, countable dispersion sets, real-line embeddability,
countable dimensionality, and weak infinite-dimensionality) for nine spaces in the catalogue:

* `TopologyByExample.MetricFan`
* `TopologyByExample.DiscreteRationalExtension`
* `TopologyByExample.IrrationalCoordinatePlane`
* `TopologyByExample.RationalTangentDisc`
* `TopologyByExample.HyperbolicRegion`
* `TopologyByExample.DispersionDouble.Space`
* `TopologyByExample.BucketHandle.Space`
* `TopologyByExample.SineInsertionConstruction.Space`
* `TopologyByExample.CompleteMetricBiconnected.Space` (under CH)

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

/-! ### Private helper lemmas -/

/-- Swapping two distinct isolated points of a `T₁` space yields a nontrivial autohomeomorphism. -/
private theorem not_rigid_of_two_open_singletons {X : Type*} [TopologicalSpace X] [T1Space X]
    {a b : X} (hab : a ≠ b) (ha : IsOpen ({a} : Set X)) (hb : IsOpen ({b} : Set X)) :
    ¬RigidSpace X := by
  intro hrig
  classical
  have hcont : Continuous (Equiv.swap a b) := by
    rw [continuous_def]
    intro W hWo
    have hpre : Equiv.swap a b ⁻¹' W =
        (W \ {a, b}) ∪ (if b ∈ W then {a} else ∅) ∪ (if a ∈ W then {b} else ∅) := by
      ext z
      by_cases hza : z = a
      · subst hza; simp [hab]
      · by_cases hzb : z = b
        · subst hzb; simp [hab.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hza hzb, hza, hzb]
    rw [hpre]
    have h1 : IsOpen (W \ {a, b}) := hWo.sdiff (isClosed_singleton.union isClosed_singleton)
    have h2 : IsOpen (if b ∈ W then ({a} : Set X) else ∅) := by
      by_cases hbW : b ∈ W <;> simp [hbW, ha]
    have h3 : IsOpen (if a ∈ W then ({b} : Set X) else ∅) := by
      by_cases haW : a ∈ W <;> simp [haW, hb]
    exact (h1.union h2).union h3
  let swap : X ≃ₜ X :=
    { toEquiv := Equiv.swap a b
      continuous_toFun := hcont
      continuous_invFun := by simpa [Equiv.symm_swap] using hcont }
  have hrid := RigidSpace.out swap
  have hfix : swap a = a := by rw [hrid]; rfl
  exact hab (by simpa [swap] using hfix.symm)

/-- The circle is not contractible, because its fundamental group is `ℤ`. -/
private theorem not_contractible_circle : ¬ContractibleSpace Circle := by
  intro _
  have _ : SimplyConnectedSpace Circle := SimplyConnectedSpace.ofContractible Circle
  obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int (1 : Circle)
  have hsub : Subsingleton (Multiplicative ℤ) := e.symm.injective.subsingleton
  have h01 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    Subsingleton.elim _ _
  have : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective h01
  omega

/-- Any space that retracts continuously onto the circle is not contractible. -/
private theorem not_contractible_of_retract_circle {X : Type*} [TopologicalSpace X]
    (i : C(Circle, X)) (r : C(X, Circle)) (hri : ∀ z : Circle, r (i z) = z) :
    ¬ContractibleSpace X := by
  intro _
  apply not_contractible_circle
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  have hid : (ContinuousMap.id Circle).Nullhomotopic := by
    refine ⟨r x₀, ⟨{
      toFun := fun p ↦ r (H (p.1, i p.2))
      continuous_toFun := r.continuous.comp
        (H.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ by simpa using hri z
      map_one_left := fun z ↦ by simp }⟩⟩
  exact (contractible_iff_id_nullhomotopic Circle).2 hid

/-- The Diophantine equation `a^2 + b^2 = 3 c^2` has no nonzero natural-number solutions. -/
private theorem no_nat_sq_add_sq_eq_three_mul_sq :
    ∀ c a b : ℕ, a ^ 2 + b ^ 2 = 3 * c ^ 2 → c = 0 := by
  intro c
  refine Nat.strongRecOn c ?_
  intro c ih a b hab
  by_contra hc0
  have hmod3 : a % 3 = 0 ∧ b % 3 = 0 := by
    have hrem : (a * a + b * b) % 3 = 0 := by
      have : a * a + b * b = 3 * (c * c) := by simpa [pow_two] using hab
      omega
    have ha3 : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hb3 : b % 3 < 3 := Nat.mod_lt b (by decide)
    have hmul : ((a % 3) * (a % 3) + (b % 3) * (b % 3)) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod a a, Nat.mul_mod b b] at hrem
      simpa [Nat.add_mod, Nat.mul_mod] using hrem
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha | ha | ha <;>
      rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
      simp_all
  obtain ⟨a', rfl⟩ : 3 ∣ a := Nat.dvd_of_mod_eq_zero hmod3.1
  obtain ⟨b', rfl⟩ : 3 ∣ b := Nat.dvd_of_mod_eq_zero hmod3.2
  have hc2 : c ^ 2 = 3 * (a' ^ 2 + b' ^ 2) := by
    have : 9 * (a' ^ 2 + b' ^ 2) = 3 * c ^ 2 := by linarith
    omega
  have hc3 : c % 3 = 0 := by
    have hrem : (c * c) % 3 = 0 := by
      have : c * c = 3 * (a' ^ 2 + b' ^ 2) := by simpa [pow_two] using hc2
      omega
    have hlt : c % 3 < 3 := Nat.mod_lt c (by decide)
    have hmul : ((c % 3) * (c % 3)) % 3 = 0 := by
      rw [Nat.mul_mod] at hrem
      exact hrem
    rcases (by omega : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2) with hc | hc | hc <;>
      simp_all
  obtain ⟨c', rfl⟩ : 3 ∣ c := Nat.dvd_of_mod_eq_zero hc3
  have hnext : a' ^ 2 + b' ^ 2 = 3 * c' ^ 2 := by
    have : 3 * (a' ^ 2 + b' ^ 2) = 9 * c' ^ 2 := by linarith
    omega
  have hc'lt : c' < 3 * c' := by omega
  have hc'0 : c' = 0 := ih c' hc'lt a' b' hnext
  exact hc0 (by simp [hc'0])

/-- No rational pair `(p, q)` satisfies `p^2 + q^2 = 3`. -/
private theorem no_rat_sq_add_sq_eq_three (p q : ℚ) :
    (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 3 := by
  intro h
  have hq : p ^ 2 + q ^ 2 = 3 := by exact_mod_cast h
  have hpden : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.den_nz
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hmul : (p.num * q.den : ℤ) ^ 2 + (q.num * p.den : ℤ) ^ 2 =
      3 * ((p.den * q.den : ℕ) : ℤ) ^ 2 := by
    have hcast : ((p.num * q.den : ℤ) : ℚ) ^ 2 + ((q.num * p.den : ℤ) : ℚ) ^ 2 =
        3 * ((p.den * q.den : ℕ) : ℚ) ^ 2 := by
      have hp : (p.num : ℚ) = p * p.den := by rw [← Rat.mul_den_eq_num]
      have hqq : (q.num : ℚ) = q * q.den := by rw [← Rat.mul_den_eq_num]
      push_cast
      rw [hp, hqq]
      linear_combination ((p.den : ℚ) * (q.den : ℚ)) ^ 2 * hq
    exact_mod_cast hcast
  have hnat : (p.num * q.den).natAbs ^ 2 + (q.num * p.den).natAbs ^ 2 =
      3 * (p.den * q.den) ^ 2 := by
    have h1 : (((p.num * q.den).natAbs ^ 2 + (q.num * p.den).natAbs ^ 2 : ℕ) : ℤ) =
        ((3 * (p.den * q.den) ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact hmul
    exact_mod_cast h1
  have hzero := no_nat_sq_add_sq_eq_three_mul_sq (p.den * q.den) _ _ hnat
  exact (Nat.mul_ne_zero p.den_nz q.den_nz) hzero

/-- Any space embedding into a product `A ×ˢ B ⊆ ℝ × ℝ` where `Aᶜ` and `Bᶜ` are dense in `ℝ`
is zero-dimensional. -/
private theorem zeroDimensional_of_embedding_plane_dense_compl {X : Type*} [TopologicalSpace X]
    {f : X → ℝ × ℝ} {A B : Set ℝ} (hf : Topology.IsEmbedding f) (hA : Dense Aᶜ) (hB : Dense Bᶜ)
    (hsub : range f ⊆ A ×ˢ B) : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s (hs : IsClopen s) ↦ hs.isOpen)
    fun x U hxU hUo ↦ ?_
  obtain ⟨W, hWo, hWpre⟩ := hf.isInducing.isOpen_iff.1 hUo
  have hfxW : f x ∈ W := by
    have : x ∈ f ⁻¹' W := hWpre.symm ▸ hxU
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (f x) hfxW
  obtain ⟨a₁, ha₁_int, ha₁_c⟩ := hA.inter_open_nonempty (Ioo ((f x).1 - ε) (f x).1) isOpen_Ioo
    ⟨(f x).1 - ε / 2, by linarith, by linarith⟩
  obtain ⟨b₁, hb₁_int, hb₁_c⟩ := hA.inter_open_nonempty (Ioo (f x).1 ((f x).1 + ε)) isOpen_Ioo
    ⟨(f x).1 + ε / 2, by linarith, by linarith⟩
  obtain ⟨a₂, ha₂_int, ha₂_c⟩ := hB.inter_open_nonempty (Ioo ((f x).2 - ε) (f x).2) isOpen_Ioo
    ⟨(f x).2 - ε / 2, by linarith, by linarith⟩
  obtain ⟨b₂, hb₂_int, hb₂_c⟩ := hB.inter_open_nonempty (Ioo (f x).2 ((f x).2 + ε)) isOpen_Ioo
    ⟨(f x).2 + ε / 2, by linarith, by linarith⟩
  refine ⟨f ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂), ⟨?_, (isOpen_Ioo.prod isOpen_Ioo).preimage hf.continuous⟩,
    ⟨⟨ha₁_int.2, hb₁_int.1⟩, ⟨ha₂_int.2, hb₂_int.1⟩⟩, ?_⟩
  · have heq : f ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) = f ⁻¹' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
      ext z
      have hzAB : f z ∈ A ×ˢ B := hsub ⟨z, rfl⟩
      simp only [mem_preimage, mem_prod, mem_Ioo, mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨lt_of_le_of_ne h1 fun h ↦ ha₁_c (h ▸ hzAB.1),
          lt_of_le_of_ne h2 fun h ↦ hb₁_c (h.symm ▸ hzAB.1)⟩,
          ⟨lt_of_le_of_ne h3 fun h ↦ ha₂_c (h ▸ hzAB.2),
          lt_of_le_of_ne h4 fun h ↦ hb₂_c (h.symm ▸ hzAB.2)⟩⟩⟩
    rw [heq]
    exact (isClosed_Icc.prod isClosed_Icc).preimage hf.continuous
  · intro z hz
    rw [← hWpre]
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [ha₁_int.1, hz.1.1], by linarith [hb₁_int.2, hz.1.2]⟩,
      ⟨by linarith [ha₂_int.1, hz.2.1], by linarith [hb₂_int.2, hz.2.2]⟩⟩

/-- Every space that embeds into `ℝ × ℝ` is countable-dimensional (covered by the four
zero-dimensional pieces `ℚ × ℚ`, `ℚ × ℚᶜ`, `ℚᶜ × ℚ`, `ℚᶜ × ℚᶜ`). -/
private theorem countableDimensionalSpace_of_embedding_plane {X : Type*} [TopologicalSpace X]
    {f : X → ℝ × ℝ} (hf : Topology.IsEmbedding f) : CountableDimensionalSpace X := by
  let Q : Set ℝ := range ((↑) : ℚ → ℝ)
  have hQd : Dense Q := Rat.denseRange_cast
  have hQcd : Dense Qᶜ := by
    have : Qᶜ = {x : ℝ | Irrational x} := rfl
    rw [this]
    exact dense_irrational
  let S : ℕ → Set X := fun n ↦
    match n with
    | 0 => f ⁻¹' (Q ×ˢ Q)
    | 1 => f ⁻¹' (Q ×ˢ Qᶜ)
    | 2 => f ⁻¹' (Qᶜ ×ˢ Q)
    | _ => f ⁻¹' (Qᶜ ×ˢ Qᶜ)
  refine ⟨S, ?_, fun n ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h1 : (f x).1 ∈ Q <;> by_cases h2 : (f x).2 ∈ Q
    · exact ⟨0, h1, h2⟩
    · exact ⟨1, h1, h2⟩
    · exact ⟨2, h1, h2⟩
    · exact ⟨3, h1, h2⟩
  · match n with
    | 0 =>
      exact zeroDimensional_of_embedding_plane_dense_compl (A := Q) (B := Q)
        (hf.comp Topology.IsEmbedding.subtypeVal) hQcd hQcd (by rintro _ ⟨x, rfl⟩; exact x.property)
    | 1 =>
      exact zeroDimensional_of_embedding_plane_dense_compl (A := Q) (B := Qᶜ)
        (hf.comp Topology.IsEmbedding.subtypeVal) hQcd (by simpa using hQd)
        (by rintro _ ⟨x, rfl⟩; exact x.property)
    | 2 =>
      exact zeroDimensional_of_embedding_plane_dense_compl (A := Qᶜ) (B := Q)
        (hf.comp Topology.IsEmbedding.subtypeVal) (by simpa using hQd) hQcd
        (by rintro _ ⟨x, rfl⟩; exact x.property)
    | n + 3 =>
      exact zeroDimensional_of_embedding_plane_dense_compl (A := Qᶜ) (B := Qᶜ)
        (hf.comp Topology.IsEmbedding.subtypeVal) (by simpa using hQd) (by simpa using hQd)
        (by rintro _ ⟨x, rfl⟩; exact x.property)

/-- Every Hausdorff space with a dispersion point is punctiform: a nondegenerate compact Hausdorff
continuum cannot become totally disconnected upon removing a single point. -/
private theorem hasDispersionPoint_t2_punctiform {X : Type*} [TopologicalSpace X] [T2Space X]
    [HasDispersionPoint X] : PunctiformSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  refine ⟨fun K hKcmp hKconn a ha b hb ↦ ?_⟩
  by_contra hab
  by_cases hpK : p ∈ K
  · have hne : a ≠ p ∨ b ≠ p := by
      by_cases hap : a = p
      · exact Or.inr fun hbp ↦ hab (hap.trans hbp.symm)
      · exact Or.inl hap
    obtain ⟨q, hqK, hqp⟩ : ∃ q ∈ K, q ≠ p := by
      rcases hne with hap | hbp
      · exact ⟨a, ha, hap⟩
      · exact ⟨b, hb, hbp⟩
    have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKcmp
    have _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hKconn
    let pK : K := ⟨p, hpK⟩
    let qK : K := ⟨q, hqK⟩
    have hqpK : qK ≠ pK := fun h ↦ hqp (congrArg Subtype.val h)
    obtain ⟨V, U, hVo, hUo, hqV, hpU, hVU⟩ := t2_separation hqpK
    let F : Set K := Uᶜ
    have hFc : IsClosed F := hUo.isClosed_compl
    have _ : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
    have _ : TotallyDisconnectedSpace F := by
      refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
      have hsub : (fun z : F ↦ z.val.val) '' s ⊆ ({p}ᶜ : Set X) := by
        rintro _ ⟨z, _, rfl⟩ hzp
        have : z.val = pK := Subtype.ext hzp
        exact z.property (this ▸ hpU)
      have hconn : IsPreconnected ((fun z : F ↦ z.val.val) '' s) :=
        hs.image _ (continuous_subtype_val.comp continuous_subtype_val).continuousOn
      exact Subtype.ext (Subtype.ext (hp _ hsub hconn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩))
    have hVF : V ⊆ F := Set.disjoint_left.1 hVU
    let qF : F := ⟨qK, hVF hqV⟩
    obtain ⟨C', hC'cl, hqC', hC'V⟩ := exists_clopen_of_closed_subset_open (X := F)
      (isClosed_singleton (x := qF)) (hVo.preimage continuous_subtype_val)
      (singleton_subset_iff.2 hqV)
    let C : Set K := Subtype.val '' C'
    have hCc : IsClosed C := (hC'cl.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hCo : IsOpen C := by
      obtain ⟨G, hGo, hGpre⟩ := isOpen_induced_iff.1 hC'cl.isOpen
      have hCGV : C = G ∩ V := by
        ext z
        constructor
        · rintro ⟨w, hwC', rfl⟩
          have hwG : w.val ∈ G := by
            have : w ∈ Subtype.val ⁻¹' G := hGpre.symm ▸ hwC'
            exact this
          exact ⟨hwG, hC'V hwC'⟩
        · rintro ⟨hzG, hzV⟩
          refine ⟨⟨z, hVF hzV⟩, ?_, rfl⟩
          rw [← hGpre]
          exact hzG
      rw [hCGV]
      exact hGo.inter hVo
    have hCuniv : C = univ := IsClopen.eq_univ ⟨hCc, hCo⟩ ⟨qK, qF, hqC' rfl, rfl⟩
    have hpC : pK ∈ C := hCuniv ▸ trivial
    obtain ⟨w, _, hwp⟩ := hpC
    exact w.property (hwp ▸ hpU)
  · have hKsub : K ⊆ ({p}ᶜ : Set X) := fun x hx hxp ↦ hpK (hxp ▸ hx)
    exact hab (hp K hKsub hKconn ha hb)

/-- Every connected space that embeds into `ℝ` is path preconnected. -/
private theorem embeddableInRealLine_preconnected_pathPreconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [EmbeddableInRealLine X] : PathPreconnectedSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  have hconv : Convex ℝ (range f) := (isPreconnected_range hf.continuous).ordConnected.convex
  refine ⟨fun x y ↦ ?_⟩
  have hpc : IsPathConnected (range f) := hconv.isPathConnected ⟨f x, x, rfl⟩
  have _ : PathConnectedSpace (range f) := isPathConnected_iff_pathConnectedSpace.1 hpc
  have e : X ≃ₜ range f := hf.toHomeomorph
  obtain ⟨γ⟩ := PathConnectedSpace.joined (e x) (e y)
  exact ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm⟩

/-- No nondegenerate compact Hausdorff connected space is punctiform. -/
private theorem not_punctiform_of_compact_connected_nontrivial {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PreconnectedSpace X] [Nontrivial X] : ¬PunctiformSpace X := by
  intro _
  have hsub : (univ : Set X).Subsingleton :=
    PunctiformSpace.out univ isCompact_univ isPreconnected_univ
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hsub trivial trivial)

/-- No nontrivial totally path-disconnected space is contractible. -/
private theorem not_contractible_of_totallyPathDisconnected_nontrivial {X : Type*}
    [TopologicalSpace X] [TotallyPathDisconnectedSpace X] [Nontrivial X] :
    ¬ContractibleSpace X := by
  intro _
  have _ : PathPreconnectedSpace X := contractible_pathPreconnected
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (TotallyPathDisconnectedSpace.eq_of_joined x y (PathPreconnectedSpace.joined x y))

/-- No nondegenerate compact second-countable Hausdorff indecomposable continuum has a countable
dispersion set. -/
private theorem indecomposable_compact_not_hasCountableDispersionSet {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [Nontrivial X] (h : IndecomposableSpace X) :
    ¬HasCountableDispersionSet X := by
  rintro ⟨D, hDc, hDtd⟩
  have hmeagre : IsMeagre (⋃ d ∈ D, composant d) := by
    have _ : Countable D := hDc.to_subtype
    have heq : (⋃ d ∈ D, composant d) = ⋃ d : D, composant d.val := by
      ext z; simp
    rw [heq]
    refine isMeagre_iUnion fun d ↦ ?_
    rw [composant_eq_iUnion]
    refine isMeagre_iUnion fun U ↦ IsNowhereDense.isMeagre ?_
    exact h.isNowhereDense (isCompact_composantPiece d.val U)
      isPreconnected_connectedComponentIn (composantPiece_ne_univ d.val U)
  have hnot_univ : (⋃ d ∈ D, composant d) ≠ univ := fun huniv ↦
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty (huniv ▸ hmeagre)
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hnot_univ
  have hdisj : Disjoint (composant x) D := by
    refine Set.disjoint_left.2 fun z hzx hzD ↦ hx ?_
    exact mem_iUnion₂.2 ⟨z, hzD, mem_composant_symm hzx⟩
  have hdense : Dense (composant x) := dense_composant x
  obtain ⟨w, hwx⟩ := exists_ne x
  obtain ⟨y, hyU, hyc⟩ := hdense.inter_open_nonempty ({x}ᶜ : Set X) isClosed_singleton.isOpen_compl
    ⟨w, hwx⟩
  have hyx : y ≠ x := hyU
  obtain ⟨K, hKc, hKconn, hKp, hxK, hyK⟩ := hyc
  have hKsub : K ⊆ Dᶜ := fun z hzK hzD ↦
    Set.disjoint_left.1 hdisj ⟨K, hKc, hKconn, hKp, hxK, hzK⟩ hzD
  exact hyx (hDtd K hKsub hKconn hyK hxK)

/-! ### 1. Metric fan -/

/-- The metric fan has an isolated point (every spine point is isolated). -/
theorem metricFan_hasIsolatedPoint : HasIsolatedPoint MetricFan :=
  ⟨MetricFan.pt 0 0, MetricFan.isOpen_singleton_pt 0 0⟩

/-- The metric fan is not nowhere locally compact. -/
theorem metricFan_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace MetricFan := by
  have _ : HasIsolatedPoint MetricFan := metricFan_hasIsolatedPoint
  exact hasIsolatedPoint_not_nowhereLocallyCompact

/-- The metric fan is not locally compact. -/
theorem metricFan_not_locallyCompact : ¬LocallyCompactSpace MetricFan := fun _ ↦
  MetricFan.not_weaklyLocallyCompactSpace inferInstance

/-- The metric fan is not homogeneous (it has both an isolated point and a non-isolated vertex). -/
theorem metricFan_not_homogeneous : ¬HomogeneousSpace MetricFan := by
  intro _
  have _ : HasIsolatedPoint MetricFan := metricFan_hasIsolatedPoint
  have _ : DiscreteTopology MetricFan := homogeneous_hasIsolatedPoint_discrete
  exact MetricFan.not_isOpen_singleton_vertex (isOpen_discrete _)

/-- The metric fan is not countable dense homogeneous. -/
theorem metricFan_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace MetricFan := by
  intro _
  have hdense : Dense (({MetricFan.vertex}ᶜ : Set MetricFan)) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    by_cases hxv : x = MetricFan.vertex
    · subst hxv
      obtain ⟨N, hN⟩ := MetricFan.isOpen_iff.1 hUo hxU
      exact ⟨MetricFan.pt N 0, hN N 0 le_rfl, MetricFan.pt_ne_vertex N 0⟩
    · exact ⟨x, hxU, hxv⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out univ ({MetricFan.vertex}ᶜ : Set MetricFan)
    (to_countable _) dense_univ (to_countable _) hdense
  have hv : MetricFan.vertex ∈ h '' univ := by
    rw [image_univ, h.surjective.range_eq]
    trivial
  rw [hh] at hv
  exact hv rfl

/-- The metric fan is not rigid (swapping two distinct spine points is a nontrivial
autohomeomorphism). -/
theorem metricFan_not_rigid : ¬RigidSpace MetricFan := by
  have hne : MetricFan.pt 0 0 ≠ MetricFan.pt 0 1 := fun h ↦ by
    have := (MetricFan.pt_inj.1 h).2
    omega
  exact not_rigid_of_two_open_singletons hne
    (MetricFan.isOpen_singleton_pt 0 0) (MetricFan.isOpen_singleton_pt 0 1)

/-- The metric fan does not have the fixed-point property. -/
theorem metricFan_not_fixedPointProperty : ¬FixedPointProperty MetricFan := by
  intro _
  have _ : PreconnectedSpace MetricFan := fixedPointProperty_preconnected
  have _ : HasIsolatedPoint MetricFan := metricFan_hasIsolatedPoint
  have _ : Subsingleton MetricFan := connected_t1_hasIsolatedPoint_subsingleton
  exact MetricFan.pt_ne_vertex 0 0 (Subsingleton.elim _ _)

/-- The metric fan is not contractible. -/
theorem metricFan_not_contractible : ¬ContractibleSpace MetricFan := by
  intro _
  have _ : PathPreconnectedSpace MetricFan := contractible_pathPreconnected
  have _ : PreconnectedSpace MetricFan := inferInstance
  have _ : HasIsolatedPoint MetricFan := metricFan_hasIsolatedPoint
  have _ : Subsingleton MetricFan := connected_t1_hasIsolatedPoint_subsingleton
  exact MetricFan.pt_ne_vertex 0 0 (Subsingleton.elim _ _)

/-! ### 2. Discrete rational extension -/

/-- The point `√2` in the discrete rational extension is not isolated. -/
private theorem discreteRationalExtension_not_isOpen_sqrtTwo :
    ¬IsOpen ({DiscreteExtension.toReal.symm (√2)} : Set DiscreteRationalExtension) := by
  intro ho
  have hnotmem : DiscreteExtension.toReal (DiscreteExtension.toReal.symm (√2) :
      DiscreteRationalExtension) ∉ range ((↑) : ℚ → ℝ) := by
    rw [Equiv.apply_symm_apply]
    exact irrational_sqrt_two
  have hnhds : ({DiscreteExtension.toReal.symm (√2)} : Set DiscreteRationalExtension) ∈
      𝓝 (DiscreteExtension.toReal.symm (√2)) := ho.mem_nhds rfl
  rw [DiscreteExtension.nhds_of_notMem hnotmem, mem_comap] at hnhds
  obtain ⟨U, hU, hUsub⟩ := hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (by simpa using hU : U ∈ 𝓝 (√2))
  have hpt : √2 + ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show √2 + ε / 2 - √2 = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith)
  have heq : (DiscreteExtension.toReal.symm (√2 + ε / 2) : DiscreteRationalExtension) =
      DiscreteExtension.toReal.symm (√2) := hUsub (by simpa using hpt)
  have hreal := congrArg (DiscreteExtension.toReal (D := range ((↑) : ℚ → ℝ))) heq
  simp only [Equiv.apply_symm_apply] at hreal
  linarith

/-- The discrete rational extension has an isolated point (`0`). -/
theorem discreteRationalExtension_hasIsolatedPoint : HasIsolatedPoint DiscreteRationalExtension :=
  ⟨DiscreteExtension.toReal.symm 0, DiscreteExtension.isOpen_singleton ⟨0, by simp⟩⟩

/-- The discrete rational extension is not nowhere locally compact. -/
theorem discreteRationalExtension_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace DiscreteRationalExtension := by
  have _ : HasIsolatedPoint DiscreteRationalExtension := discreteRationalExtension_hasIsolatedPoint
  exact hasIsolatedPoint_not_nowhereLocallyCompact

/-- The discrete rational extension is not locally compact. -/
theorem discreteRationalExtension_not_locallyCompact :
    ¬LocallyCompactSpace DiscreteRationalExtension := fun _ ↦
  DiscreteRationalExtension.not_sigmaCompactSpace inferInstance

/-- The discrete rational extension is not homogeneous. -/
theorem discreteRationalExtension_not_homogeneous :
    ¬HomogeneousSpace DiscreteRationalExtension := by
  intro _
  have _ : HasIsolatedPoint DiscreteRationalExtension := discreteRationalExtension_hasIsolatedPoint
  have _ : DiscreteTopology DiscreteRationalExtension := homogeneous_hasIsolatedPoint_discrete
  exact discreteRationalExtension_not_isOpen_sqrtTwo (isOpen_discrete _)

/-- The discrete rational extension is not countable dense homogeneous (every autohomeomorphism
preserves the countable dense set of isolated rational points). -/
theorem discreteRationalExtension_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace DiscreteRationalExtension := by
  intro _
  let Q : Set DiscreteRationalExtension :=
    DiscreteExtension.toReal ⁻¹' range ((↑) : ℚ → ℝ)
  have hQc : Q.Countable := (countable_range _).preimage DiscreteExtension.toReal.injective
  have hQd : Dense Q := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    by_cases hxQ : DiscreteExtension.toReal x ∈ range ((↑) : ℚ → ℝ)
    · exact ⟨x, hxU, hxQ⟩
    · have hnhds : U ∈ 𝓝 x := hUo.mem_nhds hxU
      rw [DiscreteExtension.nhds_of_notMem hxQ, mem_comap] at hnhds
      obtain ⟨V, hV, hVU⟩ := hnhds
      obtain ⟨q, hqQ, hqV⟩ := Rat.denseRange_cast.inter_nhds_nonempty hV
      exact ⟨DiscreteExtension.toReal.symm q, hVU (by simpa using hqV), by simpa [Q] using hqQ⟩
  let s2 : DiscreteRationalExtension := DiscreteExtension.toReal.symm (√2)
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out Q (insert s2 Q) hQc hQd
    (hQc.insert s2) (hQd.mono (subset_insert s2 Q))
  have hs2 : s2 ∈ h '' Q := hh.symm ▸ mem_insert s2 Q
  obtain ⟨q, hqQ, hqeq⟩ := hs2
  have hqo : IsOpen ({q} : Set DiscreteRationalExtension) := DiscreteExtension.isOpen_singleton hqQ
  have himg : h '' {q} = {s2} := by simp [hqeq]
  exact discreteRationalExtension_not_isOpen_sqrtTwo (himg ▸ h.isOpenMap _ hqo)

/-- The discrete rational extension is not rigid (swapping the isolated points `0` and `1` is a
nontrivial autohomeomorphism). -/
theorem discreteRationalExtension_not_rigid : ¬RigidSpace DiscreteRationalExtension := by
  have hne : (DiscreteExtension.toReal.symm (0 : ℝ) : DiscreteRationalExtension) ≠
      DiscreteExtension.toReal.symm (1 : ℝ) := fun h ↦ by
    have := congrArg (DiscreteExtension.toReal (D := range ((↑) : ℚ → ℝ))) h
    norm_num at this
  exact not_rigid_of_two_open_singletons hne
    (DiscreteExtension.isOpen_singleton ⟨0, by simp⟩)
    (DiscreteExtension.isOpen_singleton ⟨1, by simp⟩)

/-- The discrete rational extension does not have the fixed-point property. -/
theorem discreteRationalExtension_not_fixedPointProperty :
    ¬FixedPointProperty DiscreteRationalExtension := by
  intro _
  have _ : PreconnectedSpace DiscreteRationalExtension := fixedPointProperty_preconnected
  have _ : HasIsolatedPoint DiscreteRationalExtension := discreteRationalExtension_hasIsolatedPoint
  have _ : Subsingleton DiscreteRationalExtension := connected_t1_hasIsolatedPoint_subsingleton
  have h : (DiscreteExtension.toReal.symm (0 : ℝ) : DiscreteRationalExtension) =
      DiscreteExtension.toReal.symm (1 : ℝ) := Subsingleton.elim _ _
  have := congrArg (DiscreteExtension.toReal (D := range ((↑) : ℚ → ℝ))) h
  norm_num at this

/-- The discrete rational extension is not contractible. -/
theorem discreteRationalExtension_not_contractible :
    ¬ContractibleSpace DiscreteRationalExtension := by
  intro _
  have _ : PathPreconnectedSpace DiscreteRationalExtension := contractible_pathPreconnected
  have _ : PreconnectedSpace DiscreteRationalExtension := inferInstance
  have _ : HasIsolatedPoint DiscreteRationalExtension := discreteRationalExtension_hasIsolatedPoint
  have _ : Subsingleton DiscreteRationalExtension := connected_t1_hasIsolatedPoint_subsingleton
  have h : (DiscreteExtension.toReal.symm (0 : ℝ) : DiscreteRationalExtension) =
      DiscreteExtension.toReal.symm (1 : ℝ) := Subsingleton.elim _ _
  have := congrArg (DiscreteExtension.toReal (D := range ((↑) : ℚ → ℝ))) h
  norm_num at this

/-! ### 3. Irrational coordinate plane -/

/-- The irrational-coordinate plane is nowhere locally compact. -/
theorem irrationalCoordinatePlane_nowhereLocallyCompact :
    NowhereLocallyCompactSpace IrrationalCoordinatePlane :=
  ⟨fun _ hK ↦ IrrationalCoordinatePlane.interior_compact_eq_empty hK⟩

/-- The irrational-coordinate plane is not locally compact. -/
theorem irrationalCoordinatePlane_not_locallyCompact :
    ¬LocallyCompactSpace IrrationalCoordinatePlane := fun _ ↦
  IrrationalCoordinatePlane.not_weaklyLocallyCompactSpace inferInstance

/-- The irrational-coordinate plane has no isolated points. -/
theorem irrationalCoordinatePlane_not_hasIsolatedPoint :
    ¬HasIsolatedPoint IrrationalCoordinatePlane := fun _ ↦
  hasIsolatedPoint_not_nowhereLocallyCompact irrationalCoordinatePlane_nowhereLocallyCompact

/-- The irrational-coordinate plane is not punctiform (it contains the vertical segment
`{√2} × [0, 1]`). -/
theorem irrationalCoordinatePlane_not_punctiform :
    ¬PunctiformSpace IrrationalCoordinatePlane := by
  intro _
  let f : ℝ → IrrationalCoordinatePlane := fun t ↦ ⟨(√2, t), Or.inl irrational_sqrt_two⟩
  have hf : Continuous f := (continuous_const.prodMk continuous_id).subtype_mk _
  have hsub := PunctiformSpace.out (f '' Icc 0 1) (isCompact_Icc.image hf)
    (isPreconnected_Icc.image f hf.continuousOn)
  have heq := congrArg (fun p : IrrationalCoordinatePlane ↦ p.val.2)
    (hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  norm_num [f] at heq

/-- The irrational-coordinate plane is not contractible: the circle of radius `√3` lies in
`ℝ² \ ℚ²` and is a continuous retract of `ℝ² \ ℚ²`. -/
theorem irrationalCoordinatePlane_not_contractible :
    ¬ContractibleSpace IrrationalCoordinatePlane := by
  have hmem : ∀ z : Circle, (√3 * (z : ℂ).re, √3 * (z : ℂ).im) ∈ irrationalCoordinateSet := by
    intro z
    by_contra h
    simp only [irrationalCoordinateSet, mem_ofPred_eq, not_or] at h
    have h1 : ¬Irrational (√3 * (z : ℂ).re) := h.1
    have h2 : ¬Irrational (√3 * (z : ℂ).im) := h.2
    rw [Irrational, not_not] at h1 h2
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have hn := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hn
      nlinarith
    have hsum : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = 3 := by
      rw [hp, hq]
      have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (√3 * (z : ℂ).re) ^ 2 + (√3 * (z : ℂ).im) ^ 2
          = √3 ^ 2 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) := by ring
        _ = 3 * 1 := by rw [hsq, hnorm]
        _ = 3 := by ring
    exact no_rat_sq_add_sq_eq_three p q hsum
  let i : C(Circle, IrrationalCoordinatePlane) :=
    { toFun := fun z ↦ ⟨(√3 * (z : ℂ).re, √3 * (z : ℂ).im), hmem z⟩
      continuous_toFun :=
        ((continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).prodMk
          (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))).subtype_mk
            hmem }
  let toC : IrrationalCoordinatePlane → ℂ := fun p ↦ ⟨p.val.1, p.val.2⟩
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)).mul
        (continuous_const (y := Complex.I))) |>.congr fun p ↦ by
          apply Complex.ext <;> simp [toC]
  have htoC_ne : ∀ p : IrrationalCoordinatePlane, toC p ≠ 0 := by
    intro p hp
    have h1 : p.val.1 = 0 := congrArg Complex.re hp
    have h2 : p.val.2 = 0 := congrArg Complex.im hp
    rcases p.property with hirr | hirr
    · rw [h1] at hirr
      exact hirr ⟨0, by simp⟩
    · rw [h2] at hirr
      exact hirr ⟨0, by simp⟩
  have hnorm_ne : ∀ p : IrrationalCoordinatePlane, (‖toC p‖ : ℂ) ≠ 0 := fun p ↦
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (htoC_ne p))
  have hr_mem : ∀ p : IrrationalCoordinatePlane,
      toC p / (‖toC p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro p
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (htoC_ne p)]
  let r : C(IrrationalCoordinatePlane, Circle) :=
    { toFun := fun p ↦ ⟨toC p / (‖toC p‖ : ℂ), hr_mem p⟩
      continuous_toFun :=
        (htoC_cont.div (Complex.continuous_ofReal.comp htoC_cont.norm) hnorm_ne).subtype_mk
          hr_mem }
  refine not_contractible_of_retract_circle i r fun z ↦ ?_
  apply Subtype.ext
  change toC (i z) / (‖toC (i z)‖ : ℂ) = (z : ℂ)
  have htoC_i : toC (i z) = (√3 : ℂ) * (z : ℂ) := by
    apply Complex.ext
    · change √3 * (z : ℂ).re = ((√3 : ℂ) * (z : ℂ)).re
      simp
    · change √3 * (z : ℂ).im = ((√3 : ℂ) * (z : ℂ)).im
      simp
  have hnorm_i : ‖toC (i z)‖ = √3 := by
    rw [htoC_i, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3), Circle.norm_coe, mul_one]
  rw [hnorm_i, htoC_i]
  have hsq3 : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  exact mul_div_cancel_left₀ (z : ℂ) hsq3

/-- Horizontal translation by `1` on the irrational-coordinate plane. -/
private def irrationalCoordinatePlaneShift :
    IrrationalCoordinatePlane ≃ₜ IrrationalCoordinatePlane where
  toFun p := ⟨(p.val.1 + 1, p.val.2), by
    rcases p.property with h | h
    · exact Or.inl (by simpa using h.add_intCast 1)
    · exact Or.inr h⟩
  invFun p := ⟨(p.val.1 - 1, p.val.2), by
    rcases p.property with h | h
    · exact Or.inl (by simpa [sub_eq_add_neg] using h.add_intCast (-1))
    · exact Or.inr h⟩
  left_inv p := Subtype.ext (Prod.ext (by ring) rfl)
  right_inv p := Subtype.ext (Prod.ext (by ring) rfl)
  continuous_toFun :=
    (((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk fun p ↦ by
        rcases p.property with h | h
        · exact Or.inl (by simpa using h.add_intCast 1)
        · exact Or.inr h
  continuous_invFun :=
    (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk fun p ↦ by
        rcases p.property with h | h
        · exact Or.inl (by simpa [sub_eq_add_neg] using h.add_intCast (-1))
        · exact Or.inr h

/-- The irrational-coordinate plane does not have the fixed-point property (horizontal shift by
`1` has no fixed point). -/
theorem irrationalCoordinatePlane_not_fixedPointProperty :
    ¬FixedPointProperty IrrationalCoordinatePlane := by
  intro _
  obtain ⟨p, hp⟩ := FixedPointProperty.out irrationalCoordinatePlaneShift
    irrationalCoordinatePlaneShift.continuous
  have h1 := congrArg (fun q : IrrationalCoordinatePlane ↦ q.val.1) hp
  dsimp [irrationalCoordinatePlaneShift] at h1
  linarith

/-- The irrational-coordinate plane is not rigid. -/
theorem irrationalCoordinatePlane_not_rigid : ¬RigidSpace IrrationalCoordinatePlane := by
  intro _
  have hrid := RigidSpace.out irrationalCoordinatePlaneShift
  obtain ⟨p⟩ := (inferInstance : Nonempty IrrationalCoordinatePlane)
  have hfix : irrationalCoordinatePlaneShift p = p := by rw [hrid]; rfl
  have h1 := congrArg (fun q : IrrationalCoordinatePlane ↦ q.val.1) hfix
  dsimp [irrationalCoordinatePlaneShift] at h1
  linarith

/-- The irrational-coordinate plane has no countable dispersion set (every countable subset misses
some vertical line `{x} × ℝ` with `x` irrational). -/
theorem irrationalCoordinatePlane_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet IrrationalCoordinatePlane := by
  rintro ⟨D, hDc, hDtd⟩
  have hS : ((fun p : IrrationalCoordinatePlane ↦ p.val.1) '' D ∪ range ((↑) : ℚ → ℝ)).Countable :=
    (hDc.image _).union (countable_range _)
  have hex : ∃ x : ℝ, x ∉ (fun p : IrrationalCoordinatePlane ↦ p.val.1) '' D ∪
      range ((↑) : ℚ → ℝ) := by
    by_contra h
    push Not at h
    exact not_countable (Set.countable_univ_iff.1 (hS.mono fun x _ ↦ h x))
  obtain ⟨x, hx⟩ := hex
  have hxD : x ∉ (fun p : IrrationalCoordinatePlane ↦ p.val.1) '' D := fun h ↦ hx (Or.inl h)
  have hxirr : Irrational x := fun h ↦ hx (Or.inr h)
  let f : ℝ → IrrationalCoordinatePlane := fun y ↦ ⟨(x, y), Or.inl hxirr⟩
  have hf : Continuous f := (continuous_const.prodMk continuous_id).subtype_mk _
  have hsub : range f ⊆ Dᶜ := by
    rintro _ ⟨y, rfl⟩ hyD
    exact hxD ⟨f y, hyD, rfl⟩
  have heq := congrArg (fun p : IrrationalCoordinatePlane ↦ p.val.2)
    (hDtd (range f) hsub (isPreconnected_range hf) ⟨0, rfl⟩ ⟨1, rfl⟩)
  norm_num [f] at heq

/-- The irrational-coordinate plane does not embed into the real line. -/
theorem irrationalCoordinatePlane_not_embeddableInRealLine :
    ¬EmbeddableInRealLine IrrationalCoordinatePlane := fun _ ↦
  irrationalCoordinatePlane_not_hasCountableDispersionSet
    embeddableInRealLine_hasCountableDispersionSet

/-- The irrational-coordinate plane is countable-dimensional. -/
theorem irrationalCoordinatePlane_countableDimensional :
    CountableDimensionalSpace IrrationalCoordinatePlane :=
  countableDimensionalSpace_of_embedding_plane Topology.IsEmbedding.subtypeVal

/-- The irrational-coordinate plane is weakly infinite-dimensional. -/
theorem irrationalCoordinatePlane_weaklyInfiniteDimensional :
    WeaklyInfiniteDimensionalSpace IrrationalCoordinatePlane := by
  have _ : CountableDimensionalSpace IrrationalCoordinatePlane :=
    irrationalCoordinatePlane_countableDimensional
  exact countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional

/-! ### 4. Rational tangent disc topology -/

/-- The rational tangent disc topology is not nowhere locally compact (the open upper half-plane
is a locally compact open subspace). -/
theorem rationalTangentDisc_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace RationalTangentDisc := by
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
  push Not
  have hupper_open : IsOpen RationalTangentDisc.upper := by
    have heq : RationalTangentDisc.upper = RationalTangentDisc.val ⁻¹' Niemytzki.axisᶜ := rfl
    rw [heq]
    exact Niemytzki.isOpen_compl_axis.preimage RationalTangentDisc.continuous_val
  have _ : LocallyCompactSpace {q : ℝ × ℝ // 0 < q.2} :=
    (isOpen_lt continuous_const continuous_snd : IsOpen {q : ℝ × ℝ | 0 < q.2}).locallyCompactSpace
  have _ : LocallyCompactSpace RationalTangentDisc.upper :=
    RationalTangentDisc.upperHomeomorph.isOpenEmbedding.locallyCompactSpace
  let p₀ : RationalTangentDisc.upper :=
    ⟨RationalTangentDisc.ofHalfPlane ⟨(0, 1), by norm_num⟩,
      RationalTangentDisc.ofHalfPlane_mem_upper ⟨(0, 1), by norm_num⟩⟩
  obtain ⟨K', hK'cmp, hK'nhds⟩ := exists_compact_mem_nhds p₀
  refine ⟨p₀.val, Subtype.val '' K', ?_, hK'cmp.image continuous_subtype_val⟩
  exact hupper_open.isOpenMap_subtype_val.image_mem_nhds hK'nhds

/-- The rational tangent disc topology is not locally compact. -/
theorem rationalTangentDisc_not_locallyCompact : ¬LocallyCompactSpace RationalTangentDisc :=
  fun _ ↦ RationalTangentDisc.not_weaklyLocallyCompactSpace inferInstance

/-- The rational tangent disc topology has no isolated points. -/
theorem rationalTangentDisc_not_hasIsolatedPoint : ¬HasIsolatedPoint RationalTangentDisc := by
  intro _
  have _ : PreconnectedSpace RationalTangentDisc := inferInstance
  have _ : Subsingleton RationalTangentDisc := connected_t1_hasIsolatedPoint_subsingleton
  have heq := congrArg (fun p : RationalTangentDisc ↦ p.val.toPlane.1)
    (Subsingleton.elim (RationalTangentDisc.ofRat 0) (RationalTangentDisc.ofRat 1))
  simp [RationalTangentDisc.ofRat, RationalTangentDisc.val] at heq

/-- The rational tangent disc topology is not punctiform. -/
theorem rationalTangentDisc_not_punctiform : ¬PunctiformSpace RationalTangentDisc := by
  intro _
  let f : ℝ → RationalTangentDisc := fun t ↦
    RationalTangentDisc.ofHalfPlane ⟨(0, max t 1), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hf : Continuous f :=
    RationalTangentDisc.continuous_ofHalfPlane.comp
      ((continuous_const.prodMk (continuous_id.max continuous_const)).subtype_mk _)
  have hsub := PunctiformSpace.out (f '' Icc 1 2) (isCompact_Icc.image hf)
    (isPreconnected_Icc.image f hf.continuousOn)
  have heq := congrArg (fun p : RationalTangentDisc ↦ p.val.toPlane.2)
    (hsub ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩)
  simp [f, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val] at heq

/-- Straight-line contraction of the rational tangent disc space to `(0, 1)`. -/
theorem rationalTangentDisc_contractible : ContractibleSpace RationalTangentDisc := by
  let p₀ : RationalTangentDisc := RationalTangentDisc.ofHalfPlane ⟨(0, 1), by norm_num⟩
  let raw : unitInterval × RationalTangentDisc → ℝ × ℝ := fun x ↦
    ((1 - (x.1 : ℝ)) * x.2.val.toPlane.1, (1 - (x.1 : ℝ)) * x.2.val.toPlane.2 + (x.1 : ℝ))
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_fst.comp (Niemytzki.continuous_toPlane.comp
        (RationalTangentDisc.continuous_val.comp continuous_snd)))).prodMk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.comp (Niemytzki.continuous_toPlane.comp
        (RationalTangentDisc.continuous_val.comp continuous_snd)))).add
      (continuous_subtype_val.comp continuous_fst))
  have hraw_nonneg : ∀ x : unitInterval × RationalTangentDisc, 0 ≤ (raw x).2 := fun x ↦ by
    have ht0 : 0 ≤ (x.1 : ℝ) := unitInterval.nonneg x.1
    have ht1 : 0 ≤ 1 - (x.1 : ℝ) := sub_nonneg.2 (unitInterval.le_one x.1)
    have hy0 : 0 ≤ x.2.val.toPlane.2 := x.2.val.snd_nonneg
    dsimp [raw]
    positivity
  have hraw_mem : ∀ x : unitInterval × RationalTangentDisc,
      Niemytzki.ofPlane (raw x) ∈ RationalTangentDisc.carrier := fun x ↦ by
    rcases (unitInterval.nonneg x.1).eq_or_lt with ht0 | htpos
    · have hraw0 : raw x = x.2.val.toPlane := by
        dsimp [raw]
        rw [← ht0]
        ext <;> ring
      rw [hraw0, Niemytzki.ofPlane_toPlane]
      exact x.2.val_mem
    · refine RationalTangentDisc.mem_carrier_of_pos ?_
      rw [Niemytzki.toPlane_ofPlane (hraw_nonneg x)]
      have ht1 : 0 ≤ 1 - (x.1 : ℝ) := sub_nonneg.2 (unitInterval.le_one x.1)
      have hy0 : 0 ≤ x.2.val.toPlane.2 := x.2.val.snd_nonneg
      dsimp [raw]
      nlinarith
  let Hfun : unitInterval × RationalTangentDisc → RationalTangentDisc :=
    fun x ↦ ⟨Niemytzki.ofPlane (raw x), hraw_mem x⟩
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, p⟩
    by_cases hpos : 0 < (raw (t, p)).2
    · rw [ContinuousAt, RationalTangentDisc.nhds_eq_comap]
      have hne0 : (Niemytzki.ofPlane (raw (t, p))).toPlane.2 ≠ 0 := by
        rw [Niemytzki.toPlane_ofPlane (hraw_nonneg (t, p))]
        exact hpos.ne'
      change Tendsto Hfun (𝓝 (t, p))
        (comap RationalTangentDisc.val (𝓝 (Niemytzki.ofPlane (raw (t, p)))))
      rw [Niemytzki.nhds_of_ne_zero hne0, comap_comap, tendsto_comap_iff]
      have heq : (Niemytzki.toPlane ∘ RationalTangentDisc.val) ∘ Hfun = raw :=
        funext fun x ↦ Niemytzki.toPlane_ofPlane (hraw_nonneg x)
      rw [heq, Niemytzki.toPlane_ofPlane (hraw_nonneg (t, p))]
      exact hraw_cont.continuousAt
    · have ht0 : (t : ℝ) = 0 := by
        have ht_nn : 0 ≤ (t : ℝ) := unitInterval.nonneg t
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 (unitInterval.le_one t)
        have hy0 : 0 ≤ p.val.toPlane.2 := p.val.snd_nonneg
        dsimp [raw] at hpos
        nlinarith
      have hp0 : p.val.toPlane.2 = 0 := by
        have hy0 : 0 ≤ p.val.toPlane.2 := p.val.snd_nonneg
        dsimp [raw] at hpos
        rw [ht0] at hpos
        nlinarith
      obtain ⟨q, hqp⟩ := RationalTangentDisc.exists_rat_of_mem_carrier p.val_mem hp0
      have hHtp : (Hfun (t, p)).val = Niemytzki.axisPt q := by
        change Niemytzki.ofPlane (raw (t, p)) = Niemytzki.axisPt q
        have hraw0 : raw (t, p) = p.val.toPlane := by
          dsimp [raw]; rw [ht0]; ext <;> ring
        rw [hraw0, Niemytzki.ofPlane_toPlane, hqp]
      rw [ContinuousAt, RationalTangentDisc.nhds_eq_comap, hHtp, tendsto_comap_iff]
      rw [(Niemytzki.hasBasis_nhds_axisPt (q : ℝ)).tendsto_right_iff]
      intro r hr
      set δ : ℝ := min (1 / 2) (r / (2 * ((q : ℝ) ^ 2 + 1)))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      let T : Set unitInterval := Subtype.val ⁻¹' Iio δ
      have hT : T ∈ 𝓝 t := (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (by
        change (t : ℝ) < δ; linarith)
      let S : Set RationalTangentDisc :=
        RationalTangentDisc.val ⁻¹' insert (Niemytzki.axisPt q) (Niemytzki.disc q (r / 4))
      have hS : S ∈ 𝓝 p := by
        rw [RationalTangentDisc.nhds_eq_comap, hqp]
        exact preimage_mem_comap ((Niemytzki.hasBasis_nhds_axisPt q).mem_of_mem (by linarith))
      have hprod : T ×ˢ S ∈ 𝓝 (t, p) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hT hS
      filter_upwards [hprod] with x hx
      rcases x with ⟨t', p'⟩
      have ht'δ : (t' : ℝ) < δ := hx.1
      have hp'S : p'.val ∈ insert (Niemytzki.axisPt q) (Niemytzki.disc q (r / 4)) := hx.2
      have ht'0 : 0 ≤ (t' : ℝ) := unitInterval.nonneg t'
      have ht'1 : (t' : ℝ) ≤ 1 := unitInterval.le_one t'
      have ht'half : (t' : ℝ) < 1 / 2 := ht'δ.trans_le (min_le_left _ _)
      have ht'r : (t' : ℝ) < r / (2 * ((q : ℝ) ^ 2 + 1)) := ht'δ.trans_le (min_le_right _ _)
      change Niemytzki.ofPlane (raw (t', p')) ∈ insert (Niemytzki.axisPt q) (Niemytzki.disc q r)
      rcases hp'S with hp'ax | hp'disc
      · rcases ht'0.eq_or_lt with ht'z | ht'pos
        · left
          apply Niemytzki.toPlane_injective
          rw [Niemytzki.toPlane_ofPlane (hraw_nonneg (t', p')), Niemytzki.toPlane_axisPt]
          dsimp [raw]
          rw [← ht'z, hp'ax, Niemytzki.toPlane_axisPt]
          ext <;> ring
        · right
          rw [Niemytzki.ofPlane_mem_disc_iff (hraw_nonneg (t', p'))]
          simp only [Niemytzki.planeDisc, mem_ofPred_eq, raw, hp'ax, Niemytzki.toPlane_axisPt]
          have hqpos : 0 < (q : ℝ) ^ 2 + 1 := by positivity
          have hlt : 2 * (t' : ℝ) * ((q : ℝ) ^ 2 + 1) < r := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((q : ℝ) ^ 2 + 1))).1 ht'r
            linarith
          have h1 : ((1 - (t' : ℝ)) * (q : ℝ) - (q : ℝ)) ^ 2 + ((1 - (t' : ℝ)) * 0 + (t' : ℝ)) ^ 2 =
              (t' : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) := by ring
          rw [h1]
          nlinarith
      · right
        rw [Niemytzki.ofPlane_mem_disc_iff (hraw_nonneg (t', p'))]
        simp only [Niemytzki.planeDisc, mem_ofPred_eq, raw]
        set a := p'.val.toPlane.1
        set b := p'.val.toPlane.2
        have hbpos : 0 < b := Niemytzki.pos_of_mem_disc hp'disc
        have hdisc : (a - (q : ℝ)) ^ 2 + b ^ 2 < 2 * (r / 4) * b := hp'disc
        have h1 : ((1 - (t' : ℝ)) * a - (q : ℝ)) ^ 2 ≤
            2 * (1 - (t' : ℝ)) ^ 2 * (a - (q : ℝ)) ^ 2 + 2 * (t' : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
          have : ((1 - (t' : ℝ)) * a - (q : ℝ)) =
              (1 - (t' : ℝ)) * (a - (q : ℝ)) - (t' : ℝ) * (q : ℝ) := by ring
          rw [this]
          nlinarith [sq_nonneg ((1 - (t' : ℝ)) * (a - (q : ℝ)) + (t' : ℝ) * (q : ℝ))]
        have h2 : ((1 - (t' : ℝ)) * b + (t' : ℝ)) ^ 2 ≤
            2 * (1 - (t' : ℝ)) ^ 2 * b ^ 2 + 2 * (t' : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((1 - (t' : ℝ)) * b - (t' : ℝ))]
        have h3 : (1 - (t' : ℝ)) ^ 2 ≤ 1 - (t' : ℝ) := by nlinarith
        have h4 : 0 < 1 - (t' : ℝ) := by linarith
        have h5 : 2 * (1 - (t' : ℝ)) ^ 2 * ((a - (q : ℝ)) ^ 2 + b ^ 2) <
            2 * r * ((1 - (t' : ℝ)) * b) := by
          have hpos_sq : 0 ≤ (a - (q : ℝ)) ^ 2 + b ^ 2 := by positivity
          have hstep1 : 2 * (1 - (t' : ℝ)) ^ 2 * ((a - (q : ℝ)) ^ 2 + b ^ 2) ≤
              2 * (1 - (t' : ℝ)) * ((a - (q : ℝ)) ^ 2 + b ^ 2) := by nlinarith
          nlinarith
        have h6 : 2 * (t' : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) ≤ 2 * r * (t' : ℝ) := by
          have hlt : 2 * (t' : ℝ) * ((q : ℝ) ^ 2 + 1) < r := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((q : ℝ) ^ 2 + 1))).1 ht'r
            linarith
          nlinarith
        nlinarith
  have hid : (ContinuousMap.id RationalTangentDisc).Nullhomotopic := by
    refine ⟨p₀, ⟨{
      toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun p ↦ by
        apply RationalTangentDisc.val_injective
        apply Niemytzki.toPlane_injective
        change (Niemytzki.ofPlane (raw (0, p))).toPlane = p.val.toPlane
        rw [Niemytzki.toPlane_ofPlane (hraw_nonneg (0, p))]
        dsimp [raw]
        ext <;> simp
      map_one_left := fun p ↦ by
        apply RationalTangentDisc.val_injective
        apply Niemytzki.toPlane_injective
        change (Niemytzki.ofPlane (raw (1, p))).toPlane = p₀.val.toPlane
        rw [Niemytzki.toPlane_ofPlane (hraw_nonneg (1, p))]
        dsimp [raw, p₀, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val]
        rw [Niemytzki.toPlane_ofUpper]
        ext <;> simp }⟩⟩
  exact (contractible_iff_id_nullhomotopic RationalTangentDisc).2 hid

/-- Horizontal translation by a rational number `c` on the rational tangent disc space. -/
private def rationalTangentDiscShiftFun (c : ℚ) (p : RationalTangentDisc) : RationalTangentDisc :=
  ⟨Niemytzki.ofPlane (p.val.toPlane.1 + c, p.val.toPlane.2), by
    have hnn : 0 ≤ (p.val.toPlane.1 + (c : ℝ), p.val.toPlane.2).2 := p.val.snd_nonneg
    rcases p.val_mem with h | ⟨q, hq⟩
    · exact RationalTangentDisc.mem_carrier_of_pos (by
        rw [Niemytzki.toPlane_ofPlane hnn]
        exact lt_of_le_of_ne p.val.snd_nonneg (Ne.symm h))
    · right
      rw [Niemytzki.toPlane_ofPlane hnn]
      exact ⟨q + c, by push_cast; linarith⟩⟩

/-- Horizontal translation by a rational number `c` is continuous on the rational tangent disc
space. -/
private theorem continuous_rationalTangentDiscShiftFun (c : ℚ) :
    Continuous (rationalTangentDiscShiftFun c) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hnn : ∀ z : RationalTangentDisc, 0 ≤ (z.val.toPlane.1 + (c : ℝ), z.val.toPlane.2).2 :=
    fun z ↦ z.val.snd_nonneg
  by_cases hp0 : p.val.toPlane.2 = 0
  · obtain ⟨q, hqp⟩ := RationalTangentDisc.exists_rat_of_mem_carrier p.val_mem hp0
    have hval : (rationalTangentDiscShiftFun c p).val = Niemytzki.axisPt ((q + c : ℚ) : ℝ) := by
      apply Niemytzki.toPlane_injective
      change (Niemytzki.ofPlane (p.val.toPlane.1 + c, p.val.toPlane.2)).toPlane = _
      rw [Niemytzki.toPlane_ofPlane (hnn p), Niemytzki.toPlane_axisPt, hqp,
        Niemytzki.toPlane_axisPt]
      push_cast; rfl
    rw [ContinuousAt, RationalTangentDisc.nhds_eq_comap (rationalTangentDiscShiftFun c p), hval,
      tendsto_comap_iff]
    rw [(Niemytzki.hasBasis_nhds_axisPt ((q + c : ℚ) : ℝ)).tendsto_right_iff]
    intro r hr
    let S : Set RationalTangentDisc :=
      RationalTangentDisc.val ⁻¹' insert (Niemytzki.axisPt q) (Niemytzki.disc q r)
    have hS : S ∈ 𝓝 p := by
      rw [RationalTangentDisc.nhds_eq_comap, hqp]
      exact preimage_mem_comap ((Niemytzki.hasBasis_nhds_axisPt q).mem_of_mem hr)
    filter_upwards [hS] with z hz
    change Niemytzki.ofPlane (z.val.toPlane.1 + c, z.val.toPlane.2) ∈
      insert (Niemytzki.axisPt ((q + c : ℚ) : ℝ)) (Niemytzki.disc ((q + c : ℚ) : ℝ) r)
    rcases hz with hzax | hzdisc
    · left
      apply Niemytzki.toPlane_injective
      rw [Niemytzki.toPlane_ofPlane (hnn z), hzax, Niemytzki.toPlane_axisPt,
        Niemytzki.toPlane_axisPt]
      push_cast; rfl
    · right
      rw [Niemytzki.ofPlane_mem_disc_iff (hnn z)]
      simp only [Niemytzki.planeDisc, mem_ofPred_eq]
      have : z.val.toPlane.1 + (c : ℝ) - ((q + c : ℚ) : ℝ) = z.val.toPlane.1 - (q : ℝ) := by
        push_cast; ring
      rw [this]
      exact hzdisc
  · rw [ContinuousAt, RationalTangentDisc.nhds_eq_comap (rationalTangentDiscShiftFun c p)]
    have hne0 : (rationalTangentDiscShiftFun c p).val.toPlane.2 ≠ 0 := by
      change (Niemytzki.ofPlane (p.val.toPlane.1 + c, p.val.toPlane.2)).toPlane.2 ≠ 0
      rw [Niemytzki.toPlane_ofPlane (hnn p)]
      exact hp0
    rw [Niemytzki.nhds_of_ne_zero hne0, comap_comap, tendsto_comap_iff]
    have heq : (Niemytzki.toPlane ∘ RationalTangentDisc.val) ∘ rationalTangentDiscShiftFun c =
        fun z : RationalTangentDisc ↦ (z.val.toPlane.1 + c, z.val.toPlane.2) :=
      funext fun z ↦ Niemytzki.toPlane_ofPlane (hnn z)
    rw [heq]
    have hc : Continuous (fun z : RationalTangentDisc ↦ (z.val.toPlane.1 + c, z.val.toPlane.2)) :=
      (((continuous_fst.comp (Niemytzki.continuous_toPlane.comp
        RationalTangentDisc.continuous_val)).add continuous_const).prodMk
        (continuous_snd.comp (Niemytzki.continuous_toPlane.comp
          RationalTangentDisc.continuous_val)))
    have hpt : (rationalTangentDiscShiftFun c p).val.toPlane =
        (p.val.toPlane.1 + c, p.val.toPlane.2) :=
      Niemytzki.toPlane_ofPlane (hnn p)
    rw [hpt]
    exact hc.continuousAt

/-- Horizontal shift by `1` as an autohomeomorphism of the rational tangent disc space. -/
private def rationalTangentDiscShift : RationalTangentDisc ≃ₜ RationalTangentDisc where
  toFun := rationalTangentDiscShiftFun 1
  invFun := rationalTangentDiscShiftFun (-1)
  left_inv p := by
    apply RationalTangentDisc.val_injective
    apply Niemytzki.toPlane_injective
    have h1 : (rationalTangentDiscShiftFun 1 p).val.toPlane =
        (p.val.toPlane.1 + (1 : ℚ), p.val.toPlane.2) :=
      Niemytzki.toPlane_ofPlane (q := (p.val.toPlane.1 + (1 : ℚ), p.val.toPlane.2))
        p.val.snd_nonneg
    have h2 : (rationalTangentDiscShiftFun (-1) (rationalTangentDiscShiftFun 1 p)).val.toPlane =
        ((rationalTangentDiscShiftFun 1 p).val.toPlane.1 + ((-1 : ℚ) : ℝ),
          (rationalTangentDiscShiftFun 1 p).val.toPlane.2) :=
      Niemytzki.toPlane_ofPlane (q := _) (rationalTangentDiscShiftFun 1 p).val.snd_nonneg
    rw [h2, h1]
    ext <;> push_cast <;> ring
  right_inv p := by
    apply RationalTangentDisc.val_injective
    apply Niemytzki.toPlane_injective
    have h1 : (rationalTangentDiscShiftFun (-1) p).val.toPlane =
        (p.val.toPlane.1 + ((-1 : ℚ) : ℝ), p.val.toPlane.2) :=
      Niemytzki.toPlane_ofPlane (q := (p.val.toPlane.1 + ((-1 : ℚ) : ℝ), p.val.toPlane.2))
        p.val.snd_nonneg
    have h2 : (rationalTangentDiscShiftFun 1 (rationalTangentDiscShiftFun (-1) p)).val.toPlane =
        ((rationalTangentDiscShiftFun (-1) p).val.toPlane.1 + (1 : ℚ),
          (rationalTangentDiscShiftFun (-1) p).val.toPlane.2) :=
      Niemytzki.toPlane_ofPlane (q := _) (rationalTangentDiscShiftFun (-1) p).val.snd_nonneg
    rw [h2, h1]
    ext <;> push_cast <;> ring
  continuous_toFun := continuous_rationalTangentDiscShiftFun 1
  continuous_invFun := continuous_rationalTangentDiscShiftFun (-1)

/-- The rational tangent disc topology does not have the fixed-point property. -/
theorem rationalTangentDisc_not_fixedPointProperty : ¬FixedPointProperty RationalTangentDisc := by
  intro _
  obtain ⟨p, hp⟩ := FixedPointProperty.out rationalTangentDiscShift
    rationalTangentDiscShift.continuous
  have h1 := congrArg (fun q : RationalTangentDisc ↦ q.val.toPlane.1) hp
  have hsh : (rationalTangentDiscShift p).val.toPlane =
      (p.val.toPlane.1 + (1 : ℚ), p.val.toPlane.2) :=
    Niemytzki.toPlane_ofPlane (q := (p.val.toPlane.1 + (1 : ℚ), p.val.toPlane.2)) p.val.snd_nonneg
  rw [hsh] at h1
  push_cast at h1
  linarith

/-- The rational tangent disc topology is not rigid. -/
theorem rationalTangentDisc_not_rigid : ¬RigidSpace RationalTangentDisc := by
  intro _
  have hrid := RigidSpace.out rationalTangentDiscShift
  have hfix : rationalTangentDiscShift (RationalTangentDisc.ofRat 0) =
      RationalTangentDisc.ofRat 0 := by rw [hrid]; rfl
  have h1 := congrArg (fun q : RationalTangentDisc ↦ q.val.toPlane.1) hfix
  have hsh : (rationalTangentDiscShift (RationalTangentDisc.ofRat 0)).val.toPlane =
      ((RationalTangentDisc.ofRat 0).val.toPlane.1 + (1 : ℚ),
        (RationalTangentDisc.ofRat 0).val.toPlane.2) :=
    Niemytzki.toPlane_ofPlane (q := _) (RationalTangentDisc.ofRat 0).val.snd_nonneg
  rw [hsh] at h1
  simp [RationalTangentDisc.ofRat, RationalTangentDisc.val] at h1

/-- The rational tangent disc topology is not homogeneous. -/
theorem rationalTangentDisc_not_homogeneous : ¬HomogeneousSpace RationalTangentDisc := by
  intro _
  have _ : IsCompletelyMetrizableSpace RationalTangentDisc :=
    RationalTangentDisc.isCompletelyMetrizableSpace
  exact rationalTangentDisc_not_locallyCompact homogeneous_sigmaCompact_t2_baire_locallyCompact

/-- The rational tangent disc topology is not countable dense homogeneous. -/
theorem rationalTangentDisc_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace RationalTangentDisc := by
  intro _
  have _ : IsCompletelyMetrizableSpace RationalTangentDisc :=
    RationalTangentDisc.isCompletelyMetrizableSpace
  exact rationalTangentDisc_not_locallyCompact
    sigmaCompact_secondCountable_t2_baire_cdh_locallyCompact

/-- The rational tangent disc topology has no countable dispersion set (it contains the open upper
half-plane). -/
theorem rationalTangentDisc_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet RationalTangentDisc := by
  rintro ⟨D, hDc, hDtd⟩
  have hex : ∃ x : ℝ, x ∉ (fun p : RationalTangentDisc ↦ p.val.toPlane.1) '' D := by
    by_contra h
    push Not at h
    exact not_countable (Set.countable_univ_iff.1 ((hDc.image _).mono fun x _ ↦ h x))
  obtain ⟨x, hx⟩ := hex
  let f : ℝ → RationalTangentDisc := fun t ↦
    RationalTangentDisc.ofHalfPlane ⟨(x, max t 1), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hf : Continuous f :=
    RationalTangentDisc.continuous_ofHalfPlane.comp
      ((continuous_const.prodMk (continuous_id.max continuous_const)).subtype_mk _)
  have hsub : range f ⊆ Dᶜ := by
    rintro _ ⟨t, rfl⟩ htD
    refine hx ⟨f t, htD, ?_⟩
    simp [f, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val]
  have heq := congrArg (fun p : RationalTangentDisc ↦ p.val.toPlane.2)
    (hDtd (range f) hsub (isPreconnected_range hf) ⟨1, rfl⟩ ⟨2, rfl⟩)
  simp [f, RationalTangentDisc.ofHalfPlane, RationalTangentDisc.val] at heq

/-- The rational tangent disc topology does not embed into the real line. -/
theorem rationalTangentDisc_not_embeddableInRealLine :
    ¬EmbeddableInRealLine RationalTangentDisc := fun _ ↦
  rationalTangentDisc_not_hasCountableDispersionSet embeddableInRealLine_hasCountableDispersionSet

/-- The rational tangent disc topology is countable-dimensional (union of the open upper
half-plane and the discrete rational axis). -/
theorem rationalTangentDisc_countableDimensional :
    CountableDimensionalSpace RationalTangentDisc := by
  have hemb : Topology.IsEmbedding
      (Subtype.val ∘ RationalTangentDisc.upperHomeomorph : RationalTangentDisc.upper → ℝ × ℝ) :=
    Topology.IsEmbedding.subtypeVal.comp RationalTangentDisc.upperHomeomorph.isEmbedding
  obtain ⟨B, hBcov, hBzd⟩ := countableDimensionalSpace_of_embedding_plane hemb
  let A : ℕ → Set RationalTangentDisc := fun n ↦
    match n with
    | 0 => RationalTangentDisc.axisPart
    | k + 1 => Subtype.val '' B k
  refine ⟨A, ?_, fun n ↦ ?_⟩
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hp : p.val.toPlane.2 = 0
    · exact ⟨0, hp⟩
    · have hpu : p ∈ RationalTangentDisc.upper := hp
      have hmem : (⟨p, hpu⟩ : RationalTangentDisc.upper) ∈ ⋃ k, B k := hBcov ▸ trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      exact ⟨k + 1, ⟨p, hpu⟩, hk, rfl⟩
  · match n with
    | 0 =>
      change ZeroDimensionalSpace RationalTangentDisc.axisPart
      infer_instance
    | k + 1 =>
      have _ : ZeroDimensionalSpace (B k) := hBzd k
      have hy_upper : ∀ y : A (k + 1), y.val ∈ RationalTangentDisc.upper := fun y ↦ by
        obtain ⟨z, _, hz⟩ := y.property
        exact hz ▸ z.property
      have hy_B : ∀ y : A (k + 1), (⟨y.val, hy_upper y⟩ : RationalTangentDisc.upper) ∈ B k :=
        fun y ↦ by
          obtain ⟨z, hzB, hz⟩ := y.property
          have hzeq : (⟨y.val, hy_upper y⟩ : RationalTangentDisc.upper) = z := Subtype.ext hz.symm
          exact hzeq ▸ hzB
      let ek : B k ≃ₜ A (k + 1) :=
        { toFun := fun x ↦ ⟨x.val.val, x.val, x.property, rfl⟩
          invFun := fun y ↦ ⟨⟨y.val, hy_upper y⟩, hy_B y⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun y ↦ Subtype.ext rfl
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            (continuous_subtype_val.subtype_mk hy_upper).subtype_mk hy_B }
      exact (Homeomorph.zeroDimensionalSpace_iff ek).1 inferInstance

/-- The rational tangent disc topology is weakly infinite-dimensional. -/
theorem rationalTangentDisc_weaklyInfiniteDimensional :
    WeaklyInfiniteDimensionalSpace RationalTangentDisc := by
  have _ : CountableDimensionalSpace RationalTangentDisc :=
    rationalTangentDisc_countableDimensional
  exact countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional

/-! ### 5. Hyperbolic region -/

/-- The hyperbolic region is locally compact. -/
theorem hyperbolicRegion_locallyCompact : LocallyCompactSpace HyperbolicRegion := inferInstance

/-- The hyperbolic region is not nowhere locally compact. -/
theorem hyperbolicRegion_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace HyperbolicRegion := fun _ ↦
  (locallyCompact_nowhereLocallyCompact_isEmpty (X := HyperbolicRegion)).false
    (Classical.arbitrary _)

/-- The hyperbolic region is not punctiform (it contains the segment `{1} × [1, 2]`). -/
theorem hyperbolicRegion_not_punctiform : ¬PunctiformSpace HyperbolicRegion := by
  intro _
  let f : ℝ → HyperbolicRegion :=
    fun t ↦ HyperbolicRegion.verticalRay ⟨max t 1, le_max_right _ _⟩
  have hf : Continuous f :=
    (continuous_const.prodMk (continuous_id.max continuous_const)).subtype_mk _
  have hsub := PunctiformSpace.out (f '' Icc 1 2) (isCompact_Icc.image hf)
    (isPreconnected_Icc.image f hf.continuousOn)
  have heq := congrArg (fun p : HyperbolicRegion ↦ p.val.2)
    (hsub ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩)
  norm_num [f, HyperbolicRegion.verticalRay] at heq

/-- The hyperbolic region is not contractible (it is disconnected). -/
theorem hyperbolicRegion_not_contractible : ¬ContractibleSpace HyperbolicRegion := by
  intro _
  have _ : PathPreconnectedSpace HyperbolicRegion := contractible_pathPreconnected
  exact HyperbolicRegion.not_preconnectedSpace inferInstance

/-- The hyperbolic region does not have the fixed-point property (it is disconnected). -/
theorem hyperbolicRegion_not_fixedPointProperty : ¬FixedPointProperty HyperbolicRegion := by
  intro _
  exact HyperbolicRegion.not_preconnectedSpace fixedPointProperty_preconnected

/-- Central reflection `(x, y) ↦ (-x, -y)` on the hyperbolic region. -/
private def hyperbolicRegionNeg : HyperbolicRegion ≃ₜ HyperbolicRegion where
  toFun p := ⟨(-p.val.1, -p.val.2), by
    have hp : 1 ≤ p.val.1 * p.val.2 := p.property
    change 1 ≤ (-p.val.1) * (-p.val.2)
    linarith⟩
  invFun p := ⟨(-p.val.1, -p.val.2), by
    have hp : 1 ≤ p.val.1 * p.val.2 := p.property
    change 1 ≤ (-p.val.1) * (-p.val.2)
    linarith⟩
  left_inv p := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
  right_inv p := Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun p ↦ by
        have hp : 1 ≤ p.val.1 * p.val.2 := p.property
        change 1 ≤ (-p.val.1) * (-p.val.2)
        linarith
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun p ↦ by
        have hp : 1 ≤ p.val.1 * p.val.2 := p.property
        change 1 ≤ (-p.val.1) * (-p.val.2)
        linarith

/-- The hyperbolic region is not rigid (central reflection swaps its two branches). -/
theorem hyperbolicRegion_not_rigid : ¬RigidSpace HyperbolicRegion := by
  intro _
  have hrid := RigidSpace.out hyperbolicRegionNeg
  let p : HyperbolicRegion := HyperbolicRegion.verticalRay ⟨1, le_rfl⟩
  have hfix : hyperbolicRegionNeg p = p := by rw [hrid]; rfl
  have h1 := congrArg (fun q : HyperbolicRegion ↦ q.val.1) hfix
  norm_num [hyperbolicRegionNeg, p, HyperbolicRegion.verticalRay] at h1

/-- The hyperbolic region has no countable dispersion set (it contains `[1, ∞) × [1, ∞)`). -/
theorem hyperbolicRegion_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet HyperbolicRegion := by
  rintro ⟨D, hDc, hDtd⟩
  have hIci_unc : ¬(Ici (1 : ℝ)).Countable := by
    intro hc
    have h1 : Cardinal.mk (Ici (1 : ℝ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 hc
    rw [Cardinal.mk_Ici_real] at h1
    exact not_lt_of_ge h1 Cardinal.aleph0_lt_continuum
  obtain ⟨x, hx1, hxD⟩ : ∃ x ∈ Ici (1 : ℝ), x ∉ (fun p : HyperbolicRegion ↦ p.val.1) '' D := by
    by_contra h
    push Not at h
    exact hIci_unc ((hDc.image _).mono h)
  let f : ℝ → HyperbolicRegion := fun t ↦ ⟨(x, max t 1), by
    change 1 ≤ x * max t 1
    have h1 : (1 : ℝ) ≤ x := hx1
    have h2 : (1 : ℝ) ≤ max t 1 := le_max_right _ _
    nlinarith⟩
  have hf : Continuous f :=
    (continuous_const.prodMk (continuous_id.max continuous_const)).subtype_mk _
  have hsub : range f ⊆ Dᶜ := by
    rintro _ ⟨t, rfl⟩ htD
    exact hxD ⟨f t, htD, rfl⟩
  have heq := congrArg (fun p : HyperbolicRegion ↦ p.val.2)
    (hDtd (range f) hsub (isPreconnected_range hf) ⟨1, rfl⟩ ⟨2, rfl⟩)
  norm_num [f] at heq

/-- The hyperbolic region does not embed into the real line. -/
theorem hyperbolicRegion_not_embeddableInRealLine : ¬EmbeddableInRealLine HyperbolicRegion :=
  fun _ ↦ hyperbolicRegion_not_hasCountableDispersionSet
    embeddableInRealLine_hasCountableDispersionSet

/-- The hyperbolic region is countable-dimensional. -/
theorem hyperbolicRegion_countableDimensional : CountableDimensionalSpace HyperbolicRegion :=
  countableDimensionalSpace_of_embedding_plane Topology.IsEmbedding.subtypeVal

/-- The hyperbolic region is weakly infinite-dimensional. -/
theorem hyperbolicRegion_weaklyInfiniteDimensional :
    WeaklyInfiniteDimensionalSpace HyperbolicRegion := by
  have _ : CountableDimensionalSpace HyperbolicRegion := hyperbolicRegion_countableDimensional
  exact countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional

/-! ### 6. Two-point double of the complete Erdős dispersion space -/

/-- The two-point double of the complete Erdős dispersion space is punctiform. -/
theorem dispersionDouble_punctiform : PunctiformSpace DispersionDouble.Space :=
  hasDispersionPoint_t2_punctiform

/-- The two-point double of the complete Erdős dispersion space is totally path-disconnected. -/
theorem dispersionDouble_totallyPathDisconnected :
    TotallyPathDisconnectedSpace DispersionDouble.Space := by
  have _ : PunctiformSpace DispersionDouble.Space := dispersionDouble_punctiform
  exact punctiform_totallyPathDisconnected

/-- The two-point double of the complete Erdős dispersion space is nowhere locally compact. -/
theorem dispersionDouble_nowhereLocallyCompact :
    NowhereLocallyCompactSpace DispersionDouble.Space := by
  by_contra hnlc
  have _ : PunctiformSpace DispersionDouble.Space := dispersionDouble_punctiform
  have _ : Subsingleton DispersionDouble.Space :=
    connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
  exact not_subsingleton DispersionDouble.Space inferInstance

/-- The two-point double of the complete Erdős dispersion space is not locally compact. -/
theorem dispersionDouble_not_locallyCompact : ¬LocallyCompactSpace DispersionDouble.Space := by
  intro _
  have _ : NowhereLocallyCompactSpace DispersionDouble.Space :=
    dispersionDouble_nowhereLocallyCompact
  exact (locallyCompact_nowhereLocallyCompact_isEmpty (X := DispersionDouble.Space)).false
    DispersionDouble.point

/-- The two-point double of the complete Erdős dispersion space has no isolated points. -/
theorem dispersionDouble_not_hasIsolatedPoint : ¬HasIsolatedPoint DispersionDouble.Space :=
  fun _ ↦ hasIsolatedPoint_not_nowhereLocallyCompact dispersionDouble_nowhereLocallyCompact

/-- The two-point double of the complete Erdős dispersion space is not homogeneous. -/
theorem dispersionDouble_not_homogeneous : ¬HomogeneousSpace DispersionDouble.Space := by
  intro _
  have _ : Subsingleton DispersionDouble.Space := homogeneous_hasDispersionPoint_t1_subsingleton
  exact not_subsingleton DispersionDouble.Space inferInstance

/-- The two-point double of the complete Erdős dispersion space is not countable dense
homogeneous. -/
theorem dispersionDouble_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace DispersionDouble.Space := fun _ ↦
  dispersionDouble_not_homogeneous
    connected_secondCountable_baire_countableDenseHomogeneous_homogeneous

/-- Swapping the upper and lower copies of the two-point double. -/
private def dispersionDoubleFlip : DispersionDouble.Space ≃ₜ DispersionDouble.Space where
  toFun z := ⟨(z.val.1, -z.val.2), by
    rcases z.property with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)⟩
  invFun z := ⟨(z.val.1, -z.val.2), by
    rcases z.property with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv z := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun z ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rcases z.property with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk fun z ↦ by
        dsimp only [Function.comp_apply, Pi.neg_apply]
        rcases z.property with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)

/-- The two-point double of the complete Erdős dispersion space is not rigid (flipping the two
copies is a nontrivial autohomeomorphism). -/
theorem dispersionDouble_not_rigid : ¬RigidSpace DispersionDouble.Space := by
  classical
  intro _
  have hinf : Infinite DispersionDouble.Seed := by
    rw [← Cardinal.aleph0_le_mk_iff]
    change Cardinal.aleph0 ≤ Cardinal.mk CompleteErdosInfinity
    rw [CompleteErdosInfinity.cardinalityContinuum]
    exact Cardinal.aleph0_lt_continuum.le
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({DispersionDouble.apex, DispersionDouble.join} :
    Finset DispersionDouble.Seed)
  have hx_ne : x ≠ DispersionDouble.apex ∧ x ≠ DispersionDouble.join := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
  have hdisp_ne : DispersionDouble.displacement x ≠ 0 := fun h ↦ by
    rcases (DispersionDouble.displacement_eq_zero_iff x).1 h with rfl | rfl
    · exact hx_ne.1 rfl
    · exact hx_ne.2 rfl
  have hrid := RigidSpace.out dispersionDoubleFlip
  have hfix : dispersionDoubleFlip (DispersionDouble.upper x) = DispersionDouble.upper x := by
    rw [hrid]; rfl
  have h2 := congrArg (fun z : DispersionDouble.Space ↦ z.val.2) hfix
  dsimp [dispersionDoubleFlip, DispersionDouble.upper] at h2
  exact hdisp_ne (by linarith)

/-- The two-point double of the complete Erdős dispersion space is not contractible. -/
theorem dispersionDouble_not_contractible : ¬ContractibleSpace DispersionDouble.Space := by
  have _ : TotallyPathDisconnectedSpace DispersionDouble.Space :=
    dispersionDouble_totallyPathDisconnected
  exact not_contractible_of_totallyPathDisconnected_nontrivial

/-- The two-point double of the complete Erdős dispersion space does not embed into `ℝ`. -/
theorem dispersionDouble_not_embeddableInRealLine :
    ¬EmbeddableInRealLine DispersionDouble.Space := by
  intro _
  have _ : PunctiformSpace DispersionDouble.Space := dispersionDouble_punctiform
  have _ : ZeroDimensionalSpace DispersionDouble.Space :=
    embeddableInRealLine_punctiform_zeroDimensional
  have _ : TotallySeparatedSpace DispersionDouble.Space := inferInstance
  obtain ⟨x, y, hxy⟩ := exists_pair_ne DispersionDouble.Space
  exact hxy (TotallyDisconnectedSpace.isTotallyDisconnected_univ univ Subset.rfl
    isPreconnected_univ trivial trivial)

/-- The two-point double of the complete Erdős dispersion space has a countable dispersion set. -/
theorem dispersionDouble_hasCountableDispersionSet :
    HasCountableDispersionSet DispersionDouble.Space :=
  hasDispersionPoint_hasCountableDispersionSet

/-! ### 7. Bucket-handle continuum -/

/-- The bucket-handle continuum is not nowhere locally compact (it is compact and nonempty). -/
theorem bucketHandle_not_nowhereLocallyCompact : ¬NowhereLocallyCompactSpace BucketHandle.Space :=
  fun _ ↦ (locallyCompact_nowhereLocallyCompact_isEmpty (X := BucketHandle.Space)).false
    (BucketHandle.arcMap 0)

/-- The bucket-handle continuum is not punctiform. -/
theorem bucketHandle_not_punctiform : ¬PunctiformSpace BucketHandle.Space :=
  not_punctiform_of_compact_connected_nontrivial

/-- The bucket-handle continuum has no isolated points. -/
theorem bucketHandle_not_hasIsolatedPoint : ¬HasIsolatedPoint BucketHandle.Space := by
  intro _
  have _ : Subsingleton BucketHandle.Space := connected_t1_hasIsolatedPoint_subsingleton
  exact not_subsingleton BucketHandle.Space inferInstance

/-- The bucket-handle continuum is not contractible. -/
theorem bucketHandle_not_contractible : ¬ContractibleSpace BucketHandle.Space := fun _ ↦
  BucketHandle.not_pathPreconnectedSpace contractible_pathPreconnected

/-- The bucket-handle continuum has no countable dispersion set. -/
theorem bucketHandle_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet BucketHandle.Space := by
  have _ : SecondCountableTopology BucketHandle.Space := by
    let _ := TopologicalSpace.metrizableSpaceMetric BucketHandle.Space
    infer_instance
  exact indecomposable_compact_not_hasCountableDispersionSet BucketHandle.indecomposable

/-- The bucket-handle continuum does not embed into the real line. -/
theorem bucketHandle_not_embeddableInRealLine : ¬EmbeddableInRealLine BucketHandle.Space :=
  fun _ ↦ BucketHandle.not_pathPreconnectedSpace embeddableInRealLine_preconnected_pathPreconnected

/-- The bucket-handle continuum is not homogeneous: `arcMap 0` fails to cut any proper
subcontinuum containing it, whereas `arcMap (1 / 2)` cuts the proper subcontinuum `range arcMap`. -/
theorem bucketHandle_not_homogeneous : ¬HomogeneousSpace BucketHandle.Space := by
  intro _
  let z₀ : BucketHandle.Space := BucketHandle.arcMap 0
  let z₁ : BucketHandle.Space := BucketHandle.arcMap BucketHandle.midpoint
  obtain ⟨h, hh⟩ := HomogeneousSpace.out z₁ z₀
  let A : Set BucketHandle.Space := range BucketHandle.arcMap
  have hAcmp : IsCompact A := isCompact_range BucketHandle.arcMap.continuous
  have hAconn : IsPreconnected A := isPreconnected_range BucketHandle.arcMap.continuous
  have hAne : A ≠ univ := fun huniv ↦ by
    apply BucketHandle.not_pathPreconnectedSpace
    refine ⟨fun x y ↦ ?_⟩
    have hxA : x ∈ A := huniv ▸ mem_univ x
    have hyA : y ∈ A := huniv ▸ mem_univ y
    obtain ⟨s, hs⟩ := hxA
    obtain ⟨t, ht⟩ := hyA
    have hpc : PathConnectedSpace unitInterval :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected
        ⟨0, by norm_num⟩)
    obtain ⟨γ⟩ := PathConnectedSpace.joined s t
    exact ⟨(γ.map BucketHandle.arcMap.continuous).cast hs.symm ht.symm⟩
  let K : Set BucketHandle.Space := h '' A
  have hKcmp : IsCompact K := hAcmp.image h.continuous
  have hKconn : IsPreconnected K := hAconn.image h h.continuous.continuousOn
  have hKne : K ≠ univ := fun huniv ↦ hAne (by
    ext x
    simp only [mem_univ, iff_true]
    have hx : h x ∈ K := huniv ▸ mem_univ (h x)
    obtain ⟨w, hw, hwx⟩ := hx
    exact h.injective hwx ▸ hw)
  obtain ⟨n, hn⟩ := BucketHandle.exists_injOn_projection hKcmp hKconn hKne
  let π : BucketHandle.Space → ℝ := fun x ↦ (x.val n : ℝ)
  have hπ_cont : Continuous π := continuous_subtype_val.comp
    (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval) (fun _ ↦ BucketHandle.tent)
      n).continuous
  have hπ_inj : InjOn π K := fun x hx y hy hxy ↦ hn hx hy (Subtype.ext hxy)
  have hπ_z0 : π z₀ = 0 := by
    change ((BucketHandle.arcMap 0).val n : ℝ) = 0
    simp [BucketHandle.arcMap, SequentialInverseLimit.lift, BucketHandle.arcCoordinate]
  have hKdiff_conn : IsPreconnected (K \ {z₀}) := by
    have hπ_ge : ∀ x ∈ K, 0 ≤ π x := fun x _ ↦ unitInterval.nonneg (x.val n)
    have himg_conn : IsPreconnected (π '' (K \ {z₀})) := by
      have hord : (π '' (K \ {z₀})).OrdConnected := by
        refine ⟨?_⟩
        rintro _ ⟨x, ⟨hxK, hxz⟩, rfl⟩ _ ⟨y, ⟨hyK, hyz⟩, rfl⟩ t ⟨hxt, hty⟩
        have hmem : t ∈ π '' K :=
          (hKconn.image π hπ_cont.continuousOn).ordConnected.out ⟨x, hxK, rfl⟩ ⟨y, hyK, rfl⟩
            ⟨hxt, hty⟩
        obtain ⟨w, hwK, rfl⟩ := hmem
        refine ⟨w, ⟨hwK, ?_⟩, rfl⟩
        intro hwz
        have h0 : π w = 0 := hwz ▸ hπ_z0
        have hx0 : π x = 0 := le_antisymm (h0 ▸ hxt) (hπ_ge x hxK)
        exact hxz (hπ_inj hxK ⟨z₁, ⟨BucketHandle.midpoint, rfl⟩, hh⟩ (hx0.trans hπ_z0.symm))
      exact hord.convex.isPreconnected
    let fK : K → ℝ := fun x ↦ π x.val
    have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKcmp
    have hfK_emb : Topology.IsEmbedding fK :=
      ((hπ_cont.comp continuous_subtype_val).isClosedEmbedding
        (fun a b hab ↦ Subtype.ext (hπ_inj a.property b.property hab))).isEmbedding
    let S : Set K := {x : K | x.val ≠ z₀}
    have hfKS : fK '' S = π '' (K \ {z₀}) := by
      ext r
      constructor
      · rintro ⟨x, hxS, rfl⟩; exact ⟨x.val, ⟨x.property, hxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxK, hxz⟩, rfl⟩; exact ⟨⟨x, hxK⟩, hxz, rfl⟩
    have hSconn : IsPreconnected S := (hfK_emb.isInducing.isPreconnected_image (s := S)).1
      (hfKS ▸ himg_conn)
    have hSimg : Subtype.val '' S = K \ {z₀} := by
      ext x
      constructor
      · rintro ⟨w, hwS, rfl⟩; exact ⟨w.property, hwS⟩
      · rintro ⟨hxK, hxz⟩; exact ⟨⟨x, hxK⟩, hxz, rfl⟩
    exact hSimg ▸ hSconn.image Subtype.val continuous_subtype_val.continuousOn
  have hAdiff_conn : IsPreconnected (A \ {z₁}) := by
    have heq : h.symm '' (K \ {z₀}) = A \ {z₁} := by
      ext x
      simp only [mem_image, Set.mem_sdiff, K]
      constructor
      · rintro ⟨y, ⟨⟨w, hwA, rfl⟩, hyz⟩, rfl⟩
        refine ⟨by simpa using hwA, fun hwx ↦ hyz ?_⟩
        rw [← hh]
        have : w = z₁ := by simpa using hwx
        rw [this]
        rfl
      · rintro ⟨hxA, hxz⟩
        refine ⟨h x, ⟨⟨x, hxA, rfl⟩, fun hxeq ↦ hxz (h.injective (hxeq.trans hh.symm))⟩,
          h.symm_apply_apply x⟩
    exact heq ▸ hKdiff_conn.image h.symm h.symm.continuous.continuousOn
  have harc_emb : Topology.IsEmbedding BucketHandle.arcMap :=
    (BucketHandle.arcMap.continuous.isClosedEmbedding BucketHandle.injective_arcMap).isEmbedding
  have himg_eq :
      BucketHandle.arcMap '' ({BucketHandle.midpoint}ᶜ : Set unitInterval) = A \ {z₁} := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff, A]
    constructor
    · rintro ⟨t, htm, rfl⟩
      exact ⟨⟨t, rfl⟩, fun h ↦ htm (BucketHandle.injective_arcMap h)⟩
    · rintro ⟨⟨t, rfl⟩, hne⟩
      exact ⟨t, fun h ↦ hne (congrArg BucketHandle.arcMap h), rfl⟩
  have hI_conn : IsPreconnected ({BucketHandle.midpoint}ᶜ : Set unitInterval) :=
    (harc_emb.isInducing.isPreconnected_image).1 (himg_eq ▸ hAdiff_conn)
  have hU : IsOpen ({t : unitInterval | (t : ℝ) < 1 / 2}) :=
    isOpen_lt continuous_subtype_val continuous_const
  have hV : IsOpen ({t : unitInterval | 1 / 2 < (t : ℝ)}) :=
    isOpen_lt continuous_const continuous_subtype_val
  have hcov : ({BucketHandle.midpoint}ᶜ : Set unitInterval) ⊆
      {t : unitInterval | (t : ℝ) < 1 / 2} ∪ {t : unitInterval | 1 / 2 < (t : ℝ)} := by
    intro t ht
    have hne : (t : ℝ) ≠ 1 / 2 := fun h ↦ ht (Subtype.ext h)
    exact lt_or_gt_of_ne hne
  have h0m : (0 : unitInterval) ≠ BucketHandle.midpoint := fun h ↦ by
    have := congrArg (fun t : unitInterval ↦ (t : ℝ)) h
    norm_num [BucketHandle.midpoint] at this
  have h1m : (1 : unitInterval) ≠ BucketHandle.midpoint := fun h ↦ by
    have := congrArg (fun t : unitInterval ↦ (t : ℝ)) h
    norm_num [BucketHandle.midpoint] at this
  obtain ⟨t, -, ht1, ht2⟩ := hI_conn _ _ hU hV hcov
    ⟨0, h0m, by norm_num⟩ ⟨1, h1m, by norm_num⟩
  have h1 : (t : ℝ) < 1 / 2 := ht1
  have h2 : 1 / 2 < (t : ℝ) := ht2
  linarith

/-- The bucket-handle continuum is not countable dense homogeneous. -/
theorem bucketHandle_not_countableDenseHomogeneous :
    ¬CountableDenseHomogeneousSpace BucketHandle.Space := by
  intro _
  let _ := TopologicalSpace.metrizableSpaceMetric BucketHandle.Space
  exact bucketHandle_not_homogeneous
    connected_secondCountable_baire_countableDenseHomogeneous_homogeneous

/-- The shift homeomorphism on the bucket-handle inverse limit. -/
private def bucketHandleShift : BucketHandle.Space ≃ₜ BucketHandle.Space where
  toFun x := ⟨fun n ↦ x.val (n + 1), fun n ↦ x.property (n + 1)⟩
  invFun x :=
    ⟨fun n ↦ match n with | 0 => BucketHandle.tent (x.val 0) | k + 1 => x.val k,
      fun n ↦ match n with
        | 0 => rfl
        | k + 1 => x.property k⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact x.property 0
    | succ k => rfl
  right_inv x := Subtype.ext (funext fun _ ↦ rfl)
  continuous_toFun :=
    (continuous_pi fun n ↦
      (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval)
        (fun _ ↦ BucketHandle.tent) (n + 1)).continuous).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun n ↦ match n with
      | 0 => BucketHandle.tent.continuous.comp
          (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval)
            (fun _ ↦ BucketHandle.tent) 0).continuous
      | k + 1 => (SequentialInverseLimit.projection (X := fun _ ↦ unitInterval)
          (fun _ ↦ BucketHandle.tent) k).continuous).subtype_mk _

/-- The bucket-handle continuum is not rigid (the inverse-limit shift is a nontrivial
autohomeomorphism). -/
theorem bucketHandle_not_rigid : ¬RigidSpace BucketHandle.Space := by
  intro _
  have hrid := RigidSpace.out bucketHandleShift
  have hfix : bucketHandleShift (BucketHandle.arcMap 1) = BucketHandle.arcMap 1 := by
    rw [hrid]; rfl
  have h0 := congrArg (fun x : BucketHandle.Space ↦ (x.val 0 : ℝ)) hfix
  have h0' : ((1 : unitInterval) : ℝ) / (2 : ℝ) ^ 1 = ((1 : unitInterval) : ℝ) / (2 : ℝ) ^ 0 := h0
  norm_num at h0'

/-! ### 8. Arcless hereditarily decomposable continuum -/

/-- The arcless hereditarily decomposable continuum is not nowhere locally compact. -/
theorem sineInsertion_not_nowhereLocallyCompact :
    ¬NowhereLocallyCompactSpace SineInsertionConstruction.Space := fun _ ↦
  (locallyCompact_nowhereLocallyCompact_isEmpty (X := SineInsertionConstruction.Space)).false
    (Classical.arbitrary _)

/-- The arcless hereditarily decomposable continuum is not punctiform. -/
theorem sineInsertion_not_punctiform : ¬PunctiformSpace SineInsertionConstruction.Space :=
  not_punctiform_of_compact_connected_nontrivial

/-- The arcless hereditarily decomposable continuum has no isolated points. -/
theorem sineInsertion_not_hasIsolatedPoint : ¬HasIsolatedPoint SineInsertionConstruction.Space := by
  intro _
  have _ : Subsingleton SineInsertionConstruction.Space :=
    connected_t1_hasIsolatedPoint_subsingleton
  exact not_subsingleton SineInsertionConstruction.Space inferInstance

/-- The arcless hereditarily decomposable continuum is not contractible. -/
theorem sineInsertion_not_contractible : ¬ContractibleSpace SineInsertionConstruction.Space :=
  not_contractible_of_totallyPathDisconnected_nontrivial

/-- The arcless hereditarily decomposable continuum does not embed into the real line. -/
theorem sineInsertion_not_embeddableInRealLine :
    ¬EmbeddableInRealLine SineInsertionConstruction.Space := by
  intro _
  have _ : PathPreconnectedSpace SineInsertionConstruction.Space :=
    embeddableInRealLine_preconnected_pathPreconnected
  obtain ⟨x, y, hxy⟩ := exists_pair_ne SineInsertionConstruction.Space
  exact hxy (TotallyPathDisconnectedSpace.eq_of_joined x y (PathPreconnectedSpace.joined x y))

/-! ### 9. Complete metric biconnected space without a dispersion point (under CH) -/

/-- Under CH, the complete metric biconnected space is punctiform. -/
theorem completeMetricBiconnected_punctiform (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    PunctiformSpace (CompleteMetricBiconnected.Space hCH) := by
  have _ : BiconnectedSpace (CompleteMetricBiconnected.Space hCH) :=
    CompleteMetricBiconnected.biconnectedSpace hCH
  exact biconnected_t2_punctiform

/-- Under CH, the complete metric biconnected space is totally path-disconnected. -/
theorem completeMetricBiconnected_totallyPathDisconnected
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    TotallyPathDisconnectedSpace (CompleteMetricBiconnected.Space hCH) := by
  have _ : PunctiformSpace (CompleteMetricBiconnected.Space hCH) :=
    completeMetricBiconnected_punctiform hCH
  exact punctiform_totallyPathDisconnected

/-- Under CH, the complete metric biconnected space is nowhere locally compact. -/
theorem completeMetricBiconnected_nowhereLocallyCompact
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    NowhereLocallyCompactSpace (CompleteMetricBiconnected.Space hCH) := by
  by_contra hnlc
  have _ : BiconnectedSpace (CompleteMetricBiconnected.Space hCH) :=
    CompleteMetricBiconnected.biconnectedSpace hCH
  have _ : PreconnectedSpace (CompleteMetricBiconnected.Space hCH) := inferInstance
  have _ : PunctiformSpace (CompleteMetricBiconnected.Space hCH) :=
    completeMetricBiconnected_punctiform hCH
  have _ : Subsingleton (CompleteMetricBiconnected.Space hCH) :=
    connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
  exact not_subsingleton (CompleteMetricBiconnected.Space hCH) inferInstance

/-- Under CH, the complete metric biconnected space is not locally compact. -/
theorem completeMetricBiconnected_not_locallyCompact
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬LocallyCompactSpace (CompleteMetricBiconnected.Space hCH) := by
  intro _
  have _ : NowhereLocallyCompactSpace (CompleteMetricBiconnected.Space hCH) :=
    completeMetricBiconnected_nowhereLocallyCompact hCH
  exact (locallyCompact_nowhereLocallyCompact_isEmpty
    (X := CompleteMetricBiconnected.Space hCH)).false (Classical.arbitrary _)

/-- Under CH, the complete metric biconnected space is not σ-compact. -/
theorem completeMetricBiconnected_not_sigmaCompact
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬SigmaCompactSpace (CompleteMetricBiconnected.Space hCH) := by
  intro _
  have _ : NowhereLocallyCompactSpace (CompleteMetricBiconnected.Space hCH) :=
    completeMetricBiconnected_nowhereLocallyCompact hCH
  exact (sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty
    (X := CompleteMetricBiconnected.Space hCH)).false (Classical.arbitrary _)

/-- Under CH, the complete metric biconnected space is not compact. -/
theorem completeMetricBiconnected_not_compact
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬CompactSpace (CompleteMetricBiconnected.Space hCH) := fun _ ↦
  completeMetricBiconnected_not_sigmaCompact hCH inferInstance

/-- Under CH, the complete metric biconnected space has no isolated points. -/
theorem completeMetricBiconnected_not_hasIsolatedPoint
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬HasIsolatedPoint (CompleteMetricBiconnected.Space hCH) := fun _ ↦
  hasIsolatedPoint_not_nowhereLocallyCompact (completeMetricBiconnected_nowhereLocallyCompact hCH)

/-- Under CH, the complete metric biconnected space is not contractible. -/
theorem completeMetricBiconnected_not_contractible
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ContractibleSpace (CompleteMetricBiconnected.Space hCH) := by
  have _ : TotallyPathDisconnectedSpace (CompleteMetricBiconnected.Space hCH) :=
    completeMetricBiconnected_totallyPathDisconnected hCH
  exact not_contractible_of_totallyPathDisconnected_nontrivial

/-- Under CH, the complete metric biconnected space does not embed into the real line. -/
theorem completeMetricBiconnected_not_embeddableInRealLine
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬EmbeddableInRealLine (CompleteMetricBiconnected.Space hCH) := by
  intro _
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := CompleteMetricBiconnected.Space hCH)
  have _ : SecondCountableTopology (CompleteMetricBiconnected.Space hCH) :=
    hf.isInducing.secondCountableTopology
  exact CompleteMetricBiconnected.not_separableSpace hCH inferInstance

/-- Under CH, the complete metric biconnected space is not rigid (shifting the `ℝ` repetition
index yields a nontrivial isometric autohomeomorphism). -/
theorem completeMetricBiconnected_not_rigid
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬RigidSpace (CompleteMetricBiconnected.Space hCH) := by
  intro _
  let σ : Conj5Complete.Copies hCH → Conj5Complete.Copies hCH := fun i ↦ (i.1, i.2 + 1)
  let σinv : Conj5Complete.Copies hCH → Conj5Complete.Copies hCH := fun i ↦ (i.1, i.2 - 1)
  have hσ_inj : Injective σ := fun i j h ↦ by
    have h' : (i.1, i.2 + 1) = (j.1, j.2 + 1) := h
    rcases Prod.mk.inj h' with ⟨h1, h2⟩
    exact Prod.ext h1 (add_right_cancel h2)
  have hσ_dist : ∀ (a b : Σ i : Conj5Complete.Copies hCH, Conj5Complete.Piece hCH i),
      MetricAmalgam.preDist (Conj5Complete.port hCH) ⟨σ a.1, a.2⟩ ⟨σ b.1, b.2⟩ =
        MetricAmalgam.preDist (Conj5Complete.port hCH) a b := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      simp [MetricAmalgam.preDist_same]
    · have hσne : σ i ≠ σ j := fun h ↦ hij (hσ_inj h)
      rw [MetricAmalgam.preDist_ne _ hσne, MetricAmalgam.preDist_ne _ hij]
      rfl
  let shiftRaw : (Σ i : Conj5Complete.Copies hCH, Conj5Complete.Piece hCH i) →
      CompleteMetricBiconnected.Space hCH :=
    fun a ↦ MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH)
      (σ a.1) a.2
  let shiftInvRaw : (Σ i : Conj5Complete.Copies hCH, Conj5Complete.Piece hCH i) →
      CompleteMetricBiconnected.Space hCH :=
    fun a ↦ MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH)
      (σinv a.1) a.2
  have hσinv_dist : ∀ (a b : Σ i : Conj5Complete.Copies hCH, Conj5Complete.Piece hCH i),
      MetricAmalgam.preDist (Conj5Complete.port hCH) ⟨σinv a.1, a.2⟩ ⟨σinv b.1, b.2⟩ =
        MetricAmalgam.preDist (Conj5Complete.port hCH) a b := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      simp [MetricAmalgam.preDist_same]
    · have hσne : σinv i ≠ σinv j := fun h ↦ hij (by
        have h' : (i.1, i.2 - 1) = (j.1, j.2 - 1) := h
        rcases Prod.mk.inj h' with ⟨h1, h2⟩
        exact Prod.ext h1 (sub_left_inj.1 h2))
      rw [MetricAmalgam.preDist_ne _ hσne, MetricAmalgam.preDist_ne _ hij]
      rfl
  let shiftFun : CompleteMetricBiconnected.Space hCH → CompleteMetricBiconnected.Space hCH :=
    Quotient.lift shiftRaw fun a b hab ↦ by
      have hq : MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) a.1 a.2 =
          MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) b.1 b.2 := Quotient.sound hab
      have h0 : dist (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) a.1 a.2)
          (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) b.1 b.2) = 0 := by
        rw [hq, dist_self]
      rw [MetricAmalgam.dist_ofPiece] at h0
      apply dist_eq_zero.1
      change dist (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) (σ a.1) a.2)
        (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) (σ b.1) b.2) = 0
      rw [MetricAmalgam.dist_ofPiece, hσ_dist a b, h0]
  let shiftInvFun : CompleteMetricBiconnected.Space hCH → CompleteMetricBiconnected.Space hCH :=
    Quotient.lift shiftInvRaw fun a b hab ↦ by
      have hq : MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) a.1 a.2 =
          MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) b.1 b.2 := Quotient.sound hab
      have h0 : dist (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) a.1 a.2)
          (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) b.1 b.2) = 0 := by
        rw [hq, dist_self]
      rw [MetricAmalgam.dist_ofPiece] at h0
      apply dist_eq_zero.1
      change dist (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) (σinv a.1) a.2)
        (MetricAmalgam.ofPiece (Conj5Complete.port hCH)
          (Conj5Complete.isometry_port hCH) (σinv b.1) b.2) = 0
      rw [MetricAmalgam.dist_ofPiece, hσinv_dist a b, h0]
  have hshift_iso : Isometry shiftFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    obtain ⟨i, a, rfl⟩ := MetricAmalgam.exists_piece _ _ x
    obtain ⟨j, b, rfl⟩ := MetricAmalgam.exists_piece _ _ y
    exact hσ_dist ⟨i, a⟩ ⟨j, b⟩
  have hshiftInv_iso : Isometry shiftInvFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    obtain ⟨i, a, rfl⟩ := MetricAmalgam.exists_piece _ _ x
    obtain ⟨j, b, rfl⟩ := MetricAmalgam.exists_piece _ _ y
    exact hσinv_dist ⟨i, a⟩ ⟨j, b⟩
  let h : CompleteMetricBiconnected.Space hCH ≃ₜ CompleteMetricBiconnected.Space hCH :=
    { toFun := shiftFun
      invFun := shiftInvFun
      left_inv := fun x ↦ by
        obtain ⟨⟨Q, r⟩, a, rfl⟩ := MetricAmalgam.exists_piece _ _ x
        change MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH)
          (Q, r + 1 - 1) a =
          MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH) (Q, r) a
        rw [add_sub_cancel_right]
      right_inv := fun x ↦ by
        obtain ⟨⟨Q, r⟩, a, rfl⟩ := MetricAmalgam.exists_piece _ _ x
        change MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH)
          (Q, r - 1 + 1) a =
          MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH) (Q, r) a
        rw [sub_add_cancel]
      continuous_toFun := hshift_iso.continuous
      continuous_invFun := hshiftInv_iso.continuous }
  let Q := (Classical.arbitrary (Conj5Complete.Copies hCH)).1
  obtain ⟨x, hx⟩ := Conj5ThinSeed.actualStripData.exists_nonport
  let y : Conj5Complete.Piece hCH (Q, 0) := Conj5CompletePieces.inclusion Q x
  have hy_notMem : y ∉ range (Conj5Complete.port hCH (Q, 0)) :=
    Conj5CompletePieces.inclusion_notMem_range_port Q hx
  have hclosed : IsClosed (range (Conj5Complete.port hCH (Q, 0))) :=
    (Conj5Complete.isometry_port hCH (Q, 0)).isClosedEmbedding.isClosed_range
  have hne_range : (range (Conj5Complete.port hCH (Q, 0))).Nonempty :=
    ⟨Conj5Complete.port hCH (Q, 0) (Classical.arbitrary _), mem_range_self _⟩
  have hpos : 0 < Metric.infDist y (range (Conj5Complete.port hCH (Q, 0))) := by
    have hnotcl : y ∉ closure (range (Conj5Complete.port hCH (Q, 0))) := by
      rwa [hclosed.closure_eq]
    exact (Metric.infDist_pos_iff_notMem_closure hne_range).1 hnotcl
  let p : CompleteMetricBiconnected.Space hCH :=
    MetricAmalgam.ofPiece (Conj5Complete.port hCH) (Conj5Complete.isometry_port hCH) (Q, 0) y
  have hrid := RigidSpace.out h
  have hfix : h p = p := by rw [hrid]; rfl
  have hdist0 : dist p (h p) = 0 := by rw [hfix, dist_self]
  have hne_idx : ((Q, (0 : ℝ)) : Conj5Complete.Copies hCH) ≠ (Q, 1) := fun heq ↦ by
    have := congrArg Prod.snd heq
    norm_num at this
  have hle : Metric.infDist y (range (Conj5Complete.port hCH (Q, 0))) ≤ dist p (h p) := by
    change Metric.infDist y (range (Conj5Complete.port hCH (Q, 0))) ≤
      dist (MetricAmalgam.ofPiece _ _ (Q, 0) y) (MetricAmalgam.ofPiece _ _ (Q, (0 : ℝ) + 1) y)
    rw [zero_add]
    rw [← MetricAmalgam.infDist_core_ofPiece (Conj5Complete.port hCH)
      (Conj5Complete.isometry_port hCH) (Q, 0) y]
    exact MetricAmalgam.infDist_core_le_dist_of_ne (Conj5Complete.port hCH)
      (Conj5Complete.isometry_port hCH) hne_idx y y
  linarith

end TopologyByExample.PolishSpaces
