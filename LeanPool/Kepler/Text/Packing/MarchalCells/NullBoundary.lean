/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NullBoundaryKit, NullBoundary, QzksykgCover
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Topology.ContinuousOn

/-!
# Marchal Cells: Null-Boundary Coordinate Kit and `mcell {0,2} ∩ mcell 3` (`SLTSTLO.hl`, Part 2)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 2):
* Shared affine/linear coordinate uniqueness framework (`p13t_li_triple`,
  `p13t_hull_ky5`, `p13t_omega_coords_unique`, `p13t_circ2_notMem_aff_pair`).
* Proof that `mcell 2 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell2_mcell3_subset_Z`) and
  `mcell 0 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell0_mcell3_subset_Z`).
-/

@[expose] public section

/-! ### Section: `NullBoundaryKit` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

/-! ## Shared affine/linear coordinate uniqueness framework -/

/-- If a zero-sum linear combination of four affinely independent points vanishes,
all four coefficients vanish. -/
private theorem p13t_aff_eq_zero {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c])
    {A B C D : ℝ} (hsum : A + B + C + D = 0)
    (h : A • a + B • b + C • c + D • d = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hrel : A • (a - c) + B • (b - c) + D • (d - c) = 0 := by
    have hC : C = -(A + B + D) := by linarith
    rw [hC] at h
    simp only [smul_sub, neg_smul, add_smul] at h ⊢
    abel_nf at h ⊢; exact h
  have hz := (Fintype.linearIndependent_iff.mp hli) ![A, B, D]
    (by rw [Fin.sum_univ_three]; simpa using hrel)
  have hA : A = 0 := by simpa using hz 0
  have hB : B = 0 := by simpa using hz 1
  have hD : D = 0 := by simpa using hz 2
  exact ⟨hA, hB, by linarith, hD⟩

private theorem p13t_aff_coords_unique {a b c d p : V3}
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    {k1 k2 k3 k4 m1 m2 m3 m4 : ℝ}
    (hsum : k1 + k2 + k3 + k4 = 1) (hsum' : m1 + m2 + m3 + m4 = 1)
    (hp : p = k1 • a + k2 • b + k3 • c + k4 • d)
    (hp' : p = m1 • a + m2 • b + m3 • c + m4 • d) :
    k1 = m1 ∧ k2 = m2 ∧ k3 = m3 ∧ k4 = m4 := by
  have h0 : (k1 - m1) • a + (k2 - m2) • b + (k4 - m4) • d + (k3 - m3) • c = 0 := by
    have hsub : (k1 • a + k2 • b + k3 • c + k4 • d) - (m1 • a + m2 • b + m3 • c + m4 • d) = 0 := by
      rw [← hp, ← hp', sub_self]
    simp only [sub_smul]; abel_nf at hsub ⊢; exact hsub
  obtain ⟨h1, h2, h4, h3⟩ := p13t_aff_eq_zero hli (by linarith) h0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem p13t_voronoiList_mono {V : Set V3} {vl ul : List V3}
    (h : (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3)) : voronoiList V ul ⊆ voronoiList V vl :=
  fun _ hx _ ⟨v, hv, hs⟩ => hx _ ⟨v, h hv, hs⟩

theorem p13t_barV2_ne (V : Set V3) (a b c : V3) (hb : barV V 2 [a, b, c]) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 : affDim (voronoiList V [a, b, c]) + 3 = 4 := (hb.2 [a, b, c] ⟨⟨[], by simp⟩, by
    simp⟩).2.2
  have h2 : affDim (voronoiList V [a, b]) + 2 = 4 := (hb.2 [a, b] ⟨⟨[c], rfl⟩, by simp⟩).2.2
  have h1 : affDim (voronoiList V [a]) + 1 = 4 := (hb.2 [a] ⟨⟨[b, c], rfl⟩, by simp⟩).2.2
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;> subst he
  · have : voronoiList V [a, a] = voronoiList V [a] := congrArg (voronoiSet V) (by ext x; simp)
    rw [this] at h2; omega
  · have : voronoiList V [a, b, a] = voronoiList V [a, b] :=
      congrArg (voronoiSet V) (by ext x; simp; tauto)
    rw [this] at h3; omega
  · have : voronoiList V [a, b, b] = voronoiList V [a, b] :=
      congrArg (voronoiSet V) (by ext x; simp)
    rw [this] at h3; omega

theorem p13t_omega2_cc (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0, u1, u2]) (h2lt : hl [u0, u1, u2] < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 2 = circumcenter (([u0, u1, u2].toFinset : Set V3)) := by
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
  exact XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 h2lt

theorem p13t_omega2_dist (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0, u1, u2]) (h2lt : hl [u0, u1, u2] < Real.sqrt 2) :
    dist u0 (omegaListN V [u0, u1, u2, u3] 2) = hl [u0, u1, u2] := by
  rw [p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt, dist_comm]
  exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm

private theorem p13t_omega3_cc_dist (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    omegaListN V [u0, u1, u2, u3] 3 = circumcenter (([u0, u1, u2, u3].toFinset : Set V3)) ∧
      dist u0 (omegaListN V [u0, u1, u2, u3] 3) = hl [u0, u1, u2, u3] := by
  obtain ⟨a, hsing, hacc, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hcc : omegaListN V [u0, u1, u2, u3] 3 = circumcenter (([u0, u1, u2, u3].toFinset : Set V3))
    := by
    change closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2) = _
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1, hsing, CLOSEST_POINT_SING, hacc]
  exact ⟨hcc, by rw [hcc, dist_comm]; exact (HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb).symm⟩

theorem p13t_notMem_aff_of_vor (V : Set V3) (u0 u1 u2 : V3) (x : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2])
    (hxvor : x ∈ voronoiList V [u0, u1, u2])
    (hxfar : hl [u0, u1, u2] < dist u0 x) :
    x ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
  intro hmem
  have hset : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by ext y; simp
  have hperp := MHFTTZN4 V [u0, u1, u2] 2 x x hp hbar2 (subset_affineSpan ℝ _ hxvor) (hset ▸ hmem)
  have hxcc : x = circumcenter (([u0, u1, u2].toFinset : Set V3)) :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_eq_dot]; exact hperp))
  have hd : dist u0 x = hl [u0, u1, u2] := by
    rw [hxcc, dist_comm]; exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
  linarith

theorem p13t_li_triple (u0 u1 u2 s : V3)
    (hdim3 : affDim ({u0, u1, u2} : Set V3) = 2)
    (hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3))
    (hu02 : u0 ≠ u2) (hu12 : u1 ≠ u2) (hs2 : s ≠ u2) (hu01 : u0 ≠ u1)
    (hs0 : u0 ≠ s) (hs1 : u1 ≠ s) :
    LinearIndependent ℝ ![u0 - u2, u1 - u2, s - u2] := by
  have hnat : Nat.card ({u0, u1, u2, s} : Set V3) ≤ 4 := by
    have hE : ({u0, u1, u2, s} : Set V3) = (({u0, u1, u2, s} : Finset V3) : Set V3) := by
      ext x
      simp
    rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    exact (Finset.card_le_card (fun x hx => by simp_all)).trans (List.toFinset_card_le [u0, u1, u2,
      s])
  have hd4 : affDim ({u0, u1, u2, s} : Set V3) = 3 := by
    rw [show ({u0, u1, u2, s} : Set V3) = insert s {u0, u1, u2} by ext x; simp; tauto,
      affDim_insert_of_notMem ⟨u0, by simp⟩ hsnot, hdim3]; norm_num
  have hliSet := AFFINE_INDEPENDENT_IMP_INDEPENDENT ({u0, u1, u2, s} : Set V3)
    (p6_affdep_of_dim _ (by simp) (by omega)) u2 (by simp)
  let e : Fin 3 ↪ {y // y ∈ ({u0, u1, u2, s} : Set V3) \ {u2}} :=
    ⟨fun i => match i with
      | 0 => ⟨u0, by simp [hu02]⟩
      | 1 => ⟨u1, by simp [hu12]⟩
      | 2 => ⟨s, by simp [hs2]⟩,
     fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  have hcomp := hliSet.comp e e.injective
  have hfun : ((fun y : {y // y ∈ ({u0, u1, u2, s} : Set V3) \ {u2}} => (y : V3) - u2) ∘ e)
      = ![u0 - u2, u1 - u2, s - u2] := funext fun i => by fin_cases i <;> rfl
  rwa [hfun] at hcomp

theorem p13t_li_base_swap {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c]) :
    LinearIndependent ℝ ![a - d, b - d, c - d] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hrel : g 0 • (a - c) + g 1 • (b - c) + (-(g 0) - g 1 - g 2) • (d - c) = 0 := by
    simp only [smul_sub, sub_smul, neg_smul]
    have hg' : g 0 • (a - d) + g 1 • (b - d) + g 2 • (c - d) = 0 := by simpa using hg
    simp only [smul_sub] at hg'
    abel_nf at hg' ⊢; exact hg'
  have hz := hli ![g 0, g 1, -(g 0) - g 1 - g 2] (by rw [Fin.sum_univ_three]; simpa using hrel)
  have h0 : g 0 = 0 := by simpa using hz 0
  have h1 : g 1 = 0 := by simpa using hz 1
  have h2 : g 2 = 0 := by
    have hz2 := hz 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz2
    linarith
  intro i; fin_cases i <;> assumption

theorem p13t_hull_ky5 (a b c d x y p : V3)
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    (hdx : d ≠ x)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set V3))
    (hxab : x ∉ (affineSpan ℝ ({a, b} : Set V3) : Set V3))
    (hseg : d ∈ segment ℝ x y)
    (hpd : p ∈ convexHull ℝ ({a, b, c, d} : Set V3))
    (hpxy : p ∈ convexHull ℝ ({a, b, x, y} : Set V3)) :
    p ∈ convexHull ℝ ({a, b, x, d} : Set V3) := by
  have hx4 : x ∈ convexHull ℝ ({a, b, c, c} : Set V3) := by
    rwa [show ({a, b, c, c} : Set V3) = {a, b, c} by ext z; simp]
  rw [CONVEX_HULL_4] at hx4 hpxy hpd
  obtain ⟨νa, νb, νc, νc', hνa, hνb, hνc, hνc', hνsum, hxeq⟩ := hx4
  have hxrepr : x = νa • a + νb • b + (νc + νc') • c := by rw [hxeq, add_smul, add_assoc]
  obtain ⟨lA, lB, lX, lY, hlA, hlB, hlX, hlY, hlsum, hpeq⟩ := hpxy
  obtain ⟨α, β, hα, hβ, hαβ, hdiv⟩ := mem_segment_iff_div.mp hseg
  set τ : ℝ := α / (α + β)
  set η : ℝ := β / (α + β)
  have hτη : τ + η = 1 := by simp only [τ, η]; rw [← add_div, div_self hαβ.ne']
  have hηpos : 0 < η := lt_of_le_of_ne (div_nonneg hβ hαβ.le) fun h0 => hdx <| by
    have hτ1 : τ = 1 := by linarith
    rw [← hdiv, hτ1, ← h0, one_smul, zero_smul, add_zero]
  have hyeq : y = η⁻¹ • (d - τ • x) := by
    have h2 : η • y = d - τ • x := by rw [← hdiv]; abel
    rw [← h2, smul_smul, inv_mul_cancel₀ hηpos.ne', one_smul]
  set μx : ℝ := lX - lY * τ / η
  have hp1 : p = lA • a + lB • b + μx • x + (lY / η) • d := by
    rw [hpeq, hyeq, smul_smul, smul_sub, smul_smul]
    simp only [μx, sub_smul, div_eq_mul_inv, mul_comm lY, mul_assoc, mul_left_comm τ]
    abel
  have hsumμ : lA + lB + μx + lY / η = 1 := by
    have : lY / η - lY * τ / η = lY := by
      rw [show lY / η - lY * τ / η = lY * (1 - τ) / η by ring, show 1 - τ = η by linarith,
        mul_div_cancel_right₀ lY hηpos.ne']
    linarith
  obtain ⟨κa, κb, κc, κd, hκa, hκb, hκc, hκd, hκsum, hκeq⟩ := hpd
  have hp2 : p = (lA + μx * νa) • a + (lB + μx * νb) • b
      + (μx * (νc + νc')) • c + (lY / η) • d := by
    rw [hp1, hxrepr]; simp only [smul_add, add_smul, smul_smul, mul_add]; abel
  have hsum2 : (lA + μx * νa) + (lB + μx * νb) + (μx * (νc + νc')) + (lY / η) = 1 := by
    linear_combination hsumμ + μx * hνsum
  have hμν : μx * (νc + νc') = κc := (p13t_aff_coords_unique hli hsum2 hκsum hp2 hκeq).2.2.1
  have hνcpos : 0 < νc + νc' := lt_of_le_of_ne (add_nonneg hνc hνc') fun h0 => hxab <| by
    have hcz : νc + νc' = 0 := h0.symm
    have hab : x = νa • a + νb • b := by rw [hxrepr, hcz, zero_smul, add_zero]
    exact convexHull_subset_affineSpan _ (by
      rw [convexHull_pair]; exact ⟨νa, νb, hνa, hνb, by linarith, hab.symm⟩)
  rw [CONVEX_HULL_4]
  exact ⟨lA, lB, μx, lY / η, hlA, hlB, nonneg_of_mul_nonneg_left (hμν ▸ hκc) hνcpos,
    div_nonneg hlY hηpos.le, hsumμ, hp1⟩

theorem p13t_omega_coords_unique {u0 u1 u2 s1 s2 s3 p : V3}
    (hli : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2])
    (hs1 : s1 = midpoint ℝ u0 u1)
    {m0 m1 m2 : ℝ} (hm2 : m2 ≠ 0) (hmsum : m0 + m1 + m2 = 1)
    (hs2 : s2 = m0 • u0 + m1 • u1 + m2 • u2)
    {k0 k1 k2 k3 l0 l1 l2 l3 : ℝ}
    (hsumk : k0 + k1 + k2 + k3 = 1) (hsuml : l0 + l1 + l2 + l3 = 1)
    (hpk : p = k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3)
    (hpl : p = l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) :
    k0 = l0 ∧ k1 = l1 ∧ k2 = l2 ∧ k3 = l3 := by
  have hs1half : s1 = (1 / 2 : ℝ) • u0 + (1 / 2 : ℝ) • u1 := by
    rw [hs1, midpoint_eq_smul_add, show (⅟(2 : ℝ)) = (1 / 2 : ℝ) by norm_num, smul_add]
  have hrel' : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0) • u0
      + ((k1 - l1) / 2 + (k2 - l2) * m1) • u1
      + ((k2 - l2) * m2) • u2 + (k3 - l3) • s3 = 0 := by
    have hsub : (k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3) -
        (l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) = 0 := by rw [← hpk, ← hpl, sub_self]
    rw [hs1half, hs2] at hsub
    simp only [smul_add, add_smul, sub_smul, smul_smul, div_eq_mul_inv, sub_mul, one_mul] at hsub ⊢
    abel_nf at hsub ⊢; exact hsub
  have hsum0 : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0)
      + ((k1 - l1) / 2 + (k2 - l2) * m1) + ((k2 - l2) * m2) + (k3 - l3) = 0 := by
    linear_combination hsumk - hsuml + (k2 - l2) * hmsum
  obtain ⟨hA, hB, hC, hD⟩ := p13t_aff_eq_zero hli hsum0 hrel'
  have h2eq : k2 = l2 := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hm2)
  rw [h2eq, sub_self, zero_mul, add_zero] at hA hB
  exact ⟨by linarith, by linarith, h2eq, by linarith⟩

theorem p13t_circ2_notMem_aff_pair (V : Set V3) (u0 u1 u2 : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2])
    (hlt : hl [u0, u1, u2] < Real.sqrt 2) (hu01 : u0 ≠ u1) :
    circumcenter (([u0, u1, u2].toFinset : Set V3)) ∉
      (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  intro hmem
  obtain ⟨c, hc⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := u0) (p₂ := u1)).mp hmem
  set cc := circumcenter (([u0, u1, u2].toFinset : Set V3))
  have hc' : cc = (1 - c) • u0 + c • u1 := by rw [← hc, AffineMap.lineMap_apply_module]
  have hd0 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u0 (by simp)
  have hd1 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u1 (by simp)
  have e0 : dist cc u0 = |c| * dist u1 u0 := by
    rw [hc', dist_eq_norm, dist_eq_norm,
      show (1 - c) • u0 + c • u1 - u0 = c • (u1 - u0) by simp [sub_smul, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs]
  have e1 : dist cc u1 = |1 - c| * dist u1 u0 := by
    rw [hc', dist_eq_norm, dist_eq_norm,
      show (1 - c) • u0 + c • u1 - u1 = -((1 - c) • (u1 - u0)) by simp [sub_smul, smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs]
  have habs : |c| = |1 - c| := mul_right_cancel₀ (dist_pos.mpr hu01.symm).ne' (by linarith)
  have hc12 : c = 1 / 2 := by rcases abs_eq_abs.mp habs with h | h <;> linarith
  have hstrict : hl [u0, u1] < hl [u0, u1, u2] := by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u2).1] using
      XNHPWAB4 V [u0, u1, u2] 2 hp hbar2 hlt 1 2 (by omega) le_rfl
  rw [p13_hl_pair u0 u1, dist_comm u0 u1] at hstrict
  rw [hc12, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at e0
  linarith

/-! ## `mcell 2 ∩ mcell 3 ⊆ sltZ` -/

theorem p13t_mcell2_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h2 : p ∈ mcell 2 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 2 V _).2.2.1, mcell2] at h2
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3] at h3
  split_ifs at h2 with hcond2; swap; · exact absurd h2 (Set.notMem_empty _)
  split_ifs at h3 with hcond3; swap; · exact absurd h3 (Set.notMem_empty _)
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  obtain ⟨s, hseg, hdist, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hcond3.2
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have hset : ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) ∪ {mxi V [u0, u1, u2, u3]}
        = ({u0, u1, u2, s} : Set V3) := by rw [hTR2, ← hsm]; ext x; simp; tauto
    rwa [hset] at h3
  have hs2dist := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2hull : omegaListN V [u0, u1, u2, u3] 2 ∈ convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
    rw [show ({u0, u1, u2, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) by ext x; simp,
      OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
    exact XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
  rw [CONVEX_HULL_4] at hs2hull h3h
  obtain ⟨m0, m1, m2, m3, hm0, hm1, hm2, hm3, hmsum, hs2eq⟩ := hs2hull
  have hs2repr : omegaListN V [u0, u1, u2, u3] 2 = m0 • u0 + m1 • u1 + (m2 + m3) • u2 := by
    rw [hs2eq, add_smul, add_assoc]
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := h3h
  have hs2vor : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1, u2] :=
    hTR2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by omega)
  have hs3vor : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    exact p13t_voronoiList_mono (fun x hx => by simp at hx ⊢; tauto) h
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := mem_segment_iff_div.mp hseg
  set A : ℝ := α / (α + β)
  set B : ℝ := β / (α + β)
  have hA0 : 0 ≤ A := div_nonneg hα hαβpos.le
  have hB0 : 0 ≤ B := div_nonneg hβ hαβpos.le
  have hAB : A + B = 1 := by simp only [A, B]; rw [← add_div, div_self hαβpos.ne']
  have hsegdiv : s = A • omegaListN V [u0, u1, u2, u3] 2 + B • omegaListN V [u0, u1, u2, u3] 3 :=
    hsdiv.symm
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2
      (hsegdiv ▸ CONVEX_VORONOI_LIST V [u0, u1, u2] hs2vor hs3vor hA0 hB0 hAB)
      (by linarith)
  have hs3not : omegaListN V [u0, u1, u2, u3] 3 ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 _ hp hbar2 hs3vor
      (by rw [(p13t_omega3_cc_dist V u0 u1 u2 u3 hs hp hb).2]; linarith [hcond3.2])
  have hdis : Disjoint ({u0, u1} : Set V3) ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rw [Set.disjoint_left]
    rintro x (hx1 | hx1) (hx2 | hx2)
    · exact hsnot (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hs3not (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hsnot (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hs3not (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
  have h2aff : p ∈ affGe ({u0, u1} : Set V3) ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    simpa [hdV, ← hsm] using h2.2
  rw [AFF_GE_2_2 u0 u1 s _ hdis] at h2aff
  obtain ⟨t1, t2, t3, t4, ht3, ht4, htsum, hpeq⟩ := h2aff
  have hBpos : 0 < B := lt_of_le_of_ne hB0 fun h0 => by
    have hA1 : A = 1 := by linarith
    have hs2e : s = omegaListN V [u0, u1, u2, u3] 2 := by
      rw [hsegdiv, hA1, ← h0, one_smul, zero_smul, add_zero]
    linarith [hs2e ▸ hs2dist]
  set b1 : ℝ := B⁻¹
  set r : ℝ := -(A * b1)
  have hb1B : b1 * B = 1 := inv_mul_cancel₀ hBpos.ne'
  have hs3repr : omegaListN V [u0, u1, u2, u3] 3 = b1 • s + r • omegaListN V [u0, u1, u2, u3] 2 :=
    by
    rw [hsegdiv, smul_add, smul_smul, smul_smul, hb1B, one_smul, add_comm, ← add_assoc, ← add_smul,
      show r + b1 * A = 0 by simp only [r]; ring, zero_smul, zero_add]
  have hpc1 : p = (t1 + t4 * r * m0) • u0 + (t2 + t4 * r * m1) • u1
      + (t3 + t4 * b1) • s + (t4 * r * (m2 + m3)) • u2 := by
    rw [hpeq, hs3repr, hs2repr]; simp only [smul_add, add_smul, smul_smul, mul_add, mul_assoc]; abel
  have hpc2 : p = k0 • u0 + k1 • u1 + k3 • s + k2 • u2 := by rw [hkeq]; abel
  have hsum3 : b1 + r = 1 := by
    have : b1 + r = b1 * (1 - A) := by simp only [r]; ring
    rw [this, show 1 - A = B by linarith, hb1B]
  have hsum1 : (t1 + t4 * r * m0) + (t2 + t4 * r * m1) + (t3 + t4 * b1) + (t4 * r * (m2 + m3)) = 1
    := by
    linear_combination htsum + t4 * hsum3 + t4 * r * hmsum
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hli := p13t_li_triple u0 u1 u2 s
    (by rw [show ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) by ext x; simp]
        exact MHFTTZN1 V [u0, u1, u2] 2 hp hbar2)
    hsnot hu02 hu12
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
  have hcoef := (p13t_aff_coords_unique hli hsum1 (by linarith) hpc1 hpc2).2.2.2
  have hk2z : k2 = 0 := by
    have hrle : r ≤ 0 := neg_nonpos.mpr (mul_nonneg hA0 (inv_nonneg.mpr hB0))
    have : t4 * (r * (m2 + m3)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht4
      (mul_nonpos_of_nonpos_of_nonneg hrle (add_nonneg hm2 hm3))
    linarith
  have hB4 : p ∈ (affineSpan ℝ ({u0, u1, s} : Set V3) : Set V3) := by
    have hdir : p - u0 ∈ (affineSpan ℝ ({u0, u1, s} : Set V3)).direction := by
      have he : p - u0 = k1 • (u1 - u0) + k3 • (s - u0) := by
        rw [hkeq, hk2z, zero_smul, add_zero, show k0 = 1 - k1 - k3 by linarith]
        simp only [sub_smul, smul_sub, one_smul]; abel
      rw [he]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp))))
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp))))
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ (by simp : u0 ∈
      _))
  exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa [hdV, ← hsm] using hB4))))

/-! ## `mcell 0 ∩ mcell 3 ⊆ sltZ` -/

theorem p13t_mcell0_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h0 : p ∈ mcell 0 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 0 V _).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3] at h3
  split_ifs at h3 with hcond3; swap; · exact absurd h3 (Set.notMem_empty _)
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  set s1 := omegaListN V [u0, u1, u2, u3] 1
  set s2 := omegaListN V [u0, u1, u2, u3] 2
  set s3 := omegaListN V [u0, u1, u2, u3] 3
  set s := mxi V [u0, u1, u2, u3]
  obtain ⟨s', hseg0, hdist0, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hcond3.2
  have hsm' : s' = s := hsm
  have hseg : s ∈ segment ℝ s2 s3 := by rw [← hsm']; exact hseg0
  have hdist : dist u0 s = Real.sqrt 2 := by rw [← hsm']; exact hdist0
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have hset : ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) ∪ {s} = ({u0, u1, u2, s} :
      Set V3) := by
      rw [hTR2]; ext x; simp; tauto
    rwa [hset] at h3
  have hfar : Real.sqrt 2 ≤ dist p u0 := by simpa [Metric.mem_ball, not_lt, hdV] using h0.2
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := h0.1; rw [ROGERS_EXPLICIT V _ hs hp hb] at h; exact h
  have hTR1 : truncateSimplex 1 [u0, u1, u2] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2
    u0).2.1
  have hbar1 : barV V 1 [u0, u1] := hTR1 ▸ TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have hhh : hl [u0, u1] < Real.sqrt 2 :=
    lt_of_le_of_lt (hTR1 ▸ HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)) h2lt
  have hs1mid : s1 = midpoint ℝ u0 u1 := by
    change omegaListN V [u0, u1, u2, u3] 1 = midpoint ℝ u0 u1
    rw [OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh,
      show ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) by ext x; simp, CIRCUMCENTER_2]
  have hs2cc : s2 = circumcenter (([u0, u1, u2].toFinset : Set V3)) := p13t_omega2_cc V u0 u1 u2 u3
    hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hset2 : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by ext x; simp
  have hs2P : s2 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    hs2cc ▸ hset2 ▸ BARV_CIRCUMCENTER_EXISTS V [u0, u1, u2] 2 hp hbar2
  have hs1P : s1 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    affineSpan_mono ℝ (by intro z hz; simp at hz ⊢; tauto : ({u0, u1} : Set V3) ⊆ {u0, u1, u2})
      (convexHull_subset_affineSpan _ (hs1mid ▸ Convex.midpoint_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))))
  obtain ⟨hs3cc, hd03⟩ : s3 = circumcenter (([u0, u1, u2, u3].toFinset : Set V3)) ∧
      dist u0 s3 = hl [u0, u1, u2, u3] := p13t_omega3_cc_dist V u0 u1 u2 u3 hs hp hb
  obtain ⟨n, hn, horth⟩ := BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2, u3] 3 2 hp hb (by omega)
  have hs3n : s3 = s2 + n := by rw [hs3cc, hn, hTR2, ← hs2cc]
  have hnne : n ≠ 0 := fun hn0 => by
    have : dist u0 s3 = dist u0 s2 := by rw [hs3n, hn0, add_zero]
    linarith [hcond3.2]
  have hnnI : 0 < inner ℝ n n := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hnne) 2
  have hPorthI : ∀ x ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3), inner ℝ (x - s2) n = 0 :=
    fun x hx => by
    rw [inner_eq_dot]
    exact (ORTHOGONAL_TO_AFFINE_HULL_EQ ({u0, u1, u2} : Set V3) n).mp
      (fun v hv w hw => horth v (by rw [hTR2, ← hset2]; exact hv) w (by rw [hTR2, ← hset2]; exact
        hw))
      x hx s2 hs2P
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := mem_segment_iff_div.mp hseg
  set B : ℝ := β / (α + β)
  have hB0 : 0 ≤ B := div_nonneg hβ hαβpos.le
  have hss2 : s - s2 = B • n := by
    have h1 : α / (α + β) = 1 - B := by simp only [B]; field_simp; ring
    rw [← hsdiv, h1, hs3n]; simp only [sub_smul, smul_add, one_smul]; abel
  rw [CONVEX_HULL_4] at hrog4 h3h
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcsum, hceq⟩ := h3h
  have hdotrog : inner ℝ (p - s2) n = a3 * inner ℝ n n := by
    have hps2 : p - s2 = a0 • (u0 - s2) + a1 • (s1 - s2) + a3 • n := by
      rw [haeq, hs3n, show a2 = 1 - a0 - a1 - a3 by linarith]
      simp only [sub_smul, smul_sub, smul_add, one_smul]; abel
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P, mul_zero, zero_add]
  have hdot3 : inner ℝ (p - s2) n = (B * c3) * inner ℝ n n := by
    have hps2 : p - s2 = c0 • (u0 - s2) + c1 • (u1 - s2) + c2 • (u2 - s2) + c3 • (B • n) := by
      rw [← hss2, hceq, show c0 = 1 - c1 - c2 - c3 by linarith]
      simp only [sub_smul, smul_sub, one_smul]; abel
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u1 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u2 (subset_affineSpan ℝ _ (by simp)), mul_zero, zero_add, mul_assoc]
    ring
  have ha3le : a3 ≤ B := by
    have ha3eq : a3 = B * c3 := mul_right_cancel₀ hnnI.ne' (hdotrog.symm.trans hdot3)
    rw [ha3eq]; exact mul_le_of_le_one_right hB0 (by linarith)
  -- Orthogonal decomposition of `p - u0` along `s1 - s2`, `u0 - s1`, and `n`
  obtain ⟨m, hm, hmorth⟩ := BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2] 2 1 hp hbar2 (by omega)
  have hs2m : s2 = s1 + m := by
    rw [hs2cc, hm, hTR1, show ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) by ext x; simp,
      CIRCUMCENTER_2, ← hs1mid]
  have hperp_yz : inner ℝ (s1 - s2) (u0 - s1) = 0 := by
    have hm0 : inner ℝ m (u1 - u0) = 0 := by
      rw [inner_eq_dot, dotProduct_comm]
      exact hmorth u1 (by rw [hTR1]; simp) u0 (by rw [hTR1]; simp)
    rw [show s1 - s2 = -m by rw [hs2m]; abel,
      show u0 - s1 = (-(1 / 2 : ℝ)) • (u1 - u0) by
        rw [hs1mid, left_sub_midpoint, show (⅟(2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
          show u0 - u1 = -(u1 - u0) by abel, smul_neg, neg_smul],
      real_inner_smul_right, inner_neg_left, hm0, neg_zero, mul_zero]
  have hYaddZ : ‖u0 - s2‖ ^ 2 = ‖s1 - s2‖ ^ 2 + ‖u0 - s1‖ ^ 2 := by
    rw [show u0 - s2 = (s1 - s2) + (u0 - s1) by abel, norm_add_sq_real, hperp_yz, mul_zero,
      add_zero]
  set q : V3 := (a0 + a1 - 1) • (s1 - s2) + (a0 - 1) • (u0 - s1)
  have hp_u0 : p - u0 = q + a3 • n := by
    rw [haeq, hs3n, show a2 = 1 - a0 - a1 - a3 by linarith]
    simp only [q, add_smul, sub_smul, smul_add, smul_sub, one_smul]; abel
  have hqn : inner ℝ q n = 0 := by
    have hu01n : inner ℝ (u0 - s1) n = 0 := by
      rw [show u0 - s1 = (u0 - s2) - (s1 - s2) by abel, inner_sub_left,
        hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P, sub_zero]
    simp only [q, inner_add_left, real_inner_smul_left, hPorthI s1 hs1P, hu01n, mul_zero, add_zero]
  have hdistp : dist p u0 ^ 2 = ‖q‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 := by
    rw [dist_eq_norm, hp_u0, norm_add_sq_real, real_inner_smul_right, hqn, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha3, mul_pow]
  have hnormq : ‖q‖ ^ 2 = (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 + (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 := by
    simp only [q, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp_yz,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsnorm : dist u0 s ^ 2 = ‖u0 - s2‖ ^ 2 + B ^ 2 * ‖n‖ ^ 2 := by
    rw [dist_eq_norm, show u0 - s = (u0 - s2) - B • n by rw [← hss2]; abel, norm_sub_sq_real,
      real_inner_smul_right, hPorthI u0 (subset_affineSpan ℝ _ (by simp)), mul_zero, mul_zero,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0, mul_pow]
  have hcA : (a0 + a1 - 1) ^ 2 ≤ 1 := by nlinarith only [ha0, ha1, ha2, ha3, hasum]
  have hcB : (a0 - 1) ^ 2 ≤ 1 := by nlinarith only [ha0, ha1, ha2, ha3, hasum]
  have hqle1 : (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 ≤ ‖s1 - s2‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg
    _) hcA
  have hqle2 : (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 ≤ ‖u0 - s1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _)
    hcB
  have h1 : a3 ^ 2 * ‖n‖ ^ 2 ≤ B ^ 2 * ‖n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha3 ha3le 2) (sq_nonneg _)
  have hfar2 : 2 ≤ dist p u0 ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith only [hfar, hsq2, hnn]
  have hdist2 : dist u0 s ^ 2 = 2 := by rw [hdist, Real.sq_sqrt (by norm_num)]
  have hAeq : (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 = ‖s1 - s2‖ ^ 2 := by
    linarith only [hdistp, hnormq, hsnorm, hYaddZ, hqle1, hqle2, h1, hfar2, hdist2]
  have hBeq : (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 = ‖u0 - s1‖ ^ 2 := by
    linarith only [hdistp, hnormq, hsnorm, hYaddZ, hqle1, hqle2, h1, hfar2, hdist2]
  have hu0s1_ne : ‖u0 - s1‖ ^ 2 ≠ 0 := fun h0 => by
    have hz : u0 = s1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have h12 : u0 = u1 := by
      have := congrArg (fun v => (2 : ℝ) • v) (hz.trans hs1mid)
      rw [midpoint_eq_smul_add, smul_smul, show (2 : ℝ) * ⅟(2 : ℝ) = 1 by norm_num,
        one_smul] at this
      have : u0 + u0 = u0 + u1 := by simpa [two_smul] using this
      exact add_left_cancel this
    exact (p13t_barV2_ne V u0 u1 u2 hbar2).1 h12
  have ha0z : a0 = 0 := by
    have hsqB : (a0 - 1) ^ 2 = 1 := mul_right_cancel₀ hu0s1_ne (by simpa using hBeq)
    rcases sq_eq_one_iff.mp hsqB with h | h <;> linarith only [h, ha0, ha1, ha2, ha3, hasum]
  have ha1s : a1 • (s1 - s2) = 0 := by
    by_cases hY0 : ‖s1 - s2‖ ^ 2 = 0
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hY0), smul_zero]
    · have hsqA : (a0 + a1 - 1) ^ 2 = 1 := mul_right_cancel₀ hY0 (by simpa using hAeq)
      have ha1z : a1 = 0 := by rcases sq_eq_one_iff.mp hsqA with h | h <;> linarith only [h, ha0z,
        ha1, ha2, ha3, hasum]
      rw [ha1z, zero_smul]
  have hpseg : p = (1 - a3) • s2 + a3 • s3 := by
    have hq_eq : q = -(u0 - s2) := by
      simp only [q, ha0z, zero_add, zero_sub, neg_one_smul, sub_smul, one_smul, ha1s, zero_sub]
      abel
    have : p - u0 = s2 - u0 + a3 • n := by rw [hp_u0, hq_eq]; abel
    rw [show p = (p - u0) + u0 by abel, this, hs3n, sub_smul, smul_add, one_smul]; abel
  have hB5 : p ∈ convexHull ℝ ({s2, s3} : Set V3) := by
    rw [convexHull_pair]
    exact ⟨1 - a3, a3, by linarith only [ha0, ha1, ha2, hasum], ha3, by ring, hpseg.symm⟩
  exact Or.inl (Or.inl (Or.inr hB5))

end Kepler.Text
end

/-! ### Section: `NullBoundary` -/
section
/-!
# Marchal Cells: Null-Boundary Overlap `SLTSTLO2` and Cell Rigidity `DDZUPHJ` (`SLTSTLO.hl`, Part 3
& `DDZUPHJ.hl`)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 3) and `packing/DDZUPHJ.hl`:
* Proof that `mcell 1 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell1_mcell3_subset_Z`) and
  cell uniqueness off the null set `sltZ` (`p13_cell_unique_off_Z`).
* `SLTSTLO2`: pairwise overlaps of distinct Marchal cells on `ul` lie in a
  single null set `Z`.
* `DDZUPHJ`: cell rigidity for `mcell k V ul` and `mcell k V vl`.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p13t_omega3_dist (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    dist u0 (omegaListN V [u0, u1, u2, u3] 3) = hl [u0, u1, u2, u3] := by
  obtain ⟨a, hsing, hacc, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hs3cc : omegaListN V [u0, u1, u2, u3] 3 = circumcenter (([u0, u1, u2, u3].toFinset : Set V3))
    := by
    change closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3])) _ = _
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1, hsing, CLOSEST_POINT_SING, hacc]
  rw [hs3cc, dist_comm]
  exact (HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb).symm

private theorem p13t_omega1_mid (V : Set V3) (u0 u1 u2 u3 : V3)
    (hp : Packing V) (hbar1 : barV V 1 [u0, u1]) (hhh : hl [u0, u1] < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 1 = midpoint ℝ u0 u1 := by
  rw [OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh,
    show ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) by ext x; simp, CIRCUMCENTER_2]

private theorem p13t_truncate_small_pair (V : Set V3) (u0 u1 u2 : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2]) (hlt : hl [u0, u1, u2] < Real.sqrt 2) :
    hl [u0, u1] < Real.sqrt 2 ∧ barV V 1 [u0, u1] := by
  have hle : hl [u0, u1] ≤ hl [u0, u1, u2] := by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1] using
      HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)
  refine ⟨lt_of_le_of_lt hle hlt, ?_⟩
  have := TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1] at this

private theorem p13t_segment_parameter {a b z : V3} (hz : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • a + t • b := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨t, h0, h1, rfl⟩

private theorem p13t_mcell1_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hm1 : p ∈ mcell 1 V ul) (hm3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 1 V L).2.1] at hm1
  rw [(MCELL_EXPLICIT 3 V L).2.2.2.1] at hm3
  have hH : Real.sqrt 2 ≤ hl L := by by_contra hc; rw [mcell1, ite_eq_right hc] at hm1; exact hm1
  rw [mcell1, ite_eq_left hH] at hm1
  have hcond3 : hl (truncateSimplex 2 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra h; rw [mcell3, ite_eq_right h] at hm3; exact hm3
  rw [mcell3, ite_eq_left hcond3] at hm3
  have hTR2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  set s1 : V3 := omegaListN V L 1
  set s2 : V3 := omegaListN V L 2
  set s3 : V3 := omegaListN V L 3
  set s : V3 := mxi V L
  obtain ⟨s', hseg0, hdist0, hsm⟩ := MXI_EXPLICIT_OLD V L u0 u1 u2 u3 hs hp hb rfl hcond3.1 hH
  have hseg : s ∈ segment ℝ s2 s3 := by simpa [s, s2, s3, ← hsm] using hseg0
  have hdist : dist u0 s = Real.sqrt 2 := by simpa [s, ← hsm] using hdist0
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    rw [hTR2, show ([u0, u1, u2].toFinset : Set V3) ∪ {s} = ({u0, u1, u2, s} : Set V3) by
      ext x; simp; tauto] at hm3
    exact hm3
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := hm1.1.1; rwa [ROGERS_EXPLICIT V L hs hp hb] at h
  have hnotgt : p ∉ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
    have hh := hm1.2
    rwa [show hdV L = u0 from rfl, show hdV L.tail = u1 from rfl,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at hh
  obtain ⟨hhh, hbar1⟩ := p13t_truncate_small_pair V u0 u1 u2 hp hbar2 h2lt
  have hs1mid : s1 = midpoint ℝ u0 u1 := p13t_omega1_mid V u0 u1 u2 u3 hp hbar1 hhh
  have hs1' : s1 = (1 / 2 : ℝ) • (u0 + u1) := by
    rw [hs1mid, midpoint_eq_smul_add]; norm_num
  have hs2cc : s2 = circumcenter (([u0, u1, u2].toFinset : Set V3)) :=
    p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hset3 : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by ext x; simp
  have hs2hull : s2 ∈ convexHull ℝ ({u0, u1, u2} : Set V3) := by
    have h := XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
    rwa [← OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, hset3] at h
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hdim3 : affDim ({u0, u1, u2} : Set V3) = 2 := hset3 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  have hs2notab : s2 ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) :=
    hs2cc ▸ p13t_circ2_notMem_aff_pair V u0 u1 u2 hp hbar2 h2lt hu01
  have hs2vor : s2 ∈ voronoiList V [u0, u1, u2] :=
    hTR2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V L 3 2 hb (by omega)
  have hs3vor : s3 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V L 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    exact p13t_voronoiList_mono (fun x hx => by simp [L] at hx ⊢; tauto) h
  have hsvor : s ∈ voronoiList V [u0, u1, u2] :=
    (CONVEX_VORONOI_LIST V [u0, u1, u2]).segment_subset hs2vor hs3vor hseg
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2 hsvor (hdist.symm ▸ h2lt)
  have hs3not : s3 ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s3 hp hbar2 hs3vor
      (by rw [p13t_omega3_dist V u0 u1 u2 u3 hs hp hb]; linarith [hcond3.2, h2lt])
  have hli_ky : LinearIndependent ℝ ![u0 - s, u1 - s, u2 - s] :=
    p13t_li_base_swap (p13t_li_triple u0 u1 u2 s hdim3 hsnot hu02 hu12
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))))
  have hli4 : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2] :=
    p13t_li_triple u0 u1 u2 s3 hdim3 hs3not hu02 hu12
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp)))
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp)))
  have hss2 : s ≠ s2 := fun h => by linarith [h ▸ hdist, hs2dist]
  have hrog4u : p ∈ convexHull ℝ ({u0, u1, s2, s3} : Set V3) := by
    have hr := hrog4; rw [CONVEX_HULL_4] at hr ⊢
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hbsum, hbeq⟩ := hr
    exact ⟨b0 + b1 * (1 / 2), b1 * (1 / 2), b2, b3, by linarith, by positivity, hb2, hb3,
      by linarith, by rw [hbeq, hs1']; module⟩
  have hky := p13t_hull_ky5 u0 u1 u2 s s2 s3 p hli_ky hss2 hs2hull hs2notab hseg h3h hrog4u
  obtain ⟨m, n, hpmn, hmab, hncd⟩ := CONVEX_HULL_4_IMP_2_2 u0 u1 s2 s p hky
  obtain ⟨θ, hθ0, hθ1, hpw⟩ := p13t_segment_parameter hpmn
  obtain ⟨τm, hτm0, hτm1, hmw⟩ := p13t_segment_parameter hmab
  obtain ⟨ν, hν0, hν1, hnw⟩ := p13t_segment_parameter hncd
  obtain ⟨B, hB0, hB1, hsw⟩ := p13t_segment_parameter hseg
  have hnw23 : n = (1 - ν * B) • s2 + (ν * B) • s3 := by rw [hnw, hsw]; module
  by_cases hτhalf : (1 / 2 : ℝ) ≤ τm
  · set lam : ℝ := 2 * τm - 1
    have hmw' : m = (1 + lam) • s1 - lam • u0 := by
      have : u1 = (2 : ℝ) • s1 - u0 := by rw [hs1']; module
      rw [hmw, this]; module
    have hpsegA : p = (-(1 - θ) * lam) • u0 + ((1 - θ) * (1 + lam)) • s1
        + (θ * (1 - ν * B)) • s2 + (θ * (ν * B)) • s3 := by rw [hpw, hmw', hnw23]; module
    rw [CONVEX_HULL_4] at hrog4
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
    have hs2hull4 : s2 ∈ convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
      rwa [show ({u0, u1, u2, u2} : Set V3) = {u0, u1, u2} by ext z; simp]
    rw [CONVEX_HULL_4] at hs2hull4
    obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := hs2hull4
    have hs2repr : s2 = k0 • u0 + k1 • u1 + (k2 + k3) • u2 := by rw [hkeq]; module
    have hk23ne : k2 + k3 ≠ 0 := fun hz => hs2notab <| convexHull_subset_affineSpan _ <|
      convexHull_pair (𝕜 := ℝ) u0 u1 ▸ ⟨k0, k1, hk0, hk1, by linarith, by rw [hs2repr, hz]; simp⟩
    have huniq := p13t_omega_coords_unique (m0 := k0) (m1 := k1) (m2 := k2 + k3)
      hli4 hs1mid hk23ne (by linarith) hs2repr (by ring) hasum hpsegA haeq
    have ha0z : a0 = 0 := le_antisymm (by
      have hlam0 : 0 ≤ lam := by linarith only [hτhalf]
      have h1t : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      linarith only [huniq.1, mul_nonneg h1t hlam0]) ha0
    have hB7 : p ∈ (affineSpan ℝ ({s1, s2, s3} : Set V3) : Set V3) := by
      refine convexHull_subset_affineSpan _ ?_
      rw [show ({s1, s2, s3} : Set V3) = {s1, s2, s3, s3} by ext z; simp, CONVEX_HULL_4]
      exact ⟨a1, a2, a3, 0, ha1, ha2, ha3, le_rfl, by linarith, by rw [haeq, ha0z]; simp⟩
    simp only [sltZ, Set.mem_union]; tauto
  · set μ : ℝ := 2 * τm
    have hμ0 : 0 ≤ μ := by linarith
    have hμ1 : μ ≤ 1 := by linarith
    have hmw' : m = (1 - μ) • u0 + μ • s1 := by rw [hmw, hs1']; module
    set τq : ℝ := (1 - θ) * μ + θ
    have hτq0 : 0 ≤ τq := by positivity
    have hτq1 : τq ≤ 1 := by nlinarith only [hθ0, hθ1, hμ0, hμ1]
    by_cases hden : τq = 0
    · have hθz : θ = 0 := by linarith only [hden, hθ0, mul_nonneg (sub_nonneg.mpr hθ1) hμ0]
      have hpm : p = m := by rw [hpw, hθz]; simp
      have hmaff : m ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) :=
        convexHull_subset_affineSpan _ (convexHull_pair (𝕜 := ℝ) u0 u1 ▸ hmab)
      have hB6 : p ∈ (affineSpan ℝ ({hdV L, hdV L.tail, hdV L.tail.tail} : Set V3) : Set V3) := by
        rw [hpm]; exact affineSpan_mono ℝ (by intro z hz; simp [L, hdV] at hz ⊢; tauto) hmaff
      simp only [sltZ, Set.mem_union]; tauto
    · have hτqpos : 0 < τq := lt_of_le_of_ne hτq0 (Ne.symm hden)
      set q : V3 := (θ / τq) • n + ((1 - θ) * μ / τq) • s1
      have hpq : p = (1 - τq) • u0 + τq • q := by
        have hqsmul : τq • q = θ • n + ((1 - θ) * μ) • s1 := by
          simp only [q, smul_add, smul_smul, mul_div_cancel₀ _ hτqpos.ne']
        have hcoef : 1 - τq = (1 - θ) * (1 - μ) := by simp only [τq]; ring
        rw [hpw, hmw', hqsmul, hcoef]; module
      have hqseg : q ∈ segment ℝ n s1 :=
        ⟨θ / τq, (1 - θ) * μ / τq, div_nonneg hθ0 hτq0, div_nonneg (mul_nonneg (by linarith) hμ0)
            hτq0,
          by field_simp [hτqpos.ne']; ring, rfl⟩
      have hs1vor : s1 ∈ voronoiList V [u0, u1] := by
        have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1] 1 1 hbar1 le_rfl
        rw [TRUNCATE_SIMPLEX_REFL 1 [u0, u1] hbar1.1] at h
        change omegaListN V [u0, u1, u2, u3] 1 ∈ _
        rw [OMEGA_LIST_TRUNCATE_1]; exact h
      have hsub12 : ([u0, u1].toFinset : Set V3) ⊆ ([u0, u1, u2].toFinset : Set V3) := fun z hz =>
        by
        simp at hz ⊢; tauto
      have hnvor : n ∈ voronoiList V [u0, u1] :=
        (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset
          (p13t_voronoiList_mono hsub12 hs2vor) (p13t_voronoiList_mono hsub12 hs3vor)
          ⟨1 - ν * B, ν * B, by nlinarith only [hν0, hν1, hB0, hB1], by positivity, by ring,
            hnw23.symm⟩
      have hqvor : q ∈ voronoiList V [u0, u1] :=
        (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hnvor hs1vor hqseg
      have hs1ball : dist s1 u0 ≤ Real.sqrt 2 := by
        rw [hs1mid, dist_midpoint_left, show dist u0 u1 = 2 * hl [u0, u1] by rw [p13_hl_pair]; ring]
        norm_num; linarith
      have hnball : dist n u0 ≤ Real.sqrt 2 :=
        ((convexOn_univ_dist u0).le_on_segment (mem_univ s2) (mem_univ s) hncd).trans
          (max_le (by rw [dist_comm, hs2dist]; exact h2lt.le) (by rw [dist_comm, hdist]))
      have hqdist : dist q u0 ≤ Real.sqrt 2 :=
        ((convexOn_univ_dist u0).le_on_segment (mem_univ n) (mem_univ s1) hqseg).trans
          (max_le hnball hs1ball)
      have horth1 : inner ℝ (q - s1) (u1 - s1) = 0 := by
        have h := MHFTTZN4 V [u0, u1] 1 q u1 hp hbar1 (subset_affineSpan ℝ _ hqvor)
          (subset_affineSpan ℝ _ (by simp))
        rw [← inner_eq_dot, show ([u0, u1].toFinset : Set V3) = {u0, u1} by ext z; simp,
          CIRCUMCENTER_2, ← hs1mid] at h
        exact h
      have hinner_q : inner ℝ (q - u0) (u1 - u0) = (1 / 2) * ‖u1 - u0‖ ^ 2 := by
        rw [show q - u0 = (q - s1) + (s1 - u0) by abel, inner_add_left,
          show inner ℝ (q - s1) (u1 - u0) = 0 by
            rw [show u1 - u0 = (2 : ℝ) • (u1 - s1) by rw [hs1']; module,
              real_inner_smul_right, horth1, mul_zero],
          zero_add, show s1 - u0 = (1 / 2 : ℝ) • (u1 - u0) by rw [hs1']; module,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hqineq : dist q u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) ≤ inner ℝ (q - u0) (u1 -
        u0) := by
        rw [hinner_q, p13_hl_pair, show dist u1 u0 = ‖u1 - u0‖ from dist_eq_norm u1 u0,
          show dist u0 u1 = ‖u1 - u0‖ from by rw [dist_eq_norm, norm_sub_rev]]
        have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
        have hAs : dist q u0 / Real.sqrt 2 ≤ 1 := (div_le_one hs2pos).mpr hqdist
        have hring : dist q u0 * ‖u1 - u0‖ * (‖u1 - u0‖ / 2 / Real.sqrt 2) =
            (dist q u0 / Real.sqrt 2) * ((1 / 2) * ‖u1 - u0‖ ^ 2) := by ring
        rw [hring]
        nlinarith only [hAs, sq_nonneg ‖u1 - u0‖]
      have hpineq : dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) ≤ inner ℝ (p - u0) (u1 -
        u0) := by
        have hpd : p - u0 = τq • (q - u0) := by rw [hpq]; module
        rw [dist_eq_norm p u0, hpd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτq0, ← dist_eq_norm,
          real_inner_smul_left]
        have hmul := mul_le_mul_of_nonneg_left hqineq hτq0
        linarith only [hmul]
      have hB3 : p ∈ rconeEq (hdV L) (hdV L.tail) (hl (truncateSimplex 1 L) / Real.sqrt 2) := by
        change inner ℝ (p - u0) (u1 - u0) = dist p u0 * dist u1 u0 * (hl (truncateSimplex 1 L) /
          Real.sqrt 2)
        rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
        have hle : inner ℝ (p - u0) (u1 - u0) ≤ dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)
          := by
          rw [inner_eq_dot]; exact le_of_not_gt hnotgt
        exact le_antisymm hle hpineq
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB3))))

private theorem p13t_mcell0_subset_B2 (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hlt : hl ul < Real.sqrt 2) (h0 : p ∈ mcell 0 V ul) :
    p ∈ ({w : V3 | ‖w - hdV ul‖ = Real.sqrt 2}) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 0 V L).1, mcell0] at h0
  have hfar : Real.sqrt 2 ≤ dist p u0 := not_lt.mp (Metric.mem_ball.not.mp h0.2)
  have hbar2 : barV V 2 [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 :=
    lt_of_le_of_lt ((TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2 ▸ HL_DECREASE V L 3 2 hp hb (by
      omega)) hlt
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1 ▸ TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2
      (by omega)
  have h1lt : hl [u0, u1] < Real.sqrt 2 :=
    lt_of_le_of_lt ((TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1 ▸ HL_DECREASE V [u0, u1, u2] 2 1
      hp hbar2 (by omega)) h2lt
  have hrog : p ∈ convexHull ℝ ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3)
    := by
    have h := h0.1; rwa [ROGERS_EXPLICIT V L hs hp hb] at h
  have hbound : dist p u0 ≤ Real.sqrt 2 := by
    refine Metric.mem_closedBall.mp (convexHull_min ?_ (convex_closedBall u0 (Real.sqrt 2)) hrog)
    rintro z (rfl | rfl | rfl | rfl)
    · simp [Metric.mem_closedBall]
    · rw [Metric.mem_closedBall, p13t_omega1_mid V u0 u1 u2 u3 hp hbar1 h1lt, dist_midpoint_left,
        show dist u0 u1 = 2 * hl [u0, u1] by rw [p13_hl_pair]; ring]; norm_num; linarith
    · rw [Metric.mem_closedBall, dist_comm, p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt]; linarith
    · rw [Metric.mem_closedBall, dist_comm, p13t_omega3_dist V u0 u1 u2 u3 hs hp hb]; linarith
  change ‖p - u0‖ = Real.sqrt 2
  rw [← dist_eq_norm]; exact le_antisymm hbound hfar

private theorem p13_cell_unique_off_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hpi : p ∈ mcell i V ul) (hpj : p ∈ mcell j V ul) : i = j := by
  by_cases h4 : p ∈ mcell 4 V ul
  · have hlt : hl ul < Real.sqrt 2 := by
      by_contra hc; rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right hc] at h4;
        exact h4
    have hall : ∀ k ≤ 4, p ∈ mcell k V ul → k = 4 := fun k hk hpk => by
      interval_cases k
      · exfalso; have hB2 := p13t_mcell0_subset_B2 V ul p hs hp hb hlt hpk
        exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
      · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1, ite_eq_right (not_le.mpr hlt)] at hpk
        exact hpk.elim
      · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2,
          ite_eq_right (fun h => not_le.mpr hlt h.2)] at hpk
        exact hpk.elim
      · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3,
          ite_eq_right (fun h => not_le.mpr hlt h.2)] at hpk
        exact hpk.elim
      · rfl
    rw [hall i hi hpi, hall j hj hpj]
  · have hlt4 : ∀ {k}, k ≤ 4 → p ∈ mcell k V ul → k ≤ 3 := fun {k} hk hpk => by
      by_contra h; exact h4 (show k = 4 by omega ▸ hpk)
    have hi3 := hlt4 hi hpi; have hj3 := hlt4 hj hpj
    have hdisj : ∀ {a b : ℕ}, a < b → b ≤ 3 → p ∈ mcell a V ul → p ∈ mcell b V ul → False := by
      intro a b hab hb3 ha hb'
      rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
          (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact p13_disjoint_mcell0_mcell1 V ul p hpZ ha hb'
      · exact p13_disjoint_mcell0_mcell2 V ul p hs hp hb hpZ ha hb'
      · exact hpZ.2 (p13t_mcell0_mcell3_subset_Z V ul p hs hp hb ha hb')
      · exact p13_disjoint_mcell1_mcell2 V ul p hpZ ha hb'
      · exact hpZ.2 (p13t_mcell1_mcell3_subset_Z V ul p hs hp hb ha hb')
      · exact hpZ.2 (p13t_mcell2_mcell3_subset_Z V ul p hs hp hb ha hb')
    rcases lt_trichotomy i j with h | h | h
    · exact (hdisj h hj3 hpi hpj).elim
    · exact h
    · exact (hdisj h hi3 hpj hpi).elim

/-- GIANT — HOL `SLTSTLO2` (SLTSTLO.hl:582-3692): away from an explicit null
set `Z` the covering of the Rogers simplex by `mcell 0..4` is unique. -/
theorem SLTSTLO2 (V : Set V3) (ul : List V3) :
    ∃ Z : Set V3, ∀ p : V3, saturated V → Packing V → barV V 3 ul →
      nullSet Z ∧ (p ∈ rogers V ul \ Z → ∃! i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul) := by
  refine ⟨sltZ V ul, fun p hs hp hb => ⟨p13_sltZ_null V ul hs hp hb, fun hpZ => ?_⟩⟩
  obtain ⟨i, hi4, hpi⟩ := p13_sltstlo2_exists V ul p hs hp hb hpZ
  exact ⟨i, ⟨hi4, hpi⟩, fun j ⟨hj4, hpj⟩ =>
    (p13_cell_unique_off_Z V ul p hs hp hb hpZ hi4 hj4 hpi hpj).symm⟩

/-! ## `DDZUPHJ.hl` -/

private theorem p13_dd_hl_trunc_ge (V : Set V3) (ul vl : List V3) (m : ℕ) (hm : m ≤ 3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex m ul)) :
    Real.sqrt 2 ≤ hl (truncateSimplex m vl) := by
  by_contra hcon
  have hlt : hl (truncateSimplex m vl) < Real.sqrt 2 := lt_of_not_ge hcon
  have hw2 := WAUFCHE2 V (truncateSimplex m vl) m hp (TRUNCATE_SIMPLEX_BARV V m 3 vl hb2 hm) hlt
  have hw1 := WAUFCHE1 V (truncateSimplex m ul) m hp (TRUNCATE_SIMPLEX_BARV V m 3 ul hb1 hm)
  have hlen1 : m < ul.length := by rw [hb1.1]; omega
  have hlen2 : m < vl.length := by rw [hb2.1]; omega
  rw [OMEGA_LIST_LEMMA V ul m hlen1, HD_TRUNCATE_SIMPLEX ul m hlen1] at hw1
  rw [OMEGA_LIST_LEMMA V vl m hlen2, HD_TRUNCATE_SIMPLEX vl m hlen2] at hw2
  have hHD : hdV ul = hdV vl := homega 0 (by omega)
  rw [homega m hm, hHD] at hw1
  linarith

private theorem p13_dd_mxi_eq_of_omega (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i) :
    mxi V ul = mxi V vl := by
  by_cases h2 : Real.sqrt 2 ≤ hl (truncateSimplex 2 ul)
  · have h2v := p13_dd_hl_trunc_ge V ul vl 2 (by omega) hp hb1 hb2 homega h2
    simp only [mxi, ite_eq_left h2, ite_eq_left h2v, homega 2 (by omega)]
  · have h2v : ¬ Real.sqrt 2 ≤ hl (truncateSimplex 2 vl) := fun hc =>
      h2 (p13_dd_hl_trunc_ge V vl ul 2 (by omega) hp hb2 hb1 (fun i hi => (homega i hi).symm) hc)
    have hHD : hdV ul = hdV vl := homega 0 (by omega)
    simp only [mxi, ite_eq_right h2, ite_eq_right h2v]
    exact congrArg Classical.epsilon (funext fun p => by
      rw [homega 2 (by omega), homega 3 (by omega), hHD])

/-- GIANT — HOL `DDZUPHJ` (DDZUPHJ.hl:59-608): two `barV V 3` lists with the
same full-dimensional Rogers simplex carry the same Marchal cell of every index
`k ≤ 4` with nonempty `mcell k V ul`. -/
theorem DDZUPHJ (V : Set V3) (ul vl : List V3) (k : ℕ)
    (hs : saturated V) (hp : Packing V) (hk : k ≤ 4)
    (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hne : mcell k V ul ≠ ∅) :
    mcell k V ul = mcell k V vl := by
  have homega := NJIUTIU V ul vl hs hp hb1 hb2 hrogers hdim
  have hHD : hdV ul = hdV vl := homega 0 (by omega)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hge3 : Real.sqrt 2 ≤ hl ul → Real.sqrt 2 ≤ hl vl := fun h => by
    have := p13_dd_hl_trunc_ge V ul vl 3 le_rfl hp hb1 hb2 homega
      (by rwa [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1])
    rwa [TRUNCATE_SIMPLEX_REFL 3 vl hb2.1] at this
  have hpairEq : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : V3,
      truncateSimplex 1 [u0, u1, u2, u3] = truncateSimplex 1 [v0, v1, v2, v3] →
      u0 = v0 ∧ u1 = v1 := fun _ _ _ _ _ _ _ _ h => by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 ..).2.2] using h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [(MCELL_EXPLICIT 0 V ul).1, (MCELL_EXPLICIT 0 V vl).1, mcell0, mcell0, hrogers, hHD]
  · have hH : Real.sqrt 2 ≤ hl ul := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1, ite_eq_right h])
    have hHv := hge3 hH
    rw [(MCELL_EXPLICIT 1 V ul).2.1, (MCELL_EXPLICIT 1 V vl).2.1, mcell1, mcell1,
      ite_eq_left hH, ite_eq_left hHv]
    by_cases hlt1 : hl (truncateSimplex 1 ul) < Real.sqrt 2
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
      obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
      have htr1 := TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim (by
        omega) hlt1
      obtain ⟨rfl, rfl⟩ := hpairEq _ _ _ _ _ _ _ _ htr1
      rw [hrogers, htr1]; rfl
    · have hge1v : Real.sqrt 2 ≤ hl (truncateSimplex 1 vl) := by
        by_contra h
        have hltv := lt_of_not_ge h
        have htr := TEZFFSK V vl ul 1 hs hp hb2 hb1 hrogers.symm (hrogers ▸ hdim) (by omega) hltv
        exact hlt1 (htr ▸ hltv)
      rw [RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith [not_lt.mp hlt1])),
          RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith)),
          Set.sdiff_empty, Set.sdiff_empty, hrogers, hHD]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
    obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
    have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [u0, u1,
      u2, u3] := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 2 V _).2.2.1, mcell2, ite_eq_right h])
    have htr1 := TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim (by omega)
      hcond.1
    have hcondv : hl (truncateSimplex 1 [v0, v1, v2, v3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [v0, v1,
      v2, v3] :=
      ⟨htr1 ▸ hcond.1, hge3 hcond.2⟩
    have hmxi := p13_dd_mxi_eq_of_omega V _ _ hp hb1 hb2 homega
    obtain ⟨rfl, rfl⟩ := hpairEq _ _ _ _ _ _ _ _ htr1
    rw [(MCELL_EXPLICIT 2 V _).2.2.1, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2, mcell2,
      ite_eq_left hcond, ite_eq_left hcondv]
    dsimp only
    rw [htr1, hmxi, homega 3 (by omega)]; rfl
  · have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, ite_eq_right h])
    have htr2 := TEZFFSK V ul vl 2 hs hp hb1 hb2 hrogers hdim (by omega) hcond.1
    have hcondv : hl (truncateSimplex 2 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl :=
      ⟨htr2 ▸ hcond.1, hge3 hcond.2⟩
    rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, (MCELL_EXPLICIT 3 V vl).2.2.2.1, mcell3, mcell3,
      ite_eq_left hcond, ite_eq_left hcondv, htr2, p13_dd_mxi_eq_of_omega V ul vl hp hb1 hb2 homega]
  · have hlt : hl ul < Real.sqrt 2 := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right
        h])
    have htr := TEZFFSK V ul vl 3 hs hp hb1 hb2 hrogers hdim le_rfl
      (by rwa [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1])
    rw [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1, TRUNCATE_SIMPLEX_REFL 3 vl hb2.1] at htr
    rw [htr]

end Kepler.Text
end

/-! ### Section: `QzksykgCover` -/
section
/-!
# Barycentric Face Decomposition and Rogers Cover `QZKSYKG2` (`QZKSYKG.hl`, Part 3)

Port of Flyspeck `packing/QZKSYKG.hl` (`QZKSYKG2`):
* Barycentric face decomposition and 2D/3D affine simplex covers (`p14_face_decomp`,
  `p14_affine_tri_cover`, `p14_affine_tetra_cover`) and `k = 3, 4` cell-cover branches.
* `QZKSYKG2`: every Marchal cell `mcell k V ul` (`k ∈ {0, 1, 2, 3, 4}`) is covered by
  the union of Rogers simplices over all tail-fixed permutations of `0..k-1`.
-/

namespace Kepler.Text

open Kepler.Geom Set

/-! ## Barycentric coordinates & abstract face decomposition -/

private theorem p14_bary {n : ℕ} {v : Fin n → V3} (hinj : Function.Injective v)
    {x : V3} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∑ i, lam i • v i = x) := by
  have hx' : x ∈ convexHull ℝ ((Finset.univ.image v : Finset V3) : Set V3) := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx'
  have h1 : ∑ y ∈ Finset.univ.image v, w y = ∑ i, w (v i) := Finset.sum_image fun _ _ _ _ h => hinj
    h
  have h2 : ∑ y ∈ Finset.univ.image v, w y • y = ∑ i, w (v i) • v i := Finset.sum_image fun _ _ _ _
    h => hinj h
  exact ⟨fun i => w (v i), fun i => hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    h1.symm.trans hw1, h2.symm.trans hwx⟩

private theorem p14_face_decomp {n : ℕ} {v : Fin n → V3} {x c : V3} {lam mu : Fin n → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam1 : ∑ i, lam i = 1) (hmu1 : ∑ i, mu i = 1)
    (hx : ∑ i, lam i • v i = x) (hc : ∑ i, mu i • v i = c)
    (hne : x ≠ c) :
    ∃ (i0 : Fin n) (t : ℝ) (y : V3) (nu : Fin n → ℝ), 0 ≤ t ∧ t < 1 ∧
      x = t • c + (1 - t) • y ∧
      (∀ i, 0 ≤ nu i) ∧ (∑ i, nu i = 1) ∧ y = ∑ i, nu i • v i ∧ nu i0 = 0 ∧
      y ∈ convexHull ℝ (v '' {i | i ≠ i0}) := by
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 < mu i
  have hSne : S.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hz : ∀ i, mu i = 0 := fun i => by
      have hi : i ∉ S := by rw [hcon]; exact Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hmu0 i)
    exact one_ne_zero (hmu1 ▸ Finset.sum_eq_zero fun i _ => hz i)
  obtain ⟨i0, hi0S, hi0min⟩ := Finset.exists_min_image S (fun i => lam i / mu i) hSne
  have hi0pos : 0 < mu i0 := (Finset.mem_filter.mp hi0S).2
  set t : ℝ := lam i0 / mu i0
  have ht0 : 0 ≤ t := div_nonneg (hlam0 i0) hi0pos.le
  have hex : ∃ j, lam j < mu j := by
    by_contra hcon
    push Not at hcon
    have hsumz : ∑ i, (lam i - mu i) = 0 := by rw [Finset.sum_sub_distrib, hlam1, hmu1, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hcon i)).mp hsumz
    exact hne (by rw [← hx, ← hc]; exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.mp
      (hzero i (Finset.mem_univ i))])
  obtain ⟨j, hj⟩ := hex
  have hjpos : 0 < mu j := lt_of_le_of_lt (hlam0 j) hj
  have ht1 : t < 1 := (hi0min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩)).trans_lt
    ((div_lt_one hjpos).mpr hj)
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  set nu : Fin n → ℝ := fun i => (1 - t)⁻¹ * (lam i - t * mu i)
  have hnu0 : ∀ i, 0 ≤ nu i := fun i => by
    by_cases hi : 0 < mu i
    · have hti : t * mu i ≤ lam i :=
        (le_div_iff₀ hi).mp (hi0min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)
    · have hz : mu i = 0 := le_antisymm (le_of_not_gt hi) (hmu0 i)
      simpa only [nu, hz, mul_zero, sub_zero] using mul_nonneg (inv_nonneg.mpr (by linarith)) (hlam0
        i)
  have hnu_i0 : nu i0 = 0 := by
    simp only [nu, t, div_mul_cancel₀ _ hi0pos.ne', sub_self, mul_zero]
  have hnu1 : ∑ i, nu i = 1 := by
    simp only [nu, ← Finset.mul_sum, Finset.sum_sub_distrib, hlam1, hmu1, mul_one,
      inv_mul_cancel₀ h1t]
  refine ⟨i0, t, ∑ i, nu i • v i, nu, ht0, ht1, ?_, hnu0, hnu1, rfl, hnu_i0, ?_⟩
  · have hyx : (1 - t) • (∑ i, nu i • v i) = x - t • c := by
      rw [Finset.smul_sum, ← hx, ← hc, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul]
      simp only [nu, mul_inv_cancel_left₀ h1t]
    rw [hyx]; module
  · have hsum' : ∑ i, nu i • v i = ∑ i ∈ Finset.univ.erase i0, nu i • v i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0), hnu_i0, zero_smul, add_zero]
    have hcoef1 : ∑ i ∈ Finset.univ.erase i0, nu i = 1 := by
      have h := Finset.sum_erase_add Finset.univ nu (Finset.mem_univ i0)
      rw [hnu_i0, add_zero, hnu1] at h; exact h
    rw [hsum']
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnu0 i) hcoef1
      fun i hi => subset_convexHull ℝ _ ⟨i, Finset.ne_of_mem_erase hi, rfl⟩

/-! ## 2D and 3D affine covers -/

private theorem p14_in_tri_pair {A B M cc x y : V3} {t s : ℝ}
    (hM : M = midpoint ℝ A B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hy : y = (1 - s) • A + s • B) (hx : x = t • cc + (1 - t) • y) :
    x ∈ convexHull ℝ ({A, M, cc} : Set V3) ∨ x ∈ convexHull ℝ ({B, M, cc} : Set V3) := by
  have hmid : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [hM, midpoint_eq_smul_add]; norm_num
  have hcomb : ∀ P : V3, y ∈ segment ℝ P M → x ∈ convexHull ℝ ({P, M, cc} : Set V3) := fun P hyseg
    => by
    rw [hx]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (segment_subset_convexHull (by simp) (by simp) hyseg) ht0 (sub_nonneg.mpr ht1) (by linarith)
  rcases le_or_gt s (1 / 2) with hle | hgt
  · refine Or.inl (hcomb A ?_)
    rw [segment_eq_image]
    exact ⟨2 * s, ⟨by linarith, by linarith⟩, by rw [hmid, hy]; module⟩
  · refine Or.inr (hcomb B ?_)
    rw [segment_eq_image]
    exact ⟨2 - 2 * s, ⟨by linarith, by linarith⟩, by rw [hmid, hy]; module⟩

private theorem p14_affine_tri_cover {v : Fin 3 → V3} {x cc : V3}
    (hinj : Function.Injective v)
    (hx : x ∈ convexHull ℝ (Set.range v))
    (hc : cc ∈ convexHull ℝ (Set.range v)) :
    ∃ i j : Fin 3, i ≠ j ∧
      x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cc} : Set V3) := by
  by_cases hxc : x = cc
  · exact ⟨0, 1, by decide, hxc ▸ subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨lam, hlam0, hlam1, hx'⟩ := p14_bary hinj hx
  obtain ⟨mu, hmu0, hmu1, hc'⟩ := p14_bary hinj hc
  obtain ⟨i0, t, y, nu, ht0, ht1, hxdec, hnu0, hnu1, hy, hnu_i0, -⟩ :=
    p14_face_decomp hlam0 hmu0 hlam1 hmu1 hx' hc' hxc
  have hstep : ∀ a b : Fin 3, a ≠ b → (y = (1 - nu b) • v a + nu b • v b) → nu b ≤ 1 →
      ∃ i j : Fin 3, i ≠ j ∧ x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cc} : Set V3) :=
    fun a b hab hy' hb1 => by
      rcases p14_in_tri_pair rfl ht0 ht1.le (hnu0 b) hb1 hy' hxdec with h | h
      · exact ⟨a, b, hab, h⟩
      · exact ⟨b, a, hab.symm, by simpa [midpoint_comm] using h⟩
  rw [Fin.sum_univ_three] at hnu1 hy
  fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hnu_i0
  · exact hstep 1 2 (by decide) (by rw [hy, hnu_i0, zero_smul, zero_add, show nu 1 = 1 - nu 2 by
    linarith]) (by linarith [hnu0 1])
  · exact hstep 0 2 (by decide) (by
      rw [hy, hnu_i0, zero_smul, show nu 0 = 1 - nu 2 by linarith]
      abel) (by linarith [hnu0 0])
  · exact hstep 0 1 (by decide) (by rw [hy, hnu_i0, zero_smul, add_zero, show nu 0 = 1 - nu 1 by
    linarith]) (by linarith [hnu0 0])

private theorem p14_affine_tetra_cover {v : Fin 4 → V3} {x cc : V3} (cf : Fin 4 → V3)
    (hinj : Function.Injective v)
    (hx : x ∈ convexHull ℝ (Set.range v))
    (hc : cc ∈ convexHull ℝ (Set.range v))
    (hcf : ∀ l : Fin 4, cf l ∈ convexHull ℝ (v '' {i | i ≠ l})) :
    ∃ i j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cf l, cc} : Set V3) := by
  by_cases hxc : x = cc
  · exact ⟨0, 1, 2, by decide, by decide, by decide, hxc ▸ subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨lam, hlam0, hlam1, hx'⟩ := p14_bary hinj hx
  obtain ⟨mu, hmu0, hmu1, hc'⟩ := p14_bary hinj hc
  obtain ⟨l, t, y, -, ht0, ht1, hxdec, -, -, -, -, hyface⟩ :=
    p14_face_decomp hlam0 hmu0 hlam1 hmu1 hx' hc' hxc
  have hinj' : Function.Injective (fun i : Fin 3 => v (l.succAbove i)) :=
    fun _ _ h => l.succAbove_right_injective (hinj h)
  have hrange : Set.range (fun i : Fin 3 => v (l.succAbove i)) = v '' {i | i ≠ l} := by
    change Set.range (v ∘ l.succAbove) = _; rw [Set.range_comp, Fin.range_succAbove]; rfl
  obtain ⟨i', j', hne, hmem⟩ := p14_affine_tri_cover hinj' (hrange ▸ hyface) (hrange ▸ hcf l)
  refine ⟨l.succAbove i', l.succAbove j', l,
    fun h => hne (l.succAbove_right_injective h), l.succAbove_ne i', l.succAbove_ne j', ?_⟩
  rw [hxdec]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
    (convexHull_mono (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) hmem)
    ht0 (sub_nonneg.mpr ht1.le) (by linarith)

/-! ## Finite permutation & index helpers -/

private def p14_natPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun m := if h : m < n then (σ ⟨m, h⟩ : ℕ) else m
  invFun m := if h : m < n then (σ.symm ⟨m, h⟩ : ℕ) else m
  left_inv m := by by_cases h : m < n <;> simp [h]
  right_inv m := by by_cases h : m < n <;> simp [h]

private theorem p14_natPerm_permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutes (p14_natPerm σ) {j : ℕ | j < n} := fun j => by
  by_cases h : j < n <;> simp [p14_natPerm, h]

private theorem p14_natPerm_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ} (hj : n ≤ j) :
    p14_natPerm σ j = j := by
  simp [p14_natPerm, Nat.not_lt.mpr hj]

private theorem p14_natPerm_symm_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (p14_natPerm σ).symm (i : ℕ) = (σ.symm i : ℕ) := by
  simp [p14_natPerm, i.isLt]

private theorem p14_fin3_complete {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ Function.Bijective ![i, j, k] := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (first | exact ⟨0, by decide, by decide, by decide⟩
           | exact ⟨1, by decide, by decide, by decide⟩
           | exact ⟨2, by decide, by decide, by decide⟩)

private theorem p14_fin4_complete {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ k ≠ l ∧ Function.Bijective ![i, j, k, l] := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
      (first | exact ⟨0, by decide, by decide, by decide, by decide⟩
             | exact ⟨1, by decide, by decide, by decide, by decide⟩
             | exact ⟨2, by decide, by decide, by decide, by decide⟩
             | exact ⟨3, by decide, by decide, by decide, by decide⟩)

private theorem p14_barV3_inj {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    Function.Injective ![u0, u1, u2, u3] := by
  have hcard := (BARV_IMP_LENGTH_EQ_CARD V [u0, u1, u2, u3] 3 hp hb).2
  have hdist := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3] (by rw [hcard]; rfl)
  intro a b h
  by_contra hab
  exact absurd h (by
    have := hdist a b a.isLt b.isLt (Fin.val_ne_of_ne hab)
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simpa [elV] using this)

private theorem p14_three_set {v : Fin 3 → V3} {i j k : Fin 3}
    (hbij : Function.Bijective ![i, j, k]) :
    ({v i, v j, v k} : Set V3) = Set.range v := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hbij.2 t
    fin_cases s <;> simp

private theorem p14_four_set {v : Fin 4 → V3} {i j k l : Fin 4}
    (hbij : Function.Bijective ![i, j, k, l]) :
    ({v i, v j, v k, v l} : Set V3) = Set.range v := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact Set.mem_range_self _
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hbij.2 t
    fin_cases s <;> simp

private theorem p14_range_three (a b c : V3) : Set.range ![a, b, c] = ({a, b, c} : Set V3) := by
  ext z
  refine ⟨fun ⟨t, ht⟩ => by subst ht; fin_cases t <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem p14_range_four (a b c d : V3) : Set.range ![a, b, c, d] = ({a, b, c, d} : Set V3) :=
  by
  ext z
  exact ⟨fun ⟨t, ht⟩ => by subst ht; fin_cases t <;> simp,
    fun hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩

private theorem p14_face_set3 {v : Fin 4 → V3} {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ({v i, v j, v k} : Set V3) = Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
  have heq : ({i, j, k} : Finset (Fin 4)) = Finset.univ.erase l := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ
        _⟩
    · rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
        Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ l)]
      simp
  have hind : ({i, j, k} : Set (Fin 4)) = {t | t ≠ l} := by
    rw [show ({i, j, k} : Set (Fin 4)) = (({i, j, k} : Finset (Fin 4)) : Set (Fin 4)) by simp, heq]
    ext t; simp
  have h1 : ({v i, v j, v k} : Set V3) = v '' ({i, j, k} : Set (Fin 4)) := by ext z; simp
  rw [h1, hind]
  change _ = Set.range (v ∘ l.succAbove)
  rw [Set.range_comp, Fin.range_succAbove]; rfl

/-! ## `k = 3` and `k = 4` cover branches -/

private theorem p14_k3_branch {V : Set V3} {u0 u1 u2 u3 x : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl [u0, u1, u2, u3])
    (hx : x ∈ mcell3 V [u0, u1, u2, u3]) :
    x ∈ ⋃₀ ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p [u0, u1, u2, u3])) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 2) ∧ ∀ n : ℕ, 3 ≤ n → p n = n}) := by
  set L := [u0, u1, u2, u3]
  have htr2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  rw [mcell3, ite_eq_left ⟨h1, h2⟩, htr2,
    show ([u0, u1, u2].toFinset : Set V3) ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) by
      ext z; simp; tauto] at hx
  obtain ⟨x1, t1, t2, hx1, ht1, ht2, hsum, hxdec⟩ := convexHull4Imp31 hx
  have hinj4 := p14_barV3_inj hp hb
  have hinj3 : Function.Injective ![u0, u1, u2] := fun a b h => by
    have := hinj4 (show ![u0, u1, u2, u3] a.castSucc = ![u0, u1, u2, u3] b.castSucc by
      fin_cases a <;> fin_cases b <;> first | rfl | exact h)
    exact Fin.castSucc_injective 3 this
  have hbar2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have hlt2 : hl [u0, u1, u2] < Real.sqrt 2 := htr2 ▸ h1
  have hset3 : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by simp
  have hcc2mem : circumcenter ({u0, u1, u2} : Set V3) ∈ convexHull ℝ ({u0, u1, u2} : Set V3) := by
    have := XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 hlt2
    rwa [XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hlt2, hset3] at this
  obtain ⟨i, j, hij, hx1mem⟩ := p14_affine_tri_cover hinj3
    (by rw [p14_range_three]; exact hx1) (by rw [p14_range_three]; exact hcc2mem)
  obtain ⟨k, -, -, hbij⟩ := p14_fin3_complete hij
  let σ : Equiv.Perm (Fin 3) := (Equiv.ofBijective ![i, j, k] hbij).symm
  let p : Equiv.Perm ℕ := p14_natPerm σ
  have hperm : permutes p (Set.Icc 0 2) := fun m => by
    simpa [Set.Icc, Nat.lt_succ_iff] using p14_natPerm_permutes σ m
  have hfix : ∀ n : ℕ, 3 ≤ n → p n = n := fun _ hn => p14_natPerm_ge σ hn
  set vl : List V3 := leftActionList p L
  have hvl_eq : vl = [![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k, u3] := by
    rw [show vl = leftActionList p L from rfl, p14_leftActionList_four_explicit]
    have hp0 : p.symm 0 = (i : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 0
    have hp1 : p.symm 1 = (j : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 1
    have hp2 : p.symm 2 = (k : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 2
    have hp3 : p.symm 3 = 3 := by simpa [p] using (Equiv.symm_apply_eq p).mpr (hfix 3 le_rfl).symm
    have hgd : ∀ t : Fin 3, [u0, u1, u2, u3].getD (t : ℕ) default = ![u0, u1, u2] t := fun t => by
      fin_cases t <;> simp
    rw [hp0, hp1, hp2, hp3]; simp only [hgd]; rfl
  obtain ⟨hbvl, hω2, hω3, -⟩ :=
    LEFT_ACTION_LIST_PROPERTIES (V := V) (ul := L) (xl := vl) (p := p) hp hs hb h1 h2 hperm hfix rfl
  have hhlpair : hl [![u0, u1, u2] i, ![u0, u1, u2] j] < Real.sqrt 2 := by
    have hvl2eq : truncateSimplex 2 vl = [![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2
    have hvl1eq : truncateSimplex 1 vl = [![u0, u1, u2] i, ![u0, u1, u2] j] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2
    have hsetvl2 : ((truncateSimplex 2 vl).toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) :=
      by
      rw [hvl2eq, show ([![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k].toFinset : Set V3) =
        {![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k} by simp,
        p14_three_set (v := ![u0, u1, u2]) hbij, p14_range_three, hset3]
    have hhlvl2 : hl (truncateSimplex 2 vl) < Real.sqrt 2 := by rwa [hl, hsetvl2]
    have hle := RADV_MONO (((truncateSimplex 2 vl).toFinset : Set V3)) (((truncateSimplex 1
      vl).toFinset : Set V3))
      (BARV_AFFINE_INDEPENDENT V _ 2 hp (TRUNCATE_SIMPLEX_BARV V 2 3 vl hbvl (by omega)))
      (by rw [hvl1eq, hvl2eq]; intro z hz; simp at hz ⊢; tauto)
      (by rw [hvl1eq]; exact Set.ne_empty_iff_nonempty.mpr ⟨![u0, u1, u2] i, by simp⟩)
    rw [hvl1eq] at hle
    exact lt_of_le_of_lt hle hhlvl2
  have hω1vl : omegaListN V vl 1 = midpoint ℝ (![u0, u1, u2] i) (![u0, u1, u2] j) := by
    have hb1 : barV V 1 [![u0, u1, u2] i, ![u0, u1, u2] j] := by
      have := TRUNCATE_SIMPLEX_BARV V 1 3 vl hbvl (by omega)
      rwa [hvl_eq, (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2] at this
    rw [hvl_eq, OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V _ 1 hp hb1 hhlpair,
      show ([![u0, u1, u2] i, ![u0, u1, u2] j].toFinset : Set V3) =
        {![u0, u1, u2] i, ![u0, u1, u2] j} by simp, CIRCUMCENTER_2]
  have hω2vl : omegaListN V vl 2 = circumcenter ({u0, u1, u2} : Set V3) := by
    rw [hω2, OMEGA_LIST_TRUNCATE_2, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hlt2, hset3]
  have hhdvl : hdV vl = ![u0, u1, u2] i := by rw [hvl_eq]; rfl
  have hrog := ROGERS_EXPLICIT V vl hs hp hbvl
  have hx1rog : x1 ∈ rogers V vl := by
    rw [hrog]
    refine convexHull_mono (fun z hz => ?_) hx1mem
    rcases hz with rfl | rfl | rfl <;> simp [hhdvl, hω1vl, hω2vl]
  have hmrog : mxi V L ∈ rogers V vl := by
    obtain ⟨s, hseg, -, hms⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl h1 h2
    rw [hrog]
    have hseg' : mxi V L ∈ segment ℝ (omegaListN V vl 2) (omegaListN V vl 3) := by
      rwa [← hms, hω2, hω3]
    exact segment_subset_convexHull (by simp) (by simp) hseg'
  have hxrog : x ∈ rogers V vl := by
    rw [hxdec, rogers]
    exact (convex_convexHull ℝ _) hx1rog hmrog ht1 ht2 hsum
  exact Set.mem_sUnion.mpr ⟨rogers V vl, Set.mem_image_of_mem _ ⟨hperm, hfix⟩, hxrog⟩

private theorem p14_k4_branch {V : Set V3} {u0 u1 u2 u3 x : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hhl : hl [u0, u1, u2, u3] < Real.sqrt 2)
    (hx : x ∈ mcell4 V [u0, u1, u2, u3]) :
    x ∈ ⋃₀ ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p [u0, u1, u2, u3])) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 3) ∧ ∀ n : ℕ, 4 ≤ n → p n = n}) := by
  set L := [u0, u1, u2, u3]
  set v : Fin 4 → V3 := ![u0, u1, u2, u3]
  rw [mcell4, ite_eq_left hhl] at hx
  have hinj4 : Function.Injective v := p14_barV3_inj hp hb
  have hset4 : (L.toFinset : Set V3) = Set.range v := by
    rw [show (L.toFinset : Set V3) = ({u0, u1, u2, u3} : Set V3) by simp [L], p14_range_four]
  have hx' : x ∈ convexHull ℝ (Set.range v) := hset4 ▸ hx
  let cc4 : V3 := circumcenter (Set.range v)
  have hcc4mem : cc4 ∈ convexHull ℝ (Set.range v) := by
    have := XNHPWAB2 V L 3 hp hb hhl
    rwa [XNHPWAB1 V L 3 hp hb hhl, hset4] at this
  have hgd : ∀ t : Fin 4, [u0, u1, u2, u3].getD (t : ℕ) default = v t := fun t => by fin_cases t <;>
    simp [v]
  have mkPermList : ∀ (a b c d : Fin 4) (hbij : Function.Bijective ![a, b, c, d]),
      ∃ p : Equiv.Perm ℕ, permutes p (Set.Icc 0 3) ∧ (∀ n, 4 ≤ n → p n = n) ∧
        leftActionList p L = [v a, v b, v c, v d] := fun a b c d hbij => by
    let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective ![a, b, c, d] hbij).symm
    let p := p14_natPerm σ
    have hp0 : p.symm 0 = (a : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 0
    have hp1 : p.symm 1 = (b : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 1
    have hp2 : p.symm 2 = (c : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 2
    have hp3 : p.symm 3 = (d : ℕ) := by
      simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 3
    refine ⟨p, fun m => by simpa [Set.Icc, Nat.lt_succ_iff] using p14_natPerm_permutes σ m,
      fun _ hn => p14_natPerm_ge σ hn, ?_⟩
    rw [p14_leftActionList_four_explicit, hp0, hp1, hp2, hp3]; simp only [hgd]
  let cf : Fin 4 → V3 := fun l => circumcenter (Set.range fun s : Fin 3 => v (l.succAbove s))
  have hcf : ∀ l : Fin 4, cf l ∈ convexHull ℝ (v '' {i | i ≠ l}) := fun l => by
    have hτ : Function.Bijective ![l.succAbove 0, l.succAbove 1, l.succAbove 2, l] := by
      fin_cases l <;> decide
    obtain ⟨pl, hperm_l, -, hvl_eq⟩ := mkPermList _ _ _ _ hτ
    have hbvl : barV V 3 (leftActionList pl L) := YIFVQDV_1 V L 3 pl hp hb hhl hperm_l
    have htr2 : truncateSimplex 2 (leftActionList pl L) =
        [v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2)] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2
    have hsetvl : ((leftActionList pl L).toFinset : Set V3) = (L.toFinset : Set V3) := by
      rw [hvl_eq, show ([v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2), v l].toFinset :
        Set V3) =
        {v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2), v l} by simp,
        p14_four_set (v := v) hτ, ← hset4]
    have hhl2 : hl (truncateSimplex 2 (leftActionList pl L)) < Real.sqrt 2 := by
      have hle := HL_DECREASE V (leftActionList pl L) 3 2 hp hbvl (by omega)
      rw [show hl (leftActionList pl L) = hl L by rw [hl, hl, hsetvl]] at hle
      exact lt_of_le_of_lt hle hhl
    have hbar2 := TRUNCATE_SIMPLEX_BARV V 2 3 _ hbvl (by omega)
    have homega := XNHPWAB2 V _ 2 hp hbar2 hhl2
    rw [XNHPWAB1 V _ 2 hp hbar2 hhl2, htr2] at homega
    have hfs : ([v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2)].toFinset : Set V3) =
        Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
      ext z
      refine ⟨fun hz => ?_, fun ⟨s, hs⟩ => by subst hs; fin_cases s <;> simp⟩
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hfr : v '' {t | t ≠ l} = Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
      change _ = Set.range (v ∘ l.succAbove); rw [Set.range_comp, Fin.range_succAbove]; rfl
    rw [hfs] at homega; rw [hfr]; exact homega
  obtain ⟨i, j, l, hij, hil, hjl, hxmem⟩ := p14_affine_tetra_cover cf hinj4 hx' hcc4mem hcf
  obtain ⟨k, hki, hkj, hkl, hbij⟩ := p14_fin4_complete hij hil hjl
  obtain ⟨p, hperm, hfix, hvl_eq⟩ := mkPermList i j k l hbij
  set vl := leftActionList p L
  have hbvl : barV V 3 vl := YIFVQDV_1 V L 3 p hp hb hhl hperm
  have hltvl : hl vl < Real.sqrt 2 := by
    have hsetvl : (vl.toFinset : Set V3) = (L.toFinset : Set V3) := by
      rw [hvl_eq, show ([v i, v j, v k, v l].toFinset : Set V3) = {v i, v j, v k, v l} by simp,
        p14_four_set (v := v) hbij, ← hset4]
    rwa [hl, hsetvl]
  have hω1vl : omegaListN V vl 1 = midpoint ℝ (v i) (v j) := by
    rw [OMEGA_LIST_1_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq, CIRCUMCENTER_2]
  have hω2vl : omegaListN V vl 2 = cf l := by
    rw [OMEGA_LIST_2_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq]
    exact congrArg circumcenter (p14_face_set3 hij hki.symm hil hkj.symm hjl hkl)
  have hω3vl : omegaListN V vl 3 = cc4 := by
    rw [OMEGA_LIST_3_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq]
    exact congrArg circumcenter (p14_four_set (v := v) hbij)
  have hxrog : x ∈ rogers V vl := by
    rw [ROGERS_EXPLICIT V vl hs hp hbvl, show hdV vl = v i by rw [hvl_eq]; rfl, hω1vl, hω2vl, hω3vl]
    exact hxmem
  exact Set.mem_sUnion.mpr ⟨rogers V vl, Set.mem_image_of_mem _ ⟨hperm, hfix⟩, hxrog⟩

/-- HOL `QZKSYKG2` (QZKSYKG.hl:255-262): `mcell k V ul` is covered by the union
of the Rogers simplices of all left-action permutations of `ul` of `0..k-1`. -/
theorem QZKSYKG2 {V : Set V3} {ul : List V3} {k : ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) :
    mcell k V ul ⊆
      ⋃₀ ((fun p => rogers V (leftActionList p ul)) ''
        {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (k - 1)) ∧
          ∀ n : ℕ, k ≤ n → p n = n}) := by
  intro x hx
  have idMem : ∀ m : ℕ, x ∈ rogers V ul →
      x ∈ ⋃₀ ((fun p => rogers V (leftActionList p ul)) ''
        {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (m - 1)) ∧ ∀ n : ℕ, m ≤ n → p n = n}) :=
    fun m hxr => Set.mem_sUnion.mpr ⟨rogers V (leftActionList (Equiv.refl ℕ) ul),
      Set.mem_image_of_mem _ ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩, by rwa [p14_leftActionList_refl]⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [(MCELL_EXPLICIT 0 V ul).1, mcell0] at hx
    exact idMem 0 hx.1
  · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hx
    split at hx
    · exact idMem 1 hx.1.1
    · exact absurd hx (Set.notMem_empty x)
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 2 V _).2.2.1] at hx
    have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra hc; rw [mcell2, ite_eq_right hc] at hx; exact hx
    rcases mcell2_subset_rogers_pair hsat hpack hbar hcond rfl rfl rfl rfl hx with hleft | hright
    · exact idMem 2 hleft
    · refine Set.mem_sUnion.mpr ⟨rogers V (leftActionList (Equiv.swap 0 1) [u0, u1, u2, u3]),
        Set.mem_image_of_mem _ ⟨fun m => by
          rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
          · simp [Equiv.swap_apply_left]
          · simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)],
          fun n hn => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩, ?_⟩
      rwa [p14_leftActionList_swap01 u0 u1 u2 u3 (Equiv.swap 0 1) (by simp) (by simp)
        (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 3 V _).2.2.2.1] at hx
    have hcond : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra hc; rw [mcell3, ite_eq_right hc] at hx; exact hx
    exact p14_k3_branch hsat hpack hbar hcond.1 hcond.2 hx
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl] at hx
    have hhl : hl [u0, u1, u2, u3] < Real.sqrt 2 := by
      by_contra hc; rw [mcell4, ite_eq_right hc] at hx; exact hx
    exact p14_k4_branch hsat hpack hbar hhl hx

end Kepler.Text
end
