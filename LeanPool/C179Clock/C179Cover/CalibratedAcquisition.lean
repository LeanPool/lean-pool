/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.OrbitDiam
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix E: Calibrated Acquisition. -/

@[expose] public section
noncomputable section

namespace C179Cover.CalibratedAcquisition
open A62U5.Deck Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups

/-- The finite generating alphabet is exactly the elements which move
the original second lift by at most 2D. -/
def alphabet (Γ : Subgroup PGL(2, ℝ)) (v : ℍ) (D : ℝ) : Set Γ :=
  {g | dist v (g • v) ≤ 2*D}

/-- The group elements representable by words of length at most the given depth in the
alphabet. -/
def wordBall {G : Type*} [Group G] (S : Set G) (N : ℕ) : Set G :=
  {g | ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.length ≤ N ∧ w.prod = g}

private theorem finite_displacement (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (v : ℍ) (R : ℝ) :
    {g : Γ | dist v (g • v) ≤ R}.Finite := by
  apply (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := v))
    (isCompact_closedBall v R)).subset
  intro g hg
  exact ⟨g • v,⟨v,by simp,rfl⟩,by simpa [dist_comm] using hg⟩

private theorem positive_displacement_slack (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (v : ℍ) (D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Γ, dist v (g • v) ≤ 2*D+δ → g ∈ alphabet Γ v D := by
  let B := {g : Γ | 2*D < dist v (g • v) ∧ dist v (g • v) ≤ 2*D+1}
  have hB : B.Finite := (finite_displacement Γ v (2*D+1)).subset (fun _ h => h.2)
  by_cases hN : B.Nonempty
  · obtain ⟨g,hg,hMin⟩ := Set.exists_min_image B (fun i : Γ => dist v (i • v)) hB hN
    have hg' : 2*D < dist v (g • v) := hg.1
    let δ := min 1 ((dist v (g • v) - 2*D)/2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos (sub_pos.mpr hg'))
    refine ⟨δ,hδ,?_⟩
    intro k hk
    change dist v (k • v) ≤ 2*D
    by_contra h
    have h₀ : δ ≤ 1 := min_le_left _ _
    have h₁ : δ ≤ (dist v (g • v) - 2*D)/2 := min_le_right _ _
    have hK : k ∈ B := ⟨lt_of_not_ge h,by linarith⟩
    have hGK : dist v (g • v) ≤ dist v (k • v) := hMin k hK
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro g hg
    change dist v (g • v) ≤ 2*D
    by_contra h
    exact hN ⟨g,lt_of_not_ge h,hg⟩

private theorem alphabet_symmetric (Γ : Subgroup PGL(2, ℝ)) (v : ℍ) (D : ℝ)
    (g : Γ) (hg : g ∈ alphabet Γ v D) : g⁻¹ ∈ alphabet Γ v D := by
  change dist v (g⁻¹ • v) ≤ 2*D
  rw [← subgroup_dist Γ g v (g⁻¹ • v),smul_inv_smul,dist_comm]
  exact hg

/-- Actual quotient diameter gives a finite symmetric alphabet,
generating the entire original group, at the exact displacement 2D. -/
theorem actual_short_alphabet (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D) (v : ℍ) :
    (alphabet Γ v D).Finite ∧ (∀ g ∈ alphabet Γ v D, g⁻¹ ∈ alphabet Γ v D) ∧
      Subgroup.closure (alphabet Γ v D) = ⊤ := by
  obtain ⟨δ,hδ,hSharp⟩ := positive_displacement_slack Γ v D
  let r := D+δ/2
  have hr : 0 < r := by dsimp only [r]; linarith
  let K := Subgroup.closure (alphabet Γ v D)
  let U : Set ℍ := ⋃ g : K, ball (g.val • v) r
  let V : Set ℍ := ⋃ g : {g : Γ // g ∉ K}, ball (g.val • v) r
  have hU : IsOpen U := isOpen_iUnion (fun _ => isOpen_ball)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_ball)
  have hCover (x : ℍ) : x ∈ U ∪ V := by
    obtain ⟨g,hx⟩ := orbit_net Γ hD x v
    have hg : x ∈ ball (g • v) r := hx.trans_lt (by dsimp only [r]; linarith)
    by_cases hK : g ∈ K
    · exact Or.inl (mem_iUnion.mpr ⟨⟨g,hK⟩,hg⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨g,hK⟩,hg⟩)
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    obtain ⟨a,ha⟩ := mem_iUnion.mp hxU
    obtain ⟨b,hb⟩ := mem_iUnion.mp hxV
    have ha' : dist x (a.val • v) < r := ha
    have hb' : dist x (b.val • v) < r := hb
    have hDist : dist (a.val • v) (b.val • v) ≤ 2*D+δ := by
      have hh := dist_triangle (a.val • v) x (b.val • v)
      rw [dist_comm (a.val • v) x] at hh
      dsimp only [r] at ha' hb'
      linarith
    have hIso : dist (a.val • v) (b.val • v) = dist v ((a.val⁻¹*b.val) • v) := by
      have hh := subgroup_dist Γ a.val v ((a.val⁻¹*b.val) • v)
      rwa [smul_smul,mul_inv_cancel_left] at hh
    have hAB : a.val⁻¹*b.val ∈ K := Subgroup.subset_closure (hSharp _ (hIso ▸ hDist))
    have hBK : b.val ∈ K := by
      simpa only [mul_inv_cancel_left] using K.mul_mem a.property hAB
    exact b.property hBK
  have hCompl : V = Uᶜ := by
    ext x
    constructor
    · exact fun hx hy => (Set.disjoint_left.mp hUV) hy hx
    · intro hx
      exact (hCover x).resolve_left hx
  have hClosed : IsClosed U := by
    simpa only [hCompl,compl_compl] using hV.isClosed_compl
  have hvU : v ∈ U := by
    refine mem_iUnion.mpr ⟨⟨1,K.one_mem⟩,?_⟩
    change v ∈ ball ((1:Γ) • v) r
    simpa only [one_smul] using (Metric.mem_ball_self (x := v) hr)
  have hFull : U = univ := IsClopen.eq_univ ⟨hClosed,hU⟩ ⟨v,hvU⟩
  refine ⟨finite_displacement Γ v (2*D),alphabet_symmetric Γ v D,?_⟩
  change K = ⊤
  apply top_unique
  intro g _
  by_contra hg
  have hVg : g • v ∈ V := mem_iUnion.mpr ⟨⟨g,hg⟩,Metric.mem_ball_self hr⟩
  have hUg : g • v ∈ U := hFull.symm ▸ mem_univ _
  exact (Set.disjoint_left.mp hUV) hUg hVg

private theorem displacement_prod (Γ : Subgroup PGL(2, ℝ)) (v : ℍ) (D : ℝ)
    (w : List Γ) (h : ∀ s ∈ w, s ∈ alphabet Γ v D) :
    dist v (w.prod • v) ≤ (w.length:ℝ)*(2*D) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : dist v (a • v) ≤ 2*D := h a (by simp)
    have hw : ∀ s ∈ w, s ∈ alphabet Γ v D := fun s hs => h s (List.mem_cons_of_mem a hs)
    calc
      dist v ((a::w).prod • v) = dist v (a • (w.prod • v)) := by rw [List.prod_cons,mul_smul]
      _ ≤ dist v (a • v) + dist (a • v) (a • (w.prod • v)) := dist_triangle _ _ _
      _ = dist v (a • v) + dist v (w.prod • v) := by rw [subgroup_dist Γ a]
      _ ≤ 2*D + (w.length:ℝ)*(2*D) := add_le_add ha (ih hw)
      _ = ((a::w).length:ℝ)*(2*D) := by rw [List.length_cons,Nat.cast_succ]; ring

private theorem depth85_displacement (Γ : Subgroup PGL(2, ℝ)) (v : ℍ)
    {D : ℝ} (hD : 0 ≤ D) {g : Γ} (hg : g ∈ wordBall (alphabet Γ v D) 85) :
    dist v (g • v) ≤ 170*D := by
  obtain ⟨w,hw,hLength,rfl⟩ := hg
  have hw' : (w.length:ℝ) ≤ 85 := by exact_mod_cast hLength
  exact (displacement_prod Γ v D w hw).trans
    (calc (w.length:ℝ)*(2*D) ≤ 85*(2*D) := mul_le_mul_of_nonneg_right hw' (by linarith)
          _ = 170*D := by ring)

/-- The genuine calibrated depth-85 patch, for either orientation of
the guest. One choice of second-port lift is used for both gates. -/
theorem actual_calibrated_depth85_acquisition (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] {D : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D)
    (u v : ℍ) :
    ∃ s : Γ,
      let v₀ := s • v
      let S := alphabet Γ v₀ D
      S.Finite ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure S = ⊤ ∧
      (∀ g ∈ wordBall S 85, dist u (g • v₀) ∈ Icc 0 (171*D)) ∧
      ∀ a : ℝ, 0 ≤ a → ∃ t : Γ,
        ∀ g ∈ wordBall S 85, dist u (g • (t • v₀)) ∈ Icc a (a+344*D) := by
  obtain ⟨s,hs⟩ := orbit_net Γ hD u v
  let v₀ := s • v
  let S := alphabet Γ v₀ D
  obtain ⟨hFinite,hSym,hGen⟩ := actual_short_alphabet Γ hD h0 v₀
  have hPrefix (g : Γ) (hg : g ∈ wordBall S 85) : dist u (g • v₀) ≤ 171*D := by
    have h := depth85_displacement Γ v₀ h0 hg
    have hTri := dist_triangle u v₀ (g • v₀)
    have hClose : dist u v₀ ≤ D := hs
    linarith
  refine ⟨s,hFinite,hSym,hGen,fun g hg => ⟨dist_nonneg,hPrefix g hg⟩,?_⟩
  intro a ha
  obtain ⟨p,hp⟩ := radial_point v₀ (a+172*D) (by linarith)
  obtain ⟨t,ht⟩ := orbit_net Γ hD p v₀
  refine ⟨t,?_⟩
  intro g hg
  have hP := hPrefix g hg
  have h₁ := dist_triangle v₀ p (t • v₀)
  have h₂ := dist_triangle v₀ (t • v₀) p
  rw [dist_comm (t • v₀) p] at h₂
  have hUpper := dist_triangle u (g • v₀) (g • (t • v₀))
  rw [subgroup_dist Γ g] at hUpper
  have hLower := dist_triangle (g • v₀) u (g • (t • v₀))
  rw [subgroup_dist Γ g,dist_comm (g • v₀) u] at hLower
  exact ⟨by linarith,by linarith⟩

/-- The translated patch length is literally in the original guest
arrival set; neither lift change alters a quotient observation. -/
theorem rebased_word_is_original_arrival (Γ : Subgroup PGL(2, ℝ))
    (u v : ℍ) (s t g : Γ) :
    ∃ k : Γ, dist u (g • (t • (s • v))) = dist u (k • v) :=
  ⟨g*t*s,by simp only [mul_smul]⟩

end C179Cover.CalibratedAcquisition
