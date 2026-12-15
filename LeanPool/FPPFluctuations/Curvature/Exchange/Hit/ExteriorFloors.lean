/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.AttachMark
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.CentralExterior
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkLayer
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowTime
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.OrdinaryAttachments
import Mathlib.Tactic.Linarith

/-! The two original-sample exterior floors for each possible layer copy of a mark. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_pos_length_of_cut_lt {L : ℕ} (hL : 0 < L)
    {i j y w : ℤ} (hij : i < j) (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    0 < p.length := by
  refine Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne ?_)
  intro h
  have he := congrArg Prod.fst h
  change i * (L : ℤ) = j * L at he
  exact (mul_lt_mul_of_pos_right hij (by exact_mod_cast hL : 0 < (L : ℤ))).ne he

/-- At each bounded mark, attach to the approaching witness in the original sample and apply
the original level minimum or the original option floor, according to the part retained.
The floors include the price and the normalization by the witness's central continuation. -/
theorem hit_original_exterior_floors (μ : PtNorm 1) (t r B : ℝ) {L d : ℕ} (hL : 0 < L)
    (pr : LayerProblem) (o : Site) (z : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (s : ℕ) (hr : 0 < r) (hs : r = 2 * s * L) (hLr : (L : ℝ) / r ≤ 1 / 2)
    (hleft : 8 * r ≤ (o.1 : ℝ) * L) (hright : (o.1 : ℝ) * L + 8 * r ≤ (pr.m : ℝ) * L)
    (hB : 3 ≤ B) (hW : 1 ≤ scaleW μ r t) (hd : (d : ℝ) ≤ scaleW μ r t)
    {κ : OptionKind} (hκ : κ.IsAdmissible (siteCell d o.2))
    (W : OptionWalk L d pr.m o.1 κ) (hy : W.y₀ ∈ pr.grp J) (hπ : (π J).y₀ ∈ pr.grp J)
    (hoi : 0 < o.1) (him : o.1 + 1 < pr.m)
    (hbot : levelMin μ t L pr J (primaryField z) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField z) ≠ ⊤)
    {R P E δ A K ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hfloor : OptionFloor μ t L d pr o ρ z)
    (hends : LayerEndsAt μ t L R P E (primaryField z))
    (hendsOpt : LayerEndsAt μ t L R P E (κ.field L t d o.1 (primaryField z) (auxField z)))
    (hcut : ∀ a b y w : ℤ,
      (|scaledU (siteVertex L d o) r (cutSite L a y)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L a y)| ≤ B) →
      (|scaledU (siteVertex L d o) r (cutSite L b w)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L b w)| ≤ B) →
      1 / B ≤ ((b - a) * L : ℝ) / r →
      ∃ T : ℝ, cutReduced μ t L (primaryField z) a b y w = (T : EReal) ∧ |T| ≤ A)
    (hYwit : ∀ c : ℤ, |((c - o.1 : ℤ) : ℝ) * L| ≤ 3 * r →
      |witY μ t L d pr o r π J c| ≤ B)
    (hX : witX μ t L pr o z π J (scaledCut L r o (-3)) ≤ K)
    (hZ : witZ μ t L pr o z π J (scaledCut L r o 3) ≤ K)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v) :
    let ω := primaryField z
    let φ := κ.field L t d o.1 ω (auxField z)
    let M := (levelMin μ t L pr J ω).toReal
    let c₀ := witC0 μ t L pr o z π
    let E₀ := A + P + δ + K + ρ
    let square := fun x : Vertex 1 => |(x.1 : ℝ)| ≤ R ∧ |(x.2 0 : ℝ)| ≤ R ∧
      |scaledU (siteVertex L d o) r x| ≤ 2 ∧ |scaledY μ t (siteVertex L d o) r x| + 2 ≤ B
    (∀ n, n ≤ W.pre.length → square (W.pre.getVert n) →
      -E₀ ≤ optPrefix μ t L d pr J ω W n - M + c₀ ∧
      -E₀ ≤ kernelCost μ t ω (W.pre.drop n) + kernelCost μ t φ W.mid + kernelCost μ t ω W.post -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀) ∧
    (∀ n, square (W.mid.getVert n) →
      -E₀ ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) + kernelCost μ t ω W.pre +
      kernelCost μ t φ (W.mid.take n) - M + c₀ ∧
      -E₀ ≤ kernelCost μ t φ (W.mid.drop n) + kernelCost μ t ω W.post -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀) ∧
    (∀ n, n ≤ W.post.length → square (W.post.getVert n) →
      -E₀ ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) + kernelCost μ t ω W.pre +
      kernelCost μ t φ W.mid +
        kernelCost μ t ω (W.post.take n) - M + c₀ ∧
      -E₀ ≤ optSuffix μ t L d pr ω W n - c₀) := by
  intro ω φ M c₀ E₀ square
  let G := A + P + δ + K
  have hmargin : -E₀ ≤ -G := by dsimp [E₀, G]; linarith only [hρ]
  have hi : o.1 < pr.m := by omega
  have hwpre := hit_pos_length_of_cut_lt hL (i := 0) (j := o.1) (by exact_mod_cast hoi) W.pre
  have hwpost := hit_pos_length_of_cut_lt hL (i := (o.1 : ℤ) + 1) (j := pr.m)
    (by exact_mod_cast him) W.post
  have attach (ψ : Config 1) (hψ : LayerEndsAt μ t L R P E ψ)
      (i : ℤ) (x : Vertex 1) (hb : square x)
      (hl : i * L ≤ x.1) (hu : x.1 ≤ (i + 1) * L) (left right : Bool) :=
    hit_attach_marked_layer μ t r B hL pr o z π J s hr hs hLr hleft hright hB hW hd
      ψ hψ i x hb.1 hb.2.1 hl hu hb.2.2.1 hb.2.2.2 left right hδ hcut hYwit hX hZ htangent
  have join (i : ℤ) (h₀ : 0 ≤ i) (h₁ : i + 1 ≤ pr.m)
      (x : Vertex 1) (hb : square x) (hl : i * L ≤ x.1) (hu : x.1 ≤ (i + 1) * L) :
      (∃ p : (latticeGraph 1).Walk (cutSite L 0 (π J).y₀) x, IsLayeredWalk L 0 (i + 1) p ∧
        pr.price J (π J).y₀ + (pr.q - deriv (slopeCost μ) t) * (π J).y₀ +
          kernelCost μ t ω p ≤ M - c₀ + G) ∧
      (∃ q : (latticeGraph 1).Walk x (cutSite L pr.m (π J).y₁), IsLayeredWalk L i pr.m q ∧
        kernelCost μ t ω q - (pr.q - deriv (slopeCost μ) t) * (π J).y₁ ≤ G + c₀) := by
    obtain ⟨⟨p, q, hp, hq, hc⟩, ⟨p', q', hp', hq', hc'⟩⟩ := attach ω hends i x hb hl hu false false
    obtain ⟨l, hl, hcl⟩ := hit_join_left_attachment μ t L d ω i h₀ (π J).y₀ _ x p q hp hq
    obtain ⟨r, hr, hcr⟩ := hit_join_right_attachment μ t L d pr.m ω i h₁ (π J).y₁ _ x p' q' hp' hq'
    change _ ≤ M - c₀ + (A + P + δ + K) at hc
    change _ ≤ P + A + δ + K + c₀ at hc'
    exact ⟨⟨l, hl, by rw [hcl]; dsimp [G]; linarith only [hc]⟩,
      ⟨r, hr, by rw [hcr]; dsimp [G]; linarith only [hc']⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hb
    obtain ⟨i, h₀, h₁, hlo, hhi, htake, hdrop⟩ :=
      hit_layer_at_walk_index hL W.pre W.pre_layered hwpre n hn
    obtain ⟨⟨l, hl, hcl⟩, ⟨q, hq, hcq⟩⟩ := join i h₀ (by omega) _ hb hlo hhi
    refine ⟨hmargin.trans (hit_floor_of_ordinary_prefix_attachment μ t hL pr J ω hbot htop
      h₀ (by omega) hy (W.pre.take n) q htake hq G c₀ hcq), ?_⟩
    exact hit_pre_suffix_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ W n (π J).y₀ i
      hπ h₀ h₁ l hl hdrop G c₀ hcl
  · intro n hb
    have hm := hit_pos_length_of_cut_lt hL (i := o.1) (j := (o.1 : ℤ) + 1) (by omega) W.mid
    obtain ⟨hlo, hhi⟩ :=
      hit_layered_col_bounds hL W.mid W.mid_layered hm (Walk.getVert_mem_support _ _)
    obtain ⟨⟨l, p, hl, hp, hcl⟩, ⟨q, r, hq, hr, hcr⟩⟩ :=
      attach φ hendsOpt o.1 _ hb hlo hhi κ.dispCut κ.dispNext
    have hcRight : kernelCost μ t φ q + kernelCost μ t ω r -
        (pr.q - deriv (slopeCost μ) t) * (π J).y₁ ≤ G + c₀ := by
      change _ ≤ P + A + δ + K + c₀ at hcr
      dsimp [G]
      linarith only [hcr]
    constructor
    · exact hit_central_prefix_floor μ t L d pr o ρ z hfloor
        J hbot htop hi hκ W hy n _ (π J).y₁ q hq r hr G c₀ hcRight
    · exact hit_central_suffix_floor μ t L d pr o ρ z hfloor J hbot htop hi hκ W n (π J).y₀ _
        hπ l hl p hp G c₀ hcl
  · intro n hn hb
    obtain ⟨i, h₀, h₁, hlo, hhi, htake, hdrop⟩ :=
      hit_layer_at_walk_index hL W.post W.post_layered hwpost n hn
    obtain ⟨⟨l, hl, hcl⟩, ⟨q, hq, hcq⟩⟩ := join i (by omega) h₁ _ hb hlo hhi
    constructor
    · exact hit_post_prefix_floor μ t L d pr o ρ z hfloor
        J hbot htop hi hκ W hy n (π J).y₁ i h₀ h₁ htake q hq G c₀ hcq
    · exact hmargin.trans (hit_floor_of_ordinary_suffix_attachment μ t hL pr J ω hbot htop
        (by omega) h₁ hπ l (W.post.drop n) hl hdrop G c₀ hcl)

end FPPCurvature
