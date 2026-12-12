/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Sequences

/-!
# A bounded embedding with a point at infinity

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace TopologyByExample.NormInfinity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Height above the added point at infinity. -/
def height (x : E) : ℝ := (1 + ‖x‖)⁻¹

/-- The normalized graph embedding. -/
def embed (x : E) : E × ℝ := (height x ^ 2 • x, height x)

/-- Recover an original point from a graph point of nonzero height. -/
def recover (z : E × ℝ) : E := (z.2 ^ 2)⁻¹ • z.1

omit [NormedSpace ℝ E] in
/-- Heights are strictly positive. -/
theorem height_pos (x : E) : 0 < height x := by
  unfold height
  positivity

omit [NormedSpace ℝ E] in
/-- Heights do not exceed one. -/
theorem height_le_one (x : E) : height x ≤ 1 := by
  unfold height
  exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])

omit [NormedSpace ℝ E] in
/-- The height varies continuously. -/
theorem continuous_height : Continuous (height : E → ℝ) := by
  apply Continuous.inv₀ (continuous_const.add continuous_norm)
  intro x
  change 1 + ‖x‖ ≠ 0
  positivity

/-- The graph embedding is continuous. -/
theorem continuous_embed : Continuous (embed : E → E × ℝ) :=
  ((continuous_height.pow 2).smul continuous_id).prodMk continuous_height

/-- The inverse formula recovers every embedded point. -/
theorem recover_embed (x : E) : recover (embed x) = x := by
  simp [recover, embed, smul_smul, ne_of_gt (height_pos x)]

/-- The graph embedding is injective. -/
theorem embed_injective : Function.Injective (embed : E → E × ℝ) :=
  Function.LeftInverse.injective recover_embed

/-- The added zero point is not in the image. -/
theorem embed_ne_zero (x : E) : embed x ≠ 0 := by
  intro h
  have hh := congrArg Prod.snd h
  exact (ne_of_gt (height_pos x)) hh

/-- The first-coordinate norm is determined by the height. -/
theorem norm_embed_fst (x : E) : ‖(embed x).1‖ = height x - height x ^ 2 := by
  rw [embed, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hn : 1 + ‖x‖ ≠ 0 := by positivity
  unfold height
  field_simp
  ring

/-- Distance from the added point is exactly the height. -/
theorem norm_embed (x : E) : ‖embed x‖ = height x := by
  rw [Prod.norm_def, norm_embed_fst]
  change max (height x - height x ^ 2) ‖height x‖ = height x
  rw [Real.norm_of_nonneg (height_pos x).le]
  exact max_eq_right (by nlinarith [sq_nonneg (height x)])

/-- The inverse formula is continuous away from height zero. -/
theorem continuousAt_recover {z : E × ℝ} (hz : z.2 ≠ 0) : ContinuousAt recover z :=
  ((continuous_snd.pow 2).continuousAt.inv₀ (pow_ne_zero _ hz)).smul continuous_fst.continuousAt

/-- A nonzero-height point on the graph's norm surface is recovered by the inverse. -/
theorem embed_recover {z : E × ℝ} (hz : z.2 ≠ 0)
    (hs : ‖z.1‖ = z.2 - z.2 ^ 2) : embed (recover z) = z := by
  have ht : 0 < z.2 := by
    have hn := norm_nonneg z.1
    have hsq := sq_nonneg z.2
    rcases lt_trichotomy z.2 0 with h | h | h
    · nlinarith
    · exact (hz h).elim
    · exact h
  have hn : ‖recover z‖ = (z.2 ^ 2)⁻¹ * (z.2 - z.2 ^ 2) := by
    rw [recover, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), hs]
  have hh : height (recover z) = z.2 := by
    rw [height, hn]
    field_simp
    ring
  apply Prod.ext
  · change height (recover z) ^ 2 • ((z.2 ^ 2)⁻¹ • z.1) = z.1
    rw [hh, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hz), one_smul]
  · exact hh

/-- The embedded set together with its point at infinity. -/
def extension (s : Set E) : Set (E × ℝ) := insert 0 (embed '' s)

/-- Every point of the extension satisfies the same norm equation. -/
theorem norm_eq_of_mem_extension {s : Set E} {z : E × ℝ} (hz : z ∈ extension s) :
    ‖z.1‖ = z.2 - z.2 ^ 2 := by
  rcases hz with rfl | ⟨x, _, rfl⟩
  · simp
  · exact norm_embed_fst x

/-- Adjoining infinity to the normalized image of a closed set gives a closed set. -/
theorem isClosed_extension {s : Set E} (hs : IsClosed s) : IsClosed (extension s) := by
  apply IsSeqClosed.isClosed
  intro f z hf hz
  have hsurface : IsClosed {w : E × ℝ | ‖w.1‖ = w.2 - w.2 ^ 2} :=
    isClosed_eq (continuous_norm.comp continuous_fst) (continuous_snd.sub (continuous_snd.pow 2))
  have he : ‖z.1‖ = z.2 - z.2 ^ 2 :=
    hsurface.mem_of_tendsto hz (Eventually.of_forall fun n ↦ norm_eq_of_mem_extension (hf n))
  by_cases ht : z.2 = 0
  · have hu : z.1 = 0 := norm_eq_zero.mp (by simpa [ht] using he)
    have hz0 : z = 0 := Prod.ext hu ht
    exact Or.inl hz0
  · have hne : ∀ᶠ n in atTop, (f n).2 ≠ 0 :=
      ((continuous_snd.tendsto z).comp hz).eventually (isOpen_ne.mem_nhds ht)
    have hmem : ∀ᶠ n in atTop, recover (f n) ∈ s := by
      filter_upwards [hne] with n hn
      rcases hf n with hzero | ⟨x, hx, heq⟩
      · exact (hn (by simp [hzero])).elim
      · rw [← heq, recover_embed]
        exact hx
    have hr : recover z ∈ s := hs.mem_of_tendsto ((continuousAt_recover ht).tendsto.comp hz) hmem
    exact Or.inr ⟨recover z, hr, embed_recover ht he⟩

end TopologyByExample.NormInfinity
