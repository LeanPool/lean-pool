/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbX
public import LeanPool.MandelbrotLocalConnectivity.StrE

/-! # Pullback estimates XIII

The map outside `K` and the hybrid conjugacy.

Proof: `notes-review/PullBack-proof.md`, 4.4. **`close_w`**: let `w = ψ₁ (f^{n-1} z)` be the
coordinate of `z ∈ SBar₁` near `K₁`, and `w'` that of `F z`, both near the filled Julia set `K₀`
of `f_{y₀}`. Then `|w' - w| ≤ C |w - q|` and `|w' - w| ≤ C |w' - q|` for all `q ∈ K₀`.
This is what is needed to glue `F` with the hybrid conjugacy along `K₁` (`cond_fix`). -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

namespace Act
variable {n : ℕ} {t t' : ℝ} {c y₀ y y' : ℂ} {K : Set ℂ} {Φ b : ℂ → ℂ} {ε : ℝ} {N : Set ℂ}
  {α : ℂ} {U' U : Set ℂ} {e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ}
  (A : Act n t t' c y₀ y y' K Φ b ε N α U' U e ψ₀ N₀ H)
include A

lemma subK : K ⊆ U' := fun _ hz => by rw [A.K_eq] at hz; exact hz 0

/-- `y'` is not critical -/
lemma d' : deriv (f c)^[n] y' ≠ 0 := fun h => by
  have h1 := QE.crit A.D.ql (Pseudo.f_iter_diff c n) (A.subK A.X.hy') h
  have h2 := A.D.val
  rw [← h1, A.X.A.map₃] at h2
  exact Dat.not_pair A.D.crit.crit (Or.inl (Or.inl h2.symm))

/-- a point near `K` is a point of the strip, at every small level -/
lemma exists_s {δ : ℝ} (hδ : 0 < δ) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ O, z ∉ K → ∃ s ∈ St δ, s ∈ St ε ∧ Φ s = z :=
  by
  obtain ⟨O, o1, o2, o3⟩ := A.X.Z.back (min δ ε) (lt_min hδ A.X.Z.pos)
  refine ⟨O, o1, o2, fun z hz hzK => ?_⟩
  obtain ⟨q1, q2, q3⟩ := o3 z ⟨hz, hzK⟩
  have h3 : log (b z) ∈ St (min δ ε) := by constructor <;> rw [log_re]; exacts [Real.log_pos q2, q3]
  exact
    ⟨_, St_mono (min_le_left _ _) h3, St_mono (min_le_right _ _) h3,
      A.X.Z.Φb _ ⟨q1, hzK⟩ _ (St_mono (min_le_right _ _) h3)
        (exp_log (norm_pos_iff.1 (one_pos.trans q2)))⟩

end Act

/-- **`F` and the hybrid conjugacies.** -/
theorem close_w {n : ℕ} {t t' : ℝ} {y₀ : ℂ} (hy₀ : y₀ ∈ M) {c₁ y₁ y₁' : ℂ} {K₁ : Set ℂ}
    {Φ₁ b₁ : ℂ → ℂ} {ε₁ : ℝ} {N₁ : Set ℂ} {α₁ : ℂ} {U₁' U₁ : Set ℂ} {e₁ : ℂ} {ψ₁ : ℂ → ℂ}
    {N₁₀ : Set ℂ} {H₁ : ℝ} {c₂ y₂ y₂' : ℂ} {K₂ : Set ℂ} {Φ₂ b₂ : ℂ → ℂ} {ε₂ : ℝ}
    {N₂ : Set ℂ} {α₂ : ℂ} {U₂' U₂ : Set ℂ} {e₂ : ℂ} {ψ₂ : ℂ → ℂ} {N₂₀ : Set ℂ} {H₂ : ℝ}
    (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
    (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂) {F F' : ℂ → ℂ}
    (T : Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F)
    (T' : Mt c₂ c₁ n y₂ y₁ t t' y₂' y₁' K₂ K₁ F')
    (hFF : ∀ z ∈ closure (Sec (Rb c₁) y₁ t t'), z ∉ K₁ → F' (F z) = z) {M M' : ℂ → ℂ}
    {S : ℝ} (hS : 0 < S) (hM : BersR.WQ M S) (hM' : BersR.WQ M' S) (hMc : Continuous M)
    (hMc' : Continuous M') (hMF : EqOn F M (Lc c₁ n y₁' t t'))
    (hMF' : EqOn F' M' (Lc c₂ n y₂' t t'))
    (hMr : ∀ u, 0 < u → M (Rb c₁ (t + (t' - t) / 2 ^ n) u) = Rb c₂ (t + (t' - t) / 2 ^ n) u)
    (hMr' :
      ∀ u, 0 < u → M' (Rb c₂ (t + (t' - t) / 2 ^ n) u) = Rb c₁ (t + (t' - t) / 2 ^ n) u) :
    ∃ C > 0,
      ∃ O,
        IsOpen O ∧
          K₁ ⊆ O ∧
            ∀ z ∈ O,
              z ∈ closure (Sec (Rb c₁) y₁ t t') →
                z ∉ K₁ →
                  z ∈ N₁ ∧
                    F z ∈ N₂ ∧
                      ∀ q,
                        Gr y₀ q = 0 →
                          ‖ψ₂ ((f c₂)^[n - 1] (F z)) - ψ₁ ((f c₁)^[n - 1] z)‖ ≤
                              C * ‖ψ₁ ((f c₁)^[n - 1] z) - q‖ ∧
                            ‖ψ₂ ((f c₂)^[n - 1] (F z)) - ψ₁ ((f c₁)^[n - 1] z)‖ ≤
                              C * ‖ψ₂ ((f c₂)^[n - 1] (F z)) - q‖ :=
  by
  have X₁ := A₁.X; have X₂ := A₂.X
  have hε₁ := X₁.Z.pos; have hε₂ := X₂.Z.pos
  obtain ⟨k₁, δ₁, B₁, J₁⟩ := X₁.exists_idx
  obtain ⟨k₂, δ₂, B₂, J₂⟩ := X₂.exists_idx
  obtain ⟨C, hC, d, hd, h1⟩ :=
    close X₁ X₂ T J₁ J₂ A₁.D.rep A₂.D.rep A₁.d' A₂.d' hS hM hMc hMF hMr
  obtain ⟨C', hC', d', hd', h1'⟩ :=
    close X₂ X₁ T' J₂ J₁ A₂.D.rep A₁.D.rep A₂.d' A₁.d' hS hM' hMc' hMF' hMr'
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (C + C'))
  have hm0' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0'
  set η := min (min d' ε₂) 3 / (C + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨O, o1, o2, o3⟩ :=
    A₁.exists_s (lt_min (lt_min hd hη0) (show (0 : ℝ) < 3 by norm_num))
  refine ⟨9 ^ m + 1, by positivity, O, o1, o2, fun z hz hzS hzK => ?_⟩
  obtain ⟨s, hs, hsε, rfl⟩ := o3 z hz hzK
  have hs0 := hs.1
  have i1 : s ∈ St d := St_mono ((min_le_left _ _).trans (min_le_left _ _)) hs
  have i2 : s.re < η := hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have i3 : s.re < 3 := hs.2.trans_le (min_le_right _ _)
  obtain ⟨s₂, a1, a2, a3, a4⟩ := h1 s i1 hzS
  have j0 := a1.1
  have j1 : s₂.re < min (min d' ε₂) 3 :=
    by
    have h2 := (Complex.re_le_norm _).trans a4
    rw [sub_re] at h2
    rw [hη, lt_div_iff₀ (by positivity)] at i2; linarith
  have hS₂ : Φ₂ s₂ ∈ closure (Sec (Rb c₂) y₂ t t') := by rw [a2]; exact (T.maps ⟨hzS, hzK⟩).1
  obtain ⟨s₁, b1, b2, b3, b4⟩ :=
    h1' s₂ ⟨j0, j1.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ hS₂
  obtain rfl : s₁ = s :=
    tau_uniq X₁ J₁ b1 hsε (by rw [b2, a2, hFF _ hzS hzK])
      (by rw [b2, a2, hFF _ hzS hzK]; exact hzS) (by rw [b3, a3])
  have h3 : 2 * ‖s₂ - s₁‖ ≤ m * s₁.re :=
    by
    have : (2 * (C + C')) * s₁.re ≤ m * s₁.re := mul_le_mul_of_nonneg_right hm hs0.le
    have := mul_pos hC' hs0
    linarith
  have h4 : 2 * ‖s₂ - s₁‖ ≤ m * s₂.re :=
    by
    have : (2 * (C + C')) * s₂.re ≤ m * s₂.re := mul_le_mul_of_nonneg_right hm j0.le
    have := mul_pos hC j0
    rw [norm_sub_rev]
    linarith
  refine ⟨(X₁.Z.mem _ hsε).1, by rw [← a2]; exact (X₂.Z.mem _ a1).1, fun q hq => ?_⟩
  rw [← a2, A₁.coord _ hsε, A₂.coord _ a1]
  have h5 : s₂.re ≤ 3 := (j1.trans_le (min_le_right _ _)).le
  refine ⟨Str.X_chain hy₀ hm0 hs0 i3.le j0 h5 h3 h4 hq, ?_⟩
  rw [norm_sub_rev]
  exact
    Str.X_chain hy₀ hm0 j0 h5 hs0 i3.le (by rw [norm_sub_rev]; exact h4)
      (by rw [norm_sub_rev]; exact h3) hq

end MLC.Pb
