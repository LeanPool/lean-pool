/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SheetGood
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SupComp

/-!
# The deterministic comparison in Dauvergne–Zhang Proposition 3.9

On the good event the functional `midSup h V S = sup_{x,z} h(x) + S(x, z) + V(z)` takes the same
value at the two middle slabs `S₁ = M_{s,t}` and `S₂ = L_{s,t}` (`midSup_eq_of_good`). With
`Y = sup (h + V)`:
* an endpoint `z` with `h(z) + V(z) ≤ Y - 8η` contributes at most `Y - 4η`, which is below both
  suprema (`SheetFar`);
* for the other `z`, starts far from `z` do not matter for `h` nor for `F` (`SheetNear`), and near
  `z` the profiles `h` and `F` differ by a constant, so `h ◇ S₁(z) = h ◇ S₂(z)` follows from
  `F ◇ S₁ = F ◇ S₂` (DZ (27)).
-/

public section

open Set

namespace KPZIdentification.DZ.Coupling

/-- The gain allowed in the far event. -/
@[expose] noncomputable def farGain (W η z : ℝ) : ℝ := if |z| ≤ W then 4 * η else z ^ 2 / 4

/-- A closed condition on a continuous function of two variables that holds on the rationals. -/
private theorem forall_of_rat₂ {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) {c : ℝ}
    (h : ∀ x z : ℚ, φ (x, z) ≤ c) (p : ℝ × ℝ) : φ p ≤ c := by
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact (isClosed_le hφ continuous_const).closure_subset_iff.mpr
    (by rintro _ ⟨⟨x, z⟩, rfl⟩; exact h x z) (hd p)

private theorem upper_of_upper {a g : ℝ} {n : ℕ} {W η Y : ℝ} {h F V : C(ℝ, ℝ)}
    {S₁ S₂ : C(ℝ × ℝ, ℝ)} (hg : 0 < g) (hη : 0 < η) (hW : 0 ≤ W) (hηW : 16 * η ≤ W ^ 2)
    (hY : IsLUB (range fun z => h z + V z) Y)
    (hgrow : ∀ z, W < |z| → h z + V z + z ^ 2 / 4 ≤ Y - 4 * η)
    (hcover : ∀ z, |z| ≤ W → ∃ m < n, z ∈ Icc (a + m * g) (a + (m + 1) * g))
    (hF : ∀ z : ℚ, |(z : ℝ)| ≤ W → Y - 8 * η < h z + V z → ∀ x : ℝ, |x - z| < 3 * g →
      F x - F z = h x - h z)
    (h1 : SheetNear a g n W η h S₁) (h2 : SheetNear a g n W η h S₂)
    (h2' : SheetFar (farGain W η) h S₂) (hF1 : SheetNear a g n W η F S₁)
    (heq : ∀ q : ℚ, supE F S₁ q = supE F S₂ q) {c : ℝ}
    (hc : ∀ p : ℝ × ℝ, h p.1 + S₁ p + V p.2 ≤ c) (p : ℝ × ℝ) : h p.1 + S₂ p + V p.2 ≤ c := by
  -- the window contains every good endpoint
  have hwin : ∀ z : ℝ, Y - 8 * η < h z + V z → |z| ≤ W := by
    intro z hz
    by_contra hcon
    rw [not_le] at hcon
    have := hgrow z hcon
    have h4 : W ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hW hcon.le 2
    linarith
  -- lower bound of `c` at a good endpoint
  have hlow : ∀ z : ℚ, Y - 8 * η < h z + V z → h z - η ≤ c - V z := by
    intro z hz
    have hle : supE h S₁ z ≤ ((c - V z : ℝ) : EReal) := supE_le_coe_iff.mpr fun x => by
      have := hc ((x : ℝ), (z : ℝ)); simp only at this; linarith
    exact EReal.coe_le_coe_iff.mp ((h1.1 z (hwin z hz)).trans hle)
  have hcY : Y - 2 * η ≤ c := by
    have hopen : IsOpen {z : ℝ | Y - η < h z + V z} :=
      isOpen_lt continuous_const (h.continuous.add V.continuous)
    obtain ⟨_, ⟨z₀, rfl⟩, hz₀, -⟩ := hY.exists_between (by linarith : Y - η < Y)
    obtain ⟨z, hz⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨z₀, hz₀⟩
    have hz' : Y - η < h z + V z := hz
    have := hlow z (by linarith)
    linarith
  -- far starts in the cell of a good endpoint
  have hloc : ∀ {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)}, SheetNear a g n W η f S → ∀ z : ℚ,
      |(z : ℝ)| ≤ W → ∀ x : ℚ, 3 * g ≤ |(x : ℝ) - z| →
        f x + S ((x : ℝ), (z : ℝ)) ≤ f z - 2 * η := by
    intro f S hfS z hz x hx
    obtain ⟨m, hm, hzm⟩ := hcover z hz
    refine hfS.2 m hm z hz hzm x ?_
    have h3 : |(x : ℝ) - z| ≤ |(x : ℝ) - (a + m * g)| + |(a + m * g) - z| := abs_sub_le _ _ _
    have h4 : |(a + m * g) - (z : ℝ)| ≤ g := by
      rw [abs_le]; constructor <;> linarith [hzm.1, hzm.2]
    linarith
  refine forall_of_rat₂ (φ := fun p => h p.1 + S₂ p + V p.2) (by fun_prop) (fun x z => ?_) p
  simp only
  rcases le_or_gt (h z + V z) (Y - 8 * η) with hz | hz
  · have h5 := h2' z x
    unfold farGain at h5
    split_ifs at h5 with hzW
    · linarith
    · have := hgrow z (not_le.mp hzW)
      linarith
  · have hzW := hwin z hz
    have hlz := hlow z hz
    rcases le_or_gt (3 * g) |(x : ℝ) - z| with hx | hx
    · linarith [hloc h2 z hzW x hx]
    · have h6 : supE F S₁ z ≤ ((c - V z - h z + F z : ℝ) : EReal) := by
        refine supE_le_coe_iff.mpr fun x' => ?_
        rcases le_or_gt (3 * g) |(x' : ℝ) - z| with hx' | hx'
        · linarith [hloc hF1 z hzW x' hx']
        · have h7 := hF z hzW hz x' hx'
          have h8 := hc ((x' : ℝ), (z : ℝ))
          simp only at h8
          linarith
      rw [heq z] at h6
      have h9 := supE_le_coe_iff.mp h6 x
      have h7 := hF z hzW hz x hx
      linarith

/-- **`M_s = M_t` on the good event.** -/
theorem midSup_eq_of_good {a g : ℝ} {n : ℕ} {W η Y : ℝ} {h F V : C(ℝ, ℝ)}
    {S₁ S₂ : C(ℝ × ℝ, ℝ)} (hg : 0 < g) (hη : 0 < η) (hW : 0 ≤ W) (hηW : 16 * η ≤ W ^ 2)
    (hY : IsLUB (range fun z => h z + V z) Y)
    (hgrow : ∀ z, W < |z| → h z + V z + z ^ 2 / 4 ≤ Y - 4 * η)
    (hcover : ∀ z, |z| ≤ W → ∃ m < n, z ∈ Icc (a + m * g) (a + (m + 1) * g))
    (hF : ∀ z : ℚ, |(z : ℝ)| ≤ W → Y - 8 * η < h z + V z → ∀ x : ℝ, |x - z| < 3 * g →
      F x - F z = h x - h z)
    (h1 : SheetNear a g n W η h S₁) (h1' : SheetFar (farGain W η) h S₁)
    (h2 : SheetNear a g n W η h S₂) (h2' : SheetFar (farGain W η) h S₂)
    (hF1 : SheetNear a g n W η F S₁) (hF2 : SheetNear a g n W η F S₂)
    (heq : ∀ q : ℚ, supE F S₁ q = supE F S₂ q) : midSup h V S₁ = midSup h V S₂ :=
  iSup_eq_of_forall_le_iff fun _ =>
    ⟨upper_of_upper hg hη hW hηW hY hgrow hcover hF h1 h2 h2' hF1 heq,
      upper_of_upper hg hη hW hηW hY hgrow hcover hF h2 h1 h1' hF2 fun q => (heq q).symm⟩

end KPZIdentification.DZ.Coupling

end
