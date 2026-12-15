/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.MovingSectionChart
public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections
public import Mathlib.Tactic.Linarith

/-!
# A selected hit on a moving section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
the moving-chart and implicit-hit steps of `G09E_LocalPassageConstruction`.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- A smooth family of curves meeting a moving section transversely has smooth selected
hit times and section coordinates, unique on a fixed local time/section rectangle.

Source: source §2.4, lines 269–274; local-passage construction steps 3–4.
Proof: straighten the outgoing section with its given coordinate and the fixed reference
velocity n. The inverse chart supplies a defining function ψ and section coordinate κ,
with Dψ[n]=1. Apply the transverse intersection theorem with parameter (p,x), curves c,
and defining function ψ(p,·). This yields a smooth root τ in a common time window, with
every candidate hit lying in the chart. Set u=κ(p,c(p,x,τ)). The zero-set identity gives
c(p,x,τ)=o(p,u), and the chart identity gives u(p₀,0)=0. Choose R smaller than both the
chart radius and r₀, and w smaller than the implicit window, T, and d/2. Continuity at
the base point allows one open input neighborhood on which |u|<R and |τ-T|<w. If any
other time/coordinate in that rectangle is a hit, ψ vanishes, so implicit uniqueness
fixes the time; applying κ fixes the coordinate. This is selected-hit uniqueness only:
earlier and later hits outside the stated time window are permitted.
-/
theorem selectedSectionHit
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p₀ : Q) (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (o : Q → ℝ → ℝ × ℝ)
    (ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (A : Set (Q × ℝ)) (T d : ℝ) (c : Q → ℝ → ℝ → ℝ × ℝ)
    (hA : IsOpen A) (hpA : (p₀, 0) ∈ A) (hT : 0 < T) (hd : 0 < d)
    (hc : ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2)
      (A ×ˢ Ioo (-d) (T + d)))
    (hbase : c p₀ 0 T = o p₀ 0) (n : ℝ × ℝ)
    (hvelocity : HasDerivAt (c p₀ 0) n T)
    (htrans : (deriv (o p₀) 0).1 * n.2 - (deriv (o p₀) 0).2 * n.1 ≠ 0) :
    ∃ (B : Set (Q × ℝ)) (R w : ℝ) (τ u : Q → ℝ → ℝ),
      IsOpen B ∧ (p₀, 0) ∈ B ∧ B ⊆ A ∧
      0 < R ∧ R < r₀ ∧ 0 < w ∧ w < T ∧ w < d / 2 ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ τ z.1 z.2) B ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ u z.1 z.2) B ∧
      τ p₀ 0 = T ∧ u p₀ 0 = 0 ∧
      (∀ z ∈ B, τ z.1 z.2 ∈ Ioo (T - w) (T + w)) ∧
      (∀ z ∈ B, u z.1 z.2 ∈ Ioo (-R) R) ∧
      (∀ z ∈ B, c z.1 z.2 (τ z.1 z.2) = o z.1 (u z.1 z.2)) ∧
      (∀ z ∈ B, ∀ t ∈ Ioo (T - w) (T + w), ∀ y ∈ Ioo (-R) R,
        c z.1 z.2 t = o z.1 y → t = τ z.1 z.2 ∧ y = u z.1 z.2) := by
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  obtain ⟨V, ρ, e, hV, hpV, hρ, he, _, _, hN, hbN, _, _, _, _, hκ, hψ,
    _, hcoords, hsection, hnormal, _⟩ :=
    movingSectionChart p₀ (U ×ˢ Ioo (-r₀) r₀) o n (hU.prod isOpen_Ioo)
      ⟨hp₀, neg_lt_zero.mpr hr₀, hr₀⟩ ho htrans univ univ isOpen_univ isOpen_univ
      (mem_univ _) (mem_univ _)
  let κ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.1
  let ψ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.2
  let D := A ×ˢ Ioo (-d) (T + d)
  let W : Set ((Q × ℝ) × (ℝ × ℝ)) := {z | (z.1.1, z.2) ∈ e.target}
  have hW : IsOpen W := hN.preimage (continuous_fst.fst.prodMk continuous_snd)
  have hψ' : ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × (ℝ × ℝ) ↦ ψ z.1.1 z.2) W :=
    hψ.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun _ hz ↦ hz)
  have hzρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hcoord₀ : κ p₀ (o p₀ 0) = 0 ∧ ψ p₀ (o p₀ 0) = 0 := by
    simpa only [zero_smul, add_zero] using (hcoords p₀ hpV 0 hzρ 0 hzρ).2
  have htime : T ∈ Ioo (-d) (T + d) := by constructor <;> linarith
  obtain ⟨B₀, ε, a, hB₀, hpB₀, hB₀A, ha⟩ :=
    transverseSeparatrixSections (ι := Unit) A (p₀, (0 : ℝ)) hA hpA
      (fun _ z t ↦ c z.1 z.2 t) (fun _ z y ↦ ψ z.1 y) (fun _ ↦ T)
      (fun _ ↦ D) (fun _ ↦ W) (fun _ ↦ hA.prod isOpen_Ioo) (fun _ ↦ hW)
      (fun _ ↦ hc) (fun _ ↦ hψ') (fun _ ↦ ⟨hpA, htime⟩)
      (fun _ ↦ by simpa only [W, Set.mem_ofPred_eq, hbase] using hbN)
      (fun _ ↦ by simpa only [hbase] using hcoord₀.2)
      (fun _ ↦ by
        rw [hvelocity.deriv, hbase]
        exact (hnormal p₀ (o p₀ 0) hbN).trans_ne one_ne_zero)
  obtain ⟨hε, ha₀, hasmooth, hhitsmooth, hamem, hpatch⟩ := ha ()
  let τ : Q → ℝ → ℝ := fun p x ↦ a () (p, x)
  let u : Q → ℝ → ℝ := fun p x ↦ κ p (c p x (τ p x))
  have hhitN (z) (hz : z ∈ B₀) : (z.1, c z.1 z.2 (τ z.1 z.2)) ∈ e.target :=
    (hpatch z hz _ (hamem z hz)).2.1
  have hu : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ u z.1 z.2) B₀ :=
    hκ.comp (contDiffOn_fst.prodMk hhitsmooth) hhitN
  have hu₀ : u p₀ 0 = 0 := by
    change κ p₀ (c p₀ 0 (a () (p₀, 0))) = 0
    rw [ha₀, hbase]
    exact hcoord₀.1
  let R := min ρ r₀ / 2
  let w := min (ε ()) (min T (d / 2)) / 2
  have hR : 0 < R := half_pos (lt_min hρ hr₀)
  have hRρ : R < ρ := (half_lt_self (lt_min hρ hr₀)).trans_le (min_le_left _ _)
  have hRr : R < r₀ := (half_lt_self (lt_min hρ hr₀)).trans_le (min_le_right _ _)
  have hm : 0 < min (ε ()) (min T (d / 2)) := lt_min hε (lt_min hT (half_pos hd))
  have hw : 0 < w := half_pos hm
  have hwε : w < ε () := (half_lt_self hm).trans_le (min_le_left _ _)
  have hwmin : w < min T (d / 2) := (half_lt_self hm).trans_le (min_le_right _ _)
  let B := ((B₀ ∩ (fun z : Q × ℝ ↦ z.1) ⁻¹' V) ∩
    (fun z : Q × ℝ ↦ τ z.1 z.2) ⁻¹' Ioo (T - w) (T + w)) ∩
    (fun z : Q × ℝ ↦ u z.1 z.2) ⁻¹' Ioo (-R) R
  have hB : IsOpen B := by
    let C := (B₀ ∩ (fun z : Q × ℝ ↦ z.1) ⁻¹' V) ∩
      (fun z : Q × ℝ ↦ τ z.1 z.2) ⁻¹' Ioo (T - w) (T + w)
    have hC : IsOpen C :=
      (hasmooth.mono inter_subset_left).continuousOn.isOpen_inter_preimage
        (hB₀.inter (hV.preimage continuous_fst)) isOpen_Ioo
    have huC : ContinuousOn (fun z : Q × ℝ ↦ u z.1 z.2) C :=
      hu.continuousOn.mono (fun _ hz ↦ hz.1.1)
    exact huC.isOpen_inter_preimage hC isOpen_Ioo
  have hpB : (p₀, (0 : ℝ)) ∈ B := by
    refine ⟨⟨⟨hpB₀, hpV⟩, ?_⟩, ?_⟩
    · change a () (p₀, 0) ∈ Ioo (T - w) (T + w)
      rw [ha₀]
      constructor <;> linarith
    · change u p₀ 0 ∈ Ioo (-R) R
      rw [hu₀]
      exact ⟨neg_lt_zero.mpr hR, hR⟩
  have hBB₀ : B ⊆ B₀ := fun _ hz ↦ hz.1.1.1
  refine ⟨B, R, w, τ, u, hB, hpB, hBB₀.trans hB₀A, hR, hRr, hw,
    hwmin.trans_le (min_le_left _ _), hwmin.trans_le (min_le_right _ _),
    hasmooth.mono hBB₀, hu.mono hBB₀, ha₀, hu₀,
    (fun _ hz ↦ hz.1.2), (fun _ hz ↦ hz.2), ?_, ?_⟩
  · intro z hz
    apply (hsection z.1 _ (hhitN z (hBB₀ hz))).1.mp
    exact (hpatch z (hBB₀ hz) _ (hamem z (hBB₀ hz))).2.2.mpr rfl
  · intro z hz t ht y hy heq
    have hyρ : y ∈ Ioo (-ρ) ρ := by constructor <;> linarith [hy.1, hy.2]
    have hcy := (hcoords z.1 hz.1.1.2 y hyρ 0 hzρ).2
    simp only [zero_smul, add_zero] at hcy
    have htε : t ∈ Ioo (T - ε ()) (T + ε ()) := by
      constructor <;> linarith [ht.1, ht.2]
    have htτ : t = τ z.1 z.2 :=
      (hpatch z (hBB₀ hz) t htε).2.2.mp (by simpa only [heq] using hcy.2)
    refine ⟨htτ, ?_⟩
    change y = κ z.1 (c z.1 z.2 (τ z.1 z.2))
    rw [← htτ, heq]
    exact hcy.1.symm

end Hilbert16
