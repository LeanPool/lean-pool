/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BersRC
public import LeanPool.MandelbrotLocalConnectivity.SlodE
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.StrB
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Calculus.Composition

/-! # Tools for the pull-back argument (`Tun.PullBack`), I

Proof: `notes-review/PullBack-proof.md`.
* `transfer`: a family of points that moves holomorphically and injectively over a connected open
  set of parameters is transferred from one parameter to another by a quasiconformal homeomorphism
  of `ℂ`. The set of parameters need not be simply connected.
  Used for the points of finitely many external rays, over the wake.
* `cond_side`: at a point of a common boundary arc the metric condition follows from the
  conditions of the two maps on both sides.
* `cond_fix`: at a fixed point, a map that displaces each point by at most a constant times its
  distance from the fixed point satisfies the metric condition.
* `defect`: the displacement `τ(s) - s` under the doubling. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Pb
open NoWanderingDomains
open MLC.Gehr (Cond)

/-- `h` transfers the points `p i` to the points `q i` -/
def Tr {ι : Type*} (p q : ι → ℂ) : Prop :=
  ∃ h : ℂ ≃ₜ ℂ, (∃ K, IsQCGeometric h K) ∧ ∀ i, h (p i) = q i

section
variable {ι : Type*} {p q r : ι → ℂ}

lemma Tr.symm (h : Tr p q) : Tr q p := by
  obtain ⟨h, ⟨K, hK⟩, e⟩ := h
  exact ⟨h.symm, ⟨K, Str.symm_geometric hK⟩, fun i => by rw [← e i, h.symm_apply_apply]⟩

lemma Tr.trans (h : Tr p q) (h' : Tr q r) : Tr p r := by
  obtain ⟨h, ⟨K, hK⟩, e⟩ := h
  obtain ⟨h', ⟨K', hK'⟩, e'⟩ := h'
  exact ⟨h.trans h', ⟨K' * K, hK'.comp hK⟩, fun i => by rw [Homeomorph.trans_apply, e, e']⟩

/-- the points near one parameter, by the theorems of Słodkowski and Bers-Royden -/
lemma near {P : ℂ → ι → ℂ} {c₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (fun c => P c i) (ball c₀ R))
    (hi : ∀ c ∈ ball c₀ R, Function.Injective (P c)) : ∀ c ∈ ball c₀ R, Tr (P c₀) (P c) :=
  by
  classical
  intro c hc
  have hS := Near.schottky Uz.planeUnif
  have h0 := hi c₀ (mem_ball_self hR)
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨b, -, hb⟩ := BersR.motion_analytic hS Transport.Motion.const (s := 0) (by simp)
    exact ⟨_, ⟨_, Str.geometric hb⟩, fun i => isEmptyElim i⟩
  have hinv : ∀ i, Function.invFun (P c₀) (P c₀ i) = i := Function.leftInverse_invFun h0
  obtain ⟨M, hM⟩ :=
    Slod.ext hS (A := range (P c₀)) (F := fun c a => P c (Function.invFun (P c₀) a)) hR
      (by rintro _ ⟨i, rfl⟩; simpa only [hinv] using hd i)
      (by rintro c hc _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e; simp only [hinv] at e; rw [hi c hc e])
      (by rintro _ ⟨i, rfl⟩; simp only [hinv])
  have hs : ‖(c - c₀) / (R : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR, ← dist_eq_norm];
    exact hc
  obtain ⟨b, -, hb⟩ := BersR.motion_analytic hS M hs
  exact
    ⟨M.H ((c - c₀) / R), ⟨_, Str.geometric hb⟩, fun i => by
      rw [hM _ ⟨i, rfl⟩ c hc]
      simp only [hinv]⟩

/-- **Transfer along a connected open set of parameters.** -/
theorem transfer {P : ℂ → ι → ℂ} {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hd : ∀ i, DifferentiableOn ℂ (fun c => P c i) W)
    (hi : ∀ c ∈ W, Function.Injective (P c)) {c₁ c₂ : ℂ} (h₁ : c₁ ∈ W) (h₂ : c₂ ∈ W) :
    Tr (P c₁) (P c₂) :=
  by
  have hloc : ∀ c ∈ W, ∃ R > 0, ball c R ⊆ W ∧ ∀ c' ∈ ball c R, Tr (P c) (P c') :=
    fun c hc => by
    obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW c hc
    exact ⟨R, hR, hRW, near hR (fun i => (hd i).mono hRW) fun c' hc' => hi c' (hRW hc')⟩
  refine
    hWc.induction₂ (fun a b => Tr (P a) (P b)) (fun c hc => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h₁ h₂
  obtain ⟨R, hR, -, h⟩ := hloc c hc
  exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (ball_mem_nhds c hR) h)

end

end MLC.Pb
