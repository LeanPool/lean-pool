/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LevB
public import LeanPool.MandelbrotLocalConnectivity.MilSTop
public import LeanPool.MandelbrotLocalConnectivity.LitC

/-! # `LevelCite` is a theorem

`levelCite_of`: at a point of a small copy other than its root, `f_c` is simply renormalizable
with the period of the copy [Lyu99, §§5.1-5.2]. From the tuning maps of the LETTERS only:
`SatTuning.simple` for the satellites, `TuningClassP` and
`SmallP.prime` for the others; words by `Dat.comp`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lev
open MLC.HC MLC.Lit MLC.LitRen MLC.PrimCopy MLC.Prim MLC.ParamFacts
open MLC.Pseudo (Lands)

variable {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ}

/-- the data from a hybrid conjugacy, a point `β`, and the touching rule -/
theorem dat_of {c : ℂ} {p : ℕ} {E V : Set ℂ} {y : M} {ψ : ℂ → ℂ} {β : ℂ}
    (h : QL (f c)^[p] E V) (h0 : (0 : ℂ) ∈ Kf (f c)^[p] E)
    (hK : IsConnected (Kf (f c)^[p] E)) (hψ : Fib.HybVia ψ (f c)^[p] (Kf (f c)^[p] E) y)
    (hβ : β ∈ Kf (f c)^[p] E) (hl : Lands Btt.Rb y 0 (ψ β))
    (hr :
      ∀ i < p,
        ∀ j < p,
          i ≠ j →
            ∀ z ∈ (f c)^[i] '' Kf (f c)^[p] E ∩ (f c)^[j] '' Kf (f c)^[p] E,
              z = (f c)^[i] β ∧ z = (f c)^[j] β) :
    ∃ U V N ψ β, Dat Btt.Rb c p y U V N ψ β :=
  by
  obtain ⟨N, H, h1, h2, h3, h4, -, -, h5, h6, -⟩ := hψ
  obtain ⟨w, hw, hw', -⟩ := MilS.itf.ray_zero y.property
  have e : ψ β = w := tendsto_nhds_unique hl hw'
  have hm := Kf_maps hβ
  refine ⟨E, V, N, ψ, β, topQL h, h0, hK, h1, h2, h3, h4, h5, h6, hβ, ?_, hl, hr⟩
  exact h4 (h2 hm) (h2 hβ) (by rw [h5 _ (h2 hβ) (h2 hm), e, hw])

/-- the letters -/
theorem dat_letter (hT : TuningClassP T 𝒦) (hP : SmallP T 𝒦) (S : SatTuning T rot Btt.Rb)
    (hna : ∀ i, ¬T.satellite i → ¬Attached T [i]) (i : T.P) (x : M) (hx : (x : ℂ) ≠ 1 / 4) :
    ∃ U V N ψ β, Dat Btt.Rb (T.τ i x : M) (T.period i) x U V N ψ β :=
  by
  by_cases hi : T.satellite i
  · obtain ⟨U', U, ψ, β, h1, h2, h3, h4, h5, h6, h7⟩ := (S.simple i hi).ren x hx
    refine dat_of h1 h2 h3 h4 h5 h6 fun a ha b hb hab z hz => ?_
    rcases h7 a b ha hb hab with h8 | ⟨h8, h9⟩
    · rw [h8] at hz; exact hz.elim
    · rw [h8] at hz; exact ⟨hz, (mem_singleton_iff.1 hz).trans h9⟩
  · obtain ⟨E, V, h1, ⟨h2, h3, h4⟩, h5⟩ := hT [] i (hna i hi) x
    have e1 : per T [] i = T.period i := by simp [per, TuningData.wordPeriod]
    have e2 : HC.pt T [] i x = (T.τ i x : M) := by simp [HC.pt, TuningData.comp]
    rw [e1, e2] at h1 h2 h3 h4 h5
    obtain ⟨ψ, hψ⟩ := Fib.hyb_iff.1 h4
    obtain ⟨w, hw, hw', -⟩ := MilS.itf.ray_zero x.property
    have hwK : w ∈ ψ '' Kf (f (T.τ i x : M))^[T.period i] E :=
      by
      obtain ⟨N, H, -, -, -, -, -, -, -, h6, -⟩ := hψ
      rw [h6]
      refine (Bornology.isBounded_singleton (x := w)).subset ?_
      rintro _ ⟨n, rfl⟩
      exact Function.iterate_fixed hw n
    obtain ⟨β, hβ, rfl⟩ := hwK
    refine dat_of h1 h2 h3 hψ hβ hw' fun a ha b hb hab z hz => ?_
    rw [h5] at hz
    exact ((disjoint_left.1 (hP.prime i (hna i hi) x a ha b hb hab)) hz.1 hz.2).elim

/-- the words -/
theorem dat_word (hT : TuningClassP T 𝒦) (hP : SmallP T 𝒦) (S : SatTuning T rot Btt.Rb)
    (hna : ∀ i, ¬T.satellite i → ¬Attached T [i]) (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4)
    (y : M) (hy : (y : ℂ) ≠ 1 / 4) :
    ∀ w : List T.P,
      w ≠ [] → ∃ U V N ψ β, Dat Btt.Rb (T.comp w y : M) (T.wordPeriod w) y U V N ψ β :=
  by
  intro w
  induction w with
  | nil => exact fun h => absurd rfl h
  | cons i w ih =>
    intro _
    rcases w with _ | ⟨j, w⟩
    · rw [wp_one]; exact dat_letter hT hP S hna i y hy
    · obtain ⟨U', V', N', φ, β', B⟩ := ih (List.cons_ne_nil _ _)
      obtain ⟨U, V, N, ψ, β, A⟩ := dat_letter hT hP S hna i (T.comp (j :: w) y) (hq j _)
      have h2 : 2 ≤ T.wordPeriod (j :: w) := by
        rw [wp_cons]; have := T.two_le_period j; have := wp_pos (T := T) w; nlinarith
      obtain ⟨W, W', N₃, γ, D⟩ :=
        A.comp MilS.itf.riem (by have := T.two_le_period i; omega) h2 B
      rw [wp_cons]
      exact ⟨W, W', N₃, _, γ, D⟩

end MLC.Lev
