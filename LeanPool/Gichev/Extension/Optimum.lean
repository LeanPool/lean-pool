/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Energy

/-!
# Continuity and stationarity of maximizing configurations
-/

@[expose] public section

noncomputable section
namespace Niven.System
open Finset Filter Topology
variable {I J : Type} [Fintype J] (S : System I J)

/-- A maximizing root configuration on the unit parameter interval, extended by zero. -/
def root (t : ℝ) : I → ℝ :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then (S.exists_best t h).choose else 0

theorem root_best {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : S.Best t (S.root t) := by
  rw [root, dite_eq_left ht]
  exact (S.exists_best t ht).choose_spec

theorem root_cont : ContinuousOn S.root (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have bt := S.root_best ht
  rw [ContinuousWithinAt, tendsto_def]
  intro W hW
  obtain ⟨O, hO, ho, htO⟩ := mem_nhds_iff.mp hW
  let K := box I ∩ Oᶜ
  have kc : IsCompact K := (show IsCompact (box I) from isCompact_Icc).inter_right ho.isClosed_compl
  let V := {p : ℝ × (I → ℝ) | S.energy p.1 p.2 < S.energy p.1 (S.root t)}
  have vo : IsOpen V := isOpen_lt S.energy_cont
    (S.energy_cont.comp (continuous_fst.prodMk continuous_const))
  have sub : ({t} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨s, x⟩ ⟨hs, _, hx⟩
    change s = t at hs
    subst s
    apply lt_of_le_of_ne (bt.best x)
    intro he
    have bx : S.Best t x := by
      refine ⟨S.energy_pos.mp ?_, fun y => (bt.best y).trans he.ge⟩
      rw [he]; exact S.energy_pos.mpr bt.pos
    exact hx ((bt.unique bx) ▸ htO)
  obtain ⟨U, B, hu, _, h₁, h₂, h₃⟩ := generalized_tube_lemma isCompact_singleton kc vo sub
  have htU : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, s ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (h₁ rfl))
  filter_upwards [htU, self_mem_nhdsWithin] with s hs hst
  apply hO
  by_contra hb
  have bs := S.root_best hst
  have hh : S.root s ∈ K := ⟨S.bounded _ _ bs.pos, hb⟩
  exact (not_lt_of_ge (bs.best (S.root t))) (h₃ (show (s, S.root s) ∈ U ×ˢ B from ⟨hs, h₂ hh⟩))

/-- The equilibrium equation along any affine coordinate variation. -/
theorem Best.stationary {S : System I J} {t : ℝ} {x : I → ℝ} (h : S.Best t x)
    (u : ℝ → I → ℝ) (d : J → ℝ)
    (lin : ∀ r j, S.gap t (u r) j = S.gap t x j + r * d j) :
    ∑ j, (S.wt j : ℝ) * (d j / S.gap t x j) = 0 := by
  have good : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, 0 < S.gap t (u r) j := by
    rw [Filter.eventually_all]
    intro j
    simp only [lin]
    have hc : Continuous (fun r : ℝ => S.gap t x j + r * d j) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using h.pos j))
  have hm : IsLocalMax (fun r => S.phi t (u r)) (0 : ℝ) := by
    have h0 : u 0 = x := S.separates t _ _ fun j => by simp [lin]
    change ∀ᶠ r in 𝓝 (0 : ℝ), S.phi t (u r) ≤ S.phi t (u 0)
    rw [h0]
    exact good.mono fun r hr => h.phi _ hr
  apply hm.hasDerivAt_eq_zero
  unfold Niven.System.phi
  refine HasDerivAt.fun_sum ?_
  intro j _
  simp only [lin]
  have hd : HasDerivAt (fun r : ℝ => S.gap t x j + r * d j) (d j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (d j)).const_add (S.gap t x j)
  simpa using (hd.log (by simpa using (h.pos j).ne')).const_mul (S.wt j : ℝ)
end Niven.System
end
