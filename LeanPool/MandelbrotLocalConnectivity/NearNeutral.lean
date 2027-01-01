/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-! # [Jas26d], the pieces put together

`MLC/NoTwins.lean` proves Sections 7 to 10 from statements of Sections 2 to 5. Here these are
discharged by the theorems of
`MLC/Cusps.lean` (Sections 2 and 3). -/

public section

open Set Filter Topology Metric Complex

namespace MLC.Quad

/-- the points of a cycle as a sequence -/
lemma seq_cycle {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) : Cusp.Cycle c p fun i => B.b i where
  pos := Nat.pos_of_ne_zero (NeZero.ne p)
  step := fun i => by
    have := B.step i
    push_cast; rw [this]; rfl
  per := fun i => by simp
  inj := fun i hi j hj h => by
    have h1 : (i : ZMod p) = j := B.inj h
    have h2 := (ZMod.natCast_eq_natCast_iff' i j p).1 h1
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

lemma seq_mult {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) :
    (Cusp.mult p fun i => B.b i) = B.mult :=
  by
  have := Cycle.prod_shift (fun i => 2 * B.b i) 0
  simpa [Cusp.mult, Cycle.mult] using this

lemma seq_moduli {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (hp : 2 ≤ p) (h0 : 0 < B.rad)
    (hb : ‖B.b 0‖ = B.rad) : ∃ r' : ℝ, Cusp.Moduli p (fun i => B.b i) r' ∧ B.rad' ≤ r' :=
  by
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (Finset.Ico 1 p) (fun j : ℕ => ‖B.b j‖) ⟨1, by simp; omega⟩
  rw [Finset.mem_Ico] at hj
  have hle : ∀ i, B.rad ≤ ‖B.b i‖ := B.rad_le
  refine
    ⟨‖B.b j‖,
      ⟨?_, ?_, ⟨j, by omega, hj.2, rfl⟩, fun i h1 h2 =>
        hmin i (by rw [Finset.mem_Ico]; omega)⟩,
      ?_⟩
  · refine norm_pos_iff.1 ?_
    rw [Nat.cast_zero, hb]; exact h0
  · intro i; simp only [Nat.cast_zero]; rw [hb]; exact hle _
  · have hne : (0 : ZMod p) ≠ (j : ZMod p) := fun h =>
      by
      have h1 : ((0 : ℕ) : ZMod p) = (j : ZMod p) := by simpa using h
      have h2 := (ZMod.natCast_eq_natCast_iff' 0 j p).1 h1
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hj.2] at h2; omega
    refine csInf_le ⟨0, ?_⟩ ⟨(0, (j : ZMod p)), hne, ?_⟩
    · rintro _ ⟨u, -, rfl⟩; exact (norm_nonneg _).trans (le_max_left _ _)
    · exact max_eq_right (by rw [hb]; exact hle _)

/-- **(2.6) of [Jas26d, Proposition 2.6]**, from the uniformization theorem (ACCEPTED) -/
theorem prop26 (hU : Cusp.Uniformization) : Prop26 :=
  by
  intro c p _ B hp h0 hb hm hL
  choose r' hr hr' using fun n => seq_moduli (B n) (hp n) (h0 n) (hb n)
  have hL' : Tendsto (fun k => r' k / ‖(B k).b ((0 : ℕ) : ZMod (p k))‖) atTop atTop :=
    by
    refine tendsto_atTop_mono (fun k => ?_) hL
    rw [Nat.cast_zero, hb, Cycle.ratio]
    exact div_le_div_of_nonneg_right (hr' k) (h0 k).le
  have h :=
    (Cusp.prop_2_6 hU (fun k => seq_cycle (B k)) hp hr
        (fun k => by rw [seq_mult]; exact hm k) hL').2
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  filter_upwards [h (‖x‖ + 1) (by positivity) (ε / 2) (by positivity)] with k hk y hy
  have h1 := hk y (by simpa using (mem_ball_zero_iff.1 hy).le)
  rw [seq_mult, Nat.cast_zero] at h1
  rw [dist_zero_left]
  exact lt_of_le_of_lt h1 (by linarith)

end MLC.Quad
