/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Panel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Contacts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Contacts.Consequences

/-!
# Diagonal forcing

We fix anchors of sufficient total weight, and also a vertical motion
panel with rounded depths. For a single moving rectangle in this panel,
contacts with the anchors and the light estimate show that its miss
dimension tends to zero. This then holds for the whole moving block.
The local cloud law suffices to conclude that the anchors force the
fixed target rectangles.

We do not need specialization to distribute over arbitrary products of
meets, nor even exact specialization for the staircases: contacts with
anchors are applied to individual moving rectangles.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Zonal] {E : Curve}

omit [W.Zonal] in
theorem reg_inf' {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    {A : W.C.Ob} {f : ι → W.G.Cut} (hf : ∀ i ∈ s, W.Reg A (f i)) :
    W.Reg A (s.inf' hs f) :=
  Finset.inf'_induction hs _ (fun _ h _ k => h.inf k) hf

omit [W.Zonal] in
theorem gap_small {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (X : W.G.Cut) (f : ι → ℕ → W.G.Cut)
    (hf : ∀ i ∈ s, Tendsto (fun n => gap X (f i n)) highFilter (𝓝 0)) :
    Tendsto (fun n => gap X (s.inf' hs fun i => f i n)) highFilter (𝓝 0) := by
  let p (g : ℕ → W.G.Cut) := Tendsto (fun n => gap X (g n)) highFilter (𝓝 0)
  suffices p (s.inf' hs f) by simpa only [p, Finset.inf'_apply]
  refine Finset.inf'_induction hs f ?_ hf
  unfold p
  intro a ha b hb
  have h := ha.add hb
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => gap_nonneg ..) (fun n => by simpa using gap_inf_le X X (a n) (b n))

theorem exists_panel (D : Duo W E) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : D.Panel, I.t = t ∧ I.margin = ε := by
  have h := div_pos hε D.B.nuLo_pos
  obtain ⟨s,hs,hr⟩ := Stair.exists_rounded.{1} D.B.h_nonneg (t / D.B.nuLo) h
    (fun y => ∃ q : ℚ, y = D.a * q) (by
      intro x
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
        (div_lt_div_of_pos_right (lt_add_of_pos_right x (half_pos h)) D.v.apos)
      exact ⟨_, ⟨(div_le_iff₀' D.v.apos).mp hq.le,
        (le_div_iff₀' D.v.apos).mp hq'.le⟩, q, rfl⟩)
  exact ⟨⟨t,ε,s,hs,hr⟩, rfl, rfl⟩

variable {D : Duo W E}

namespace Panel
variable (I : D.Panel)

theorem bound (r) (hr : r ∈ I.stair.steps) :
    D.B.nuLo * (r.1+r.2) ≤ I.t + I.margin :=
  (le_div_iff₀' D.B.nuLo_pos).mp (by rw [add_div]; exact I.good.bounds _ hr)

public theorem reg_vert {P} (hp : P ∈ E.labels) : W.Reg D.V.amb (I.vert P) :=
  reg_inf' I.stair.nonempty
    (fun _ hr => (D.v.reg_age (I.good.times _ hr)).sup (D.v.reg hp _))

public theorem reg_block {P} (hp : P ∈ E.labels) (z : ℝ) :
    W.Reg D.amb (I.block P z) :=
  D.reg_cross (I.reg_vert hp) (D.h.reg ..)

theorem block_eq {P} (hp : P ∈ E.labels) (z : ℝ) :
    I.block P z = I.stair.steps.inf' I.stair.nonempty
      (fun r => D.rect r.1 P r.2 z) :=
  Ob.cross_finset_inf'_left _
    (fun _ hr => ((D.v.reg_age (I.good.times _ hr)).sup (D.v.reg hp _)).le)
    (D.h.reg ..).le

theorem barrier {P} (hp : P ∈ E.labels) (z : ℝ) :
    Barrier D.flag (fun y => D.dual P y z) D.B.h
      ((I.t+I.margin)/D.B.nuLo) (I.block P z) := by
  rw [I.block_eq hp]
  apply Barrier.inf'
  intro r hr
  rw [← D.rect_eq]
  exact Barrier.rect D.flag_anti
    (fun _ _ h => D.cross_mono (D.v.anti hp h) le_rfl)
    (I.good.times _ hr) ((le_div_iff₀' D.B.nuLo_pos).mpr (I.bound _ hr))

end Panel

theorem slack {ι : Type} [Fintype ι] (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) {L c : ℝ} (hs : L < ∑ i, d i) (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ e < c ∧ (∀ i, 0 < d i - 3*e) ∧ L < ∑ i, (d i - 3*e) := by
  have him i : Tendsto (fun e : ℝ => d i - 3*e) (𝓝[>] 0) (𝓝 (d i)) := by
    simpa using (tendsto_const_nhds (x := d i)).sub
      ((show Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ)) from tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id).const_mul 3)
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 < d i - 3*e :=
    eventually_all.mpr fun i => (him i).eventually (lt_mem_nhds (hd i))
  have h := (tendsto_finsetSum Finset.univ fun i _ => him i).eventually (lt_mem_nhds hs)
  exact ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)) (hp.and h))).exists

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo
