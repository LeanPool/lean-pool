/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzZ
public import LeanPool.MandelbrotLocalConnectivity.SepB
public import LeanPool.MandelbrotLocalConnectivity.BdA

/-! # The core: `M` is locally connected at the nonrenormalizable parameters in `Mrep`

* `point`: the parameter pieces `Q_n` of `d` shrink to `d` (`exh`, `exTimes`, `transfer`, with the
  base of `exists_base` and `rootOff`);
* `Base.trap_fin`: `M ∩ frontier Q_m` is finite, if `closure Q_m` is a compact part of `W`: these
  are zeros of `c ↦ f_c^m(c) - α(c)`;
* **`traps`**: for each `δ` there is `m` with `closure Q_m ⊆ ball d δ`, `closure Q_m` compact in
  `W`, and `M ∩ frontier Q_m` finite;
* **`core_lc`**: local connectivity at `d`. No hypotheses; nothing about landing of rational
  parameter rays is used besides `exists_base`, `rootOff`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb

/-- finitely many zeros in a compact set -/
lemma fin_zeros {F : ℂ → ℂ} {W K : Set ℂ} {d : ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hF : DifferentiableOn ℂ F W) (hd : d ∈ W) (h0 : F d ≠ 0) (hK : IsCompact K)
    (hKW : K ⊆ W) : {c ∈ K | F c = 0}.Finite :=
  by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ :=
    (show {c ∈ K | F c = 0}.Infinite from hinf).exists_accPt_of_subset_isCompact hK
      (sep_subset _ _)
  refine
    h0
      ((hF.analyticOnNhd hW).eqOn_zero_of_preconnected_of_frequently_eq_zero hWc (hKW hx) ?_
        hd)
  exact (accPt_iff_frequently_nhdsNE.1 hacc).mono fun c hc => hc.2

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d : ℂ}

/-- **the frontier of a parameter piece meets `M` in finitely many points** -/
theorem Base.trap_fin (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) {m : ℕ}
    (hcl : closure (Q Θ W m d) ⊆ W) : (M ∩ frontier (Q Θ W m d)).Finite :=
  by
  have hK : IsCompact (closure (Q Θ W m d)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (B.bdd.subset (Base.Q_W _)).closure
  refine
    (fin_zeros (F := fun c => (f c)^[m] c - α c) B.opn
          B.conn.isPathConnected.isConnected.isPreconnected
          ((own_diff m).differentiableOn.sub B.hol) hd (fun h => ?_) hK hcl).subset
      fun c hc => ⟨hc.2.1, ?_⟩
  · have h1 : (f d)^[m] d = α d := sub_eq_zero.1 h
    rw [Pz.w_succ] at h1; exact B.orb_ne hd hm _ h1
  · have hcW := hcl hc.2.1
    have h1 : c ∈ G Θ m c := by
      by_contra h
      have h2 := hc.2
      rw [(B.Q_open _).frontier_eq] at h2
      exact h2.2 (B.Q_clos h2.1 hcW h)
    exact sub_eq_zero.2 (own_mis B hc.1 hcW h1).1

/-- **the parameter pieces shrink** -/
theorem point (hm : d ∈ Mrep) (hr : ∀ p, ¬Renorm d p) :
    ∃ Θ W α,
      Base Θ W α ∧
        d ∈ W ∧ (∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) ∧ ⋂ n, Q Θ W n d = { d } :=
  by
  obtain ⟨Θ, W, α, B, hd, n, t, t', r, R⟩ := exists_base hm
  have hs : ∃ r, (∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r) ∧ RootOff W r :=
    ⟨r, R.clo, rootOff B R⟩
  have hdQ : d ∈ ⋂ n, Q Θ W n d := mem_iInter.2 fun n => B.Q_mem hd hm n
  exact
    ⟨Θ, W, α, B, hd, (exh B hd hm hr hs).1,
      (core_of exh exTimes transfer B hd hm hr hs).eq_singleton_of_mem hdQ⟩

/-- **traps**: small parameter pieces with finitely many points of `M` on the frontier -/
theorem traps (hm : d ∈ Mrep) (hr : ∀ p, ¬Renorm d p) :
    ∃ Θ W α,
      Base Θ W α ∧
        d ∈ W ∧
          ∀ δ > 0,
            ∃ m,
              closure (Q Θ W m d) ⊆ ball d δ ∧
                closure (Q Θ W m d) ⊆ W ∧
                  IsCompact (closure (Q Θ W m d)) ∧
                    IsOpen (Q Θ W m d) ∧
                      d ∈ Q Θ W m d ∧ (M ∩ frontier (Q Θ W m d)).Finite :=
  by
  obtain ⟨Θ, W, α, B, hd, hcl, hpt⟩ := point hm hr
  have hK : ∀ m, IsCompact (closure (Q Θ W m d)) := fun m =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (B.bdd.subset (Base.Q_W _)).closure
  have hdir : Directed (· ⊇ ·) fun m => closure (Q Θ W m d) :=
    Antitone.directed_ge fun a b h => closure_mono (B.Q_anti hd hm h)
  have h1 : ⋂ m, closure (Q Θ W m d) ⊆ {d} := by
    rw [← hpt]; exact
      subset_iInter fun n => by
        obtain ⟨m, hm'⟩ := hcl n
        exact (iInter_subset _ m).trans hm'
  refine ⟨Θ, W, α, B, hd, fun δ hδ => ?_⟩
  obtain ⟨m, hm'⟩ :=
    exists_subset_nhds_of_isCompact hdir hK
      ((isOpen_ball.inter B.opn).mem_nhdsSet.2
        (h1.trans (singleton_subset_iff.2 ⟨mem_ball_self hδ, hd⟩)))
  have h2 := hm'.trans inter_subset_right
  exact
    ⟨m, hm'.trans inter_subset_left, h2, hK m, B.Q_open m, B.Q_mem hd hm m,
      B.trap_fin hd hm h2⟩

/-- **`M` is locally connected at the nonrenormalizable parameters in `Mrep`** -/
theorem core_lc (d : M) (hm : (d : ℂ) ∈ Mrep) (hr : ∀ p, ¬ Renorm d p) : LCAt d := by
  obtain ⟨Θ, W, α, -, -, h⟩ := traps hm hr
  refine Bd.lcAt_of_traps Btt.conn_M d fun δ hδ => ?_
  obtain ⟨m, h1, -, -, h4, h5, h6⟩ := h δ hδ
  exact ⟨_, h4.mem_nhds h5, subset_closure.trans h1, h6⟩

end MLC.Yoc
