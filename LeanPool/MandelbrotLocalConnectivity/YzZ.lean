/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzW
public import LeanPool.MandelbrotLocalConnectivity.YzX
public import LeanPool.MandelbrotLocalConnectivity.YzY

/-! # Transfer (`transfer`)

Paper proof: `notes-review/Yoccoz-proof.md`, section 10. `Z_k(c) = H_c⁻¹(f_c^k(c))` maps `Q_{n+k}`
to `P_n(d; w)` and `Q_{n+r+k}` to the inner piece; over the ring it is locally quasiconformal with
a constant that does not depend on `k` (`exists_mqc`, `Stg.simple`), and has
at most `N k` points in each fiber (`Stg.count`). So `ring_sum` applies to `⋂ Q_n`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

lemma own_diff (k : ℕ) : Differentiable ℂ fun c : ℂ => (f c)^[k] c := fun c =>
  DifferentiableAt.comp (g := fun p : ℂ × ℂ => (f p.1)^[k] p.2) (f := fun c : ℂ => (c, c)) c
    (iter_an k (c, c)).differentiableAt (differentiableAt_id.prodMk differentiableAt_id)

lemma tail_div {S : Set ℕ} {a : ℕ → ℝ} (h : ¬Summable fun k : S => a k) (m : ℕ) :
    ¬Summable fun k : {k ∈ S | m ≤ k} => a k := fun h' =>
  h (by
      have h1 : Summable ({k ∈ S | m ≤ k}.indicator a) :=
        summable_subtype_iff_indicator.1 h'
      refine summable_subtype_iff_indicator.2 ((summable_congr_cofinite ?_).1 h1)
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop m] with k hk
      by_cases hkS : k ∈ S
      · rw [indicator_of_mem hkS,
          indicator_of_mem (show k ∈ {k ∈ S | m ≤ k} from ⟨hkS, hk⟩)]
      · rw [indicator_of_notMem hkS,
          indicator_of_notMem fun h : k ∈ {k ∈ S | m ≤ k} => hkS h.1])

/-- the transferred critical value -/
def Zk (ψ : ℂ → ℂ) (Mo : Transport.Motion) (k : ℕ) (c : ℂ) : ℂ := (Mo.H (ψ c)).symm ((f c)^[k] c)

section
variable {Θ : Finset ℝ} {W U : Set ℂ} {α : ℂ → ℂ} {d c : ℂ} {n s k j m : ℕ} {ψ : ℂ → ℂ}
  {Mo : Transport.Motion}

lemma Zk_cont (X : Ext Θ α U d s ψ Mo) : ContinuousOn (Zk ψ Mo k) U := fun _ hc =>
  (ContinuousAt.comp (g := fun p : ℂ × ℂ => (Mo.H p.1).symm p.2) (f := fun c =>
      (ψ c, (f c)^[k] c))
      (Mo.cont_symm.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨X.ball hc, mem_univ _⟩))
      ((X.diff.differentiableAt (X.opn.mem_nhds hc)).continuousAt.prodMk
        (own_diff k).continuous.continuousAt)).continuousWithinAt

lemma Zk_eq : Mo.H (ψ c) (Zk ψ Mo k c) = (f c)^[k] c := (Mo.H (ψ c)).apply_symm_apply _

lemma Zk_G (X : Ext Θ α U d s ψ Mo) (B : Base Θ W α) (hUW : U ⊆ W) (hc : c ∈ U)
    (hj : j ≤ s) : Zk ψ Mo k c ∈ G Θ j d ↔ (f c)^[k] c ∈ G Θ j c := by
  rw [← X.G_iff B hUW hc hj, Zk_eq]

/-- `Z_k` maps `Q_m` into the piece of depth `j ≤ m - k` -/
lemma Zk_maps (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (X : Ext Θ α U d s ψ Mo)
    (hUW : U ⊆ W) (hQ : Q Θ W m d ⊆ U) (hj : j ≤ s) (hjk : j + k ≤ m) (hc : c ∈ Q Θ W m d) :
    Zk ψ Mo k c ∈ P Θ j d ((f d)^[k] d) :=
  by
  have e : Zk ψ Mo k d = (f d)^[k] d := (Mo.H (ψ d)).injective (by rw [Zk_eq, X.id_at])
  have h1 : IsPreconnected (Zk ψ Mo k '' Q Θ W m d) :=
    isPreconnected_connectedComponentIn.image _ ((Zk_cont X).mono hQ)
  refine
    h1.subset_connectedComponentIn (e ▸ mem_image_of_mem _ (B.Q_mem hd hm m)) ?_
      (mem_image_of_mem _ hc)
  rintro _ ⟨x, hx, rfl⟩ h
  exact B.iter_off hd hm hx hjk ((Zk_G X B hUW (hQ hx) hj).1 h)
end

/-- the constant of `exists_mqc` -/
def LocC (ρ H : ℝ) : Prop :=
  ∀ (N : Transport.Motion) (ψ p : ℂ → ℂ) (U O : Set ℂ),
    IsOpen U →
      DifferentiableOn ℂ ψ U →
        InjOn ψ U →
          ψ '' U = ball 0 1 →
            DifferentiableOn ℂ p U →
              IsOpen O →
                O ⊆ U →
                  (∀ c ∈ O,
                      ‖ψ c‖ < ρ ∧
                        deriv (fun c' => p c' - N.H (ψ c') ((N.H (ψ c)).symm (p c))) c ≠
                          0) →
                    ∀ c ∈ O,
                      ∃ ε > 0,
                        ball c ε ⊆ O ∧
                          Gehr.MQc (ball c ε) (fun c => (N.H (ψ c)).symm (p c)) H

section
variable {Θ : Finset ℝ} {W A : Set ℂ} {α : ℂ → ℂ} {d y z : ℂ} {n r k : ℕ} {ψ : ℂ → ℂ}
  {Mo : Transport.Motion} {ρ H : ℝ} {w w' : ℂ}

/-- over the ring, `Z_k` is locally quasiconformal -/
lemma Stg.loc_mqc (T : Stg Θ W α d n r k ψ Mo) (hq : LocC ρ H)
    (hR : Rg Θ d n r k = P Θ n d w \ closure (P Θ (n + r) d w'))
    (hρ : ∀ c ∈ Q Θ W (n + k) d, ‖ψ c‖ < ρ) (hQ : Q Θ W (n + k) d ⊆ Q Θ W (n + r) d)
    (hP : IsOpen (P Θ n d w)) (hz : z ∈ Q Θ W (n + k) d)
    (hz' : Zk ψ Mo k z ∈ P Θ n d w \ closure (P Θ (n + r) d w')) :
    ∃ ε > 0, Gehr.MQc (ball z ε) (Zk ψ Mo k) H :=
  by
  have hOo :
    IsOpen (Q Θ W (n + k) d ∩ Zk ψ Mo k ⁻¹' (P Θ n d w \ closure (P Θ (n + r) d w'))) :=
    ((Zk_cont T.X).mono hQ).isOpen_inter_preimage (T.B.Q_open _) (hP.sdiff isClosed_closure)
  obtain ⟨ε, hε, -, h3⟩ :=
    hq Mo ψ (fun c => (f c)^[k] c) (Q Θ W (n + r) d) _ T.X.opn T.X.diff T.X.inj T.X.img
      (own_diff k).differentiableOn hOo (inter_subset_left.trans hQ)
      (fun c hc =>
        ⟨hρ c hc.1, T.simple (x := Zk ψ Mo k c) (by rw [hR]; exact hc.2) hc.1 Zk_eq.symm⟩)
      z ⟨hz, hz'⟩
  exact ⟨ε, hε, h3⟩

lemma Stg.loc_count (T : Stg Θ W α d n r k ψ Mo)
    (hR : Rg Θ d n r k = P Θ n d w \ closure (P Θ (n + r) d w'))
    (hy : y ∈ P Θ n d w \ closure (P Θ (n + r) d w')) :
    {z ∈ Q Θ W (n + k) d | Zk ψ Mo k z = y}.encard ≤
      {x ∈ P Θ (n + k) d d | (f d)^[k] x = y}.encard :=
  by
  refine
    (encard_le_encard (s := {z ∈ Q Θ W (n + k) d | Zk ψ Mo k z = y}) (t :=
          {c | c ∈ Q Θ W (n + k) d ∧ (f c)^[k] c = Mo.H (ψ c) y}) fun z hz =>
          ⟨hz.1, ?_⟩).trans
      (T.count (x := y) (by rw [hR]; exact hy))
  have := Zk_eq (ψ := ψ) (Mo := Mo) (k := k) (c := z)
  rw [hz.2] at this; exact this.symm
end

/-- **Transfer** -/
theorem transfer : Transfer := fun {Θ W α d n r w w' S N} B hd hm hcl T => by
  obtain ⟨m₁, hm₁⟩ := hcl (n + r)
  obtain ⟨ψ, Mo, X⟩ := B.Q_ext hd hm (n + r)
  have hUW : Q Θ W (n + r) d ⊆ W := Base.Q_W _
  have hbd : ∀ m, Bornology.IsBounded (Q Θ W m d) := fun m => B.bdd.subset (Base.Q_W _)
  have hcpt : ∀ m, IsCompact (closure (Q Θ W m d)) := fun m =>
      Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbd m).closure
  have hS := B.pz hd hm.1
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter hS.zero_fill 1
  have hPw : P Θ (n + r) d w' ⊆ P Θ n d w := subset_closure.trans T.ring
  have hPn : ∀ k ∈ S, P Θ n d ((f d)^[k] d) = P Θ n d w := fun k hk => Pz.P_same (hPw (T.hit k hk))
  have hPr : ∀ k ∈ S, P Θ (n + r) d ((f d)^[k] d) = P Θ (n + r) d w' := fun k hk => Pz.P_same
      (T.hit k hk)
  rcases S.eq_empty_or_nonempty with hSe | ⟨k₀, hk₀⟩
  · exact (T.div (by subst hSe; exact summable_empty)).elim
  have hUb : Bornology.IsBounded (P Θ n d w) := by rw [← hPn k₀ hk₀]; exact hS.P_bdd (Prim.fill_iter
    hdK k₀)
  -- a disk that contains `ψ(Q_{n+k})` for the large `k`
  obtain ⟨ρ, hρ, hψρ⟩ : ∃ ρ < 1, ∀ c ∈ closure (Q Θ W m₁ d), ‖ψ c‖ < ρ := by
    obtain ⟨c₀, h1, h2⟩ := (hcpt m₁).exists_isMaxOn ⟨d, subset_closure (B.Q_mem hd hm m₁)⟩
        (X.diff.continuousOn.mono hm₁).norm
    have h3 : ‖ψ c₀‖ < 1 := mem_ball_zero_iff.1 (X.ball (hm₁ h1))
    exact ⟨(‖ψ c₀‖ + 1) / 2, by linarith, fun c hc => by have : ‖ψ c‖ ≤ ‖ψ c₀‖ := h2 hc; linarith⟩
  obtain ⟨H, hH, hψH⟩ := exists_mqc (Near.schottky Uz.planeUnif) hρ
  have hle : ∀ {k}, k ∈ {k ∈ S | m₁ ≤ k} → closure (Q Θ W (n + k) d) ⊆ closure (Q Θ W m₁ d) :=
      fun {k} hk => closure_mono (B.Q_anti hd hm (by have := hk.2; omega))
  have hStg : ∀ k ∈ {k ∈ S | m₁ ≤ k}, Stg Θ W α d n r k ψ Mo := fun k hk => ⟨B, hd, hm,
      T.unb k hk.1, T.tame k hk.1, (hle hk).trans hm₁, X⟩
  have hRg : ∀ k ∈ S, Rg Θ d n r k = P Θ n d w \ closure (P Θ (n + r) d w') := fun k hk => by rw
      [Rg, hPn k hk, hPr k hk]
  have hQU : ∀ {k}, k ∈ {k ∈ S | m₁ ≤ k} → Q Θ W (n + k) d ⊆ Q Θ W (n + r) d := fun hk =>
      subset_closure.trans ((hle hk).trans hm₁)
  -- the inner piece
  have hin : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ z ∈ Q Θ W (n + r + k) d, Zk ψ Mo k z ∈ closure (P Θ (n + r)
      d w') := fun k hk z hz => by
    have := Zk_maps B hd hm X hUW (j := n + r) (k := k) (B.Q_anti hd hm (by omega)) (by omega)
        le_rfl hz
    rw [hPr k hk.1] at this; exact subset_closure this
  obtain ⟨R, hR⟩ := (hbd 0).exists_norm_le
  -- the continuum
  have hF : IsPreconnected (⋂ m, Q Θ W m d) := by
    have e : ⋂ m, Q Θ W m d = ⋂ m, closure (Q Θ W m d) := Subset.antisymm (iInter_mono fun m =>
        subset_closure) (subset_iInter fun m => by
      obtain ⟨m', hm'⟩ := hcl m; exact (iInter_subset _ m').trans hm')
    rw [e]
    exact TauCeti.isPreconnected_iInter_of_directed (Antitone.directed_ge fun a b h =>
        closure_mono (B.Q_anti hd hm h)) (fun m => hcpt m) fun m =>
        isPreconnected_connectedComponentIn.closure
  have hdiv : ¬ Summable fun k : {k ∈ S | m₁ ≤ k} => (1 : ℝ) / N k := tail_div (a :=
      fun k => (1 : ℝ) / N k) T.div m₁
  have hR0 : 0 < max R 0 + 1 := by positivity
  have hK : IsCompact (closure (P Θ (n + r) d w')) := Metric.isCompact_of_isClosed_isBounded
      isClosed_closure (hUb.subset T.ring)
  have hVR : ∀ k ∈ {k ∈ S | m₁ ≤ k}, Q Θ W (n + k) d ⊆ ball 0 (max R 0 + 1) := fun k _ z hz => by
    have := hR z (B.Q_anti hd hm (Nat.zero_le _) hz)
    rw [mem_ball_zero_iff]; linarith [le_max_left R 0]
  have hZ : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ContinuousOn (Zk ψ Mo k) (closure (Q Θ W (n + k) d)) :=
      fun k hk => (Zk_cont X).mono ((hle hk).trans hm₁)
  have hfr : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ z ∈ frontier (Q Θ W (n + k) d), Zk ψ Mo k z ∉ P Θ n d w :=
      fun k hk z hz h => by
    rw [(B.Q_open _).frontier_eq] at hz
    exact connectedComponentIn_subset _ _ h ((Zk_G X B hUW (hm₁ (hle hk hz.1)) (by omega)).2
        ((hStg k hk).bdy hz.1 hz.2))
  have hFV : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ z ∈ ⋂ m, Q Θ W m d, z ∈ Q Θ W (n + k) d ∧ Zk ψ Mo k z ∈
      closure (P Θ (n + r) d w') := fun k hk z hz => by
    rw [mem_iInter] at hz
    exact ⟨hz _, hin k hk z (hz _)⟩
  have hqc : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ z ∈ Q Θ W (n + k) d, Zk ψ Mo k z ∈ P Θ n d w → Zk ψ Mo k z
      ∉ closure (P Θ (n + r) d w') → ∃ ε > 0, Gehr.MQc (ball z ε) (Zk ψ Mo k) H :=
      fun k hk z hz h1 h2 =>
    (hStg k hk).loc_mqc hψH (hRg k hk.1) (fun c hc => hψρ c (hle hk (subset_closure hc))) (hQU hk)
        hS.P_open hz ⟨h1, h2⟩
  have hN : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ y ∈ P Θ n d w, y ∉ closure (P Θ (n + r) d w')
      → {z ∈ Q Θ W (n + k) d | Zk ψ Mo k z = y}.encard ≤ N k := fun k hk y hy hy' =>
    ((hStg k hk).loc_count (hRg k hk.1) ⟨hy, hy'⟩).trans (T.deg k hk.1 y hy)
  have hdis : ∀ k ∈ {k ∈ S | m₁ ≤ k}, ∀ k' ∈ {k ∈ S | m₁ ≤ k}, k < k' → ∀ z ∈ Q Θ W (n + k') d,
      Zk ψ Mo k z ∈ closure (P Θ (n + r) d w') := fun k hk k' hk' hlt z hz =>
    hin k hk z (B.Q_anti hd hm (by have := T.sep k hk.1 k' hk'.1 hlt; omega) hz)
  exact ring_sum (V := fun k => Q Θ W (n + k) d) (Z := Zk ψ Mo) hF hR0 (zero_le_one.trans hH)
      hS.P_open hUb hK T.ring (fun k _ => B.Q_open _) hVR hZ hfr hFV hqc hN hdis hdiv

end MLC.Yoc
