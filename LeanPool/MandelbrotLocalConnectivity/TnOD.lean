/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOC
public import LeanPool.MandelbrotLocalConnectivity.GehrTop

/-! # The tuning data, package O, IV: the satellite letters, the centers, Milnor's copies

Paper proof: `notes-review/TunPackages-proof.md`, O5 and O6.
* `RR T i`: the rotation number in `[-1/2, 1/2]` at the root of a satellite letter;
* **`Sys.satTuning : SatTuning T (RR T) Rb`**, `Sys.half`;
* `Sys.copies`, `Sys.cover`, **`Sys.allCenters`**. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned Kn)
open MLC.Prim (fill comp_snoc wordPeriod_snoc)
open MLC.Pseudo (Lands)
open MLC.Annul (wordPeriod_pos)
open MLC.Btt (Phi Rb Yb)

variable {n m p q : ℕ} {t t' s s' : ℝ} {r u c β : ℂ} {U V N : Set ℂ} {ψ : ℂ → ℂ}

lemma HDat.via (hn : 0 < n) {y : M} (D : HDat c n y U V N ψ β) :
    HybVia ψ (f c)^[n] (Kf (f c)^[n] U) y :=
  by
  obtain ⟨H, hH⟩ := D.mqc
  have A := D.dat
  exact
    ⟨N, H, A.opN, A.sub, A.cont, A.inj, hH.met,
      (ae_restrict_iff' A.opN.measurableSet).2 D.pos, A.conj, A.img,
      (ae_restrict_iff' (K_compact hyps.riem hn A.ql).isClosed.measurableSet).2 D.hol⟩

lemma dat_zero {y : ℂ} (hn : 0 < n) (A : Lev.Dat Rb c n y U V N ψ β) : ψ 0 = 0 :=
  by
  have h2 := A.sub (Kf_maps A.zero)
  have hO : IsOpen (N ∩ (f c)^[n] ⁻¹' N) :=
    A.opN.inter (A.opN.preimage (Pseudo.f_iter_diff c n).continuous)
  exact
    Lev.crit_zero (g := (f c)^[n]) (N := N ∩ (f c)^[n] ⁻¹' N) (y := y)
      (hO.mem_nhds ⟨A.sub A.zero, h2⟩) (A.cont.continuousAt (A.opN.mem_nhds (A.sub A.zero)))
      (A.inj.mono inter_subset_left) (fun z => Pseudo.f_iter_even c z hn) fun z hz =>
      A.conj z hz.1 hz.2

/-- the class of a parameter of the main cardioid gives an attracting cycle -/
lemma att_of (hn : 0 < n) {y : M} (hy : (y : ℂ) ∈ Card) (D : HDat c n y U V N ψ β) :
    c ∈ Att := by
  obtain ⟨x, h1, h2⟩ := hy
  have hx : IsCycle (y : ℂ) 1 x (deriv (f y) x) :=
    ⟨one_pos, Function.minimalPeriod_eq_one_iff_isFixedPt.2 h1, by
      rw [Function.iterate_one]⟩
  obtain ⟨ζ, -, -, h3, h4⟩ :=
    hyb_cycle Gehr.hybHol (D.via hn) (fun z hz => Kf_maps hz) (Pseudo.f_iter_diff c n) hx h2
  have h3 := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h3
  rw [Function.iterate_one] at h4
  exact ⟨n, hn, ζ, h3, by rw [h4]; exact h2⟩

lemma card_conn : IsPreconnected (Subtype.val ⁻¹' Card : Set M) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h1 : Card ⊆ M := by
    rw [PrimCopy.card_eq]; rintro _ ⟨l, hl, rfl⟩; exact cardioid_mem (mem_ball_zero_iff.1 hl).le
  rw [Subtype.image_preimage_coe, inter_eq_right.2 h1, PrimCopy.card_eq]
  refine (convex_ball _ _).isPreconnected.image _ (Continuous.continuousOn ?_)
  unfold Chart.cardioid; fun_prop

lemma quarter_card : q4 ∈ closure (Subtype.val ⁻¹' Card : Set M) := by
  rw [closure_subtype]
  have h1 : Card ⊆ M := by
    rw [PrimCopy.card_eq]; rintro _ ⟨l, hl, rfl⟩; exact cardioid_mem (mem_ball_zero_iff.1 hl).le
  rw [Subtype.image_preimage_coe, inter_eq_right.2 h1]; exact PrimCopy.quarter_closure

open Classical in
/-- the rotation number at the root of a satellite letter -/
def RR (T : TuningData) (i : T.P) : ℝ :=
  if h : ∃ l : ℂ, IsPrimitiveRoot l (T.period i) ∧ T.root [i] = Chart.cardioid l then
    arg h.choose / (2 * Real.pi)
  else 0

lemma rr_spec {T : TuningData} {i : T.P}
    (h : ∃ l : ℂ, IsPrimitiveRoot l (T.period i) ∧ T.root [i] = Chart.cardioid l) :
    IsPrimitiveRoot (Chart.e (RR T i)) (T.period i) ∧
      T.root [i] = Chart.cardioid (Chart.e (RR T i)) :=
  by
  have h1 := h.choose_spec
  have h2 : ‖h.choose‖ = 1 := h1.1.norm'_eq_one (by have := T.two_le_period i; omega)
  have e : Chart.e (RR T i) = h.choose :=
    by
    have h3 := norm_mul_exp_arg_mul_I h.choose
    rw [h2, ofReal_one, one_mul] at h3
    rw [RR, dite_eq_left h, Chart.e]
    conv_rhs => rw [← h3]
    congr 1
    have := Real.pi_ne_zero
    push_cast; field_simp
  rw [e]; exact h1

lemma rr_half (T : TuningData) (i : T.P) : |RR T i| ≤ 1 / 2 := by
  unfold RR
  split_ifs with h
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity)]
    linarith [abs_arg_le_pi h.choose]
  · rw [abs_zero]; norm_num

namespace Sys
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a')
include S

lemma rot (i : T.P) (hi : T.satellite i) :
    IsPrimitiveRoot (Chart.e (RR T i)) (T.period i) ∧
      T.root [i] = Chart.cardioid (Chart.e (RR T i)) :=
  rr_spec (sat_root (S.po i) (S.max i) ((S.sat i).1 hi))

/-- hybrid data for a letter -/
lemma letter (i : T.P) {y : M} (hy : (y : ℂ) ≠ 1 / 4 ∨ ¬T.satellite i) :
    ∃ U V N ψ β, HDat (T.τ i y : M) (T.period i) y U V N ψ β :=
  by
  obtain ⟨U, V, N, ψ, β, D, -⟩ :=
    hdat_all (S.po i) (S.tu i) (hy.imp_right fun h h1 => h ((S.sat i).2 h1))
  exact ⟨U, V, N, ψ, β, D⟩

/-- **the tuning maps of the letters are simple tunings** -/
theorem simple (i : T.P) : SimpleTuning Rb (T.τ i) (T.period i) :=
  by
  have hn := T.two_le_period i
  have hn0 : 0 < T.period i := by omega
  have h0q : ((⟨0, zero_mem_M⟩ : M) : ℂ) ≠ 1 / 4 := by norm_num
  obtain ⟨U, V, N, ψ, β, D⟩ := S.letter i (y := ⟨0, zero_mem_M⟩) (Or.inl h0q)
  have h0 := hres_center hn0 (D.hres hn0)
  refine
    ⟨T.cont i, T.inj i, hn,
      ⟨h0, fun k h1 h2 =>
        Fbr.ren_orbit (renorm_off (S.po i) (S.mem i _) (ne_root h0q)) h1 h2
          (Nat.zero_le _)⟩,
      ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have hc : Continuous fun y : M => ((T.τ i y : M) : ℂ) :=
      continuous_subtype_val.comp (T.cont i)
    have h1 := map_mem_closure hc quarter_card (mapsTo_image _ _)
    refine closure_mono ?_ h1
    refine
      (card_conn.image _ hc.continuousOn).subset_connectedComponentIn
        ⟨⟨0, zero_mem_M⟩, zero_mem_Card, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨U, V, N, ψ, β, D⟩ :=
      S.letter i (y := y)
        (Or.inl fun h => by
          have hy : (y : ℂ) ∈ Card := hy
          rw [h, PrimCopy.card_eq] at hy
          obtain ⟨l, hl, e⟩ := hy
          exact cardioid_ne (mem_ball_zero_iff.1 hl) e)
    exact att_of hn0 hy D
  · obtain ⟨-, -, y, -, -, -, -, -, C, hd⟩ := root_data (S.po i)
    exact ⟨y, C.fix, hd⟩
  · obtain ⟨U, V, N, ψ, β, D⟩ := S.letter i (y := y) (Or.inl hy)
    have A := D.dat
    refine
      ⟨U, V, ψ, β, ql_of_top hyps.riem hn0 A.ql, A.zero, A.conn, D.via hn0, A.mem, A.land,
        fun j k hj hk hjk => ?_⟩
    rcases
      eq_empty_or_nonempty
        ((f (T.τ i y : M))^[j] '' Kf (f (T.τ i y : M))^[T.period i] U ∩
          (f (T.τ i y : M))^[k] '' Kf (f (T.τ i y : M))^[T.period i] U) with
      h | ⟨z, hz⟩
    · exact Or.inl h
    · obtain ⟨e1, e2⟩ := A.rule j hj k hk hjk z hz
      refine
        Or.inr
          ⟨Subset.antisymm (fun w hw => (A.rule j hj k hk hjk w hw).1) ?_, e1.symm.trans e2⟩
      rintro _ rfl
      rw [← e1]; exact hz

theorem satTuning : SatTuning T (RR T) Rb :=
  ⟨fun i _ => S.simple i, fun i hi => (S.rot i hi).2, fun i hi => (S.rot i hi).1⟩

/-- **the copies of the words are Milnor's** -/
theorem copies (hT : Tun.DHT) : Fib.Copies T Phi Rb := fun w hw => by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
  · exact absurd rfl hw
  · rw [List.concat_eq_append]
    obtain ⟨s, s', P, h, -⟩ := S.word hT w i
    exact ⟨_, s, s', _, P, h.img⟩

/-- **every center is in the copy of a letter** -/
theorem cover (hT : Tun.DHT) : Tun.LetterCover T := fun c p hp h hc => by
  have h1 : Function.IsPeriodicPt (f c) p 0 := h
  obtain ⟨t, t', r, P, h2, -⟩ := inCopy c _ rfl (by
    have h3 := h1.minimalPeriod_pos hp
    by_contra h4
    have h5 : Function.minimalPeriod (f c) 0 = 1 := by omega
    have h6 : f c 0 = 0 := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h5
    exact hc (by simpa [f] using h6))
  obtain ⟨m, s, s', u, P₂, h3, h4⟩ := exists_max hT P
  obtain ⟨i, rfl, rfl, rfl, rfl⟩ := S.all _ _ _ _ P₂ h3
  have h5 := h4 h2
  rw [← (S.tu i).img] at h5
  obtain ⟨_, ⟨x, rfl⟩, e⟩ := h5
  exact ⟨i, x, e⟩

/-- **every center is the center of a word** -/
theorem allCenters (hT : Tun.DHT) : AllCenters T :=
  by
  refine Tun.allCenters_of (S.cover hT) fun i x p hp h => ?_
  have hn := T.two_le_period i
  have hn0 : 0 < T.period i := by omega
  have hr := center_ne hp h (S.po i)
  have hx : (x : ℂ) ≠ 1 / 4 := fun e =>
    hr
      (congrArg (fun y => ((T.τ i y : M) : ℂ)) (Subtype.ext e : x = ⟨1 / 4, quarter_mem_M⟩))
  obtain ⟨U, V, N, ψ, β, D⟩ := S.letter i (y := x) (Or.inl hx)
  have A := D.dat
  have h3 := Nat.div_add_mod p (T.period i)
  have h5 := dat_iter A A.zero (p / T.period i)
  by_cases h4 : p % T.period i = 0
  · rw [h4, Nat.add_zero] at h3
    rw [h3, h, dat_zero hn0 A] at h5
    have h6 : 0 < p / T.period i := Nat.pos_of_ne_zero fun h6 => by rw [h6] at h3; omega
    exact ⟨_, h6, by nlinarith, h5.2.symm⟩
  · exfalso
    have h7 :
      (f (T.τ i x : M))^[p % T.period i]
          ((f (T.τ i x : M))^[T.period i * (p / T.period i)] 0) =
        0 :=
      by rw [← Function.iterate_add_apply, Nat.add_comm, h3, h]
    have h8 : (0 : ℂ) = β :=
      (A.rule 0 hn0 _ (Nat.mod_lt _ hn0) (Ne.symm h4) 0 ⟨⟨0, A.zero, rfl⟩, ⟨_, h5.1, h7⟩⟩).1
    have h9 : (f (T.τ i x : M))^[T.period i * (p / T.period i)] 0 = 0 := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed (by rw [h8]; exact A.fix) _
    rw [h9] at h7
    exact
      Fbr.ren_orbit (renorm_off (S.po i) (S.mem i x) hr) (Nat.pos_of_ne_zero h4)
        (Nat.mod_lt _ hn0) (Nat.zero_le _) h7

end Sys

end MLC.Tn
