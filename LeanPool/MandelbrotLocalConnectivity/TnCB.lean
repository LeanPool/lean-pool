/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnCA
public import LeanPool.MandelbrotLocalConnectivity.TnDA
public import LeanPool.MandelbrotLocalConnectivity.TnAD

/-! # The tuning data, package C, II: `CoCompact` and `Semi`

Paper proof: `notes-review/TunPackages-proof.md`, C.
* `co_iff`: the copy without its root in terms of `closure S_c`;
* `coCompact : Tun.CoCompact`: **a small copy is compact**;
* `semi : Tun.Semi`: **the little filled Julia set is upper semicontinuous over the copy**, at the
  points other than the root.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.WakeD
open MLC.Tun (Po Co Kn)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open MLC.FinOrb (Gr)
open MLC.Thurston (z)
open MLC.Crossing (cut)

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

lemma s4_eq {y y' α e : ℂ} {U' U : Set ℂ} (D : Data Rb c n y t t' y' α U' U e) :
    S4 n t t' c = Sec' (Rb c) n y y' t t' ∧
      E4 n t t' c =
        ry (Rb c) y t ∪ ry (Rb c) y t' ∪
          (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) :=
  by
  have e5 :
    E4 n t t' c =
      ry (Rb c) y t ∪ ry (Rb c) y t' ∪
        (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) :=
    by rw [E4, ld_eq D.crit.land, ld_eq D.crit.land', ld_eq D.pull.land, ld_eq D.pull.land']
  exact ⟨by rw [S4, e5]; rfl, e5⟩

/-- the closures of `Fib.piece` and of `S_c` have the same points in `K(f_c)` -/
lemma piece_iff (P : Po n t t' r) (hc : c ∈ M) (hw : c ∈ WP Phi t t' r) {x : ℂ}
    (hx : x ∈ fill c) :
    x ∈ closure (piece Rb (four n t t') (mid n t t') c) ↔ x ∈ closure (S4 n t t' c) :=
  by
  obtain ⟨y, y', α, U', U, e, D, -⟩ := data4 P hc hw
  rw [(s4_eq D).1]
  exact
    ⟨fun h =>
      closure_mono (hyps.piece_sub hc D.crit D.pull.mem' D.pull.land D.pull.land') h,
      fun h => hyps.closure_piece hc D.crit D.pull hx h⟩

lemma z_fill (hc : c ∈ M) (m : ℕ) : z c m ∈ fill c := Prim.fill_iter (w := 0) hc m

lemma wp_off (P : Po n t t' r) (hw : c ∈ WP Phi t t' r) :
    c ∉ cut Phi t t' r ∧ c ∉ connectedComponentIn (cut Phi t t' r)ᶜ 0 :=
  by
  refine
    ⟨connectedComponentIn_subset _ _ hw, fun h => zero_not itf.boe (pair P) (wp_sub' P ?_)⟩
  have h0 : (0 : ℂ) ∈ (cut Phi t t' r)ᶜ := by by_contra h1; rw
      [connectedComponentIn_eq_empty h1] at h; exact h
  rw [WP, connectedComponentIn_eq hw, ← connectedComponentIn_eq h];
  exact mem_connectedComponentIn h0

lemma root_not (P : Po n t t' r) : r ∉ WP Phi t t' r := fun h => (wp_off P h).1 (Or.inr rfl)

/-- **The copy without its root** -/
theorem co_iff (P : Po n t t' r) (hc : c ∈ M) (hr : c ≠ r) :
    c ∈ Co n t t' r ↔
      c ∈ WP Phi t t' r ∧ ∀ k : ℕ, z c (k * n + 1) ∈ closure (S4 n t t' c) :=
  by
  constructor
  · intro h
    have hw := copy_wake P h hr
    exact ⟨hw, fun k => (piece_iff P hc hw (z_fill hc _)).1 ((h.2.resolve_left hr).2.2 k)⟩
  · rintro ⟨hw, h⟩
    exact
      ⟨hc,
        Or.inr
          ⟨(wp_off P hw).1, (wp_off P hw).2, fun k =>
            (piece_iff P hc hw (z_fill hc _)).2 (h k)⟩⟩

lemma z_cont (m : ℕ) : Continuous fun c : ℂ => z c m :=
  (joint m).comp (by fun_prop : Continuous fun c : ℂ => (c, (0 : ℂ)))

/-- a limit in `M` of points of the wake is in the wake or the root -/
lemma wake_lim (P : Po n t t' r) (hc : c ∈ M) (hr : c ≠ r)
    (h : c ∈ closure (WP Phi t t' r)) : c ∈ WP Phi t t' r :=
  by
  have hcut : c ∉ cut Phi t t' r := fun h1 =>
    hr
      (by
        have h2 : c ∈ M ∩ cut Phi t t' r := ⟨hc, h1⟩
        rwa [(line_cut itf.ext P.root_mem P.lands P.lands').2] at h2)
  have ho :=
    (Crossing.isClosed_cut itf.ext P.lands P.lands').isOpen_compl.connectedComponentIn (x :=
      c)
  obtain ⟨v, h1, h2⟩ := mem_closure_iff.1 h _ ho (mem_connectedComponentIn hcut)
  rw [WP, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1];
  exact mem_connectedComponentIn hcut

theorem co_closed (P : Po n t t' r) : IsClosed (Co n t t' r) :=
  by
  refine isClosed_of_closure_subset fun c hc => ?_
  have hM : c ∈ M := closure_minimal (fun b (hb : b ∈ Co n t t' r) => hb.1) isClosed_M hc
  by_cases hr : c = r
  · exact
      ⟨hM, Or.inl hr⟩
        -- only points other than the root matter
  have hne : ∀ᶠ b in 𝓝 c, b ≠ r := isOpen_ne.mem_nhds hr
  have hf : ∃ᶠ b in 𝓝 c, b ∈ Co n t t' r := mem_closure_iff_frequently.1 hc
  have hw : c ∈ WP Phi t t' r :=
    wake_lim P hM hr
      (mem_closure_iff_frequently.2
        ((hf.and_eventually hne).mono fun b (hb : b ∈ Co n t t' r ∧ b ≠ r) =>
          copy_wake P hb.1 hb.2))
  refine (co_iff P hM hr).2 ⟨hw, fun k => ?_⟩
  by_contra h
  have h1 := far P hM hw (z_fill hM _) h
  have h2 : Tendsto (fun b : ℂ => (b, z b (k * n + 1))) (𝓝 c) (𝓝 (c, z c (k * n + 1))) :=
    (continuous_id.prodMk (z_cont _)).tendsto c
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ :=
    ((hf.and_eventually hne).and_eventually (h2.eventually h1)).exists
  exact b3 b1.1 (((co_iff P b1.1 b2).1 b1).2 k)

/-- **A small copy is compact.** -/
theorem coCompact : Tun.CoCompact := fun _ _ _ _ P =>
  (isCompact_of_isClosed_isBounded isClosed_M
        (isBounded_closedBall.subset M_subset)).of_isClosed_subset
    (co_closed P) fun _ h => h.1

/-- the little filled Julia set in terms of `S_c` -/
theorem kn_iff (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {x : ℂ} :
    x ∈ Kn c n ↔
      f c x ∈ fill c ∧ ∀ k : ℕ, ((f c)^[n])^[k] (f c x) ∈ closure (S4 n t t' c) :=
  by
  obtain ⟨y, y', α, U', W, e, β, Z⟩ := exists_zero P hc hr
  obtain ⟨U, D⟩ := Z.D
  obtain ⟨V, hV⟩ := Z.ql
  rw [kn_of Z.hn hV Z.zero Z.conn, Z.pre, (s4_eq D).1]
  change f c x ∈ Kf (f c)^[n] U' ↔ _
  rw [D.Kf]; rfl

lemma fill_two (hc : c ∈ M) {x : ℂ} (h : f c x ∈ fill c) : x ∈ closedBall (0 : ℂ) 2 :=
  by
  rw [mem_closedBall_zero_iff]
  by_contra! h1
  have hc2 : ‖c‖ ≤ 2 := by simpa using M_subset hc
  set δ := ‖x‖ - 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have h2 : ∀ k : ℕ, 2 + δ * k ≤ ‖(f c)^[k] x‖ ∧ 2 + δ ≤ ‖(f c)^[k] x‖ := fun k => by
    induction k with
    | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, δ]; constructor <;> linarith
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      have h3 : ‖(f c)^[k] x‖ ^ 2 - 2 ≤ ‖(f c)^[k + 1] x‖ :=
        by
        rw [Function.iterate_succ_apply', ← norm_pow]
        have := norm_sub_le (((f c)^[k] x) ^ 2 + c) c
        rw [add_sub_cancel_right] at this
        change _ ≤ ‖((f c)^[k] x) ^ 2 + c‖
        linarith
      set m := ‖(f c)^[k] x‖
      have h4 : m + δ ≤ m ^ 2 - 2 := by nlinarith
      push_cast
      constructor <;> linarith
  obtain ⟨B, hB⟩ :=
    (show Bornology.IsBounded (range fun k => (f c)^[k] (f c x)) from h).exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt (B / δ)
  have h3 := hB _ ⟨k, rfl⟩
  simp only [← Function.iterate_succ_apply] at h3
  have h4 := (h2 (k + 1)).1
  rw [div_lt_iff₀ hδ] at hk
  push_cast at h4
  nlinarith

/-- escaping is an open condition in the point and the parameter -/
lemma esc_near {x : ℂ} (h : f c x ∉ fill c) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c, x), f q.1 q.2 ∉ fill q.1 :=
  by
  have hfc : Continuous fun q : ℂ × ℂ => f q.1 q.2 := by simpa using joint 1
  have h0 : 0 < Gr c (f c x) := Gr_pos h
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℝ, ∀ q, G q = Gr q.1 (f q.1 q.2) := ⟨_, fun _ => rfl⟩
  have h3 : Continuous G :=
    (LitRen.Gr_joint.comp (continuous_fst.prodMk hfc)).congr fun q => (hG q).symm
  have h1 : 0 < G (c, x) := by rw [hG]; exact h0
  filter_upwards [(h3.tendsto (c, x)).eventually (lt_mem_nhds h1)] with q hq h5
  have h6 : Gr q.1 (f q.1 q.2) = 0 := Gr_fill h5
  rw [hG, h6] at hq; exact lt_irrefl _ hq

/-- **Upper semicontinuity of the little filled Julia set** -/
theorem semi : Tun.Semi := fun n t t' r P c hc hr O hO hK =>
  by
  have hM := hc.1
  have hw := copy_wake P hc hr
  have key :
    ∀ᶠ b in 𝓝 c, ∀ x ∈ closedBall (0 : ℂ) 2 \ O, b ∈ Co n t t' r → b ≠ r → x ∉ Kn b n :=
    by
    refine
      ((isCompact_closedBall (0 : ℂ) 2).diff hO).eventually_forall_of_forall_eventually
        (P := fun b x => b ∈ Co n t t' r → b ≠ r → x ∉ Kn b n) fun x hx => ?_
    have h1 : x ∉ Kn c n := fun h => hx.2 (hK h)
    have hfc : Continuous fun q : ℂ × ℂ => f q.1 q.2 := by simpa using joint 1
    rw [kn_iff P hc hr, not_and_or, not_forall] at h1
    by_cases h2 : f c x ∈ fill c
    · obtain ⟨k, hk⟩ := h1.resolve_left (not_not.2 h2)
      have h3 : ((f c)^[n])^[k] (f c x) ∈ fill c := by
        rw [← Function.iterate_mul]
        exact Prim.fill_iter h2 _
      have h4 : Continuous fun q : ℂ × ℂ => (q.1, ((f q.1)^[n])^[k] (f q.1 q.2)) := by
        refine continuous_fst.prodMk ?_
        simp only [← Function.iterate_mul]
        exact (joint (n * k)).comp (continuous_fst.prodMk hfc)
      filter_upwards [(h4.tendsto (c, x)).eventually (far P hM hw h3 hk)] with q a1 a2 a3 a4
      exact a1 a2.1 (((kn_iff P a2 a3).1 a4).2 k)
    · filter_upwards [esc_near h2] with q a1 a2 a3 a4 using a1 ((kn_iff P a2 a3).1 a4).1
  filter_upwards [nhdsWithin_le_nhds key, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hr),
    self_mem_nhdsWithin] with b h1 h2 h3 x hx
  by_contra hxO
  exact h1 x ⟨fill_two h3.1 ((kn_iff P h3 h2).1 hx).1, hxO⟩ h3 h2 hx

end MLC.Tn
