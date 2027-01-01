/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrF
public import LeanPool.MandelbrotLocalConnectivity.TrG
public import LeanPool.MandelbrotLocalConnectivity.YzCo
public import LeanPool.MandelbrotLocalConnectivity.YzI
public import LeanPool.MandelbrotLocalConnectivity.YzN
public import LeanPool.MandelbrotLocalConnectivity.BdE
public import LeanPool.MandelbrotLocalConnectivity.TnLB
public import LeanPool.MandelbrotLocalConnectivity.TrD

/-! # From `d` to `τ(d)`, VIII: the theorem

Paper proof: `notes-review/Trans-proof.md`. No hypothesis on fibers and no field of `SchFacts` is
used.
* `pieces`: the parameter pieces of a nonrenormalizable `d ∈ Mrep` shrink to `d`, for each base
  with a root (from `Yoc.exh`, `Yoc.exTimes`, `Yoc.transfer`);
* **`trans_tuned`**: if the pieces of `d` shrink and `τ` is the tuning map of a portrait, `M` is
  locally connected at `τ(d) ∈ Mrep`;
* **`ren_words`**, **`ren : Bd.Ren`**: the finitely renormalizable parameters. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS MLC.TnI MLC.Yoc
open MLC.ParamFacts (WP)
open MLC.Tun (Po Co HRes Tuned q4)
open MLC.Thurston (z)
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi Rb Yb)

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {n n₀ m A B : ℕ} {t t' t₀ t₀' φ : ℝ}
  {r r₀ : ℂ} {τ : M → M}

/--
**the parameter pieces shrink** at the nonrenormalizable parameters of `Mrep`, for each base with
a root
-/
theorem pieces {d : ℂ} (B : Base Θ W α) (R : Root Θ W α n t t' r) (hd : d ∈ W)
    (hm : d ∈ Mrep) (hr : ∀ p, ¬Renorm d p) : (⋂ m, Q Θ W m d).Subsingleton :=
  Yoc.core_of exh exTimes transfer B hd hm hr ⟨r, R.clo, Yoc.rootOff B R⟩

lemma inf_of {c : ℂ} (hc : c ∈ Mrep) : Inf c := fun a b hab e =>
  hc.2.2
    (finite_of_per (c := c) (j := a) (k := b - a) (by omega)
      (by
        change (f c)^[b - a] ((f c)^[a] 0) = (f c)^[a] 0
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]; exact e))

lemma notInf_countable : {c : ℂ | ¬ Inf c}.Countable := by
  have h : {c : ℂ | ¬ Inf c} ⊆ ⋃ p : ℕ × ℕ, {c | p.1 < p.2 ∧ z c p.2 = z c p.1} := fun c hc => by
    simp only [Inf, not_forall, not_not, mem_ofPred_eq] at hc
    obtain ⟨a, b, hab, e⟩ := hc
    exact mem_iUnion.2 ⟨(a, b), hab, e⟩
  refine (countable_iUnion fun p => ?_).mono h
  by_cases hp : p.1 < p.2
  · have h1 : {c | p.1 < p.2 ∧ z c p.2 = z c p.1} ⊆ {c | z c p.2 = z c p.1} := fun c hc => hc.2
    exact ((Tn.pre_finite hp).subset h1).countable
  · have h1 : {c | p.1 < p.2 ∧ z c p.2 = z c p.1} ⊆ ∅ := fun c hc => hp hc.1
    exact countable_empty.mono h1

/-- `1/4` is in no wake -/
lemma quarter_out (P : Po n₀ t₀ t₀' r₀) : (1 / 4 : ℂ) ∉ WP Phi t₀ t₀' r₀ := fun h =>
  by
  obtain ⟨g, hg, hg0⟩ :=
    ((quarter_land.eventually ((Tn.wp_open P).mem_nhds h)).and self_mem_nhdsWithin).exists
  exact
    (arc_of_WP P.root_mem P.lands P.lands' P.pos.le P.lt P.lt_one le_rfl one_pos hg0
            hg).1.not_gt
      P.pos

/-- the orbit of the angle of a portrait has no integer -/
lemma orb_nint (P : Po n₀ t₀ t₀' r₀) (i : ℕ) (k : ℤ) : 2 ^ i * t₀ ≠ k := fun h =>
  by
  have hn := Tn.npos P
  have key : ∀ q : ℕ, ∃ p : ℤ, 2 ^ (n₀ * q) * t₀ = t₀ + p := fun q => by
    induction q with
    | zero => exact ⟨0, by simp⟩
    | succ q ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨p', hp'⟩ := P.per
      exact
        ⟨p' + 2 ^ n₀ * p, by
          rw [show n₀ * (q + 1) = n₀ + n₀ * q by ring, pow_add, mul_assoc, hp]; push_cast;
          linear_combination hp'⟩
  obtain ⟨p, hp⟩ := key i
  have h2 : i ≤ n₀ * i := Nat.le_mul_of_pos_left i hn
  have h3 : t₀ = ((2 ^ (n₀ * i - i) * k - p : ℤ) : ℝ) :=
    by
    push_cast
    rw [← h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h2, hp]; ring
  have p1 := P.pos; have p2 := P.lt.trans P.lt_one
  rw [h3] at p1 p2
  have p1 : 0 < 2 ^ (n₀ * i - i) * k - p := by exact_mod_cast p1
  have p2 : 2 ^ (n₀ * i - i) * k - p < 1 := by exact_mod_cast p2
  omega

/-- **The rays of the pair are tuned.** -/
theorem ok_tune (P₀ : Po n₀ t₀ t₀' r₀) (P : Po n t t' r) (E : Ends n A B t t')
    (H : Tuned n t t' r τ) {v : M} (h : Ok n₀ m t₀ t₀' r₀ φ v) (hl : PLands Phi φ v) :
    ∃ a N k, Pre a N k ∧ φ = S 1 0 1 a ∧ PLands Phi (S n A B a) (τ v : M) :=
  by
  have hn := Tn.npos P₀
  have p1 := P₀.pos; have p2 := P₀.lt; have p3 := P₀.lt_one
  have per :
    0 < φ →
      φ < 1 →
        (∃ k : ℤ, 2 ^ n₀ * φ = φ + k) →
          ∃ a N k, Pre a N k ∧ φ = S 1 0 1 a ∧ PLands Phi (S n A B a) (τ v : M) :=
    fun h0 h1 h2 => by
    obtain ⟨a, ha, e, a0, a1⟩ := bin' hn h0 h1 h2
    rw [← S_dg one_pos ha] at e
    exact ⟨a, 0, n₀, Pre.of ha a0 a1, e, tune_per P E H ha a0 a1 (e ▸ hl)⟩
  rcases h with ⟨-, rfl | rfl⟩ | ⟨⟨h1, h2⟩, h3, h4, -, h6⟩
  · exact per p1 (by linarith) P₀.per
  · exact per (by linarith) p3 P₀.per'
  · obtain ⟨a, ha, e⟩ :=
      exists_pre (M := m) (m := n₀) (by linarith [h1.1]) (by linarith [h1.2]) hn
        (per2 P₀ h2) fun k hk => by
        obtain ⟨i, j, hj⟩ := h2
        exact orb_nint P₀ i (k - j) (by push_cast; linarith)
    have hv4 : v ≠ q4 := fun e =>
      quarter_out P₀
        (by
          have : (v : ℂ) = 1 / 4 := congrArg Subtype.val e
          rwa [this] at h3)
    exact
      ⟨a, m, n₀, ha, e,
        tune_pre P E ha (tau_mem H v) (tau_ne H hv4) (H.cls v (Or.inl hv4)) (e ▸ h4)
          fun h => by rw [h, norm_one] at h6; exact lt_irrefl _ h6⟩

/-- **The separating pair**, ordered, with the sides -/
theorem pair_sides {d : M} (Bs : Base Θ W α) (R : Root Θ W α n₀ t₀ t₀' r₀)
    (hW : W = connectedComponentIn (cut Phi t₀ t₀' r₀ ∪ {c | 1 ≤ Gr c c})ᶜ (d : ℂ))
    (hdW : (d : ℂ) ∈ W) (hd : (d : ℂ) ∈ Mrep) (hQ : (⋂ m, Q Θ W m d).Subsingleton) {e : M}
    (hei : Inf e) (her : (e : ℂ) ≠ r₀) (hed : e ≠ d) :
    ∃ m θ θ',
      ∃ v : M,
        θ < θ' ∧
          PLands Phi θ v ∧
            PLands Phi θ' v ∧
              Ok n₀ m t₀ t₀' r₀ θ v ∧
                Ok n₀ m t₀ t₀' r₀ θ' v ∧
                  d ≠ v ∧
                    e ≠ v ∧ (e : ℂ) ∉ connectedComponentIn (cut Phi θ θ' v)ᶜ (d : ℂ) :=
  by
  obtain ⟨m, hm⟩ : ∃ m, (e : ℂ) ∉ Q Θ W m d :=
    by
    by_contra! h
    exact
      hed
        (Subtype.ext
          (hQ (mem_iInter.2 h)
            (mem_iInter.2 fun m => mem_connectedComponentIn ⟨hdW, off Bs hd hdW m⟩)))
  have hdr : (d : ℂ) ≠ r₀ := fun h => Tn.root_not R.po (h ▸ R.wp hdW)
  obtain ⟨θ, θ', v, hv, l1, l2, o1, o2, c1, c2, c3⟩ :=
    sep_pair Bs R hW d.property (inf_of hd) hdr e.property hei her hm
  have n1 : d ≠ ⟨v, hv⟩ := fun h => c1 (Or.inr (congrArg Subtype.val h))
  have n2 : e ≠ ⟨v, hv⟩ := fun h => c2 (Or.inr (congrArg Subtype.val h))
  have hsymm : cut Phi θ' θ v = cut Phi θ θ' v := by rw [cut_eq, cut_eq, union_comm]
  rcases lt_trichotomy θ θ' with h | h | h
  · exact ⟨m, θ, θ', ⟨v, hv⟩, h, l1, l2, o1, o2, n1, n2, c3⟩
  · subst h; exact absurd (single hv l1 c1 c2) c3
  · exact
      ⟨m, θ', θ, ⟨v, hv⟩, h, l2, l1, o2, o1, n1, n2, by
        rw [show cut Phi θ' θ ((⟨v, hv⟩ : M) : ℂ) = _ from hsymm]; exact c3⟩

/-- **From `d` to `τ(d)`.** -/
theorem trans_tuned {d : M} (hd : (d : ℂ) ∈ Mrep)
    (hQ :
      ∀ {Θ W α n t t' r},
        Base Θ W α → Root Θ W α n t t' r → (d : ℂ) ∈ W → (⋂ m, Q Θ W m d).Subsingleton)
    (P : Po n t t' r) (H : Tuned n t t' r τ) (hc : ((τ d : M) : ℂ) ∈ Mrep) : LCAt (τ d) :=
  by
  obtain ⟨Θ, W, α, Bs, hdW, n₀, t₀, t₀', r₀, R, hW⟩ := exists_base_eq hd
  obtain ⟨A, B, E⟩ := TnL.exists_ends P
  have hd4 : d ≠ q4 := fun e =>
    quarter_out R.po
      (by
        have h1 := R.wp hdW
        have : (d : ℂ) = 1 / 4 := congrArg Subtype.val e
        rwa [this] at h1)
  let F : Set ℂ := { r } ∪ (fun e : M => ((τ e : M) : ℂ)) '' {e | ¬Inf e ∨ (e : ℂ) = r₀}
  have hF : F.Countable :=
    (countable_singleton r).union
      (((notInf_countable.union (countable_singleton r₀)).preimage
            Subtype.val_injective).image
        _)
  refine
    (Bd.cik_iff (τ d)).1
      (cik_of_cuts Btt.conn_M.isPreconnected isCompact_M (τ d).property hF fun y hy hyF hyd => ?_)
  by_cases hyT : y ∈ Co n t t' r
  swap;
  · exact
      cut_out P (tau_mem H d) (tau_ne H hd4) (inf_of hc) hy (fun h => hyF (Or.inl h)) hyT
  rw [← H.img] at hyT
  obtain ⟨_, ⟨e, rfl⟩, rfl⟩ := hyT
  have hed : e ≠ d := fun h => hyd (by rw [h])
  obtain ⟨m, θ, θ', v, hlt, l1, l2, o1, o2, n1, n2, h⟩ :=
    pair_sides Bs R hW hdW hd (hQ Bs R hdW)
      (not_not.1 fun h => hyF (Or.inr ⟨e, Or.inl h, rfl⟩))
      (fun h => hyF (Or.inr ⟨e, Or.inr h, rfl⟩)) hed
  obtain ⟨a, N₁, k₁, ha, rfl, l1'⟩ := ok_tune R.po P E H o1 l1
  obtain ⟨b, N₂, k₂, hb, rfl, l2'⟩ := ok_tune R.po P E H o2 l2
  have hne : ∀ {x : M}, x ≠ v → (x : ℂ) ≠ v := fun h e => h (Subtype.ext e)
  have hne' : ∀ {x : M}, x ≠ v → ((τ x : M) : ℂ) ≠ (τ v : M) := fun h e =>
    h (H.inj (Subtype.ext e))
  have s1 := sides P E H ha hb l1 l2 l1' l2' hlt n1
  have s2 := sides P E H ha hb l1 l2 l1' l2' hlt n2
  have cd := cut_M v.property l1 l2 d.property (hne n1)
  have ce := cut_M v.property l1 l2 e.property (hne n2)
  refine
    cut_pair (τ v).property l1' l2' (cut_M (τ v).property l1' l2' (τ d).property (hne' n1))
      (cut_M (τ v).property l1' l2' (τ e).property (hne' n2)) fun h' =>
      h
        ?_
          -- the images are on one side, so `d` and `e` are
  have hiff :
    ((τ e : M) : ℂ) ∈ WP Phi (S n A B a) (S n A B b) (τ v : M) ↔
      ((τ d : M) : ℂ) ∈ WP Phi (S n A B a) (S n A B b) (τ v : M) :=
    ⟨fun h1 => comp_eq h1 h', fun h1 => by rw [WP, connectedComponentIn_eq h1]; exact h'⟩
  by_cases hdO : (d : ℂ) ∈ WP Phi (S 1 0 1 a) (S 1 0 1 b) v
  · have heO := s2.2 (hiff.2 (s1.1 hdO))
    rw [← connectedComponentIn_eq hdO]; exact heO
  · have heO : (e : ℂ) ∉ WP Phi (S 1 0 1 a) (S 1 0 1 b) v := fun h1 =>
      hdO (s1.2 (hiff.1 (s2.1 h1)))
    exact two_sides v.property l1 l2 hlt (by linarith [ha.unit.1, hb.unit.2]) cd ce hdO heO

/--
**The parameters of `Mrep` that are not infinitely renormalizable**, for the constructed tuning
data: take the longest word
-/
theorem ren_words (hT : Tun.DHT) (L : Lit.LitRen (Tn.TT hT)) (c : M) (hc : (c : ℂ) ∈ Mrep)
    (hr : ¬(Tn.TT hT).InfRen c) : LCAt c :=
  by
  obtain ⟨w, hw, hmax⟩ := (not_infinite.1 hr).exists_maximalFor List.length _ ⟨[], c, rfl⟩
  obtain ⟨d, hd⟩ := hw
  have hdN : ∀ p, ¬Renorm (d : ℂ) p := fun p hp =>
    by
    obtain ⟨u, y, hu, -, h2⟩ := Lit.ren_copy L hp
    have h3 : c ∈ (Tn.TT hT).copy (w ++ u) :=
      ⟨y, by rw [(Tn.TT hT).comp_append, Function.comp_apply, Subtype.ext h2, hd]⟩
    have h4 := hmax h3 (by simp)
    exact hu (by simpa using h4)
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · obtain rfl : d = c := hd
    exact Yoc.core_lc d hc hdN
  · obtain ⟨s, s', P, H, -⟩ := (Tn.sys hT).word hT w' i
    rw [List.concat_eq_append] at hd
    rw [← hd] at hc ⊢
    have hd4 : d ≠ q4 := fun e => P.root (by rw [← H.root, ← e]; exact hc.2.1)
    have hdR := mrep_of_res (Tn.npos P) hc (H.cls d (Or.inl hd4))
    exact trans_tuned hdR (fun B R hW => pieces B R hW hdR hdN) P H hc

/-- **The finitely renormalizable parameters**: `Bd.Ren` -/
theorem ren (hT : Tun.DHT) (O : Bd.Out₀ (Tn.TT hT)) : Bd.Ren := fun c hc _ hfin =>
  ren_words hT O.ren c hc (Bd.not_inf O hfin)

end MLC.Tr
