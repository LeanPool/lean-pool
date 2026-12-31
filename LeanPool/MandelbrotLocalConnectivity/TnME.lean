/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnMD
public import LeanPool.MandelbrotLocalConnectivity.TnBC
public import LeanPool.MandelbrotLocalConnectivity.TnMB

/-! # The tuning data, package M, V: `Comp`

Paper proof: `notes-review/TunPackages-proof.md`, M7 and M10.
* `hdat_port`: a parameter with hybrid data of period `p ≥ 2` and class `≠ 1/4` lies in the copy
  of a portrait of period `p`, off the root, of the right type;
* `one_copy`: a connected family of such parameters lies in one copy;
* **`comp_of : DHT → Comp`**. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes q4 Tuned)
open MLC.Prim (fill)
open MLC.Pseudo (Lands)
open MLC.Btt (Phi Rb Yb)

variable {n m p : ℕ} {t t' s s' : ℝ} {r u c β : ℂ} {U V N : Set ℂ} {ψ : ℂ → ℂ}

theorem hdat_port {y : M} (hp : 2 ≤ p) (D : HDat c p y U V N ψ β) (hy : y ≠ q4) :
    ∃ t t' r,
      Po p t t' r ∧
        c ∈ Co p t t' r ∧ c ≠ r ∧ (SameOrb t t' ↔ Function.minimalPeriod (f c) β < p) :=
  by
  have hp0 : 0 < p := by omega
  have A := D.dat
  have hB : Function.minimalPeriod (f c) β < p → Bet c p U β := fun h =>
    by
    obtain ⟨d, h1, h2, h3⟩ := (per_lt hp0 A.fix).1 h
    refine
      ⟨A.mem, A.fix,
        conn_pull (K_compact hyps.riem hp0 A.ql) (A.cont.mono A.sub) (A.inj.mono A.sub)
          (by rw [A.img]; exact hyps.mcm.beta y y.property _ A.land) A.mem,
        fun i k hik hk => A.rule i (hik.trans hk) k hk hik.ne, 0, d, h1, h2,
        not_disjoint_iff.2 ⟨β, ⟨β, A.mem, rfl⟩, ⟨β, A.mem, h3⟩⟩⟩
  have hD : ¬Function.minimalPeriod (f c) β < p → Dis c p U := fun h i k hik hk =>
    disjoint_left.2 fun z h1 h2 => h ((per_lt hp0 A.fix).2 ⟨k - i, by omega, by omega, ?_⟩)
  · have ht : Dis c p U ∨ ∃ β, Bet c p U β :=
      by
      by_cases h : Function.minimalPeriod (f c) β < p
      · exact Or.inr ⟨β, hB h⟩
      · exact Or.inl (hD h)
    by_cases hs : Simple c p
    · obtain ⟨t, t', r, P, h1, h2, h3, h4⟩ :=
        hyps.repelling Str.strExists hp A.ql A.conn ht hs
      exact
        ⟨t, t', r, P, h1, h2, fun h => by_contra fun h5 => h3 (hD h5) h, fun h =>
          h4 β (hB h)⟩
    · unfold Simple at hs; push Not at hs
      obtain ⟨w, hw, hd⟩ := hs
      obtain ⟨⟨t, t', P, h1⟩, -⟩ := hyps.parabolic Flw.flower hp A.ql A.conn ht hw hd
      obtain ⟨U₁, V₁, a1, a2, -⟩ := resRoot p t t' c P h1
      exact absurd (Tun.hres_unique hp0 (D.hres hp0) ⟨U₁, V₁, a1, a2⟩) hy
  · obtain ⟨e1, e2⟩ := A.rule i (hik.trans hk) k hk hik.ne z ⟨h1, h2⟩
    have h5 : (f c)^[p - i] ((f c)^[k] β) = (f c)^[p - i] ((f c)^[i] β) := by rw [← e2, e1]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show p - i + k = k - i + p by omega, show p - i + i = p by omega,
      Function.iterate_add_apply, A.fix] at h5
    exact h5

/-- `1/4` is not in a copy, off the root -/
lemma ne_quarter (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) : c ≠ 1 / 4 :=
  by
  rintro rfl
  have hn := npos P
  obtain ⟨U, V, β, hQ, h0, hK, -, -, hrep, -, hD, hB⟩ := resOff n t t' r P _ hc hr
  have h1 : (1 / 2 : ℂ) ∈ Kf (f (1 / 4))^[n] U :=
    by
    refine
      (K_compact hyps.riem hn (topQL hQ)).isClosed.mem_of_tendsto
        (Prim.quarter_orbit.comp (tendsto_id.const_mul_atTop' hn))
        (Eventually.of_forall fun k => ?_)
    induction k with
    | zero => exact h0
    | succ k ih =>
      have h2 := Kf_maps ih
      simp only [Function.comp, id] at h2 ⊢
      rwa [← Function.iterate_add_apply, show n + n * k = n * (k + 1) by ring] at h2
  have hf : f (1 / 4) (1 / 2) = (1 / 2 : ℂ) := by norm_num [f]
  have h2 : (1 / 2 : ℂ) ∈ (f (1 / 4))^[1] '' Kf (f (1 / 4))^[n] U := ⟨_, h1, hf⟩
  by_cases hs : SameOrb t t'
  · have h3 :=
      ((hB hs).meet 0 1 one_pos (by have := P.two_le; omega) _ ⟨⟨_, h1, rfl⟩, h2⟩).1
    have h3 : (1 / 2 : ℂ) = β := h3
    rw [← h3, Prim.quarter_deriv, norm_one] at hrep; exact lt_irrefl _ hrep
  · exact disjoint_left.1 (hD hs 0 1 one_pos (by have := P.two_le; omega)) ⟨_, h1, rfl⟩ h2

/-- the angles of portraits of period `p` are finitely many -/
lemma ang_fin (p : ℕ) : {t : ℝ | ∃ t' r, Po p t t' r}.Finite := by
  refine ((Set.finite_Icc (0 : ℤ) (2 ^ p)).image fun k : ℤ => (k : ℝ) / (2 ^ p - 1)).subset ?_
  rintro t ⟨t', r, P⟩
  obtain ⟨k, hk⟩ := P.per
  have h1 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ one_lt_two (npos P).ne'
  have p0 := P.pos; have p1 := P.lt.trans P.lt_one
  have h2 : (k : ℝ) = (2 ^ p - 1) * t := by linear_combination -hk
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ k := by rw [h2]; exact mul_nonneg (by linarith) p0.le
    exact_mod_cast this
  · have : (k : ℝ) ≤ 2 ^ p := by rw [h2]; nlinarith
    exact_mod_cast this
  · change (k : ℝ) / (2 ^ p - 1) = t
    rw [h2]; field_simp [show (2 : ℝ) ^ p - 1 ≠ 0 by linarith]

lemma port_unique {t₂' : ℝ} {r₂ : ℂ} (P : Po p t t' r) (P₂ : Po p t t₂' r₂) :
    t' = t₂' ∧ r = r₂ :=
  by
  obtain rfl : r = r₂ := tendsto_nhds_unique P.lands P₂.lands
  exact ⟨(root_same P P₂).2.2, rfl⟩

/-- **A connected family of parameters, each in a copy of period `p`, lies in one copy.** -/
theorem one_copy {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) {ρ : X → ℂ} (hρ : Continuous ρ)
    (h : ∀ y ∈ S, ∃ t t' r, Po p t t' r ∧ ρ y ∈ Co p t t' r) :
    ∃ t t' r, Po p t t' r ∧ ∀ y ∈ S, ρ y ∈ Co p t t' r :=
  by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨t, t', r, P, hP⟩ := h y₀ hy₀
  refine ⟨t, t', r, P, ?_⟩
  set A := {s : ℝ | ∃ s' u, Po p s s' u}
  set C : ℝ → Set ℂ := fun s => {c | ∃ s' u, Po p s s' u ∧ c ∈ Co p s s' u}
  have hC : ∀ s ∈ A, IsClosed (C s) :=
    by
    rintro s ⟨s', u, P₂⟩
    have e : C s = Co p s s' u := by
      ext c; constructor
      · rintro ⟨s₂, u₂, P₃, h3⟩
        obtain ⟨rfl, rfl⟩ := port_unique P₂ P₃; exact h3
      · exact fun h3 => ⟨s', u, P₂, h3⟩
    rw [e]; exact co_closed P₂
  have h1 : IsClosed (⋃ s ∈ A \ { t }, C s) :=
    ((ang_fin p).subset sdiff_subset).isClosed_biUnion fun s hs => hC s hs.1
  by_contra! hcon
  obtain ⟨y₁, hy₁, hy₁'⟩ := hcon
  have hcov : ∀ y ∈ S, ρ y ∉ Co p t t' r → ρ y ∈ ⋃ s ∈ A \ { t }, C s := fun y hy hy' =>
    by
    obtain ⟨s, s', u, P₂, h2⟩ := h y hy
    refine mem_iUnion₂.2 ⟨s, ⟨⟨s', u, P₂⟩, fun e => hy' ?_⟩, s', u, P₂, h2⟩
    obtain rfl : s = t := e
    obtain ⟨rfl, rfl⟩ := port_unique P P₂; exact h2
  obtain ⟨y, -, h2, h3⟩ :=
    isPreconnected_closed_iff.1 hS _ _ ((co_closed P).preimage hρ) (h1.preimage hρ)
      (fun y hy => or_iff_not_imp_left.2 (hcov y hy)) ⟨y₀, hy₀, hP⟩
      ⟨y₁, hy₁, hcov y₁ hy₁ hy₁'⟩
  obtain ⟨s, ⟨-, hs⟩, s', u, P₂, h4⟩ := mem_iUnion₂.1 h3
  exact hs ((nest p t t' r p s s' u P P₂ ⟨ρ y, h2, h4⟩ le_rfl).2.2 rfl).1.symm

lemma off_conn : IsPreconnected {y : M | y ≠ q4} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert hyps.mil.limb using 1
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, fun h => hy (Subtype.ext h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨z, h1⟩, fun h => h2 (congrArg Subtype.val h), rfl⟩

lemma off_dense : Dense {y : M | y ≠ q4} := fun y =>
  by
  by_cases h : y = q4
  · rw [h, closure_subtype]
    have h1 : (1 / 4 : ℂ) ∈ closure (ball (0 : ℂ) (1 / 4)) := by
      rw [closure_ball _ (by norm_num)]; simp
    refine closure_mono (fun z hz => ?_) h1
    refine ⟨⟨z, MLC.ball_quarter_subset_M hz⟩, fun e => ?_, rfl⟩
    have h2 : z = 1 / 4 := congrArg Subtype.val e
    rw [h2] at hz; simp at hz
  · exact subset_closure h

/--
**The composition of two tuning maps is the tuning map of a portrait of the product period, of the
type of the inner one.**
-/
theorem comp_of (hT : Tun.DHT) : Tun.Comp := fun n t t' r τ m s s' u σ P T P₂ T₂ =>
  by
  have hn := npos P
  have hm := P₂.two_le
  have hτ : ∀ y, ((τ y : M) : ℂ) ∈ Co n t t' r := fun y => by
    rw [← T.img]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have hσ : ∀ y, ((σ y : M) : ℂ) ∈ Co m s s' u := fun y => by
    rw [← T₂.img]
    exact
      ⟨_, ⟨y, rfl⟩, rfl⟩
        -- hybrid data at each point off the root
  have key :
    ∀ y : M,
      y ≠ q4 →
        HRes ((τ (σ y) : M) : ℂ) (n * m) y ∧
          ∃ a a' v,
            Po (n * m) a a' v ∧
              ((τ (σ y) : M) : ℂ) ∈ Co (n * m) a a' v ∧
                ((τ (σ y) : M) : ℂ) ≠ v ∧ (SameOrb a a' ↔ SameOrb s s') :=
    fun y hy =>
    by
    have h1 : ((σ y : M) : ℂ) ≠ u := fun h =>
      hy (T₂.inj (Subtype.ext (h.trans T₂.root.symm)))
    have h2 : σ y ≠ q4 := fun h => ne_quarter P₂ (hσ y) h1 (congrArg Subtype.val h)
    have h3 : ((τ (σ y) : M) : ℂ) ≠ r := fun h =>
      h2 (T.inj (Subtype.ext (h.trans T.root.symm)))
    obtain ⟨U, V, N, ψ, β, A, -⟩ := exists_hdat P (hτ (σ y)) h3 (T.cls (σ y) (Or.inl h2))
    obtain ⟨U', V', N', φ, β', B, hB⟩ := exists_hdat P₂ (hσ y) h1 (T₂.cls y (Or.inl hy))
    obtain ⟨W, W', N₃, γ, D, hD⟩ := hdat_comp hn hm (σ y).property y.property A B
    obtain ⟨a, a', v, P₃, h4, h5, h6⟩ :=
      hdat_port (hm.trans (Nat.le_mul_of_pos_left m hn)) D hy
    exact
      ⟨D.hres (Nat.mul_pos hn (by omega)), a, a', v, P₃, h4, h5,
        h6.trans (hD.trans hB.symm)⟩
  have hz : (⟨0, zero_mem_M⟩ : M) ≠ q4 := fun h => by
    have h1 : (0 : ℂ) = 1 / 4 := congrArg Subtype.val h; norm_num at h1
  obtain ⟨a, a', v, P₃, h1⟩ :=
    one_copy (p := n * m) off_conn ⟨_, hz⟩
      (continuous_subtypeVal.comp (T.cont.comp T₂.cont)) fun y hy => by
      obtain ⟨-, a, a', v, h2, h3, -⟩ := key y hy; exact ⟨a, a', v, h2, h3⟩
  have h2 : ∀ y : M, y ≠ q4 → ((τ (σ y) : M) : ℂ) ≠ v ∧ (SameOrb a a' ↔ SameOrb s s') :=
    fun y hy => by
    obtain ⟨-, b, b', v', P₄, h3, h4, h5⟩ := key y hy
    obtain ⟨rfl, rfl, rfl⟩ := (nest _ _ _ _ _ _ _ _ P₃ P₄ ⟨_, h1 y hy, h3⟩ le_rfl).2.2 rfl
    exact ⟨h4, h5⟩
  obtain ⟨θ, T₃⟩ := hT _ _ _ _ P₃
  have e : τ ∘ σ = θ :=
    by
    refine (T.cont.comp T₂.cont).ext_on off_dense T₃.cont fun y hy => ?_
    obtain ⟨_, ⟨z, rfl⟩, hz'⟩ := T₃.img.symm ▸ h1 y hy
    have hz' : ((θ z : M) : ℂ) = (τ (σ y) : M) := hz'
    have hzq : z ≠ q4 := fun h => (h2 y hy).1 (by rw [← hz', h]; exact T₃.root)
    have h3 := T₃.cls z (Or.inl hzq)
    rw [hz'] at h3
    have h4 : y = z := Tun.hres_unique (npos P₃) (key y hy).1 h3
    change τ (σ y) = θ y
    rw [show θ y = θ z from congrArg θ h4]
    exact (Subtype.ext hz').symm
  exact ⟨a, a', v, P₃, e ▸ T₃, (h2 _ hz).2⟩

end MLC.Tn
