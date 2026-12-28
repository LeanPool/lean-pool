/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrA
public import LeanPool.MandelbrotLocalConnectivity.TrE
public import LeanPool.MandelbrotLocalConnectivity.FbrF
public import LeanPool.MandelbrotLocalConnectivity.FbrJ
public import LeanPool.MandelbrotLocalConnectivity.TrB

/-! # From `d` to `τ(d)`, VI: one pair separates `d` from any other point

Paper proof: `notes-review/Trans-proof.md`, Proposition 4.
* `exists_base_eq`: `Yoc.exists_base` with the equation for `W`; the proof is the one of
  `MLC/YzM.lean`, where the equation is known but not stated;
* **`sep_pair`**: if `e ∉ Q_m(d)`, a pair of parameter rays with one landing point separates `d`
  and `e`; it is the pair of the root, or both rays are as in `land2`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC MLC.MilS
  MLC.WakeD MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)

end MLC.Yoc

namespace MLC.Tr
open MLC.StarRot MLC.FinOrb MLC.Fib MLC.MilS MLC.Tn MLC.DynR MLC.Yoc
open MLC.ParamFacts (WP)
open MLC.Tun (Po Co)
open MLC.Thurston (z)
open MLC.Pseudo (Lands)
open MLC.Crossing (rayG cut isClosed_cut)
open MLC.Btt (Phi Rb Yb)

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d e r v x : ℂ} {n m : ℕ} {t t' φ : ℝ}

/-- the angles of depth `m` in the arc -/
def Am (m : ℕ) (t t' : ℝ) : Set ℝ := {φ | φ ∈ Ioo t t' ∧ ∃ i, ∃ k : ℤ, 2 ^ m * φ = 2 ^ i * t + k}

/-- a ray of depth `m` that lands at `v` -/
def Ok (n m : ℕ) (t t' : ℝ) (r : ℂ) (φ : ℝ) (v : ℂ) : Prop :=
  (v = r ∧ (φ = t ∨ φ = t')) ∨
    (φ ∈ Am m t t' ∧
      v ∈ WP Phi t t' r ∧
        Ld (Rb v) φ v ∧ (f v)^[m + n] v = (f v)^[m] v ∧ 1 < ‖deriv (f v)^[n] ((f v)^[m] v)‖)

lemma mem_orbT {θ : ℝ} (h : θ ∈ orbT n t) : ∃ i, ∃ k : ℤ, θ = 2 ^ i * t + k := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨i, -⌊2 ^ i * t⌋, by rw [Int.fract]; push_cast; ring⟩

/-- the finite set of angles of depth `m` -/
def Θm (Θ : Finset ℝ) (m : ℕ) (t t' : ℝ) : Set ℝ :=
  {φ | φ ∈ Ioo t t' ∧ ∃ θ ∈ Θ, ∃ k : ℤ, 2 ^ m * φ = θ + k}

lemma Θm_fin (B : Base Θ W α) (h0 : 0 ≤ t) (h1 : t' ≤ 1) : (Θm Θ m t t').Finite :=
  by
  refine
    (Θ.finite_toSet.biUnion fun θ _ =>
          (finite_Icc (-1 : ℤ) (2 ^ m)).image fun k : ℤ => (θ + k) / 2 ^ m).subset
      fun φ hφ => ?_
  obtain ⟨⟨a1, a2⟩, θ, hθ, k, hk⟩ := hφ
  obtain ⟨b1, b2⟩ := B.mem θ hθ
  have p : (0 : ℝ) < 2 ^ m := by positivity
  refine mem_iUnion₂.2 ⟨θ, hθ, k, ⟨?_, ?_⟩, by beta_reduce; rw [← hk]; field_simp⟩
  · have h2 : 0 < 2 ^ m * φ := mul_pos p (by linarith)
    have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    exact (Int.cast_lt.1 h3).le
  · have h2 : 2 ^ m * φ < 2 ^ m := by nlinarith
    have h3 : (k : ℝ) ≤ ((2 ^ m : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_le.1 h3

/--
a parameter in the wake on its own graph of depth `m`, of small level, is on a ray of depth `m`
-/
theorem own_graph (B : Base Θ W α) (R : Root Θ W α n t t' r) (hx : x ∈ W)
    (hlow : Gr x x < (1 / 2) ^ m) (h : x ∈ G Θ m x) :
    ∃ φ ∈ Θm Θ m t t', (∃ g, 0 < g ∧ x = rayG Phi φ g) ∨ (x ∈ M ∧ PLands Phi φ x) :=
  by
  have p : (0 : ℝ) < 2 ^ m := by positivity
  have P := R.po
  have hG : Gr x ((f x)^[m] x) = 2 ^ m * Gr x x := Gr_iter _ _ _
  have hfr :
    ∀ {ψ : ℝ} {θ : ℝ} {k : ℤ}, 2 ^ m * ψ = θ + k → ∃ j : ℤ, 2 ^ m * Int.fract ψ = θ + j :=
    fun {ψ θ k} e => ⟨k - 2 ^ m * ⌊ψ⌋, by rw [Int.fract, mul_sub, e]; push_cast; ring⟩
  have harc : ∀ {ψ g : ℝ}, 0 < g → rayG Phi ψ g ∈ WP Phi t t' r → Int.fract ψ ∈ Ioo t t' :=
    fun {ψ g} hg h1 =>
    arc_of_WP P.root_mem P.lands P.lands' P.pos.le P.lt P.lt_one (Int.fract_nonneg _)
      (Int.fract_lt_one _) hg
      (by
        have := (WakeD.param_ex itf.ext).add (Int.fract ψ) ⌊ψ⌋ hg
        rw [Int.fract_add_floor] at this; rwa [← this])
  have hG0 : (f x)^[m] x ∈ G0 Θ x := h
  rcases hG0 with h1 | ⟨θ, hθ, ⟨τ, hτ, h1⟩ | h1⟩
  · exfalso
    have h1 : Gr x ((f x)^[m] x) = 1 := h1
    rw [hG] at h1
    have h2 := mul_lt_mul_of_pos_left hlow p
    rw [h1, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow] at h2
    exact lt_irrefl _ h2
  · -- outside `M`
    obtain ⟨hD, -⟩ := B.land x hx θ hθ
    have h2 := dyr_gr itf.boe hD le_rfl hτ.1
    rw [← h1, hG] at h2
    have h3 : 0 < Gr x x := pos_of_mul_pos_right (h2 ▸ hτ.1) p.le
    obtain ⟨ψ, g, hg, e⟩ :=
      WakeD.exists_param itf.ext (c := x) fun h => by
        rw [gr_M h] at h3
        exact lt_irrefl _ h3
    have e1 : Gr x x = g := by have := gr_ray ψ hg; rwa [← e] at this
    have hx0 : Gr x 0 < g := by rw [← e1, gr_two] at *; linarith
    have h4 : (f x)^[m] x = top Yb x (2 ^ m * ψ) (2 ^ m * g) :=
      by
      have h5 := param_top itf.dh ψ hg
      rw [← e] at h5
      rw [← top_iter itf.boe hx0, h5]
    have h6 : g ≤ 2 ^ m * g := le_mul_of_one_le_left hg.le (one_le_pow₀ one_le_two)
    rw [e1] at h2
    rw [h1, ← h2, dyr_top itf.boe (hx0.trans_le h6)] at h4
    obtain ⟨-, k, hk⟩ := top_inj itf.boe (hx0.trans_le h6) (hx0.trans_le h6) h4
    refine ⟨Int.fract ψ, ⟨harc hg (e ▸ R.wp hx), θ, hθ, hfr hk⟩, Or.inl ⟨g, hg, ?_⟩⟩
    have := (WakeD.param_ex itf.ext).add (Int.fract ψ) ⌊ψ⌋ hg
    rw [Int.fract_add_floor] at this; rw [← this]; exact e
  · -- in `M`
    obtain ⟨hD, hl⟩ := B.land x hx θ hθ
    obtain ⟨hf1, hf2⟩ := B.fix x hx
    have ea : (f x)^[m] x = α x := tendsto_nhds_unique h1 hl
    have hxM : x ∈ M :=
      by
      have h2 : Gr x (α x) = 2 * Gr x (α x) := by conv_lhs => rw [← hf1, FinOrb.Gr_f]
      rw [← ea, hG] at h2
      have h3 : 2 ^ m * Gr x x = 0 := by linarith
      exact Yoc.mem_M_iff.2 ((mul_eq_zero.1 h3).resolve_left p.ne')
    obtain ⟨ψ, ⟨k, hk⟩, hψ⟩ :=
      Fbr.pull_ray itf hxM m (w := x) (b := θ) (by rw [ea]; exact (lands_dyr hxM).1 hl)
    obtain ⟨i, j, hj⟩ := mem_orbT (R.ang ▸ hθ)
    have hper : ∃ a : ℤ, 2 ^ (m + n) * ψ = 2 ^ m * ψ + a :=
      per2 P ⟨i, j + k, by rw [hk, hj]; push_cast; ring⟩
    have hn := npos P
    have hrep : 1 < ‖deriv (f x)^[n] ((f x)^[m] x)‖ :=
      by
      rw [ea,
        (HasDerivAt.iterate _ ((FinOrb.differentiable_f x) (α x)).hasDerivAt hf1 n).deriv,
        norm_pow]
      exact one_lt_pow₀ hf2 hn.ne'
    have hfix : (f x)^[n] ((f x)^[m] x) = (f x)^[m] x :=
      by rw [ea]; exact Function.iterate_fixed hf1 n
    have hpl : PLands Phi ψ x :=
      Fbr.param_land itf.boe itf.ext itf.dh hn hper (def_conn itf.boe (Gr_eq_zero hxM) _)
        ((lands_dyr hxM).2 hψ) hrep fun i _ h0 =>
        by
        have h3 : (f x)^[i + 1] x = x := by rw [Function.iterate_succ_apply', h0]; simp [f]
        have h4 : (f x)^[(i + 1) * m] x = x := by
          rw [Function.iterate_mul]
          exact Function.iterate_fixed h3 m
        refine orb_ne hn hfix hrep (i + (i + 1) * m - m) ?_
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith),
          Function.iterate_add_apply, h4, h0]
    have hpl' : PLands Phi (Int.fract ψ) x :=
      by
      have := (WakeD.param_ex itf.ext).ld_add (-⌊ψ⌋) hpl
      rwa [show ψ + ((-⌊ψ⌋ : ℤ) : ℝ) = Int.fract ψ by rw [Int.fract]; push_cast; ring] at
        this
    obtain ⟨g, hg, hg0⟩ :=
      ((hpl.eventually ((wp_open P).mem_nhds (R.wp hx))).and self_mem_nhdsWithin).exists
    exact ⟨_, ⟨harc hg0 hg, θ, hθ, hfr hk⟩, Or.inr ⟨hxM, hpl'⟩⟩

/-- **One pair separates.** -/
theorem sep_pair (B : Base Θ W α) (R : Root Θ W α n t t' r)
    (hW : W = connectedComponentIn (cut Phi t t' r ∪ {c | 1 ≤ Gr c c})ᶜ d) (hd : d ∈ M)
    (hdi : Inf d) (hdr : d ≠ r) (he : e ∈ M) (hei : Inf e) (her : e ≠ r)
    (hQ : e ∉ Q Θ W m d) :
    ∃ θ θ' v,
      v ∈ M ∧
        PLands Phi θ v ∧
          PLands Phi θ' v ∧
            Ok n m t t' r θ v ∧
              Ok n m t t' r θ' v ∧
                d ∉ cut Phi θ θ' v ∧
                  e ∉ cut Phi θ θ' v ∧ e ∉ connectedComponentIn (cut Phi θ θ' v)ᶜ d :=
  by
  classical
  by_contra! hcon
  have P := R.po
  have hn := npos P
  have hs : (0 : ℝ) < (1 / 2) ^ m := by positivity
  let T : Set ℝ := { t, t' } ∪ Θm Θ m t t'
  have hT : T.Finite :=
    ((finite_singleton t').insert t).union (Θm_fin B P.pos.le P.lt_one.le)
  have hex : ∀ φ ∈ T, ∃ v, v ∈ M ∧ PLands Phi φ v ∧ Ok n m t t' r φ v :=
    by
    rintro φ ((rfl | h) | ⟨h1, θ, hθ, k, hk⟩)
    · exact ⟨r, P.root_mem, P.lands, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · have h : φ = t' := h
      exact ⟨r, P.root_mem, h ▸ P.lands', Or.inl ⟨rfl, Or.inr h⟩⟩
    · obtain ⟨i, j, hj⟩ := mem_orbT (R.ang ▸ hθ)
      have h2 : ∃ i, ∃ k : ℤ, 2 ^ m * φ = 2 ^ i * t + k :=
        ⟨i, j + k, by rw [hk, hj]; push_cast; ring⟩
      obtain ⟨v, a1, a2, a3, a4, a5, a6⟩ := land2 P h1 h2
      exact ⟨v, a1, a3, Or.inr ⟨⟨h1, h2⟩, a2, a4, a5, a6⟩⟩
  choose! w hw1 hw2 hw3 using hex
  have hne : ∀ {x : ℂ}, x ∈ M → Inf x → x ≠ r → ∀ φ ∈ T, ∀ θ θ', x ∉ cut Phi θ θ' (w φ) :=
    fun {x} hx hxi hxr φ hφ θ θ' h =>
    by
    rcases h with (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | h
    · exact Crossing.rayG_notMem itf.ext θ hg hx
    · exact Crossing.rayG_notMem itf.ext θ' hg hx
    · have h : x = w φ := h
      rcases hw3 φ hφ with ⟨h1, -⟩ | ⟨-, -, -, h1, -⟩
      · exact hxr (h.trans h1)
      · rw [← h, iter_z, iter_z] at h1
        exact hxi _ _ (by omega) h1
  have hj :=
    join_all hs hd he w hT.toFinset
      (fun θ hθ => by
        have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
        rcases hT.mem_toFinset.1 hθ with (rfl | h) | ⟨h, -⟩
        · exact ⟨p1.le, by linarith⟩
        · have h : θ = t' := h
          rw [h]; exact ⟨by linarith, p3⟩
        · exact ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun θ hθ => ⟨hw1 θ (hT.mem_toFinset.1 hθ), hw2 θ (hT.mem_toFinset.1 hθ)⟩)
      (fun θ hθ θ' hθ' h => by
        have hθ := hT.mem_toFinset.1 hθ; have hθ' := hT.mem_toFinset.1 hθ'
        exact
          hcon θ θ' (w θ) (hw1 θ hθ) (hw2 θ hθ) (h ▸ hw2 θ' hθ') (hw3 θ hθ) (h ▸ hw3 θ' hθ')
            (hne hd hdi hdr θ hθ _ _) (hne he hei her θ hθ _ _))
      ⟨t, hT.mem_toFinset.2 (Or.inl (Or.inl rfl))⟩
  set N : Set ℂ :=
    {c | (1 / 2) ^ m ≤ Gr c c} ∪ ⋃ θ ∈ hT.toFinset, ry (rayG Phi) (w θ) θ with hN
  have hJ : connectedComponentIn Nᶜ d ⊆ Nᶜ := connectedComponentIn_subset _ _
  have hry : ∀ φ ∈ T, ∀ x ∈ ry (rayG Phi) (w φ) φ, x ∈ N := fun φ hφ x hx =>
    Or.inr (mem_iUnion₂.2 ⟨φ, hT.mem_toFinset.2 hφ, hx⟩)
  have hdJ : d ∈ connectedComponentIn Nᶜ d :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨e, hj⟩)
  have htT : t ∈ T := Or.inl (Or.inl rfl)
  have htT' : t' ∈ T := Or.inl (Or.inr rfl)
  have hJW : connectedComponentIn Nᶜ d ⊆ W :=
    by
    rw [hW]
    refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_)
    rintro x (h | h)
    · rw [cut_eq] at h
      rcases h with h | h
      · rw [← tendsto_nhds_unique (hw2 t htT) P.lands] at h; exact hry t htT x h
      · rw [← tendsto_nhds_unique (hw2 t' htT') P.lands'] at h; exact hry t' htT' x h
    · have h : 1 ≤ Gr x x := h
      have h1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact Or.inl (h1.trans h)
  have hJQ : connectedComponentIn Nᶜ d ⊆ {c | c ∈ W ∧ c ∉ G Θ m c} := fun x hx =>
    ⟨hJW hx, fun h =>
      by
      obtain ⟨φ, hφ, h1⟩ := own_graph B R (hJW hx) (not_le.1 fun h => hJ hx (Or.inl h)) h
      have hφT : φ ∈ T := Or.inr hφ
      rcases h1 with ⟨g, hg, e1⟩ | ⟨-, h1⟩
      · exact hJ hx (hry φ hφT x (Or.inr ⟨g, hg, e1.symm⟩))
      · exact hJ hx (hry φ hφT x (Or.inl (tendsto_nhds_unique h1 (hw2 φ hφT))))⟩
  exact hQ (isPreconnected_connectedComponentIn.subset_connectedComponentIn hdJ hJQ hj)

end MLC.Tr
