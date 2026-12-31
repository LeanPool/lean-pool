/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzB
public import LeanPool.MandelbrotLocalConnectivity.PbB

/-! # The moving graph (`exists_mot`)

Paper proof: `notes-review/Yoccoz-proof.md`, 9.0 and 10.1, before the extension to the plane.
`E Θ s c` is the graph of depth `s` together with all points of level `≥ 2^{-s}`. Over a simply
connected `U ⊆ W` with `c ∉ E_s(c)` for `c ∈ U`, the set `E_{s+1}(c₀)` moves holomorphically
(`Mot`), respecting the dynamics, the levels, the names of
the points of level `≥ 2^{-s-1}`, `α` and the rays at `α`: at depth `0` by the Böttcher
coordinate, and from `s` to `s + 1` by lifting through `f_c` (`Mot.succ`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)

lemma hYb : RecordWire.Boe Yb := MilS.itf.boe

/-- depth `0`, with all higher levels -/
def E0 (Θ : Finset ℝ) (c : ℂ) : Set ℂ := G0 Θ c ∪ {w | 1 ≤ Gr c w}
/-- depth `s`, with all higher levels -/
def E (Θ : Finset ℝ) (s : ℕ) (c : ℂ) : Set ℂ := (f c)^[s] ⁻¹' E0 Θ c

/-- the names of the points of depth `0` -/
def Nm (Θ : Finset ℝ) (φ t : ℝ) : Prop := 0 < t ∧ (1 ≤ t ∨ ∃ θ ∈ Θ, ∃ m : ℤ, φ = θ + m)

variable {Θ : Finset ℝ} {W U : Set ℂ} {α : ℂ → ℂ} {c c₀ d : ℂ} {s n : ℕ} {φ φ' t : ℝ}

lemma gr_self (c : ℂ) : Gr c c = 2 * Gr c 0 := by
  have := Gr_f c 0; rwa [show f c 0 = c by simp [f]] at this

namespace Base
variable (B : Base Θ W α)
include B

lemma gr_zero (hc : c ∈ W) : Gr c 0 < 1 / 2 := by have := B.low c hc; rw [gr_self] at this; linarith

lemma gr_al (hc : c ∈ W) : Gr c (α c) = 0 := by
  have hGr := Gr_f c (α c)
  rw [(B.fix c hc).1] at hGr
  linarith

lemma nm_two (h : Nm Θ φ t) : Nm Θ (2 * φ) (2 * t) := by
  refine ⟨by linarith [h.1], h.2.imp (fun h => by linarith) ?_⟩
  rintro ⟨θ, hθ, m, rfl⟩
  obtain ⟨θ', h1, m', h2⟩ := B.dbl θ hθ
  exact ⟨θ', h1, m' + 2 * m, by push_cast; linear_combination h2⟩

/-- the ray of a name exists, with a bound that does not depend on `c` -/
lemma nm_def (h : Nm Θ φ t) :
    ∃ s, 0 ≤ s ∧ s < t ∧ (s = 0 ∨ s = 1 / 2 ∧ 1 ≤ t) ∧ ∀ c ∈ W, Def Yb c φ s :=
  by
  rcases h.2 with h1 | ⟨θ, hθ, m, rfl⟩
  · exact
      ⟨1 / 2, by norm_num, by linarith, Or.inr ⟨rfl, h1⟩, fun c hc =>
        Def.above hYb (B.gr_zero hc).le⟩
  · exact ⟨0, le_rfl, h.1, Or.inl rfl, fun c hc => (B.land c hc θ hθ).1.add m⟩

lemma nm_gr (h : Nm Θ φ t) (hc : c ∈ W) : Gr c (dyr Yb c φ t) = t := by
  obtain ⟨s, h1, h2, -, h3⟩ := B.nm_def h
  exact dyr_gr hYb (h3 c hc) h1 h2

lemma nm_inj (h : Nm Θ φ t) (h' : Nm Θ φ' t) (hc : c ∈ W)
    (e : dyr Yb c φ t = dyr Yb c φ' t) : ∃ m : ℤ, φ' = φ + m :=
  by
  obtain ⟨s, h1, h2, -, h3⟩ := B.nm_def h
  obtain ⟨s', h1', h2', -, h3'⟩ := B.nm_def h'
  exact
    (Pb.dyr_inj hYb ((h3 c hc).mono (le_max_left s s'))
        ((h3' c hc).mono (le_max_right s s')) (h1.trans (le_max_left _ _)) (max_lt h2 h2')
        (max_lt h2 h2') e).2

lemma nm_add (h : Nm Θ φ t) (hc : c ∈ W) (m : ℤ) : dyr Yb c (φ + m) t = dyr Yb c φ t := by
  obtain ⟨s, h1, h2, -, h3⟩ := B.nm_def h
  exact dyr_add (h3 c hc) h1 h2 m

lemma nm_step (h : Nm Θ φ t) (hc : c ∈ W) : f c (dyr Yb c φ t) = dyr Yb c (2 * φ) (2 * t) := by
  obtain ⟨s, h1, h2, -, h3⟩ := B.nm_def h
  exact dyr_step (h3 c hc) h1 h2

lemma nm_diff (h : Nm Θ φ t) (hc : c ∈ W) : DifferentiableAt ℂ (fun c => dyr Yb c φ t) c := by
  obtain ⟨s, h1, h2, -, h3⟩ := B.nm_def h
  exact Pb.dyr_diff hYb (h3 c hc) h1 h2

lemma mem_E0 (hc : c ∈ W) {z : ℂ} :
    z ∈ E0 Θ c ↔ z = α c ∨ ∃ φ t, Nm Θ φ t ∧ z = dyr Yb c φ t :=
  by
  have key : 1 ≤ Gr c z → ∃ φ t, Nm Θ φ t ∧ z = dyr Yb c φ t := fun h =>
    by
    have h0 := B.gr_zero hc
    obtain ⟨w, w1, w2, rfl⟩ := ParamFacts.boe_surj hYb c z (by linarith)
    have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans w1)
    have e : exp (((Real.log ‖w‖ : ℝ) : ℂ) + 2 * π * I * ((arg w / (2 * π) : ℝ) : ℂ)) = w :=
      by
      rw [show
          (((Real.log ‖w‖ : ℝ) : ℂ) + 2 * π * I * ((arg w / (2 * π) : ℝ) : ℂ)) =
            Complex.log w
          by rw [Complex.log]; push_cast; field_simp,
        exp_log hw]
    have h2 := hYb.gr w c w1 w2
    refine
      ⟨arg w / (2 * π), Real.log ‖w‖, ⟨(Gr_nonneg c 0).trans_lt w2, Or.inl (h2 ▸ h)⟩, ?_⟩
    rw [dyr_top hYb w2]; change _ = Yb _ c; rw [e]
  constructor
  · rintro ((h | ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩) | h)
    · exact Or.inr (key (ge_of_eq h))
    · exact Or.inr ⟨θ, t, ⟨ht.1, Or.inr ⟨θ, hθ, 0, by simp⟩⟩, h⟩
    · exact Or.inl (h.unique (B.land c hc θ hθ).2)
    · exact Or.inr (key h)
  · rintro (rfl | ⟨φ, t, h, rfl⟩)
    · obtain ⟨θ, hθ⟩ : Θ.Nonempty := Finset.card_pos.1 (by have := B.two; omega)
      exact Or.inl (Or.inr ⟨θ, hθ, Or.inr (B.land c hc θ hθ).2⟩)
    · by_cases h1 : 1 ≤ t
      · right; change 1 ≤ Gr _ _; rwa [B.nm_gr h hc]
      · obtain ⟨θ, hθ, m, rfl⟩ := h.2.resolve_left h1
        have h2 : Nm Θ θ t := ⟨h.1, Or.inr ⟨θ, hθ, 0, by simp⟩⟩
        exact Or.inl (Or.inr ⟨θ, hθ, Or.inl ⟨t, ⟨h.1, (not_le.1 h1).le⟩, B.nm_add h2 hc m⟩⟩)

lemma E0_f (hc : c ∈ W) {z : ℂ} (h : z ∈ E0 Θ c) : f c z ∈ E0 Θ c := by
  rw [B.mem_E0 hc] at h ⊢
  rcases h with rfl | ⟨φ, t, h, rfl⟩
  · exact Or.inl (B.fix c hc).1
  · exact Or.inr ⟨_, _, B.nm_two h, B.nm_step h hc⟩

lemma E_succ (hc : c ∈ W) {z : ℂ} (h : z ∈ E Θ s c) : z ∈ E Θ (s + 1) c := by
  change (f c)^[s + 1] z ∈ E0 Θ c; rw [Function.iterate_succ_apply']; exact B.E0_f hc h

lemma E_mono (hc : c ∈ W) {m n : ℕ} (h : m ≤ n) : E Θ m c ⊆ E Θ n c := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact Subset.trans ih fun z (hz : z ∈ E Θ n c) => B.E_succ hc hz

lemma E_f (hc : c ∈ W) {z : ℂ} (h : z ∈ E Θ s c) : f c z ∈ E Θ s c := by
  have h1 := B.E_succ hc h
  rw [E, mem_preimage, Function.iterate_succ_apply] at h1; exact h1

lemma nm_E (hc : c ∈ W) (h : Nm Θ φ t) (s : ℕ) : dyr Yb c φ t ∈ E Θ s c :=
  B.E_mono hc (Nat.zero_le s) ((B.mem_E0 hc).2 (Or.inr ⟨φ, t, h, rfl⟩))
lemma al_E (hc : c ∈ W) (s : ℕ) : α c ∈ E Θ s c :=
  B.E_mono hc (Nat.zero_le s) ((B.mem_E0 hc).2 (Or.inl rfl))

end Base

lemma lev_E {z : ℂ} (h : (1 / 2) ^ s ≤ Gr c z) : z ∈ E Θ s c := by
  right; change 1 ≤ Gr c _
  rw [Gr_iter]
  have h1 : (0 : ℝ) < 2 ^ s := by positivity
  calc (1 : ℝ) = 2 ^ s * (1 / 2) ^ s := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h h1.le

lemma G_sub_E {Θ : Finset ℝ} {s : ℕ} {c : ℂ} : G Θ s c ⊆ E Θ s c := fun _ h => Or.inl h

/-- the level of the critical point, if the critical value is not on the graph -/
lemma low_of_not {c : ℂ} (h : c ∉ E Θ s c) : Gr c 0 < (1 / 2) ^ (s + 1) := by
  by_contra! h1
  exact h (lev_E (by rw [gr_self]; rw [pow_succ] at h1; linarith))

lemma top_diff (h : Gr c₀ 0 < t) : DifferentiableAt ℂ (fun c => top Yb c φ t) c₀ :=
  by
  obtain ⟨h1, h2⟩ :=
    RecordWire.one_lt_exp (c := c₀) (ζ := (t : ℂ) + 2 * π * I * (φ : ℂ)) (by rwa [arg_re])
  exact
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => Yb p.1 p.2) (f := fun x : ℂ =>
        (exp ((t : ℂ) + 2 * π * I * (φ : ℂ)), x)) (hYb.an _ _ h1 h2)
        (analyticAt_const.prod analyticAt_id)).differentiableAt

/-- **a holomorphic motion of `E_s(c₀)` over `U`** that respects the dynamics and the names -/
structure Mot (Θ : Finset ℝ) (α : ℂ → ℂ) (U : Set ℂ) (c₀ : ℂ) (s : ℕ) (h : ℂ → ℂ → ℂ) : Prop where
  start : ∀ z ∈ E Θ s c₀, h c₀ z = z
  hol : ∀ z ∈ E Θ s c₀, DifferentiableOn ℂ (fun c => h c z) U
  inj : ∀ c ∈ U, InjOn (h c) (E Θ s c₀)
  img : ∀ c ∈ U, h c '' E Θ s c₀ = E Θ s c
  dyn : ∀ c ∈ U, ∀ z ∈ E Θ s c₀, h c (f c₀ z) = f c (h c z)
  lev : ∀ c ∈ U, ∀ z ∈ E Θ s c₀, Gr c (h c z) = Gr c₀ z
  top : ∀ c ∈ U, ∀ φ t : ℝ, (1 / 2) ^ s ≤ t → h c (top Yb c₀ φ t) = top Yb c φ t
  ray : ∀ c ∈ U, ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → h c (dyr Yb c₀ θ t) = dyr Yb c θ t
  al : ∀ c ∈ U, h c (α c₀) = α c
  low : ∀ c ∈ U, Gr c 0 < (1 / 2) ^ s

theorem mot_zero (B : Base Θ W α) (hUW : U ⊆ W) (h0 : c₀ ∈ U) : ∃ h, Mot Θ α U c₀ 0 h := by
  classical
  have hex :
    ∀ z, ∃ φ', ∀ φ t, Nm Θ φ t → z = dyr Yb c₀ φ t → Nm Θ φ' t ∧ z = dyr Yb c₀ φ' t :=
    fun z => by
    by_cases h : ∃ φ t, Nm Θ φ t ∧ z = dyr Yb c₀ φ t
    · obtain ⟨φ, t, h1, h2⟩ := h
      refine ⟨φ, fun φ' t' h3 h4 => ?_⟩
      have e : t = t' := by rw [← B.nm_gr h1 (hUW h0), ← h2, h4, B.nm_gr h3 (hUW h0)]
      exact e ▸ ⟨h1, h2⟩
    · exact ⟨0, fun φ t h1 h2 => (h ⟨φ, t, h1, h2⟩).elim⟩
  choose nm hnm' using hex
  have hc₀ := hUW h0
  have hnm : ∀ φ t, Nm Θ φ t → ∃ m : ℤ, nm (dyr Yb c₀ φ t) = φ + m := fun φ t h =>
    by
    have h3 := hnm' _ φ t h rfl
    exact B.nm_inj h h3.1 hc₀ h3.2
  let h : ℂ → ℂ → ℂ := fun c z => if z = α c₀ then α c else dyr Yb c (nm z) (Gr c₀ z)
  have hal : ∀ c, h c (α c₀) = α c := fun c => ite_eq_left rfl
  have hne : ∀ φ t, Nm Θ φ t → ∀ c ∈ W, dyr Yb c φ t ≠ α c := fun φ t hn c hc e =>
    by
    have h1 := B.nm_gr hn hc
    rw [e, B.gr_al hc] at h1; exact hn.1.ne h1
  have hh : ∀ φ t, Nm Θ φ t → ∀ c ∈ W, h c (dyr Yb c₀ φ t) = dyr Yb c φ t :=
    fun φ t hn c hc => by
    obtain ⟨m, hm⟩ := hnm φ t hn
    simp only [h, ite_eq_right (hne φ t hn c₀ hc₀), hm, B.nm_gr hn hc₀, B.nm_add hn hc]
  have hE : E Θ 0 c₀ = E0 Θ c₀ := rfl
  have top0 : ∀ c ∈ W, ∀ φ t : ℝ, 1 ≤ t → dyr Yb c φ t = DynR.top Yb c φ t :=
    fun c hc φ t ht => dyr_top hYb (by linarith [B.gr_zero hc])
  refine
    ⟨h, fun z hz => ?_, fun z hz => ?_, fun c hc z hz z' hz' e => ?_, fun c hc => ?_,
      fun c hc z hz => ?_, fun c hc z hz => ?_, fun c hc φ t ht => ?_, fun c hc θ hθ t ht =>
      ?_, fun c _ => hal c, fun c hc => by
        rw [pow_zero]
        linarith [B.gr_zero (hUW hc)]⟩
  · rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩
    · exact hal _
    · exact hh φ t hn c₀ hc₀
  · rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩
    · simp only [hal]; exact B.hol.mono hUW
    · exact fun c hc =>
        ((B.nm_diff hn (hUW hc)).differentiableWithinAt).congr
          (fun c hc => hh φ t hn c (hUW hc)) (hh φ t hn c (hUW hc))
  · have hc := hUW hc
    rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩ <;>
      rcases (B.mem_E0 hc₀).1 hz' with rfl | ⟨φ', t', hn', rfl⟩
    · rfl
    · rw [hal, hh _ _ hn' c hc] at e; exact (hne _ _ hn' c hc e.symm).elim
    · rw [hal, hh _ _ hn c hc] at e; exact (hne _ _ hn c hc e).elim
    · rw [hh _ _ hn c hc, hh _ _ hn' c hc] at e
      have e1 : t = t' := by rw [← B.nm_gr hn hc, e, B.nm_gr hn' hc]
      subst e1
      obtain ⟨m, rfl⟩ := B.nm_inj hn hn' hc e
      exact (B.nm_add hn hc₀ m).symm
  · have hc := hUW hc
    ext w
    change _ ↔ w ∈ E0 Θ c
    rw [B.mem_E0 hc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩
      · exact Or.inl (hal c)
      · exact Or.inr ⟨φ, t, hn, hh φ t hn c hc⟩
    · rintro (rfl | ⟨φ, t, hn, rfl⟩)
      · exact ⟨α c₀, (B.mem_E0 hc₀).2 (Or.inl rfl), hal c⟩
      · exact ⟨_, (B.mem_E0 hc₀).2 (Or.inr ⟨φ, t, hn, rfl⟩), hh φ t hn c hc⟩
  · have hc := hUW hc
    rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩
    · rw [(B.fix c₀ hc₀).1, hal, (B.fix c hc).1]
    · rw [B.nm_step hn hc₀, hh _ _ (B.nm_two hn) c hc, hh _ _ hn c hc, B.nm_step hn hc]
  · have hc := hUW hc
    rcases (B.mem_E0 hc₀).1 hz with rfl | ⟨φ, t, hn, rfl⟩
    · rw [hal, B.gr_al hc, B.gr_al hc₀]
    · rw [hh _ _ hn c hc, B.nm_gr hn hc, B.nm_gr hn hc₀]
  · rw [pow_zero] at ht
    rw [← top0 c₀ hc₀ φ t ht, ← top0 c (hUW hc) φ t ht]
    exact hh φ t ⟨by linarith, Or.inl ht⟩ c (hUW hc)
  · exact hh θ t ⟨ht, Or.inr ⟨θ, hθ, 0, by simp⟩⟩ c (hUW hc)

/-- a holomorphic square root with a given value -/
lemma sqrt_on (hU : IsOpen U) (hs : IsSimplyConnected U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hne : ∀ c ∈ U, g c ≠ 0) (h0 : c₀ ∈ U) {z : ℂ}
    (hz : z ^ 2 = g c₀) :
    ∃ X : ℂ → ℂ, DifferentiableOn ℂ X U ∧ (∀ c ∈ U, X c ^ 2 = g c) ∧ X c₀ = z :=
  by
  obtain ⟨L, hL, he⟩ := RayL.exists_log hU hs hg hne
  have h1 : ∀ c ∈ U, exp (L c / 2) ^ 2 = g c := fun c hc => by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (L c / 2) = L c by push_cast; ring,
      he c hc]
  have hd : DifferentiableOn ℂ (fun c => exp (L c / 2)) U := (hL.div_const 2).cexp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((h1 c₀ h0).trans hz.symm) with h | h
  · exact ⟨_, hd, h1, h⟩
  · exact
      ⟨fun c => -exp (L c / 2), hd.neg, fun c hc => by rw [neg_sq]; exact h1 c hc, by
        simp only [h, neg_neg]⟩

/-- two square roots of the same function without zeros agree if they agree at one point -/
lemma sqrt_uniq (hs : IsPreconnected U) {X X' g : ℂ → ℂ} (hX : ContinuousOn X U)
    (hX' : ContinuousOn X' U) (h1 : ∀ c ∈ U, X c ^ 2 = g c) (h2 : ∀ c ∈ U, X' c ^ 2 = g c)
    (hne : ∀ c ∈ U, g c ≠ 0) (h0 : c₀ ∈ U) (e : X c₀ = X' c₀) : EqOn X X' U :=
  hs.eq_of_sq_eq hX hX' (fun c hc => by simp only [Pi.pow_apply]; rw [h1 c hc, h2 c hc])
    (fun {c} hc h => hne c hc (by rw [← h2 c hc, h]; ring)) h0 e

/-- **the lift** -/
theorem Mot.succ (B : Base Θ W α) (hUW : U ⊆ W) (hU : IsOpen U) (hs : IsSimplyConnected U)
    (h0 : c₀ ∈ U) {h : ℂ → ℂ → ℂ} (M : Mot Θ α U c₀ s h) (hv : ∀ c ∈ U, c ∉ E Θ s c) :
    ∃ h', Mot Θ α U c₀ (s + 1) h' :=
  by
  have hc₀ := hUW h0
  have hUp : IsPreconnected U := hs.isPathConnected.isConnected.isPreconnected
  have hin : ∀ c ∈ U, ∀ w ∈ E Θ s c₀, h c w ∈ E Θ s c := fun c hc w hw =>
    M.img c hc ▸ mem_image_of_mem _ hw
  have hne : ∀ w ∈ E Θ s c₀, ∀ c ∈ U, h c w - c ≠ 0 := fun w hw c hc e =>
    hv c hc (by have := hin c hc w hw; rwa [sub_eq_zero.1 e] at this)
  have hd : ∀ w ∈ E Θ s c₀, DifferentiableOn ℂ (fun c => h c w - c) U := fun w hw =>
    (M.hol w hw).sub differentiableOn_id
  have key :
    ∀ z,
      ∃ X : ℂ → ℂ,
        z ∈ E Θ (s + 1) c₀ →
          DifferentiableOn ℂ X U ∧ (∀ c ∈ U, X c ^ 2 = h c (f c₀ z) - c) ∧ X c₀ = z :=
    fun z => by
    by_cases hz : z ∈ E Θ (s + 1) c₀
    · have hz' : f c₀ z ∈ E Θ s c₀ := hz
      obtain ⟨X, h1⟩ :=
        sqrt_on hU hs (hd _ hz') (hne _ hz') h0 (z := z) (by rw [M.start _ hz', f_eq]; ring)
      exact ⟨X, fun _ => h1⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose X hX using key
  have hXf : ∀ z ∈ E Θ (s + 1) c₀, ∀ c ∈ U, f c (X z c) = h c (f c₀ z) := fun z hz c hc =>
    by rw [f_eq, (hX z hz).2.1 c hc]; ring
  have huniq :
    ∀ z ∈ E Θ (s + 1) c₀,
      ∀ g : ℂ → ℂ,
        ContinuousOn g U →
          (∀ c ∈ U, f c (g c) = h c (f c₀ z)) → g c₀ = z → ∀ c ∈ U, X z c = g c :=
    fun z hz g hg h1 h2 =>
    sqrt_uniq (g := fun c => h c (f c₀ z) - c) hUp (hX z hz).1.continuousOn hg (hX z hz).2.1
      (fun c hc => by rw [← h1 c hc, f_eq]; ring) (hne _ hz) h0
      ((hX z hz).2.2.trans h2.symm)
  have hneg : ∀ z ∈ E Θ (s + 1) c₀, -z ∈ E Θ (s + 1) c₀ ∧ ∀ c ∈ U, X (-z) c = -X z c :=
    fun z hz => by
    have e : f c₀ (-z) = f c₀ z := by simp [f_eq]
    have h1 : -z ∈ E Θ (s + 1) c₀ := by change f c₀ (-z) ∈ E Θ s c₀; rw [e]; exact hz
    exact
      ⟨h1,
        huniq _ h1 _ (hX z hz).1.continuousOn.neg
          (fun c hc => by rw [e, ← hXf z hz c hc]; simp [f_eq])
          (by simp only [(hX z hz).2.2])⟩
  have hold : ∀ z ∈ E Θ s c₀, ∀ c ∈ U, X z c = h c z := fun z hz =>
    huniq z (B.E_succ hc₀ hz) _ (M.hol z hz).continuousOn
      (fun c hc => (M.dyn c hc z hz).symm) (M.start z hz)
  have hlow : ∀ c ∈ U, Gr c 0 < (1 / 2) ^ (s + 1) := fun c hc => low_of_not (hv c hc)
  refine
    ⟨fun c z => X z c, fun z hz => (hX z hz).2.2, fun z hz => (hX z hz).1,
      fun c hc z hz z' hz' e => ?_, fun c hc => ?_, fun c hc z hz => ?_, fun c hc z hz =>
      ?_, fun c hc φ t ht => ?_, fun c hc θ hθ t ht => ?_, fun c hc => ?_, hlow⟩
  · have e : X z c = X z' c := e
    have h1 : h c (f c₀ z) = h c (f c₀ z') := by rw [← hXf z hz c hc, ← hXf z' hz' c hc, e]
    rcases f_pm (M.inj c hc hz hz' h1) with h2 | h2
    · exact h2
    · subst h2
      rw [(hneg z' hz').2 c hc] at e
      have e2 : X z' c = 0 := by have := neg_eq_iff_add_eq_zero.1 e; exact (add_self_eq_zero.1 this)
      exact (hne _ hz' c hc (by rw [← (hX z' hz').2.1 c hc, e2]; ring)).elim
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      change f c (X z c) ∈ E Θ s c
      rw [hXf z hz c hc]; exact hin c hc _ hz
    · intro hx
      obtain ⟨w, hw, e⟩ : f c x ∈ h c '' E Θ s c₀ := by rw [M.img c hc]; exact hx
      obtain ⟨z, hz⟩ : ∃ z, z ^ 2 = w - c₀ := IsAlgClosed.exists_pow_nat_eq _ two_pos
      have e1 : f c₀ z = w := by rw [f_eq, hz]; ring
      have hzE : z ∈ E Θ (s + 1) c₀ := by change f c₀ z ∈ E Θ s c₀; rwa [e1]
      have h2 : f c x = f c (X z c) := by rw [hXf z hzE c hc, e1, e]
      rcases f_pm h2 with h3 | h3
      · exact ⟨z, hzE, h3.symm⟩
      · exact ⟨-z, (hneg z hzE).1, by rw [h3]; exact (hneg z hzE).2 c hc⟩
  · show X (f c₀ z) c = f c (X z c)
    rw [hXf z hz c hc]; exact hold _ hz c hc
  · have h1 := M.lev c hc _ hz
    rw [← hXf z hz c hc, Gr_f, Gr_f] at h1
    change Gr c (X z c) = _; linarith
  · have h1 := hlow c₀ h0
    have h2 : DynR.top Yb c₀ φ t ∈ E Θ (s + 1) c₀ :=
      lev_E (by rwa [top_gr hYb (h1.trans_le ht)])
    refine
      huniq _ h2 (fun c => DynR.top Yb c φ t)
        (fun c hc => (top_diff ((hlow c hc).trans_le ht)).continuousAt.continuousWithinAt)
        (fun c hc => ?_) rfl c hc
    have e : ∀ c ∈ U, f c (DynR.top Yb c φ t) = DynR.top Yb c (2 * φ) (2 * t) := fun c hc =>
      by simpa using top_iter hYb (θ := φ) ((hlow c hc).trans_le ht) 1
    rw [e c hc, e c₀ h0, M.top c hc]
    rw [pow_succ] at ht; linarith
  · show X _ c = _
    rw [hold _ (B.nm_E hc₀ ⟨ht, Or.inr ⟨θ, hθ, 0, by simp⟩⟩ s) c hc];
    exact M.ray c hc θ hθ t ht
  · show X _ c = _
    rw [hold _ (B.al_E hc₀ s) c hc]; exact M.al c hc

/-- **the moving graph** -/
theorem exists_mot (B : Base Θ W α) (hUW : U ⊆ W) (hU : IsOpen U) (hs : IsSimplyConnected U)
    (h0 : c₀ ∈ U) : ∀ s, (∀ j < s, ∀ c ∈ U, c ∉ E Θ j c) → ∃ h, Mot Θ α U c₀ s h
  | 0, _ => mot_zero B hUW h0
  | s + 1, hv =>
    by
    obtain ⟨h, M⟩ := exists_mot B hUW hU hs h0 s fun j hj => hv j (by omega)
    exact M.succ B hUW hU hs h0 (hv s (by omega))

end MLC.Yoc
