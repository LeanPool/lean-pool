/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReF
public import LeanPool.MandelbrotLocalConnectivity.ReG
public import LeanPool.MandelbrotLocalConnectivity.RdG

/-! # The end of Part B, VIII: there is a map in the class, for all marks

* `pcEx2`: `Rd.pcEx` for several marks in one hole. The hypotheses are given in coverings of the
  punctured planes: `hbase` for one mark `bs i` in each hole, `hloop` for the other marks.
* `outEx2`: the outer region with one hole, with the lift of the new map. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Re
open MLC.PBw MLC.Cusp MLC.Rd

variable {B B' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

private lemma homeomorph_coordinate_region {χ χ' H : ℂ ≃ₜ ℂ} {S : Set ℂ}
    (h : ∀ x, χ x ∈ S → χ' (H x) = χ x) (z : ℂ) :
    χ' (H z) ∈ S ↔ χ z ∈ S := by
  constructor
  · intro hz
    let x := χ.symm (χ' (H z))
    have hx : χ x = χ' (H z) := χ.apply_symm_apply _
    have hxS : χ x ∈ S := hx.symm ▸ hz
    have hxz := H.injective (χ'.injective ((h x hxS).trans hx))
    rw [← hxz, hx]
    exact hz
  · intro hz
    rw [h z hz]
    exact hz

/-- `hbase`: the lift of `F` takes the path `α` with the radius to `α'` with the radius, where
`α`, `ω · τ (bs i)` have lifts with the same end. `hloop`: the lift of `F` takes the loop `(ω · τ
m) (ω · τ (bs i))⁻¹` to that of `ω'`, `τ'`. -/
theorem pcEx2 {k N : ℕ} (hm : Fin N → Fin k) (bs : Fin k → Fin N) (hb : ∀ i, hm (bs i) = i)
    {O O' : Set ℂ} {φ φ' : Fin (k + 1) → ℂ → ℂ} {P P' : ℂ → ℂ} {u v : Fin N → ℂ} {a a' : Fin k →
    ℂ} {χ₀ χ₀' : ℂ ≃ₜ ℂ} {χ χ' : Fin k → ℂ ≃ₜ ℂ}
    {F : ℂ ≃ₜ ℂ} {T : ℂ → ℂ} {o s : ℂ} {ω ω' : ℝ → ℂ} {τ τ' : Fin N → ℝ → ℂ} (h : Cv B (range a)ᶜ
        p) (h' : Cv B' (range a')ᶜ p') (hT : Lft B B' p p' F T) (hsB : s ∈ B) (hso : p s = o)
    (hr : 1 < r) (C : Cts r O φ a χ₀ χ) (C' : Cts r O' φ' a' χ₀' χ') (hP : Univ O P)
        (hP' : Univ O' P') (hb0 : P 0 = φ 0 1) (hb0' : P' 0 = φ' 0 1)
    (hF : QcH F) (hFa : ∀ i, F (a i) = a' i) (hout : ∀ z, ‖χ₀ o‖ ≤ ‖χ₀ z‖ → 1 / r < ‖χ₀' (F z)‖)
        (hω : Pth {z | 1 / r < ‖χ₀ z‖} o (φ 0 1) ω) (hω' : Pth {z | 1 / r < ‖χ₀' z‖} (F o)
        (φ' 0 1) ω')
    (hτ : ∀ m, Pth O (φ 0 1) (φ (hm m).succ 1) (τ m) ∧ Pth O' (φ' 0 1) (φ' (hm m).succ 1) (τ' m))
        (hu : ∀ m, En (ball 0 1) P (τ m) 0 (u m) ∧ En (ball 0 1) P' (τ' m) 0 (v m))
    (hbase : ∀ i, ∃ (α α' : ℝ → ℂ) (x e x' e' : ℂ), En B p (cat ω (τ (bs i))) s e ∧ En B p α x e ∧
        En B' p' (cat ω' (τ' (bs i))) (T s) e' ∧ En B' p' α' x' e' ∧ T x = x' ∧ Lnd (range a')ᶜ (F
        ∘ cat α (rad (χ i))) (cat α' (rad (χ' i))))
    (hloop : ∀ m, ∃ z e z' e' : ℂ, En B p (cat ω (τ m)) s e ∧ En B p (cat ω (τ (bs (hm m))))
        z e ∧ En B' p' (cat ω' (τ' m)) (T s) e' ∧ En B' p' (cat ω' (τ' (bs (hm m)))) z' e' ∧ T z =
        z') :
    ∃ H K, Gehr.MQc O H K ∧ Mp2 r O O' φ φ' P P' u v H := by
  have r0 : 0 < r := by linarith
  have ir : 0 < 1 / r := by positivity
  have ir1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have n1 : 1 / r < ‖(1 : ℂ)‖ := by rw [norm_one]; exact ir1
  have n2 : ‖(1 : ℂ)‖ < r := by rw [norm_one]; exact hr
  have l1 : (0 : ℂ) ∈ Lh r := by change ‖exp 0‖ < r; simpa using hr
  have hX : IsOpen (range a)ᶜ := (finite_range a).isClosed.isOpen_compl
  have hX' : IsOpen (range a')ᶜ := (finite_range a').isClosed.isOpen_compl
  have hOX : O ⊆ (range a)ᶜ := fun z hz => ((cts_mem C hr).1 hz).1
  have hOX' : O' ⊆ (range a')ᶜ := fun z hz => ((cts_mem C' hr).1 hz).1
  have hO := C.opn
  have hO' := C'.opn
  have Q := cts_ed C hr
  have Q' := cts_ed C' hr
  have hFX : MapsTo F (range a)ᶜ (range a')ᶜ := by
    rintro z hz ⟨i, hi⟩
    exact hz ⟨i, F.injective (by rw [hFa, hi])⟩
  have fO : ∀ j, φ j 1 ∈ O := fun j => C.sub' hr j ⟨1, ⟨n1, n2⟩, rfl⟩
  have fO' : ∀ j, φ' j 1 ∈ O' := fun j => C'.sub' hr j ⟨1, ⟨n1, n2⟩, rfl⟩
  have wX : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∈ (range a)ᶜ := fun t ht => (Q 0).sub (hω.2.1 ht)
  have wX' : ∀ t ∈ Icc (0 : ℝ) 1, ω' t ∈ (range a')ᶜ := fun t ht => (Q' 0).sub (hω'.2.1 ht)
  have hFo : p' (T s) = ω' 0 := by rw [hT.eq _ hsB, hso, hω'.2.2.1]
  obtain ⟨b, e_b⟩ := En.ex h hX hω.1 wX hsB (by rw [hso, hω.2.2.1])
  obtain ⟨b', e_b'⟩ := En.ex h' hX' hω'.1 wX' (hT.maps hsB) hFo
  obtain ⟨-, bB, -, hb1⟩ := e_b.mem
  obtain ⟨-, bB', -, hb1'⟩ := e_b'.mem
  rw [hω.2.2.2] at hb1
  rw [hω'.2.2.2] at hb1'
  -- the lifted disks at `∞`
  obtain ⟨E₀, hE₀, hE₀0⟩ := exists_lf h hX r0 (Q 0)
    l1 bB (by rw [hb1, C.outer 1 n1 n2, exp_zero]; simp [Ee])
  obtain ⟨E₀', hE₀', hE₀0'⟩ := exists_lf h' hX' r0 (Q' 0)
    l1 bB' (by rw [hb1', C'.outer 1 n1 n2, exp_zero]; simp [Ee])
  obtain ⟨w, w1, w0, w2⟩ := id e_b
  obtain ⟨w', w1', w0', w2'⟩ := id e_b'
  obtain ⟨ξ, x1, x2⟩ := stay h (Q 0) hE₀ w1.1 (fun t ht => ⟨(w1.2 t ht).1,
      by rw [(w1.2 t ht).2]; exact hω.2.1 ht⟩) i1 ⟨0, l1, by rw [w2, hE₀0]⟩ 0 i0
  have x' := stay h' (Q' 0) hE₀' w1'.1 (fun t ht => ⟨(w1'.2 t ht).1,
      by rw [(w1'.2 t ht).2]; exact hω'.2.1 ht⟩) i1 ⟨0, l1, by rw [w2', hE₀0']⟩ 0 i0
  have hT0 : T (w 0) = w' 0 := by rw [w0, w0']
  have ho : ‖χ₀ o‖ = ‖exp ξ‖⁻¹ := by
    have h1 := (w1.2 0 i0).2
    rw [x2, hE₀.eq _ x1, hω.2.2.1] at h1
    rw [← h1]; simp [Ee]
  have M0 : Mt r (Ee χ₀ χ 0) (Ee χ₀' χ' 0) E₀ E₀' F T := by
    refine Mt.of h' (Q' 0) hE₀ hE₀' hT (lc_inf C.qc₀ C'.qc₀ hF r0) fun δ hδ => ?_
    set y : ℝ := min ξ.re (Real.log δ - 1) with hy
    have y1 : (y : ℂ) ∈ Lh δ := by
      change ‖exp (y : ℂ)‖ < δ
      rw [norm_exp, ofReal_re, ← Real.lt_log_iff_exp_lt hδ]
      linarith [min_le_right ξ.re (Real.log δ - 1)]
    refine ⟨y, y1, stay_seg h' (Q' 0) hE₀ hE₀' hT (ζ₀ := ξ) (fun x hx => ?_)
        (by rw [← x2, hT0]; exact x')⟩
    have x3 : x.re ≤ ξ.re := by
      have hcv : Convex ℝ {z : ℂ | z.re ≤ ξ.re} := (convex_Iic ξ.re).linear_preimage Complex.reLm
      exact hcv.segment_subset (show ξ.re ≤ ξ.re from le_rfl) (show (y : ℂ).re ≤ ξ.re by
          rw [ofReal_re]; exact min_le_left _ _) hx
    have x4 : ‖exp x‖ ≤ ‖exp ξ‖ := by rw [norm_exp, norm_exp]; exact Real.exp_le_exp.2 x3
    refine ⟨lt_of_le_of_lt x4 x1, hout _ ?_⟩
    change ‖χ₀ o‖ ≤ ‖χ₀ (χ₀.symm (exp x)⁻¹)‖
    rw [Homeomorph.apply_symm_apply, norm_inv, ho]
    exact inv_anti₀ (norm_pos_iff.2 ez_ne) x4
  -- the lifts of `τ i`, `τ' i`
  have L1 := fun i => h.lp hX (hτ i).1.1 (fun t ht => hOX ((hτ i).1.2.1 ht)) i0 bB (by rw [hb1,
      (hτ i).1.2.2.1])
  choose c c1 c2 using L1
  have L2 := fun i => h'.lp hX' (hτ i).2.1 (fun t ht => hOX' ((hτ i).2.2.1 ht)) i0 bB' (by rw
      [hb1', (hτ i).2.2.2.1])
  choose c' c1' c2' using L2
  have L3 := fun i : Fin k => exists_lf h hX r0 (Q i.succ) l1 ((c1 (bs i)).2 1 i1).1 (by
      rw [((c1 (bs i)).2 1 i1).2, (hτ _).1.2.2.2, hb, exp_zero]; exact C.inner i 1 n1 n2)
  choose E hE hE0 using L3
  have L4 := fun i : Fin k => exists_lf h' hX' r0 (Q' i.succ) l1 ((c1' (bs i)).2 1 i1).1 (by
      rw [((c1' (bs i)).2 1 i1).2, (hτ _).2.2.2.2, hb, exp_zero]; exact C'.inner i 1 n1 n2)
  choose E' hE' hE0' using L4
  -- the ends of `ω · τ m`
  have en : ∀ m, En B p (cat ω (τ m)) s (c m 1) := fun m => e_b.cat ⟨c m, c1 m, c2 m, rfl⟩
  have en' : ∀ m, En B' p' (cat ω' (τ' m)) (T s) (c' m 1) := fun m => e_b'.cat ⟨c' m, c1' m,
      c2' m, rfl⟩
  have M : ∀ i, Mt r (χ i).symm (χ' i).symm (E i) (E' i) F T := fun i => by
    obtain ⟨α, α', x, e, x', e', g1, g2, g3, g4, g5, g6⟩ := hbase i
    obtain rfl := (en (bs i)).uniq h g1
    obtain rfl := (en' (bs i)).uniq h' g3
    obtain ⟨d, d1, d2, d3⟩ := id g2
    obtain ⟨d', d1', d2', d3'⟩ := id g4
    have α1 : α 1 = (χ i).symm 1 := by rw [← g2.mem.2.2.2, (en (bs
        i)).mem.2.2.2, ← C.inner i 1 n1 n2]; norm_num [PBw.cat, (hτ _).1.2.2.2, hb]
    refine mt_fin h' hX' hr (Q' i.succ) (cts_ne C' i) (C'.zero i) (hE i) (hE' i) hT (lc_fin (C.qc
        i) (C'.qc i) hF r0 (C.zero i) (C'.zero i) (hFa i))
      (d1.cat (lp_rad hr (hE i)) (by rw [rl_zero, hE0, d3])) (d1'.cat (lp_rad hr (hE' i))
          (by rw [rl_zero, hE0', d3'])) ?_ g6 ?_ (m := 2) (by norm_num) fun t _ ht => ?_
    · simp [PBw.cat, d2, d2', g5]
    · have : PBw.cat α (PBw.rad (χ i)) 1 = a i := by
        have h1 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
        rw [PBw.cat, ite_eq_right h1, PBw.rad, Homeomorph.symm_apply_eq, C.zero]; norm_num
      rw [this, hFa]
    · have h1 : ¬ t ≤ 1 / 2 := by norm_num at ht ⊢; exact ht
      rw [PBw.cat, PBw.cat, ite_eq_right h1, ite_eq_right h1, show 2 * t - 1 = 1 - 2 * (1 - t)
          by ring]; exact ⟨rfl, rfl⟩
  -- the normalized map
  obtain ⟨H, T₁, m1, m2, -, -, m5, m6⟩ := normal2 h h' hX hX' hr Q Q' (cts_dj C) (cts_dj C') (E :=
      Fin.cases E₀ E) (E' := Fin.cases E₀' E') (Fin.cases hE₀ hE) (Fin.cases hE₀' hE')
      hF hT (Fin.cases M0 M)
  have m0 : ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E₀ ζ) = E₀' ζ := m5 0
  have ms : ∀ i, ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E i ζ) = E' i ζ := fun i => m5 i.succ
  have rel : ∀ i z, ‖χ i z‖ ≤ 1 → χ' i (H z) = χ i z := fun i => disk_id hr (hE i) (hE' i) m2 (ms i)
  have rel0 : ∀ z, 1 ≤ ‖χ₀ z‖ → χ₀' (H z) = χ₀ z := fun z hz => by
    have h0 : (χ₀ z)⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 (by linarith))
    have h2 : ‖exp (log (χ₀ z)⁻¹)‖ ≤ 1 := by
      rw [exp_log h0, norm_inv]
      exact inv_le_one_of_one_le₀ hz
    have h3 : log (χ₀ z)⁻¹ ∈ Lh r := lt_of_le_of_lt h2 hr
    have h4 := m2.eq _ (hE₀.maps _ h3)
    rw [m0 _ h2, hE₀'.eq _ h3, hE₀.eq _ h3, exp_log h0] at h4
    simp only [Ee, Fin.cases_zero, inv_inv, Homeomorph.symm_apply_apply] at h4
    rw [← h4, Homeomorph.apply_symm_apply]
  have HO : ∀ z, H z ∈ O' ↔ z ∈ O := fun z => by
    rw [C.region, C'.region]
    have q0 : ‖χ₀' (H z)‖ < r ↔ ‖χ₀ z‖ < r := by
      rw [← not_le, ← not_le, not_iff_not]
      exact homeomorph_coordinate_region (S := {w | r ≤ ‖w‖})
        (fun x hx => rel0 x (hr.le.trans hx)) z
    have qi : ∀ i, 1 / r < ‖χ' i (H z)‖ ↔ 1 / r < ‖χ i z‖ := fun i => by
      rw [← not_le, ← not_le, not_iff_not]
      exact homeomorph_coordinate_region (S := {w | ‖w‖ ≤ 1 / r})
        (fun x hx => rel i x (hx.trans ir1.le)) z
    simp only [mem_ofPred_eq, q0, qi]
  have col : ∀ j, ∀ w, 1 / r < ‖w‖ → ‖w‖ ≤ 1 → H (φ j w) = φ' j w := by
    refine Fin.cases (fun w h1 h2 => ?_) fun i w h1 h2 => ?_
    · have h3 : ‖w‖ < r := by linarith
      have h4 := rel0 (φ 0 w) (by rw [C.c0 h1 h3, le_div_iff₀ (by linarith)]; linarith)
      rw [C'.outer w h1 h3, ← Homeomorph.symm_apply_apply χ₀' (H (φ 0 w)), h4, C.outer w h1 h3,
          Homeomorph.apply_symm_apply]
    · have h3 : ‖w‖ < r := by linarith
      have h4 := rel i (φ i.succ w) (by rw [C.ci h1 h3]; exact h2)
      rw [C'.inner i w h1 h3, ← Homeomorph.symm_apply_apply (χ' i) (H (φ i.succ w)), h4, C.ci h1 h3]
  have col1 : ∀ j, H (φ j 1) = φ' j 1 := fun j => col j 1 n1 (by rw [norm_one])
  -- all marks
  have mb : ∀ i, T₁ (c (bs i) 1) = c' (bs i) 1 := fun i => by rw [← hE0, ← hE0', ms i 0 (by simp)]
  have mk : ∀ m, T₁ (c m 1) = c' m 1 := fun m => by
    obtain ⟨z, e, z', e', g1, g2, g3, g4, g5⟩ := hloop m
    obtain rfl := (en m).uniq h g1
    obtain rfl := (en' m).uniq h' g3
    have hι : Nontrivial (Fin (k + 1)) := ⟨⟨0, (hm m).succ, (Fin.succ_ne_zero _).symm⟩⟩
    obtain ⟨g, d1, d2⟩ := dk h hX hsB g2.mem.1 (by rw [g2.mem.2.2.1, (en m).mem.2.2.1]; simp
        [PBw.cat])
    obtain ⟨g', d1', d2'⟩ := dk h' hX' (hT.maps hsB)
      g4.mem.1 (by rw [g4.mem.2.2.1, (en' m).mem.2.2.1]; simp [PBw.cat])
    have e1 : g (c (bs (hm m)) 1) = c m 1 := by
      have := (en (bs (hm m))).dk d1
      rw [d2] at this
      exact this.uniq h g2
    have e2 : g' (c' (bs (hm m)) 1) = c' m 1 := by
      have := (en' (bs (hm m))).dk d1'
      rw [d2'] at this
      exact this.uniq h' g4
    have e3 := m6 hι g g' d1 d1' (lft_eq h h' (F := F) (d1.comp hT) (hT.comp d1')
        hsB (by simp only [d2, d2']; exact g5)) _ (en (bs (hm m))).mem.2.1
    rw [← e1, e3, mb, e2]
  -- the lift to the coverings of the pieces
  have V := cv_univ hP
  have V' := cv_univ hP'
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨T₂, t1, t2⟩ := exists_lft V V' hO' H.continuous.continuousOn (fun z hz => (HO z).2 hz)
      z0 z0 (by rw [hb0, hb0', col1])
  obtain ⟨Cq, s1, s2, s3, s4, s5, s6⟩ := squeeze hr Q' (cts_dj C') ir1
  obtain ⟨K, hK⟩ := Qc.mqc m1
  refine ⟨H, K, MLC.Str.mono hK hO (subset_univ _), H.injective.injOn, ?_, col, T₂, t1.cont,
      t1.maps, fun z hz => t1.eq z (mem_ball_zero_iff.2 hz), t2, fun i => ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (HO z).2 hz
    · intro hy
      exact ⟨H.symm y, (HO _).1 (by rwa [Homeomorph.apply_symm_apply]), H.apply_symm_apply y⟩
  · obtain ⟨⟨l, A1, l0, l1⟩, l', A2, l0', l1'⟩ := hu i
    obtain ⟨κ, k1, k2, k3, k4⟩ := lnd_of h' ((c1 i).map m2) (c1' i)
      (by rw [Function.comp_apply, c2, c2', ← hE₀0, ← hE₀0', m0 0 (by simp)])
      (by rw [Function.comp_apply, mk i])
    have e0 : (H ∘ τ i) 0 = φ' 0 1 := by rw [Function.comp_apply, (hτ i).1.2.2.1, col1]
    have e1 : (H ∘ τ i) 1 = φ' (hm i).succ 1 := by rw [Function.comp_apply, (hτ i).1.2.2.2, col1]
    have := sq_ends V' hO' hOX' s1 s3 (fun t ht z hz => (cts_mem C' hr).2 ⟨s2 t ht z (hOX' hz),
        fun j => s4 t ht z (hOX' hz) j (((cts_mem C' hr).1 hz).2 j)⟩) (fun z hz => (cts_mem C'
        hr).2 ⟨s2 1 i1 z hz, s5 z hz⟩) (A1.map t1) A2 (by rw [Function.comp_apply, l0, l0', t2])
      (by rw [e0]; exact s6 _ (hOX' (fO' 0)) (cts_core C' hr 0))
          (by rw [e1]; exact s6 _ (hOX' (fO' _)) (cts_core C' hr _)) k1 k2 k3 k4
    rwa [Function.comp_apply, l1, l1'] at this

/--
**The outer region with one hole.** `T` = the lift of `F`; the new map has a lift `T₁` that is `T`
over the points where nothing changes, and takes the end `e` of `α` to the end `e'` of `α'`.
-/
theorem outEx2 {a a' : ℂ} {χ χ' F : ℂ ≃ₜ ℂ} {T : ℂ → ℂ} (h : Cv B { a }ᶜ p)
    (h' : Cv B' { a' }ᶜ p') (hT : Lft B B' p p' F T) (hr : 1 < r) (hχ : QcH χ)
    (hχ' : QcH χ') (h0 : χ a = 0) (h0' : χ' a' = 0) (hF : QcH F) (hFa : F a = a')
    {α α' : ℝ → ℂ} {x e x' e' : ℂ} (g1 : En B p α x e) (g2 : En B' p' α' x' e')
    (g3 : T x = x') (α1 : α 1 = χ.symm 1) (α1' : α' 1 = χ'.symm 1)
    (hL : Lnd { a' }ᶜ (F ∘ cat α (rad χ)) (cat α' (rad χ'))) :
    ∃ (H : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ),
      QcH H ∧
        Lft B B' p p' H T₁ ∧
          (∀ z, ‖χ z‖ ≤ 1 → χ' (H z) = χ z) ∧
            (∀ z, r ≤ ‖χ z‖ → r ≤ ‖χ' (F z)‖ → H z = F z) ∧
              (∀ u ∈ B, r ≤ ‖χ (p u)‖ → r ≤ ‖χ' (F (p u))‖ → T₁ u = T u) ∧ T₁ e = e' :=
  by
  have r0 : 0 < r := by linarith
  have hX : IsOpen ({ a }ᶜ : Set ℂ) := isOpen_compl_singleton
  have hX' : IsOpen ({ a' }ᶜ : Set ℂ) := isOpen_compl_singleton
  have hne : ∀ z ∈ ({ a }ᶜ : Set ℂ), χ z ≠ 0 := fun z hz h1 =>
    hz (χ.injective (h1.trans h0.symm))
  have hne' : ∀ z ∈ ({ a' }ᶜ : Set ℂ), χ' z ≠ 0 := fun z hz h1 =>
    hz (χ'.injective (h1.trans h0'.symm))
  have P :=
    ed_fin (r := r) hχ (X := { a }ᶜ)
      (fun z hz h1 => hz.1 (by rw [show z = a from h1]; exact h0)) hne
  have P' :=
    ed_fin (r := r) hχ' (X := { a' }ᶜ)
      (fun z hz h1 => hz.1 (by rw [show z = a' from h1]; exact h0')) hne'
  have l1 : (0 : ℂ) ∈ Lh r := by change ‖exp 0‖ < r; simpa using hr
  obtain ⟨E, hE, hE0⟩ :=
    exists_lf h hX r0 P l1 g1.mem.2.1 (by rw [g1.mem.2.2.2, α1, exp_zero])
  obtain ⟨E', hE', hE0'⟩ :=
    exists_lf h' hX' r0 P' l1 g2.mem.2.1 (by rw [g2.mem.2.2.2, α1', exp_zero])
  obtain ⟨d, d1, d2, d3⟩ := id g1
  obtain ⟨d', d1', d2', d3'⟩ := id g2
  have M : Mt r χ.symm χ'.symm E E' F T :=
    by
    refine
      mt_fin h' hX' hr P' hne' h0' hE hE' hT (lc_fin hχ hχ' hF r0 h0 h0' hFa)
        (d1.cat (lp_rad hr hE) (by rw [rl_zero, hE0, d3]))
        (d1'.cat (lp_rad hr hE') (by rw [rl_zero, hE0', d3'])) ?_ hL ?_ (m := 2)
        (by norm_num) fun t _ ht => ?_
    · simp [PBw.cat, d2, d2', g3]
    · have : PBw.cat α (PBw.rad χ) 1 = a :=
        by
        have h1 : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
        rw [PBw.cat, ite_eq_right h1, PBw.rad, Homeomorph.symm_apply_eq, h0]; norm_num
      rw [this, hFa]
    · have h1 : ¬t ≤ 1 / 2 := by norm_num at ht ⊢; exact ht
      rw [PBw.cat, PBw.cat, ite_eq_right h1, ite_eq_right h1,
        show 2 * t - 1 = 1 - 2 * (1 - t) by ring];
      exact ⟨rfl, rfl⟩
  obtain ⟨H, T₁, n1, n2, n3, n4, n5⟩ :=
    normal h h' hX hX' hr (ι := Unit) (fun _ => P) (fun _ => P')
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hE) (fun _ => hE') hF hT
      fun _ => M
  exact
    ⟨H, T₁, n1, n2, disk_id hr hE hE' n2 (n5 ()), fun z h1 h2 =>
      n3 z fun _ =>
        ⟨fun h3 => absurd h3.2 (not_lt.2 h1), fun h3 => absurd h3.2 (not_lt.2 h2)⟩,
      fun u hu h1 h2 =>
      n4 u hu fun _ =>
        ⟨fun h3 => absurd h3.2 (not_lt.2 h1), fun h3 => absurd h3.2 (not_lt.2 h2)⟩,
      by rw [← hE0, ← hE0', n5 () 0 (by simp)]⟩

end MLC.Re
