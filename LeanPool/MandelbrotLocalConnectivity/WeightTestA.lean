/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonA
public import LeanPool.MandelbrotLocalConnectivity.SurfacePairA

/-! # The pair `(I, J)` of a time-`m` segment in Moebius form ([Jas26a, Section 2.3])

`Θ` (`Surf.Chg`) relates the annular covers `G`, `G'` of `V \ A` at two holes. This file treats
covers of a general `V \ A`: `Θ` is invertible (`chg_inv`), and if it is conformal and nontrivial,
then the ideal interval `J` is bounded
(`cf_of`): otherwise `J` is the whole upper line, `V \ A` lies in a compact subset of `V`, and `V`
is compact and open. The first part of the proof of `cf_of` follows `CanonProof.Sys.cf`; the third
end of that proof is not needed. -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OTriv OPath)
open CanonProof (Nt Mob Cf th tt half_iff_cos sin_th_pos exists_pt shift_mem tt_add th_add
  half_sub th_mem exists_mob)

lemma mid_mem {r : ℝ} (hr : 0 < r) : ((r / 2 : ℝ) : ℂ) * I ∈ S r := by
  constructor <;> simp <;> linarith

/-- if `J` is unbounded, then it meets `J - 1` (from the proof of `CanonProof.Sys.cf`) -/
lemma common_pt {r r' : ℝ} (he : 0 < r) (hf : 0 < r') {Θ : ℂ → ℂ} {a b c d : ℝ}
    (M : Mob r r' Θ a b c d) (hm : MapsTo Θ (S r) (S r')) (h0 : (a * c) * (b * d) = 0)
    (hB : a * d + b * c = -1) : ∃ z ∈ S r, Θ z ∈ S (r' / 2) ∧ Θ (z + 1) ∈ S (r' / 2) :=
  by
  have hk : 0 < π / r := div_pos Real.pi_pos he
  have key :
    ∀ z ∈ S r,
      a * c * Real.exp (tt r z) + b * d * Real.exp (-tt r z) > Real.cos (th r z) →
        Θ z ∈ S (r' / 2) :=
    fun z hz h4 => by
    rw [half_iff_cos hf (hm hz)]
    have h5 := M.rel hz
    have h6 := sin_th_pos he hz
    have h7 := sin_th_pos hf (hm hz)
    rw [hB] at h5
    have h8 :
      0 <
        Real.sin (th r' (Θ z)) *
          (a * c * Real.exp (tt r z) + -1 * Real.cos (th r z) +
            b * d * Real.exp (-tt r z)) :=
      mul_pos h7 (by linarith)
    rw [← h5] at h8
    exact pos_of_mul_pos_left h8 h6.le
  have ek : ∀ z : ℂ, tt r (z + 1) = tt r z + π / r := fun z => by simpa using tt_add r z 1
  have eθ : ∀ z : ℂ, th r (z + 1) = th r z := fun z => by simpa using th_add r z 1
  rcases mul_eq_zero.1 h0 with h0 | h0
  · obtain ⟨z, hz, h4, h5, -⟩ :=
      exists_pt he (u := 1 + 2 * |b * d|) (k := -(3 / 4)) (by positivity)
        ⟨by norm_num, by norm_num⟩
    have h6 : |b * d| * Real.exp (-tt r z) ≤ 1 / 2 := by
      rw [Real.exp_neg, h4, ← div_eq_mul_inv, div_le_iff₀ (by positivity)];
      linarith [abs_nonneg (b * d)]
    have h7 := neg_abs_le (b * d)
    refine ⟨z, hz, key z hz ?_, key _ (shift_mem hz) ?_⟩
    · rw [h0, h5]; nlinarith [Real.exp_pos (-tt r z)]
    · rw [h0, eθ, h5, ek]
      have h8 : Real.exp (-(tt r z + π / r)) ≤ Real.exp (-tt r z) :=
        Real.exp_le_exp.2 (by linarith)
      nlinarith [Real.exp_pos (-(tt r z + π / r)), abs_nonneg (b * d)]
  · obtain ⟨z, hz, h4, h5, -⟩ :=
      exists_pt he (u := (1 + 2 * |a * c|)⁻¹ * Real.exp (-(π / r))) (k := -(3 / 4))
        (by positivity) ⟨by norm_num, by norm_num⟩
    have h6 : |a * c| * Real.exp (tt r z + π / r) ≤ 1 / 2 := by
      rw [Real.exp_add, h4, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)];
      linarith [abs_nonneg (a * c)]
    have h7 := neg_abs_le (a * c)
    refine ⟨z, hz, key z hz ?_, key _ (shift_mem hz) ?_⟩
    · rw [h0, h5]
      have h8 : Real.exp (tt r z) ≤ Real.exp (tt r z + π / r) :=
        Real.exp_le_exp.2 (by linarith)
      nlinarith [Real.exp_pos (tt r z), abs_nonneg (a * c)]
    · rw [h0, eθ, h5, ek]; nlinarith [Real.exp_pos (tt r z + π / r)]

section Gen
variable {V A B B' : Set ℂ} {G G' : ℂ → ℂ} {r r' : ℝ} (C : ACov V A B G r) (C' : ACov V A B' G' r')
include C C'

/-- `Θ` is invertible: both strips are universal covers. -/
theorem chg_inv {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) :
    ∃ Θ', Chg G' r' G r Θ' ∧ (∀ z ∈ S r, Θ' (Θ z) = z) ∧ ∀ w ∈ S r', Θ (Θ' w) = w :=
  by
  have h0 := mid_mem C.pos
  obtain ⟨Θ', X', h1⟩ := C'.exists_chg C (X.maps h0) h0 (X.eq _ h0).symm
  refine
    ⟨Θ', X',
      C.uniq (Strips.convex_S r).isPreconnected (X'.cont.comp X.cont X.maps) continuousOn_id
        (fun z hz => X'.maps (X.maps hz)) (fun z hz => hz)
        (fun z hz => by rw [X'.eq _ (X.maps hz), X.eq z hz]) h0 h1,
      ?_⟩
  exact
    C'.uniq (Strips.convex_S r').isPreconnected (X.cont.comp X'.cont X'.maps)
      continuousOn_id (fun z hz => X.maps (X'.maps hz)) (fun z hz => hz)
      (fun z hz => by rw [X.eq _ (X'.maps hz), X'.eq z hz]) (X.maps h0) (by rw [h1])

/--
A conformal `Θ` that maps a point of the lower half to the lower half is low at the lower end.
-/
lemma low_of_half {P P' Θ Θ' : ℂ → ℂ} (hBA : B ⊆ A) (X : Chg G r G' r' Θ)
    (L : CanonProof.Lift P P' r r' Θ Θ') {z : ℂ} (hz : z ∈ S (r / 2))
    (hz' : Θ z ∈ S (r' / 2)) : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S r, z.im < δ → (Θ z).im < ε :=
  fun ε hε => by
  have hp := C'.pos
  have h0 : 0 < min ε (r' / 2) := lt_min hε (by linarith)
  obtain ⟨O, o1, o2, o3⟩ := C'.gap (r₀ := min ε (r' / 2)) (r := r' / 2) h0 (by linarith)
  obtain ⟨δ, d1, d2⟩ := C.low O o1 (hBA.trans o2)
  have hS : S (min δ r) ⊆ S r := S_mono (min_le_right _ _)
  obtain ⟨z', k1, k2, k3⟩ :=
    CoverFacts.low_points C.pos hp L.d L.m L.d' L.m' L.l L.r hz hz' (ε :=
      min (min δ r) (min ε (r' / 2))) (lt_min (lt_min d1 C.pos) h0)
  refine ⟨δ, d1, fun x hx hd => ?_⟩
  rcases
    low_or_high (Strips.convex_S (min δ r)).isPreconnected (X.cont.mono hS)
      (min_le_right _ _)
      (fun y hy =>
        o3 _ (X.maps (hS hy)) (by
          rw [X.eq y (hS hy)]
          exact d2 y (hS hy) (hy.2.trans_le (min_le_left _ _)))) with
    h1 | h1
  · exact (h1 x ⟨hx.1, lt_min hd hx.2⟩).trans_le (min_le_left _ _)
  · have := h1 z' ⟨k1.1, k2.trans_le (min_le_left _ _)⟩
    linarith [k3.trans_le ((min_le_right _ _).trans (min_le_right _ _))]

/-- **`Θ` is nontrivial for the pair of a nontrivial path.** -/
theorem nt_of {P P' Θ Θ' : ℂ → ℂ} (hBA : B ⊆ A) (hBA' : B' ⊆ A) (X : Chg G r G' r' Θ)
    (L : CanonProof.Lift P P' r r' Θ Θ') {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ)
    (hn : ¬OTriv V A γ) : Nt r r' Θ := fun z hz hz' =>
  by
  refine hn (C'.otriv hBA' (X.lf J.lf) (fun ε hε => ?_) J.high)
  obtain ⟨δ, d1, d2⟩ := low_of_half C C' hBA X L hz hz' ε hε
  obtain ⟨δ', e1, e2⟩ := J.low δ d1
  exact ⟨δ', e1, fun u hu hd => d2 _ (J.lf.mem u hu) (e2 u hu hd)⟩

omit C' in
lemma acov_surj (hVA : IsPreconnected (V \ A)) (ho : IsOpen (V \ A)) :
    ∀ y ∈ V \ A, ∃ z ∈ S r, G z = y := fun y hy =>
  by
  have h0 := mid_mem C.pos
  have h1 : IsPathConnected (V \ A) := ho.isConnected_iff_isPathConnected.1 ⟨⟨y, hy⟩, hVA⟩
  obtain ⟨g, hg⟩ := h1.joinedIn _ (C.maps h0) y hy
  obtain ⟨Γ, h2, -⟩ :=
    C.cov.exists_path_lifts ⟨fun s => ⟨g s, hg s⟩, by fun_prop⟩ ⟨_, h0⟩
      (Subtype.ext g.source)
  refine ⟨Γ 1, (Γ 1).property, ?_⟩
  have := congrArg Subtype.val (congrFun h2 1)
  exact this.trans g.target

/-- If `Θ` turns the strip upside down, then `V \ A` lies in a compact part of `V`, and `V` is
compact and open. -/
lemma not_flip {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) (hV : IsOpen V) (hA : IsCompact A) (hAV : A ⊆ V)
    (hB : IsCompact B) (hB' : IsCompact B') (hBA : B ⊆ A) (hBA' : B' ⊆ A) (hVA : IsPreconnected (V
    \ A))
    (hf : ∀ z ∈ S r, (Θ z).im / r' = 1 - z.im / r) : False := by
  have hp := C.pos
  have hp' := C'.pos
  obtain ⟨O, o1, o2, o3, o4⟩ := exists_open_between_and_isCompact_closure hB hV (hBA.trans hAV)
  obtain ⟨O', o1', o2', o3', o4'⟩ := exists_open_between_and_isCompact_closure hB' hV (hBA'.trans
      hAV)
  obtain ⟨ε, e1, e2⟩ := C.low O o1 o2
  obtain ⟨ε', e1', e2'⟩ := C'.low O' o1' o2'
  -- the compact middle part
  set Bx : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc ε (r - r * (ε' / (2 * r'))) with hBx
  have hsub : Bx ⊆ S r := fun z hz => ⟨e1.trans_le hz.2.1, hz.2.2.trans_lt (sub_lt_self _ (by
      positivity))⟩
  have hc : IsCompact (G '' Bx) := (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (C.cont.mono hsub)
  have hcov : V ⊆ A ∪ (closure O ∪ closure O' ∪ G '' Bx) := fun y hy => by
    by_cases hyA : y ∈ A
    · exact .inl hyA
    refine .inr ?_
    obtain ⟨z, hz, rfl⟩ := acov_surj C hVA (hV.sdiff hA.isClosed) y ⟨hy, hyA⟩
    by_cases h1 : z.im < ε
    · exact .inl (.inl (subset_closure (e2 z hz h1)))
    by_cases h2 : r - r * (ε' / (2 * r')) < z.im
    · refine .inl (.inr (subset_closure ?_))
      rw [← X.eq z hz]
      refine e2' _ (X.maps hz) ?_
      have h3 := hf z hz
      have h4 : 1 - z.im / r < ε' / (2 * r') := by
        have : 1 - ε' / (2 * r') < z.im / r := by rw [lt_div_iff₀ hp]; linarith
        linarith
      rw [← h3, div_lt_iff₀ hp'] at h4
      have h5 : ε' / (2 * r') * r' = ε' / 2 := by field_simp
      linarith
    · refine .inr ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨?_, ?_⟩, ?_⟩, C.per _ hz⟩
      · simpa only [Int.cast_neg, add_re, neg_re, intCast_re, le_add_neg_iff_add_le, zero_add]
          using Int.floor_le z.re
      · simp; linarith [Int.lt_floor_add_one z.re]
      · simpa using ⟨not_lt.1 h1, not_lt.1 h2⟩
  have hcV : IsCompact V := by
    have h1 : V = A ∪ (closure O ∪ closure O' ∪ G '' Bx) := Subset.antisymm hcov
      (union_subset hAV (union_subset (union_subset o3 o3') (by rintro _ ⟨z, hz, rfl⟩; exact
          (C.maps (hsub hz)).1)))
    rw [h1]; exact hA.union ((o4.union o4').union hc)
  have h2 : V = univ := IsClopen.eq_univ ⟨hcV.isClosed, hV⟩ ⟨_, (C.maps (mid_mem hp)).1⟩
  exact NormedSpace.unbounded_univ ℂ ℂ (h2 ▸ hcV.isBounded)

/--
the shift on the other side of `Θ`, if it maps a point of the lower half to the lower half, is an
integer translation
-/
lemma shift_of {P P' Θ Θ' : ℂ → ℂ} (hBA' : B' ⊆ A) (X : Chg G r G' r' Θ)
    (X' : Chg G' r' G r Θ') (L : CanonProof.Lift P P' r r' Θ Θ')
    (hP : ∀ z ∈ S r, P (z + 1) = P z) {z : ℂ} (hz : z ∈ S r) (h1 : Θ z ∈ S (r' / 2))
    (h2 : Θ (z + 1) ∈ S (r' / 2)) : ∃ k : ℤ, ∀ x ∈ S r, Θ (x + 1) = Θ x + k :=
  by
  have hm : ∀ {x : ℂ}, x ∈ S r → x - 1 ∈ S r := fun hx => by simpa [S] using hx
  have L1 : CanonProof.Lift P P r r (fun z => z + 1) (fun z => z - 1) :=
    ⟨by fun_prop, fun z hz => shift_mem hz, by fun_prop, fun z hz => hm hz, fun z _ => by
      ring, fun z _ => by ring, hP⟩
  have L2 := (L.symm.trans L1).trans L
  have Y : Chg G' r' G' r' fun w => Θ (Θ' w + 1) :=
    ⟨X.cont.comp (X'.cont.add continuousOn_const) fun w hw => shift_mem (X'.maps hw),
      fun w hw => X.maps (shift_mem (X'.maps hw)), fun w hw => by
      rw [X.eq _ (shift_mem (X'.maps hw)), C.period _ (X'.maps hw), X'.eq w hw]⟩
  have low := low_of_half C' C' hBA' Y L2 h1 (by rw [L.l z hz]; exact h2)
  obtain ⟨ε, e1, e2⟩ := C'.inj
  obtain ⟨δ, d1, d2⟩ := low ε e1
  have hp := C'.pos
  have hm0 : 0 < min (min ε δ) r' := by positivity
  have hw : ((min (min ε δ) r' / 2 : ℝ) : ℂ) * I ∈ S r' := by
    constructor <;> simp [-lt_min_iff, -min_lt_iff] <;> linarith [min_le_right (min ε δ) r']
  have him : (((min (min ε δ) r' / 2 : ℝ) : ℂ) * I).im = min (min ε δ) r' / 2 := by simp
  have l1 := (min_le_left (min ε δ) r').trans (min_le_left _ _)
  have l2 := (min_le_left (min ε δ) r').trans (min_le_right _ _)
  obtain ⟨k, hk⟩ :=
    e2 _ hw _ (Y.maps hw) (by rw [him]; linarith) (d2 _ hw (by rw [him]; linarith))
      (Y.eq _ hw).symm
  have hS : ∀ {z : ℂ}, z ∈ S r' → z + k ∈ S r' := fun hz => by simpa [S] using hz
  have h3 :=
    C'.uniq (Strips.convex_S r').isPreconnected Y.cont (g := fun w => w + k) (by fun_prop)
      Y.maps (fun w hw => hS hw) (fun w hw => by rw [Y.eq w hw, C'.per k hw]) hw hk
  refine ⟨k, fun x hx => ?_⟩
  have := h3 (Θ x) (X.maps hx)
  simpa only [L.l x hx] using this

/-- **`J` is bounded**: a conformal nontrivial `Θ` has the Moebius form `Cf`. -/
theorem cf_of {P P' Θ Θ' : ℂ → ℂ} (X : Chg G r G' r' Θ) (X' : Chg G' r' G r Θ') (L :
    CanonProof.Lift P P' r r' Θ Θ') (hP : ∀ z ∈ S r, P (z + 1) = P z) (N : Nt r r' Θ)
    (hV : IsOpen V) (hA : IsCompact A) (hAV : A ⊆ V) (hB : IsCompact B) (hB' : IsCompact B')
        (hBA : B ⊆ A) (hBA' : B' ⊆ A) (hVA : IsPreconnected (V \ A)) : ∃ a b c d,
        Cf r r' Θ a b c d := by
  have he := C.pos
  have hf := C'.pos
  obtain ⟨a, b, c, d, M⟩ := exists_mob he hf L
  obtain ⟨h1, h2, h3⟩ := M.neg he hf L.m N
  have hsq : (a * d + b * c) ^ 2 = 1 + 4 * (a * c) * (b * d) := by linear_combination (a * d - b *
      c + 1) * M.det
  by_cases h0 : (a * c) * (b * d) = 0
  swap
  · have h6 := h1.lt_of_ne (left_ne_zero_of_mul h0)
    have h7 := h2.lt_of_ne (right_ne_zero_of_mul h0)
    exact ⟨a, b, c, d, M, he, hf, h6, by nlinarith [mul_pos_of_neg_of_neg h6 h7], h7⟩
  exfalso
  have hB1 : a * d + b * c = -1 := by
    have : (a * d + b * c + 1) * (a * d + b * c - 1) = 0 := by linear_combination hsq + 4 * h0
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hk : 0 < π / r := div_pos Real.pi_pos he
  have ek : ∀ z : ℂ, tt r (z + 1) = tt r z + π / r := fun z => by simpa using tt_add r z 1
  have eθ : ∀ z : ℂ, th r (z + 1) = th r z := fun z => by simpa using th_add r z 1
  -- a common point of `J` and `J - 1`
  obtain ⟨z, hz, hz1, hz2⟩ := common_pt he hf M L.m h0 hB1
  obtain ⟨k, hn⟩ := shift_of C C' hBA' X X' L hP hz hz1 hz2
  have hQ : a * c * Real.exp (tt r z) + b * d * Real.exp (-tt r z) =
      a * c * (Real.exp (tt r z) * Real.exp (π / r)) + b * d * (Real.exp (-tt r z)
          * Real.exp (-(π / r))) := by
    have h4 := M.rel hz
    have h5 := M.rel (shift_mem hz)
    rw [hn z hz, th_add, eθ, ek, h4, neg_add, Real.exp_add, Real.exp_add] at h5
    have := mul_left_cancel₀ (sin_th_pos hf (L.m hz)).ne' h5
    linarith
  have hac : a * c = 0 ∧ b * d = 0 := by
    have h4 : 1 < Real.exp (π / r) := Real.one_lt_exp_iff.2 hk
    have h5 : Real.exp (-(π / r)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by
        linarith)
    have p1 := Real.exp_pos (tt r z)
    have p2 := Real.exp_pos (-tt r z)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · refine ⟨h0, ?_⟩
      rw [h0] at hQ
      have : b * d * (Real.exp (-tt r z) * (1 - Real.exp (-(π / r)))) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (mul_pos p2 (by linarith)).ne'
    · refine ⟨?_, h0⟩
      rw [h0] at hQ
      have : a * c * (Real.exp (tt r z) * (1 - Real.exp (π / r))) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (mul_neg_of_pos_of_neg p1 (by linarith)).ne
  -- so `Θ` turns the strip upside down
  refine not_flip C C' X hV hA hAV hB hB' hBA hBA' hVA fun x hx => ?_
  have h4 := M.rel hx
  rw [hac.1, hac.2, hB1] at h4
  have t1 := th_mem he hx
  have t2 := th_mem hf (L.m hx)
  have h5 : Real.sin (th r' (Θ x) + th r x) = 0 := by rw [Real.sin_add]; linarith
  have h6 : th r' (Θ x) + th r x = π := by
    rcases lt_trichotomy (th r' (Θ x) + th r x) π with h | h | h
    · exact absurd h5 (Real.sin_pos_of_mem_Ioo ⟨by linarith [t1.1, t2.1], h⟩).ne'
    · exact h
    · have h7 := Real.sin_pos_of_mem_Ioo (x := th r' (Θ x) + th r x - π) ⟨by linarith,
        by linarith [t1.2, t2.2]⟩
      rw [Real.sin_sub_pi, h5] at h7; linarith
  have hp := Real.pi_pos
  have e1 : th r' (Θ x) = π * ((Θ x).im / r') := by rw [th]; ring
  have e2 : th r x = π * (x.im / r) := by rw [th]; ring
  rw [e1, e2, ← mul_add] at h6
  have := mul_left_cancel₀ hp.ne' (h6.trans (mul_one π).symm)
  linarith

end Gen
end MLC.Surf
