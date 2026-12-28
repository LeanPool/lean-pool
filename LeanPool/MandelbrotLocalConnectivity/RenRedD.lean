/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RenRedC
public import LeanPool.MandelbrotLocalConnectivity.LitRenH

/-! # Milnor's small copies are the copies of `T`

`portCopies_of`: `LitRen.PortCopies` from `Fib.Copies` (the copy of each word is some `P * M`),
`AllCenters` ([Lyu99, §5.1]) and `WakeConv` (the second half of the "if and only if" of [Mil00b,
Theorem 1.2], of which the first half is the field `wake` of `Mil00bP`).

Proof of `word`. Let `r` be the root of the portrait `P` of ray period `n`. By `Hyps.rootConv` it
is the root of a word `u` of period `n`. By `Copies` the copy of `u` is `P₂ * M`, and the root of
`P₂` is the root of a word `v`, of period `n₂`. This root is in the copies of `u` and of `v`, so
one of the
two words is a prefix of the other. `v` is not shorter, since `1/4` is in no copy. Let `v` be
longer; then `n < n₂`. The center `c₀` of `u` is in `P₂ * M`, and it is not the root, so by
`WakeConv` the critical value sector `S` of an orbit with portrait `P₂` contains the critical
value `c₀`, and `c₀` is in the closure of `S'`. But `f^n(c₀) = c₀`,
in contradiction to `Dyn.off`: the points `f^i(c₀)`, `0 < i < n₂`, are not in `S`. So `u = v`, and
the two portraits have the same root and the same period, hence they are equal. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.StarRot.Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g) {y y' c : ℂ}
  {n : ℕ} {t t' : ℝ}
include X

/-- `Dyn.mem_sec'` with the only part of `Pull` that it needs -/
lemma mem_sec'' (C : Crit r K P n c y t t') (Q : y' ∈ K) {θ u : ℝ}
    (hθ : θ ∈ Ioo t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) : r θ u ∈ Sec' r n y y' t t' :=
  by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  have av :
    ∀ {θ u : ℝ},
      θ ∈ Ioo t (t + (t' - t) / 2 ^ n) →
        0 < u →
          r θ u ∈
            (ry r y t ∪ ry r y t' ∪
                (ry r y' (t + (t' - t) / 2 ^ n) ∪ ry r y' (t' - (t' - t) / 2 ^ n)))ᶜ :=
    by
    intro θ u hθ hu
    have key : ∀ {a b : ℝ}, 0 < b - a → b - a < 1 → ∀ k : ℤ, b - a ≠ k := fun h2 h3 k e =>
      by
      rw [e] at h2 h3
      have : (0 : ℤ) < k := by exact_mod_cast h2
      have : k < (1 : ℤ) := by exact_mod_cast h3
      omega
    rintro (h | h | h)
    · exact X.avoid C.mem (by linarith) ⟨hθ.1, by linarith [hθ.2]⟩ hu h
    · obtain ⟨k, hk⟩ := X.ray_mem_ry Q hu h
      exact
        key (a := θ) (b := t + (t' - t) / 2 ^ n) (by linarith [hθ.2]) (by linarith [hθ.1]) k
          (by linarith)
    · obtain ⟨k, hk⟩ := X.ray_mem_ry Q hu h
      exact
        key (a := θ) (b := t' - (t' - t) / 2 ^ n) (by linarith [hθ.2]) (by linarith [hθ.1])
          k (by linarith)
  refine
    (X.box_conn t (t + (t' - t) / 2 ^ n)).subset_connectedComponentIn
      ⟨(t + (t' - t) / 2 ^ (n + 1), 1),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
      ?_ ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩; exact av hq.1 hq.2

end MLC.StarRot.Dyn

namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands graph)
open MLC.Prim (fill)
open MLC.Crossing (cut)
open MLC.FinOrb (IsCycle)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}

/-- **`Fib.piece` lies in `Sec'`.** -/
lemma Hyps.piece_sub (H : Hyps Φ Y R) {c y y' : ℂ} {n : ℕ} {t t' : ℝ} (hc : c ∈ M) (C : Crit (R c)
    (fill c) (f c) n c y t t') (h1 : y' ∈ fill c) (h2 : Lands R c (t + (t' - t) / 2 ^ n) y')
    (h3 : Lands R c (t' - (t' - t) / 2 ^ n) y') :
    piece R (four n t t') (mid n t t') c ⊆ Sec' (R c) n y y' t t' := by
  have X := H.dyn hc
  have hm : ∀ {θ u : ℝ}, θ ∈ Ioo t (t + (t' - t) / 2 ^ n) → 0 < u → R c θ u ∈ Sec' (R c)
      n y y' t t' := fun hθ hu => X.mem_sec'' C h1 hθ hu
  obtain ⟨n1, n2, n3, n4⟩ := StarRot.Dyn.num C
  set p₀ := R c (mid n t t') (1 / 2)
  by_cases hp : p₀ ∈ (graph R (four n t t') c)ᶜ
  swap
  · rw [piece, connectedComponentIn_eq_empty hp]; exact empty_subset _
  have h0 : p₀ ∈ piece R (four n t t') (mid n t t') c := mem_connectedComponentIn hp
  -- the piece is below level `1`
  have hlow : ∀ w ∈ piece R (four n t t') (mid n t t') c, FinOrb.Gr c w < 1 := by
    have h3 : IsPreconnected (FinOrb.Gr c '' piece R (four n t t') (mid n t t') c) :=
        isPreconnected_connectedComponentIn.image _ X.gc.continuousOn
    intro w hw
    by_contra! h4
    have h5 : FinOrb.Gr c p₀ ≤ 1 := by rw [X.gr _ _ (by norm_num)]; norm_num
    obtain ⟨v, hv, hv'⟩ := h3.ordConnected.out ⟨_, h0, rfl⟩ ⟨w, hw, rfl⟩ (show (1 : ℝ)
        ∈ Icc _ _ from ⟨h5, h4⟩)
    refine connectedComponentIn_subset _ _ hv (Or.inl ?_)
    obtain ⟨θ, hθ⟩ := ray_surj H.boe H.eq hc (z := v)
      fun h6 => by rw [X.gK v h6] at hv'; exact zero_ne_one hv'
    exact ⟨θ, by rw [hθ, hv']⟩
  have hmid : mid n t t' ∈ Ioo t (t + (t' - t) / 2 ^ n) := ⟨by simp only [mid]; linarith,
      by simp only [mid]; linarith⟩
  refine comp_sub (hm hmid one_pos |> connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn (fun w hw hw' => ?_) h0 (hm hmid (by norm_num))
  have hg := connectedComponentIn_subset _ _ hw
  have key : ∀ {θ : ℝ} {b : ℂ}, θ ∈ four n t t' → Lands R c θ b → w ∉ ry (R c) b θ := by
    rintro θ b hθ hl (h4 | ⟨u, hu, rfl⟩)
    · obtain rfl : w = b := h4
      exact hg (Or.inr ⟨θ, hθ, Or.inr hl⟩)
    · have := hlow _ hw
      rw [X.gr _ _ hu] at this
      exact hg (Or.inr ⟨θ, hθ, Or.inl ⟨u, hu, this.le, rfl⟩⟩)
  rcases hw' with (h | h) | h | h
  · exact key (by simp [four]) C.land h
  · exact key (by simp [four]) C.land' h
  · exact key (by simp [four]) h2 h
  · exact key (by simp [four]) h3 h

lemma z_one (c : ℂ) (n : ℕ) : Thurston.z c (0 * n + 1) = c := by
  change (f c)^[0 * n + 1] 0 = c
  simp [f]

/--
**[Mil00b, Lemmas 6.1, 6.2]**: the main component of the word at the root `r_P` is attached to
another component iff the two characteristic angles are on one orbit under doubling
-/
theorem Hyps.attached (H : Hyps Φ Y R) (W : Words T) {n : ℕ} {t t' : ℝ} {r : ℂ}
    (P : Portrait Φ n t t' r) {u : List T.P} (hur : T.root u = r) :
    Prim.Attached T u ↔ SameOrb t t' :=
  by
  obtain ⟨a, b, hab⟩ := H.rootConv W
  obtain ⟨u', -, u1, u2, -, -, y, C, hd⟩ := hab P
  obtain rfl : u' = u := W.root_inj (u2.trans hur.symm)
  obtain ⟨p, q, y₀, l, D, hq, hl, hn⟩ := W.par_of_word u'
  rw [hur] at D
  rw [u1] at hn
  have hn0 : 0 < n := by have := P.two_le; omega
  have X := H.dyn P.root_mem
  obtain ⟨i, hi⟩ := W.one r y₀ l p q D hq hl y n hn0 C.fix (by rw [hd]; simp)
  have hyp : Function.minimalPeriod (f r) y = p := by
    rw [hi, Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts D.pos D.fix),
      D.per]
  rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | hq2
  · -- the primitive case
    rw [mul_one] at hn
    have hl1 : l = 1 := by simpa using hl.pow_eq_one
    refine iff_of_false ?_ (not_same X C (by rw [hyp, hn]))
    rintro ⟨v, hne, hcl⟩
    refine hne ?_
    have := neZero_word T v
    obtain ⟨ψ, h1, h2, -, h4⟩ := W.chart v
    rw [← h2, hur] at hcl
    obtain ⟨m, hm, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    choose k hk hkm using hm
    obtain ⟨μ, hμ, φ, hφ, hkφ⟩ :=
      tendsto_subseq_of_bounded (isBounded_ball (x := (0 : ℂ)) (r := 1)) hk
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hμ
    have hu' : Tendsto (fun j => ψ (k (φ j))) atTop (𝓝 r) :=
      (hlim.comp hφ.tendsto_atTop).congr fun j => (hkm (φ j)).symm
    obtain ⟨z, hz, hdz⟩ := lim_cycle (fun j => multChart_cycle h1 (hk (φ j))) hu' hkφ
    have hv0 : 0 < T.wordPeriod v := T.one_le_wordPeriod v
    obtain ⟨j, hj⟩ := W.one r y₀ l p 1 D one_pos hl z _ hv0 hz (by rw [hdz]; exact hμ)
    have hzp : Function.minimalPeriod (f r) z = p := by
      rw [hj,
        Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts D.pos D.fix),
        D.per]
    obtain ⟨e, he⟩ : p ∣ T.wordPeriod v := by rw [← hzp]; exact
        Function.IsPeriodicPt.minimalPeriod_dvd hz
    have hμ1 : μ = 1 :=
      by
      have h5 := (D.hasDerivAt_mul (hl1 ▸ one_ne_zero) (D.mem j) e).2
      rw [← hj, Nat.mul_comm, ← he, hl1, one_pow] at h5
      rw [← hdz]; exact h5.deriv
    subst hμ1
    have h6 : Tendsto (fun j => k (φ j)) atTop (𝓝[ball (0 : ℂ) 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hkφ, Eventually.of_forall fun j => hk (φ j)⟩
    have h7 : T.root v = T.root u' := by
      rw [hur]
      exact tendsto_nhds_unique (h4.comp h6) hu'
    rw [W.root_inj h7]
  · -- the satellite case
    have hpn : p < n := by have := D.pos; rw [hn]; nlinarith
    refine iff_of_true ?_ ?_
    · obtain ⟨w, w1, w2, h3⟩ := W.word_of_par D hq hl
      obtain ⟨v, v1, v2⟩ := h3 hq2
      refine ⟨v, fun h => ?_, by rw [hur]; exact v2⟩
      have := neZero_word T v; have := neZero_word T u'
      obtain ⟨ψ, h1, h2, -, -⟩ := W.chart v
      obtain ⟨χ, k1, k2, -, -⟩ := W.chart u'
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h5 : ψ 0 ∈ χ '' ball 0 1 := by rw [k2, ← h, ← h2]; exact mem_image_of_mem _ h0
      obtain ⟨m, hm, hm'⟩ := h5
      obtain ⟨ζ, hζ⟩ := multChart_cycle h1 h0
      obtain ⟨ζ', hζ'⟩ := multChart_cycle k1 hm
      rw [hm'] at hζ'
      have :=
        attP_unique (c := ψ 0) ⟨ζ, 0, hζ, by simp⟩ ⟨ζ', m, hζ', mem_ball_zero_iff.1 hm⟩
      omega
    · rcases H.port.cases r P.root_mem y p t D.pos hyp ⟨n, hn0, C.perAng⟩ C.land with
        ⟨h4, -⟩ | h4
      · obtain ⟨m, hm⟩ := h4 t C.land
        exact absurd hm (C.exact _ D.pos hpn m)
      · exact h4 t' C.land'

end MLC.LitRen
