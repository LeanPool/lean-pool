/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CasesB
public import LeanPool.MandelbrotLocalConnectivity.RayLG

/-! # `LitRen.Mil00bR.sector` proved: [Mil00b, Theorem 1.1]

The critical value sector. Let `(t, t')` be a shortest pair of angles with a common landing point
`y` on the orbit (`StarRot.Orb`), `ℓ = t' - t < 1/2`, `w = P^(n-1)(y)`.
* `Orb.preim`: over `t, t'` the rays `σ`, `σ + 1/2 + ℓ/2` land at `w`, and `σ + 1/2`, `σ + ℓ/2` at
  `-w` (else a pair of length `ℓ/2` lands at `w`).
* `Orb.crit`: `P(0)` is in the sector. The sector `B` at `w` over the arc from `σ + 1/2 + ℓ/2` to
  `σ + 1` does not contain `0`, since otherwise `-B ⊆ B`, but `B` is over an arc shorter than
  `1/2`. The component of `0` in the complement of the four rays contains a point of a ray
  (`Dyn.comp_ray`), not in `B` or `-B`, so over the arc from `t` to `t'`.
* `Orb.no_int`: the angle `0` is not in the arc ([Mil00b], remark after Lemma 2.6).
* `sector_of`: the field `sector`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.StarRot

namespace Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
include X

/--
A component of the complement of a closed set that consists of points of rays and finitely many
points of `K` contains a point of a ray.
-/
theorem comp_ray (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) {Q F : Set ℂ} (hF : F.Finite)
    (hFK : F ⊆ K) (hQ : IsClosed Q) (hQr : ∀ z ∈ Q, z ∈ F ∨ ∃ θ t, 0 < t ∧ z = r θ t)
    {s : ℂ} (hs : s ∈ Qᶜ) : ∃ α t, 0 < t ∧ r α t ∈ connectedComponentIn Qᶜ s :=
  by
  set W := connectedComponentIn Qᶜ s with hW
  have hWQ : W ⊆ Qᶜ := connectedComponentIn_subset _ _
  have hsW : s ∈ W := mem_connectedComponentIn hs
  by_contra! hcon
  have hWK : W ⊆ K := fun z hz => by
    by_contra h
    obtain ⟨θ, t, ht, rfl⟩ := hsur z h
    exact hcon θ t ht hz
  have hWo : IsOpen W := hQ.isOpen_compl.connectedComponentIn
  have h1 : closure W ⊆ {z | g z = 0} :=
    closure_minimal (fun z hz => X.gK z (hWK hz))
      (isClosed_eq X.gc continuous_const)
        -- `W` contains a point outside `F`
  obtain ⟨s', hs', hsF⟩ : ∃ s' ∈ W, s' ∉ F :=
    by
    obtain ⟨s', h3, h4⟩ := (hF.countable.dense_compl ℂ).inter_open_nonempty W hWo ⟨s, hsW⟩
    exact ⟨s', h3, h4⟩
  have h2 : Fᶜ ⊆ W :=
    by
    refine
      (hF.countable.isPathConnected_compl_of_one_lt_rank
            (by simp)).isConnected.isPreconnected.subset_of_closure_inter_subset
        hWo ⟨s', hsF, hs'⟩ ?_
    rintro z ⟨hz, hzF⟩
    by_cases hzQ : z ∈ Q
    · rcases hQr z hzQ with h | ⟨θ, t, ht, rfl⟩
      · exact absurd h hzF
      · have h3 : g (r θ t) = 0 := h1 hz
        rw [X.gr _ _ ht] at h3; exact absurd h3 ht.ne'
    · have h3 : IsPreconnected (insert z W) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hz subset_closure)
      exact
        h3.subset_connectedComponentIn (mem_insert_of_mem _ hsW) (insert_subset hzQ hWQ)
          (mem_insert _ _)
  exact X.esc _ _ one_pos (hWK (h2 fun h => X.esc 0 1 one_pos (hFK h)))

end Dyn

namespace Orb
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} {n : ℕ} {y : ℂ} {t t' : ℝ}
variable (X : Dyn r K P g) (hJ : Fib.Janiszewski) (O : Orb r K P n y t t')
include X O

omit X in
lemma w_ne : P^[n - 1] y ≠ -P^[n - 1] y := fun h => O.ne (n - 1) (by
  have h4 : (2 : ℂ) * P^[n - 1] y = 0 := by linear_combination h
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)

omit X in
lemma map_w : P (P^[n - 1] y) = y := by
  rw [← Function.iterate_succ_apply' P, Nat.succ_eq_add_one, Nat.sub_add_cancel O.hn, O.fix]

/-- the rays over the shortest pair -/
lemma preim :
    ∃ (σ : ℝ) (m : ℤ),
      2 * σ = t + m ∧
        Ld r σ (P^[n - 1] y) ∧
          Ld r (σ + 1 / 2 + Int.fract (t' - t) / 2) (P^[n - 1] y) ∧
            Ld r (σ + 1 / 2) (-P^[n - 1] y) ∧
              Ld r (σ + Int.fract (t' - t) / 2) (-P^[n - 1] y) :=
  by
  have hl0 := O.pos
  have hl1 := Int.fract_lt_one (t' - t)
  have e : 1 + (n - 1) = n := by have := O.hn; omega
  obtain ⟨σ, hσ, m, hm⟩ :=
    O.prev X (i := 1) (j := n - 1) (θ := t) (by rw [e, O.fix]; exact O.land)
  obtain ⟨σ', hσ', m', hm'⟩ :=
    O.prev X (i := 1) (j := n - 1) (θ := t') (by rw [e, O.fix]; exact O.land')
  rw [pow_one] at hm hm'
  obtain ⟨j, hj⟩ := fr_ex (t' - t)
  set ℓ := Int.fract (t' - t)
  have h1 : Ld r (σ + 1 / 2 + ℓ / 2) (P^[n - 1] y) :=
    by
    rcases Int.even_or_odd' (m - j - m') with ⟨a, ha | ha⟩
    · exfalso
      have ha' : (m : ℝ) - j - m' = 2 * a := by exact_mod_cast ha
      have h2 : Ld r (σ + ℓ / 2) (P^[n - 1] y) := by
        have := X.ld_add a hσ'; rwa [show σ' + (a : ℝ) = σ + ℓ / 2 by linarith] at this
      have h3 : Int.fract (σ + ℓ / 2 - σ) = ℓ / 2 := by
        rw [add_sub_cancel_left]
        exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
      have := O.min (n - 1) _ _ hσ h2 (by rw [h3]; linarith)
      rw [h3] at this; linarith
    · have ha' : (m : ℝ) - j - m' = 2 * a + 1 := by exact_mod_cast ha
      have := X.ld_add (a + 1) hσ';
      rwa [show σ' + ((a + 1 : ℤ) : ℝ) = σ + 1 / 2 + ℓ / 2 by push_cast; linarith] at this
  refine ⟨σ, m, hm, hσ, h1, X.ld_neg hσ, ?_⟩
  have := X.ld_add (-1) (X.ld_neg h1)
  rwa [show σ + 1 / 2 + ℓ / 2 + 1 / 2 + ((-1 : ℤ) : ℝ) = σ + ℓ / 2 by push_cast; ring] at
    this

include hJ

/-- the angle `0` is not in the shortest arc -/
lemma no_int (k : ℤ) : (k : ℝ) ∉ Ioo t (t + Int.fract (t' - t)) := fun ⟨h1, h2⟩ =>
  by
  obtain ⟨σ, m, hm, a1, a2, -, -⟩ := O.preim X
  have hl := O.lt_half X
  set ℓ := Int.fract (t' - t)
  rcases Int.even_or_odd' (k + m) with ⟨j, hj | hj⟩
  · have hj' : (k : ℝ) + m = 2 * j := by exact_mod_cast hj
    have h3 : Int.fract (σ - t) = j - σ :=
      fr_eq (by linarith) (by linarith) ⟨j - k, by push_cast; linarith⟩
    have := O.none X hJ a1 (by rw [h3]; linarith)
    rw [h3] at this; linarith
  · have hj' : (k : ℝ) + m = 2 * j + 1 := by exact_mod_cast hj
    have h3 : Int.fract (σ + 1 / 2 + ℓ / 2 - t) = j + 1 / 2 - σ + ℓ / 2 :=
      fr_eq (by linarith) (by linarith) ⟨j + 1 - k, by push_cast; linarith⟩
    have := O.none X hJ a2 (by rw [h3]; linarith)
    rw [h3] at this; linarith

/-- **The sector over the shortest arc contains the critical value.** -/
theorem crit (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) (h2 : ∀ z w, P z = P w → z = w ∨ z = -w)
    (h0K : (0 : ℂ) ∈ K) : P 0 ∈ Sec r y t (t + Int.fract (t' - t)) := by
  obtain ⟨σ, m, hm, a1, a2, a3, a4⟩ := O.preim X
  have hl := O.lt_half X
  have hl0 := O.pos
  obtain ⟨j, hj⟩ := fr_ex (t' - t)
  set ℓ := Int.fract (t' - t)
  set w := P^[n - 1] y with hw
  have hww : w ≠ -w := O.w_ne
  have hPw : P w = y := O.map_w
  have hwK : w ∈ K := X.mem_iter O.mem _
  have hwK' : -w ∈ K := X.nK _ hwK
  have hw0 : w ≠ 0 := O.ne _
  have lT : Ld r (t + ℓ) y := by have := X.ld_add (-j) O.land'; rwa [show t' + ((-j : ℤ) : ℝ) =
      t + ℓ by push_cast; linarith] at this
  -- `L` at `w`, `L'` at `-w`
  set β := σ + 1 / 2 + ℓ / 2 with hβ
  have a1' : Ld r (σ + 1) w := by have := X.ld_add 1 a1; rwa [Int.cast_one] at this
  set L := ry r w β ∪ ry r w (σ + 1) with hL
  set L' := ry r (-w) (σ + 1 / 2) ∪ ry r (-w) (σ + ℓ / 2) with hL'
  have hdis : Disjoint L L' := by
    simp only [hL, hL', disjoint_union_left, disjoint_union_right]
    exact ⟨⟨X.ry_disj hwK hwK' a2 a3 hww, X.ry_disj hwK hwK' a1' a3 hww⟩, X.ry_disj hwK hwK' a2 a4
        hww, X.ry_disj hwK hwK' a1' a4 hww⟩
  have hLc : IsClosed L := (X.ry_closed a2).union (X.ry_closed a1')
  have hLc' : IsClosed L' := (X.ry_closed a3).union (X.ry_closed a4)
  -- the symmetry
  have nry : ∀ {θ : ℝ} {x z : ℂ}, z ∈ ry r x θ → -z ∈ ry r (-x) (θ + 1 / 2) := fun {θ x z} h => by
    rcases h with rfl | ⟨u, hu, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu, X.neg θ u hu⟩
  have hneg : ∀ z ∈ L, -z ∈ L' := by
    rintro z (h | h)
    · have h3 := nry h
      rw [show β + 1 / 2 = σ + ℓ / 2 + ((1 : ℤ) : ℝ) by simp only [hβ]; push_cast; ring, X.ry_add]
          at h3; exact Or.inr h3
    · have h3 := nry h
      rw [show σ + 1 + 1 / 2 = σ + 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring, X.ry_add]
          at h3; exact Or.inl h3
  have h0L : (0 : ℂ) ∉ L := fun h => by
    rcases h with h | h
    · exact hw0 (X.mem_K_ry h0K h).symm
    · exact hw0 (X.mem_K_ry h0K h).symm
  have h0L' : (0 : ℂ) ∉ L' := fun h => by
    rcases h with h | h
    · exact hw0 (neg_eq_zero.1 (X.mem_K_ry h0K h).symm)
    · exact hw0 (neg_eq_zero.1 (X.mem_K_ry h0K h).symm)
  -- the sector `B` does not contain `0`
  have b1 : β < σ + 1 := by simp only [hβ]; linarith
  have b2 : σ + 1 < β + 1 := by simp only [hβ]; linarith
  set B := Sec r w β (σ + 1) with hB
  have hbase : r ((β + (σ + 1)) / 2) 1 ∈ Lᶜ := X.avoid hwK b2 ⟨by linarith, by linarith⟩ one_pos
  have hB0 : (0 : ℂ) ∉ B := fun h0 => by
    -- `L'` is not in `B`
    have h3 : Disjoint L' B := by
      rw [disjoint_left]
      intro z hz hzB
      have h4 : L' ⊆ B := comp_sub hbase (X.pair_conn a3 a4) (fun z hz hz' => disjoint_left.1 hdis
          hz' hz) hz hzB
      obtain ⟨k, hk1, hk2⟩ := X.angle_sec hJ hwK b1 b2 a2 a1' one_pos (h4 (Or.inl (Or.inr ⟨1,
          mem_Ioi.2 one_pos, rfl⟩)))
      simp only [hβ] at hk1
      have h5 : (0 : ℝ) < k := by linarith
      have h6 : (k : ℝ) < 1 := by linarith
      have h5 : (0 : ℤ) < k := by exact_mod_cast h5
      have h6 : k < (1 : ℤ) := by exact_mod_cast h6
      omega
    have h4 : (fun z : ℂ => -z) '' B ⊆ B := by
      refine comp_sub hbase (isPreconnected_connectedComponentIn.image _
          continuous_neg.continuousOn) ?_ ⟨0, h0, neg_zero⟩ h0
      rintro _ ⟨z, hz, rfl⟩ h
      have h5 := hneg _ h
      simp only [neg_neg] at h5
      exact disjoint_left.1 h3 h5 hz
    have h5 : r ((β + (σ + 1)) / 2) 1 ∈ B := mem_connectedComponentIn hbase
    have h6 : r ((β + (σ + 1)) / 2 + 1 / 2) 1 ∈ B := by rw [X.neg _ _ one_pos]; exact h4 ⟨_, h5,
        rfl⟩
    obtain ⟨k, hk1, hk2⟩ := X.angle_sec hJ hwK b1 b2 a2 a1' one_pos h6
    simp only [hβ] at hk1 hk2
    have h7 : (-1 : ℝ) < k := by linarith
    have h8 : (k : ℝ) < 0 := by linarith
    have h7 : (-1 : ℤ) < k := by exact_mod_cast h7
    have h8 : k < (0 : ℤ) := by exact_mod_cast h8
    omega
  -- the component of `0`
  have h0Q : (0 : ℂ) ∈ (L ∪ L')ᶜ := by rintro (h | h); exacts [h0L h, h0L' h]
  set V := connectedComponentIn (L ∪ L')ᶜ 0 with hV
  have hVQ : V ⊆ (L ∪ L')ᶜ := connectedComponentIn_subset _ _
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0Q
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  obtain ⟨θ, s, hs, hθ⟩ := X.comp_ray hsur (F := {w, -w}) (by simp)
      (by rintro z (rfl | rfl); exacts [hwK, hwK']) (hLc.union hLc') (by
    have key : ∀ {x : ℂ} {θ : ℝ} {z : ℂ}, z ∈ ry r x θ → z = x ∨ ∃ θ t, 0 < t ∧ z = r θ t := by
      rintro x θ z (h | ⟨u, hu, rfl⟩); exacts [Or.inl h, Or.inr ⟨θ, u, hu, rfl⟩]
    rintro z ((h | h) | h | h)
    · exact (key h).imp_left Or.inl
    · exact (key h).imp_left Or.inl
    · exact (key h).imp_left Or.inr
    · exact (key h).imp_left Or.inr) h0Q
  -- no point of `V` is in `B`
  have hVB : ∀ z ∈ V, z ∉ B := fun z hz hzB => hB0 (comp_sub hbase hVc (fun z hz h => hVQ hz
      (Or.inl h)) hz hzB h0V)
  have hVn : ∀ z ∈ V, -z ∉ B := fun z hz hzB => hB0 (comp_sub hbase (hVc.image _
      continuous_neg.continuousOn) (by
    rintro _ ⟨u, hu, rfl⟩ h
    have h5 := hneg _ h
    simp only [neg_neg] at h5
    exact hVQ hu (Or.inr h5)) ⟨z, hz, rfl⟩ hzB ⟨0, h0V, neg_zero⟩)
  -- the angle of the point of a ray, from `σ`
  obtain ⟨k, hk⟩ := fr_ex (θ - σ)
  set x := Int.fract (θ - σ) with hx
  have x0 : 0 ≤ x := Int.fract_nonneg _
  have x1 : x < 1 := Int.fract_lt_one _
  have hθ' : r (σ + x) s ∈ V := by rw [show σ + x = θ + ((-k : ℤ) : ℝ)
      by push_cast; linarith, X.add _ _ hs]; exact hθ
  have ray : ∀ {x' α : ℝ} {z : ℂ}, x' = α → r x' s ∈ ry r z α := fun {x' α z} h => Or.inr ⟨s, hs,
      by rw [h]⟩
  have n1 : x ≠ 0 := fun h => hVQ hθ' (Or.inl (Or.inr (by rw [show σ +
      1 = σ + ((1 : ℤ) : ℝ) by push_cast; ring, X.ry_add]; exact ray (by rw [h, add_zero]))))
  have n2 : x ≠ 1 / 2 := fun h => hVQ hθ' (Or.inr (Or.inl (ray (by rw [h]))))
  have n3 : x ≠ ℓ / 2 := fun h => hVQ hθ' (Or.inr (Or.inr (ray (by rw [h]))))
  have n4 : x ≠ 1 / 2 + ℓ / 2 := fun h => hVQ hθ' (Or.inl (Or.inl (ray (by rw [h, hβ]; ring))))
  have n5 : ¬ (1 / 2 + ℓ / 2 < x) := fun h => hVB _ hθ' (X.mem_sec hwK b1 b2 ⟨by
      simp only [hβ]; linarith, by linarith⟩ hs)
  have n6 : ¬ (ℓ / 2 < x ∧ x < 1 / 2) := fun h => hVn _ hθ' (by
          rw [← X.neg _ _ hs]; exact X.mem_sec hwK b1 b2 ⟨by
          simp only [hβ]; linarith [h.1], by linarith [h.2]⟩ hs)
  -- the image
  have t1 : t < t + ℓ := by linarith
  have t2 : t + ℓ < t + 1 := by linarith
  have him : P (r (σ + x) s) ∈ Sec r y t (t + ℓ) := by
    rw [X.step _ _ hs]
    have hs2 : 0 < 2 * s := by linarith
    rcases lt_or_ge x (ℓ / 2) with h | h
    · rw [show 2 * (σ + x) = t + 2 * x + (m : ℝ) by linarith, X.add _ _ hs2]
      exact X.mem_sec O.mem t1 t2 ⟨by linarith [lt_of_le_of_ne x0 n1.symm], by linarith⟩ hs2
    · have h3 : ℓ / 2 < x := lt_of_le_of_ne h n3.symm
      have h4 : 1 / 2 < x := lt_of_le_of_ne (not_lt.1 fun h4 => n6 ⟨h3, h4⟩) n2.symm
      have h5 : x < 1 / 2 + ℓ / 2 := lt_of_le_of_ne (not_lt.1 n5) n4
      rw [show 2 * (σ + x) = t + (2 * x - 1) + ((m + 1 : ℤ) : ℝ) by push_cast; linarith,
          X.add _ _ hs2]
      exact X.mem_sec O.mem t1 t2 ⟨by linarith, by linarith⟩ hs2
  refine comp_sub (X.avoid O.mem t2 ⟨by linarith, by linarith⟩ one_pos) (hVc.image P
      X.Pc.continuousOn) ?_ ⟨_, hθ', rfl⟩ him ⟨0, h0V, rfl⟩
  -- the preimages of the two rays
  have pre : ∀ {α z}, P z ∈ ry r y (2 * α) → z ∈ ry r w α ∨ z ∈ ry r (-w) (α + 1 / 2) := fun {α z}
      h => RayL.ry_pre X h2 α (y := w) (by rw [hPw]; exact h)
  rintro _ ⟨z, hz, rfl⟩ (h | h)
  · rw [← X.ry_add t m, ← hm] at h
    rcases pre h with h | h
    · exact hVQ hz (Or.inl (Or.inr (by rw [show σ + 1 = σ + ((1 : ℤ) : ℝ)
        by push_cast; ring, X.ry_add]; exact h)))
    · exact hVQ hz (Or.inr (Or.inl h))
  · rw [← X.ry_add (t + ℓ) (m + 1), show t + ℓ + ((m + 1 : ℤ) : ℝ) =
      2 * β by simp only [hβ]; push_cast; linarith] at h
    rcases pre h with h | h
    · exact hVQ hz (Or.inl (Or.inl h))
    · rw [show β + 1 / 2 = σ + ℓ / 2 + ((1 : ℤ) : ℝ) by simp only [hβ]; push_cast; ring, X.ry_add]
        at h
      exact hVQ hz (Or.inr (Or.inr h))

end Orb
end MLC.StarRot

namespace MLC.LitRen
open MLC.StarRot
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.FinOrb (Gr)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ}

/-- **A shortest pair on the orbit**, if two rays land at `z` -/
theorem exists_orb {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
    (hJ : Fib.Janiszewski) {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ∈ K) (hfix : P^[n] z = z)
    (h0 : ∀ i, P^[i] z ≠ 0) (hfx : ∀ i θ, Ld r θ (P^[i] z) → ∃ m : ℤ, 2 ^ n * θ = θ + m)
    {θ θ' : ℝ} (hθ : Ld r θ z) (hθ' : Ld r θ' z) (hpos : 0 < Int.fract (θ' - θ)) :
    ∃ i₀ t t', Orb r K P n (P^[i₀] z) t t' :=
  by
  have hmod : ∀ i, P^[i] z = P^[i % n] z := fun i => by
    conv_lhs =>
      rw [← Nat.mod_add_div i n, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed hfix]
  have two : ∀ i α, Ld r α (P^[i] z) → ∃ β, Ld r β (P^[i] z) ∧ 0 < Int.fract (β - α) :=
    fun i α hα => by
    by_contra! hcon
    obtain ⟨m, hm⟩ := fr_zero.1 (not_lt.2 (hcon _ (X.ld_iter hθ i)))
    obtain ⟨m', hm'⟩ := fr_zero.1 (not_lt.2 (hcon _ (X.ld_iter hθ' i)))
    have h3 :=
      X.order_iter hJ hz (m := i) (fun j _ => h0 j) hθ hθ hθ'
        (by rw [sub_self, Int.fract_zero]; exact hpos)
    rw [sub_self, Int.fract_zero] at h3
    exact fr_zero.2 ⟨m' - m, by rw [hm, hm']; push_cast; ring⟩ h3
  let A : Set ℝ := insert 0 (Fx n)
  have hA : A.Finite := (Fx_card hn).1.insert 0
  let S : Set (ℕ × ℝ × ℝ) :=
    {v |
      v.1 < n ∧
        (v.2.1 ∈ A ∧ v.2.2 ∈ A) ∧
          Ld r v.2.1 (P^[v.1] z) ∧ Ld r v.2.2 (P^[v.1] z) ∧ 0 < Int.fract (v.2.2 - v.2.1)}
  have hS : S.Finite :=
    ((finite_lt_nat n).prod (hA.prod hA)).subset fun v hv => ⟨hv.1, hv.2.1⟩
  have red : ∀ i α, Ld r α (P^[i] z) → Int.fract α ∈ A ∧ Ld r (Int.fract α) (P^[i % n] z) :=
    fun i α h => by
    obtain ⟨k, hk⟩ := fr_ex α
    have h3 : Ld r (Int.fract α) (P^[i] z) :=
      by
      have := X.ld_add (-k) h
      rwa [show α + ((-k : ℤ) : ℝ) = Int.fract α by push_cast; linarith] at this
    refine ⟨?_, hmod i ▸ h3⟩
    rcases (Int.fract_nonneg α).lt_or_eq with h4 | h4
    · exact Or.inr ⟨h4, Int.fract_lt_one _, hfx i _ h3⟩
    · exact Or.inl h4.symm
  have fr2 : ∀ α β : ℝ, Int.fract (Int.fract β - Int.fract α) = Int.fract (β - α) :=
    fun α β => by
    obtain ⟨k, hk⟩ := fr_ex α; obtain ⟨j, hj⟩ := fr_ex β
    exact fr_congr ⟨k - j, by push_cast; linarith⟩
  have memS :
    ∀ i α β,
      Ld r α (P^[i] z) →
        Ld r β (P^[i] z) → 0 < Int.fract (β - α) → (i % n, Int.fract α, Int.fract β) ∈ S :=
    fun i α β ha hb h =>
    ⟨Nat.mod_lt _ hn, ⟨(red i α ha).1, (red i β hb).1⟩, (red i α ha).2, (red i β hb).2, by
      change 0 < Int.fract (Int.fract β - Int.fract α); rw [fr2]; exact h⟩
  obtain ⟨⟨i₀, t, t'⟩, ⟨-, -, ht, ht', htt⟩, hmin⟩ :=
    Set.exists_min_image S (fun v => Int.fract (v.2.2 - v.2.1)) hS
      ⟨_, memS 0 θ θ' hθ hθ' hpos⟩
  dsimp only at ht ht' htt hmin
  have hyi : ∀ i, P^[i] (P^[i₀] z) = P^[i + i₀] z := fun i =>
    (Function.iterate_add_apply _ _ _ _).symm
  exact
    ⟨i₀, t, t',
      { hn := hn
        mem := X.mem_iter hz i₀
        fix := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
        ne := fun i => by rw [hyi]; exact h0 _
        fx := fun i α h => hfx (i + i₀) α (hyi i ▸ h)
        land := ht
        land' := ht'
        pos := htt
        min := fun i α β ha hb h =>
          by
          have := hmin _ (memS (i + i₀) α β (hyi i ▸ ha) (hyi i ▸ hb) h)
          dsimp only at this
          rwa [fr2] at this
        two := fun i α h => by rw [hyi] at h ⊢; exact two _ α h }⟩

/-- the orbit of a landing point of a periodic ray -/
theorem orbit_data (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hc : c ∈ M) {z : ℂ} {n : ℕ} {θ : ℝ} (hn : 0 < n)
    (hm : ∃ m : ℤ, 2 ^ n * θ = θ + m) (hθ : Lands R c θ z) :
    z ∈ fill c ∧
      (f c)^[n] z = z ∧
        (∀ i, (f c)^[i] z ≠ 0) ∧
          ∀ i x, Lands R c x ((f c)^[i] z) → ∃ m : ℤ, 2 ^ n * x = x + m :=
  by
  obtain ⟨m, hm⟩ := hm
  have X := dyn hR hY hRY hc
  have hRL' := hRL Y (ParamFacts.ext_of_boe hY) c (Gr_fill (zero_fill hc))
  have pt :
    ∀ i,
      (f c)^[n] ((f c)^[i] z) = (f c)^[i] z ∧
        (1 < ‖deriv (f c)^[n] ((f c)^[i] z)‖ ∨
          ∃ q : ℕ, 0 < q ∧ deriv (f c)^[n] ((f c)^[i] z) ^ q = 1) :=
    fun i =>
    by
    obtain ⟨w, h1, h2, h3⟩ :=
      (hRL' (2 ^ i * θ)).1 n hn
        ⟨2 ^ i * m, by push_cast; linear_combination (2 : ℝ) ^ i * hm⟩
    obtain rfl : w = (f c)^[i] z :=
      tendsto_nhds_unique h1 (lands_iff hRY hc (X.ld_iter hθ i))
    exact ⟨h2, h3⟩
  have hne : ∀ i, (f c)^[i] z ≠ 0 := fun i =>
    by
    refine orbit_ne (a := c) (n := n) (y := (f c)^[i] z) (fun h => ?_) 0 hn
    rcases (pt i).2 with h1 | ⟨q, hq, h1⟩
    · rw [h, norm_zero] at h1; linarith
    · rw [h, zero_pow hq.ne'] at h1; exact zero_ne_one h1
  have hzK : z ∈ fill c := by
    by_contra h
    have h3 := Gr_pos h
    have h4 : Tendsto (fun s : ℝ => Gr c (R c θ s)) (𝓝[>] 0) (𝓝 (Gr c z)) :=
      (X.gc.tendsto _).comp hθ
    have h5 :=
      tendsto_nhds_unique h4
        ((tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (by filter_upwards [self_mem_nhdsWithin] with s hs using (X.gr θ s hs).symm))
    exact h3.ne' h5
  refine ⟨hzK, (pt 0).1, hne, fun i x hx => ?_⟩
  refine
    X.all_fixed hJ (X.mem_iter hzK i) (pt i).1 (fun j _ => ?_)
      (fun x' hx' => (hRL' x').2 _ n hn (pt i).1 (pt i).2 (lands_iff hRY hc hx'))
      (X.ld_iter hθ i) ⟨2 ^ i * m, by push_cast; linear_combination (2 : ℝ) ^ i * hm⟩ hx
  rw [← Function.iterate_add_apply]; exact hne _

/-- as `sector_of`, and the pair is a shortest one -/
theorem sector_orb (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand)
    (hc : c ∈ M) {n : ℕ} {z : ℂ} {θ θ' : ℝ} (hn : 0 < n) (hper : PerAng n θ) (hθ : Lands R c θ z)
        (hθ' : Lands R c θ' z) (hne : ∀ m : ℤ, θ' ≠ θ + m) :
    ∃ (j : ℕ) (t t' : ℝ), Crit (R c) (fill c) (f c) n c ((f c)^[j] z) t t' ∧ Orb (R c) (fill c)
        (f c) n ((f c)^[j] z) t t' := by
  obtain ⟨hθn, hex⟩ := hper
  have X := dyn hR hY hRY hc
  obtain ⟨hzK, hfix, h0, hfx⟩ := orbit_data hJ hR hY hRY hRL hc hn hθn hθ
  obtain ⟨i₀, t, t', O⟩ := exists_orb X hJ hn hzK hfix h0 hfx hθ hθ' (not_not.1 fun h => by
      obtain ⟨m, hm⟩ := fr_zero.1 h; exact hne m hm)
  have hsur : ∀ w ∉ fill c, ∃ θ t, 0 < t ∧ w = R c θ t := fun w hw => by
    obtain ⟨x, s, hs, e⟩ := RayL.boe_sur (ArmTen.ext_boettcher (ParamFacts.ext_of_boe hY)
        (Gr_fill (zero_fill hc))) w (Gr_pos hw).ne'
    exact ⟨x, s, hs, by rw [hRY c hc _ _ hs]; exact e⟩
  have hcrit := O.crit X hJ hsur (fun _ _ e => CoverFacts.f_eq_iff.1 e) (zero_fill hc)
  have hno := O.no_int X hJ
  have hl := O.lt_half X
  have hl0 := O.pos
  set y := (f c)^[i₀] z with hy
  set ℓ := Int.fract (t' - t) with hℓ
  obtain ⟨k, hk⟩ := fr_ex t
  obtain ⟨j, hj⟩ := fr_ex (t' - t)
  set s := Int.fract t with hs
  have s0 : 0 ≤ s := Int.fract_nonneg _
  have s1 : s < 1 := Int.fract_lt_one _
  have ls : Lands R c s y := by have := X.ld_add (-k) O.land; rwa [show t + ((-k : ℤ) : ℝ) =
      s by push_cast; linarith] at this
  have ls' : Lands R c (s + ℓ) y := by have := X.ld_add (-k - j) O.land'; rwa [show t' + ((-k - j
      : ℤ) : ℝ) = s + ℓ by push_cast; linarith] at this
  -- no ray of the orbit has the angle `0`
  have hint : ∀ a : ℤ, ¬ Lands R c a y := fun a ha => by
    have h1 : f c y = y := by
      have h2 : Lands R c (2 * a) (f c y) := X.ld_step ha
      rw [show 2 * (a : ℝ) = a + (a : ℤ) by ring] at h2
      exact tendsto_nhds_unique h2 (X.ld_add a ha)
    have h3 : ∀ x, Lands R c x y → ∃ b : ℤ, x = b := fun x hx => by
      obtain ⟨b, hb⟩ := X.all_fixed hJ O.mem (n := 1) h1 (fun j _ => O.ne j) (fun x hx => by
          obtain ⟨b, hb⟩ := O.fx 0 x hx; exact ⟨n, hn, b, by linarith⟩) ha ⟨a, by ring⟩ hx
      exact ⟨b, by linarith⟩
    obtain ⟨b, hb⟩ := h3 _ O.land; obtain ⟨b', hb'⟩ := h3 _ O.land'
    exact fr_zero.2 ⟨b' - b, by rw [hb, hb']; push_cast; ring⟩ hl0
  have s0 : 0 < s := lt_of_le_of_ne s0 fun h => hint 0 (by rw [Int.cast_zero, h]; exact ls)
  have s2 : s + ℓ < 1 := by
    rcases lt_trichotomy (s + ℓ) 1 with h | h | h
    · exact h
    · exact absurd (by rw [Int.cast_one, ← h]; exact ls') (hint 1)
    · exact absurd ⟨by push_cast; linarith, by push_cast; linarith⟩ (hno (k + 1))
  -- no angle of the orbit in the arc
  have hnone : ∀ i x, Lands R c x ((f c)^[i] y) → x ∉ Ioo s (s + ℓ) := fun i x hx ⟨h1, h2⟩ => by
    have h3 : Int.fract (x - t) = x - s := fr_eq (by linarith) (by linarith) ⟨-k,
        by push_cast; linarith⟩
    have := O.none X hJ hx (by rw [h3]; linarith)
    rw [h3] at this; linarith
  have hsec : Sec (R c) y t (t + ℓ) = Sec (R c) y s (s + ℓ) := by
    unfold Sec
    rw [show t = s + (k : ℝ) by linarith, show s + (k : ℝ) + ℓ = s + ℓ + (k : ℝ) by ring,
        X.ry_add, X.ry_add, show (s + (k : ℝ) + (s + ℓ + (k : ℝ))) / 2 = (s + (s + ℓ))
        / 2 + (k : ℝ) by ring, X.add _ _ one_pos]
  have fl : Int.fract (s + ℓ - s) = ℓ := by rw [add_sub_cancel_left, hℓ, Int.fract_fract]
  refine ⟨i₀, s, s + ℓ, ⟨hn, s0, by linarith, s2, O.mem, O.fix, O.fx 0 _ ls, O.fx 0 _ ls',
      fun a ha han m hm => ?_, ls, ls', fun x hx hxl => hnone 0 x hxl hx, ?_, fun i hi hmem => ?_⟩,
    ⟨hn, O.mem, O.fix, O.ne, O.fx, ls, ls', by rw [fl]; exact hl0, fun i α β ha hb h =>
        by rw [fl]; exact O.min i α β ha hb h, O.two⟩⟩
  · -- the exact period
    have h1 : (f c)^[a] y = y := by
      have h2 : Lands R c (2 ^ a * s) ((f c)^[a] y) := X.ld_iter ls a
      rw [hm] at h2; exact tendsto_nhds_unique h2 (X.ld_add m ls)
    obtain ⟨b, hb⟩ := X.all_fixed hJ O.mem h1 (fun j _ => O.ne j) (fun x hx => by
        obtain ⟨b, hb⟩ := O.fx 0 x hx; exact ⟨n, hn, b, by linarith⟩) ls ⟨m, hm⟩ (X.ld_iter hθ i₀)
    obtain ⟨d, hd⟩ := fix_mul hθn i₀
    have hle : i₀ ≤ n * i₀ := Nat.le_mul_of_pos_left i₀ hn
    have h2 : (2 : ℝ) ^ (n * i₀) = 2 ^ (n * i₀ - i₀) * 2 ^ i₀ := by rw [← pow_add,
        Nat.sub_add_cancel hle]
    rw [h2] at hd
    exact hex a ha han (2 ^ (n * i₀ - i₀) * b + d - 2 ^ a * d)
        (by push_cast; linear_combination (2 : ℝ) ^ (n * i₀ - i₀) * hb + hd - (2 : ℝ) ^ a * hd)
  · rw [← hsec]; simpa [f] using hcrit
  · -- the other points of the orbit
    have l1 : Lands R c (2 ^ i * s) ((f c)^[i] y) := X.ld_iter ls i
    have hKi := X.mem_iter O.mem i
    have h1 : ry (R c) ((f c)^[i] y) (2 ^ i * s) ⊆ Sec (R c) y s (s + ℓ) := by
      refine comp_sub (X.avoid O.mem (by linarith) ⟨by linarith, by linarith⟩ one_pos)
          (X.ry_conn l1) (fun w hw hw' => ?_) (Or.inl rfl) hmem
      rcases hw' with hw' | hw'
      · exact disjoint_left.1 (X.ry_disj hKi O.mem l1 ls hi) hw hw'
      · exact disjoint_left.1 (X.ry_disj hKi O.mem l1 ls' hi) hw hw'
    obtain ⟨b, hb⟩ := X.angle_sec hJ O.mem (by linarith) (by linarith) ls ls' one_pos (h1 (Or.inr
        ⟨1, mem_Ioi.2 one_pos, rfl⟩))
    exact hnone i _ (X.ld_add b l1) hb

/-- **The field `sector` of `Mil00bP`** ([Mil00b, Theorem 1.1]) -/
theorem sector_of (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n p : ℕ) (θ θ' : ℝ),
        0 < n →
          0 < p →
            (f c)^[p] z = z →
              PerAng n θ →
                Lands R c θ z →
                  Lands R c θ' z →
                    (∀ m : ℤ, θ' ≠ θ + m) →
                      ∃ (j : ℕ) (t t' : ℝ),
                        Crit (R c) (fill c) (f c) n c ((f c)^[j] z) t t' :=
  fun _ hc _ _ _ _ _ hn _ _ hper h h' hne =>
  let ⟨j, t, t', C, _⟩ := sector_orb hJ hR hY hRY hRL hc hn hper h h' hne;
  ⟨j, t, t', C⟩

end MLC.LitRen
