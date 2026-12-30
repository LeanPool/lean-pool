/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Lift.LongGap

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Length bound for crystalline classes with few low weights (see
New.Lift.ExponentTheorems).

This file: Colength bound for constants lifting to deep points; cup products vanish on that
submodule. -/

@[expose] public section

namespace GRH

open Int Finset Submodule Lift.KummerChart JumpLattice

namespace Lift.KummerChart.PairingSide

attribute [-instance] NormedAlgebra.toAlgebra

variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} (S : PairingSide O) (i :
  Letter)

/-- The images in W(C^♭) ⊗ C of the x in `Lift.KummerChart.PairingSide.deepElements` i c that lie at
the letter i with exponents t − u at E and −u at φ^a E, a ≥ 1. -/
noncomputable def deepConstants t c :=
  (locKisinPart (withExponents i (raisedAtE t)) ⊓ S.deepElements i c).map S.projTrivLoc

attribute [local grind =] stepBack_zero

variable {S : PairingSide O} {i : Letter} {c : ℕ → ℤ → ℤ} (c' : ℕ → ℤ → ℤ) (hk : IsUnramified)
  (hp : 5 ≤ p) {a η W : ℕ} {b n r : _ → ℕ} {ε : _ → _} (ha : ∀ i, b i + W + η ≤ (p - 3) * a) (hb :
  ∀ i, 6 * (a + η + W) < b i) (hs : ∀ i, NoMultipleNear p (6 * (a + η + W)) (b i)) (hU : ∀ i,
  IsInJumpWindow η (ε i) (b i) W (S.U i)) (hn : ∀ i, ∑ u ∈ Icc (-↑η) ↑η,
  k.f * S.jumpMultiplicity i u ≤ n i) (hr : ∀ i, ∑ u ∈ S.U i, k.f * S.jumpMultiplicity i u ≤ r i)

include hk in
private lemma relLength_deepConstants_raiseExponent_le {i'} {a : ℕ} {u : ℤ}
    (f : i.stepBack a = i')
    (ha : ∀ v, ∀ m ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ m)
    (nonneg : ∀ b, ∀ v ∈ S.U (i.stepBack b), -v ≤ c b v)
    (minimal : ∀ v ∈ S.U i', v < u → c a u < c a v) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 (raiseExponent c a u)) ≤
      ↑(cost a (c a u) * (k.f * S.jumpMultiplicity i' u)) := by
  have M : locKisinPart (S.kerWithExponents i c) ≤ locKisinPart
    (S.extLattice.withExponents i (raisedAtE 0)) := by
    intro x hx
    exact mem_withExponents_of_le hx.1 fun b v hv ↦ by
      simpa only [raisedAtE, ite_self, zero_sub] using nonneg b v hv
  grw [deepConstants, deepConstants, ← relLength_comap, comap_map_eq, relLength_mono le_rfl
    (sup_le_sup_left (fun _ ↦ (·.2) : locKisinPart (S.kerWithExponents i c) ≤ _) _),
    relLength_le_of_relations] <;> intro x hx
  · refine (S.exists_reaches_deep {⟨a, c a u⟩}).rec fun A ⟨R, d⟩ ↦
      mem_sup.2 ⟨_, ⟨R.mem_of_stable M hx.1 hx.2, d hx.2 _ ?_⟩, _, neg_mem (R hx.2), by simp⟩
    intro index v _ m hlo hhi
    by_cases equality : index = a ∧ v = u
    · obtain ⟨rfl, rfl⟩ := equality
      simp only [raiseExponent, and_self, ↓reduceIte] at hhi
      exact mem_singleton.mpr (by congr 1; omega)
    · simp only [raiseExponent, equality, ↓reduceIte, add_zero] at hhi
      exact (not_lt_of_ge hlo hhi).elim
  · choose x' n m b e using (mem_sup.1 <| hx · |>.2)
    choose y d q B using (exists_inclKer_eq_of_projTriv_eq_zero <| b ·)
    obtain ⟨b, j, hb, t⟩ := exists_comb_of_jumpMultiplicity_le c hk .refl a i f
      minimal (⟨_, B · (m _).property⟩) d
    refine ⟨b, j, hb, ?_⟩
    obtain ⟨w, m, z, o, s⟩ := mem_sup.1 t
    have t := sum_smul_mem (t := univ) _ b fun l _ ↦ (hx l).1
    have m : ⟨_, S.inclKer.wittMap_mem_kisinLoc w.property⟩ ∈ locKisinPart (S.kerWithExponents i
        _) :=
      ⟨S.inclKer.map_mem_withExponents le_rfl m, by simp⟩
    have e : _ ∈ S.deepElements i (raiseExponent c a u) :=
      ⟨sub_mem (smul_mem _ ↑p t.2.1) (kerWithExponents_le_deepElements m).1, by
      simpa -implicitDefEqProofs [eq_sub_of_add_eq' s, smul_sum, smul_comm _ (b _), ← e, q, add_sub]
        using (invariantsMod _).add_mem (sum_smul_mem _ b fun l _ ↦
        (n l).2.2) (smul_sub_mem_withExponents (S.inclKer.map_mem_withExponents le_rfl o))⟩
    -- an operator of cost `0` moves `E M` into `E ^ p ^ a M ⊆ p M + M'`: apply it to `x`
    obtain ⟨A, R, d⟩ :=
      S.exists_reaches_deep (.image (.mk 0) ((S.U i).biUnion fun v ↦ Ioo (c 0 v) (c 0 v + p ^ a)))
    have zeroCosts : ∀ x ∈ image (fun m : ℤ ↦ (⟨0, m⟩ : Σ _ : ℕ, ℤ))
        ((S.U i).biUnion fun v ↦ Ioo (c 0 v) (c 0 v + p ^ a)), cost x.fst x.snd = 0 := by
      rintro _ hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hm
      exact Nat.eq_zero_of_le_zero (by
        simpa only [mul_zero] using (cost_le_of_isUnramified (a := 0) hk
          (fun h ↦ False.elim (ha v m hv h))))
    rw [sum_eq_zero zeroCosts] at R
    obtain ⟨y, z⟩ := R.mem_of_stable le_rfl m (kerWithExponents_le_deepElements m)
    have bounded : ∀ index, ∀ v ∈ S.U (i.stepBack index), ∀ m,
        (c index v + ite (0 = index) 1 0) ≤ m →
        m < c index v + raisedAtE (p ^ a) index 0 →
        (⟨index, m⟩ : Σ _ : ℕ, ℤ) ∈ image (fun v : ℤ ↦ ⟨0, v⟩)
          ((S.U i).biUnion fun v ↦ Ioo (c 0 v) (c 0 v + p ^ a)) := by
      intro index v hv m hlo hhi
      cases index with
      | zero =>
        simp only [stepBack_zero] at hv
        refine mem_image.mpr ⟨m, mem_biUnion.mpr ⟨v, hv, mem_Ioo.mpr ⟨?_, ?_⟩⟩, rfl⟩
        · simp only [↓reduceIte] at hlo
          omega
        · simpa only [raisedAtE, ↓reduceIte, sub_zero] using hhi
      | succ index =>
        have ne : 0 ≠ index + 1 := (Nat.succ_ne_zero index).symm
        simp only [ite_eq_right ne, ite_eq_right ne.symm, raisedAtE, sub_zero, add_zero] at hlo hhi
        exact (not_lt_of_ge hlo hhi).elim
    have m₂ := frobEUnit_zpow_mem_withExponents (c' := c) 0 (-p ^ a)
      (mem_withExponents_of_deep y (d (kerWithExponents_le_deepElements m) (fun b v ↦ c b v +
      raisedAtE (p ^ a) b 0) bounded).2) fun _ v _ ↦ by clear * - ha; grind [ha v 0, dvd_zero]
    obtain ⟨r, f⟩ : ↑p ∣ k.frobE 0 ^ p ^ a - k.frobE a := by
      simpa [k.dvd_iff_coe_dvd, frobE_eq, hk.1, phi_pow_smul_z, ← sub_sub, dvd_sub_left,
        -isUnit_natCast_iff_eq_one] using sub_dvd_pow_sub_pow (k.z.val + p) k.z.val _
    have n := (locKisinPart (S.kerWithExponents i c)).sub_mem (x :=
      r • ⟨_, frobEUnit_zpow_smul_mem_kisinLoc.2 (A _).property⟩) ⟨smul_mem _ r.val m₂, by
      simp [by simpa using z]⟩ (R t.2)
    refine mem_sup.2 ⟨_, ⟨sub_mem t.1 (M n), (sub_mem t.2 (kerWithExponents_le_deepElements
      n)).imp_right fun m g ↦ mem_withExponents_of_smul not_frobE_dvd_p (m g).1.1 ?_⟩,
      _, n, by simp⟩
    convert (invariantsMod _).add_mem (R.mem_of_stable kerWithExponents_le_deepElements e e).2
      (smul_sub_mem_withExponents (frobEUnit_zpow_mem_withExponents a 1 m₂)) g
    simp [S_smul, ← sub_eq_iff_comm.1 f, ← frobEUnit_pow_smul, ← zpow_natCast (k.frobEUnit 0),
      sub_smul, mul_smul, smul_sub, smul_comm g, Nat.cast_smul_eq_nsmul, -map_smul]
    abel

include hk hn hr in
/-- Unramified chart: raising the depth from c ≥ −u to c' at φ^a E only (c'_a antitone, no
multiple of p in any (c_0(v), c_0(v)+p^a), cost ≤ A per line, plus B if |u| ≤ η) shrinks
`Lift.KummerChart.PairingSide.deepConstants` by length ≤ A·r + B·n. -/
lemma relLength_deepConstants_le {i'} a A B (f : i.stepBack a = i') (ha : ∀ v, ∀ n ∈ Ioo (c 0 v) (c
  0 v + p ^ a), ¬↑p ∣ n) (hc : ∀ b, ∀ u ∈ S.U (i.stepBack b), -u ≤ c b u ∧ (b ≠ a → c' b u ≤ c b u))
  (ho : AntitoneOn (c' a) (S.U i')) (hA : ∀ u ∈ S.U i', ∑ n ∈ Ico (c a u) (c' a u), cost a n ≤ A +
  ite (u ∈ Icc (-↑η) ↑η) B 0) : relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
  ↑(A * r i' + B * n i') := by
  have summed := sum_le_sum fun u m ↦ mul_le_mul_left (hA u m) (k.f * S.jumpMultiplicity i' u)
  have counts : ∑ u ∈ (S.U i').filter (· ∈ Icc (-↑η) ↑η), k.f * S.jumpMultiplicity i' u ≤ n i' :=
    (sum_le_sum_of_subset (fun u hu ↦ (mem_filter.mp hu).2)).trans (hn i')
  have bound : ∑ x ∈ (S.U i').sigma (fun u ↦ Ico (c a u) (c' a u)),
      cost a x.2 * (k.f * S.jumpMultiplicity i' x.1) ≤ A * r i' + B * n i' := by
    rw [sum_sigma (S.U i') (fun u ↦ Ico (c a u) (c' a u))
      (fun x ↦ cost a x.2 * (k.f * S.jumpMultiplicity i' x.1))]
    simp only [← sum_mul]
    apply summed.trans
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum]
    apply add_le_add
    · exact Nat.mul_le_mul_left _ (by simpa only [← mul_sum] using hr i')
    · exact Nat.mul_le_mul_left _ (by simpa only [← mul_sum] using counts)
  trans ↑(∑ x ∈ (S.U i').sigma (fun u ↦ Ico (c a u) (c' a u)),
    cost a x.2 * (k.f * S.jumpMultiplicity i' x.1))
  swap
  · exact_mod_cast bound
  clear hA summed counts bound
  induction E : (S.U i').sigma (fun u ↦ Ico (c a u) (c' a u))
    using eraseInduction generalizing c with | H I ih => ?_
  subst E
  let changes := (S.U i').filter fun v ↦ c a v < c' a v
  by_cases nonempty : changes.Nonempty
  swap
  · have unchanged (v : ℤ) (hv : v ∈ S.U i') : c' a v ≤ c a v := by
      apply le_of_not_gt
      intro change
      exact nonempty ⟨v, mem_filter.mpr ⟨hv, change⟩⟩
    have exponentLe (b : ℕ) (v : ℤ) (hv : v ∈ S.U (i.stepBack b)) : c' b v ≤ c b v := by
      by_cases condition : b = a
      · subst b
        exact unchanged v (f ▸ hv)
      · exact (hc b v hv).2 condition
    have inclusion : (locKisinPart (S.extLattice.withExponents i (raisedAtE 0)) ⊓
        S.deepElements i c) ≤ locKisinPart (S.extLattice.withExponents i (raisedAtE 0)) ⊓
        S.deepElements i c' := by
      intro x hx
      exact ⟨hx.1, hx.2.1, fun g ↦ mem_withExponents_of_le (hx.2.2 g) (exponentLe · ·)⟩
    exact (relLength_eq_zero.2 (map_mono inclusion)).trans_le bot_le
  obtain ⟨u, hu, minimum⟩ := Finset.exists_min_image changes id nonempty
  have hu : (u ∈ S.U i' ∧ c a u < c' a u) ∧
      ∀ v ∈ S.U i', c a v < c' a v → u ≤ v :=
    ⟨mem_filter.mp hu, fun v hv h ↦ minimum v (mem_filter.mpr ⟨hv, h⟩)⟩
  grw [← add_sum_erase (a := ⟨u, c a u⟩), relLength_trans _ (ih (c := raiseExponent c a u) ..)]
  · exact relLength_deepConstants_raiseExponent_le hk f ha (fun b v hv ↦ (hc b v hv).1) (by
      clear * - hu ho
      grind [AntitoneOn])
  all_goals clear * - hu ha hc hk; cases a <;> grind [cost_le_of_isUnramified]

include hk hp ha hb hs hU in
private lemma relLength_deepConstants_low_jumps (i : Letter) :
    ∀ t, -↑η ≤ t → t ≤ 0 → relLength (S.constantAt i).range
      (S.deepConstants i t (raisedAtE (2 * a + η))) ≤
        ↑(a * ∑ u ∈ Ico (-↑η) t, k.f * S.jumpMultiplicity i u) := by
  have X s d m H : p ^ s • S.constantAt i d ∈ S.deepConstants i m (raisedAtE (2 * a + η)) :=
    (pointsOver_nonempty_of_noMultipleNear
    (pointsOver_nonempty_of_killsCokernel (killsCokernel_of_isUnramified
    s (a - s) (by grw [← le_add_tsub]; grind) hk hp) d) (hs i) _ (by grind)).rec fun x ⟨a, b, c,
    d⟩ ↦ ⟨⟨x, a⟩, ⟨mem_withExponents_of_le c H, by simp [b, nsmul_mem], d⟩, by simp [b, hk.2]⟩
  refine Int.leInduction (fun _ ↦ by
    simpa [le_iff_mem_imp_mem] using (X 0 · _ (by grind))) fun t ht ih h₀ ↦ ?_
  rw [← sum_Ico_add_eq_sum_Ico_add_one ht, mul_add]
  refine relLength_trans (ih (by lia))
    ((relLength_comap ..).ge.trans (relLength_le_of_relations _ (fun x ⟨_, ⟨d, e⟩, _⟩ ↦
    by simpa [e] using X a d _ (by clear * - h₀; simp; grind)) fun x l ↦ ?_))
  obtain ⟨b, j, hb, m⟩ := exists_comb_of_jumpMultiplicity_le _ hk (sum_le_sum fun _ _ ↦
    jump_extension_le _ (by omega)) 0 i rfl (by simp [raisedAtE]) x (l · |>.1.1)
  refine ⟨b, j, hb, ?_⟩
  rw [sup_of_le_right fun _ e ↦ mem_withExponents_of_le e (by clear * -; grind)] at m
  exact ⟨_, (sum_smul_mem _ b fun j _ ↦ (l j).1.2).rec fun x s ↦
    ⟨mem_withExponents_of_le (mem_withExponents_of_deep m s) (by clear * - h₀; grind), x, s⟩, rfl⟩

include hk hp ha hb hs hU hn hr

/-- Unramified chart, p ≥ 5, jumps in the windows, p away from 0 and ±b_i: the constants at i
lifting to points of `kisinLoc` of the stated sign-dependent depth have colength ≤ (2a+1)n_i +
3(W+1)r_{i−1} + 6a·n_{i−1}; n, r bound f times the low and total jump counts. -/
lemma exists_relLength_deepConstants_le i : relLength (S.constantAt i).range
  (S.deepConstants i 0 (if ε i = 1 then raisedAtE (2 * a + η) else fun l u ↦
  if l = 1 then W + 1 - u + if |u| ≤ η then 2 * a else 0 else if l = 0 then b i + W + 2 * a else
  -u)) ≤ ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  have U (n : ℕ) : ∑ m ∈ Ico (0 : ℤ) (n + 1), cost 0 m = multiplicity p n.factorial := by
    induction n with
    | zero =>
      have interval : Finset.Ico (0 : ℤ) 1 = {0} := by
        ext i
        simp only [mem_Ico, mem_singleton]
        omega
      rw [Nat.cast_zero, zero_add, interval, sum_singleton]
      simp [cost, hk.2.2, multiplicity_one_right]
    | succ n ih =>
      simp_all [↓← insert_Ico_right_eq_Ico_add_one, add_nonneg, cost, IsUnramified,
        Nat.factorial, Nat.multiplicity_mul, Nat.factorial_ne_zero]
      simpa only [Nat.cast_add, Nat.cast_one] using (padicValInt.of_nat (p := p) (n := n + 1))
  have h₁ := relLength_deepConstants_low_jumps (S := S) (η := η) hk hp ha hb hs hU i
  specialize h₁ 0 (by lia) le_rfl
  grw [Ico_subset_Icc_self, η.cast_nonneg, hn] at h₁
  split_ifs with sign
  · exact h₁.trans (mod_cast by lia)
  obtain ⟨q, h₀, -⟩ := existsUnique_add_zsmul_mem_Ico (natCast_pos.2 p.pos_of_neZero) 0
    (b i + W + 2 * a)
  simp only [IsInJumpWindow, zero_add, zsmul_eq_mul, Int.cast_id] at hU h₀
  refine relLength_trans ((relLength_trans h₁ (relLength_deepConstants_le (fun l u ↦
    raisedAtE (q * p + u) l u) hk hn hr 0 0 (a + 1)
    rfl ?_ ?_ ?_ fun u hu ↦ ?_)).trans (mod_cast ?_)) (relLength_deepConstants_le _ hk hn hr _ _ _
    rfl (fun _ n x ↦ (not_dvd_iff_lt_mul_succ _ ?_).2 ⟨q, ?_⟩) ?_ ?_ fun u hu ↦ (sum_le_card_nsmul _
    _ _ fun y e ↦ cost_le_of_isUnramified hk (hs (i.stepBack 1) y ?_)).trans ?_) <;> clear h₁
  any_goals grind [card_Ico, AntitoneOn]
  split_ifs with lowJump
  · refine (sum_le_sum_of_subset (by grind)).trans ((U (q * p).toNat).trans_le ?_)
    apply Nat.le_of_mul_le_mul_left (c := p - 1) _ (by omega)
    rw [(Fact.out : p.Prime).sub_one_mul_multiplicity_factorial]
    apply (Nat.sub_le _ _).trans
    have nonnegative : (0 : ℤ) ≤ q * p := by
      have lower := h₀.1
      exact le_trans (by positivity) lower
    have upper := h₀.2
    have parameter : ((b i + W + η : ℕ) : ℤ) ≤ ((p - 3 : ℕ) : ℤ) * a := by exact_mod_cast ha i
    have primeSubOne : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have primeSubThree : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
    rw [primeSubThree] at parameter
    rw [← Int.ofNat_le]
    push_cast
    rw [Int.toNat_of_nonneg nonnegative, primeSubOne]
    push_cast at parameter
    nlinarith only [upper, parameter, (show (0 : ℤ) ≤ η by exact_mod_cast Nat.zero_le η)]
  · refine sum_nonpos fun y hy ↦ cost_le_of_isUnramified hk fun divides ↦ ?_
    have jump := hU i u (by simpa only [stepBack_zero] using hu)
    have negative : (b i : ℤ) ≤ -u ∧ -u ≤ (b i : ℤ) + W := by
      rcases jump with low | ⟨positive, _, _⟩ | ⟨_, range⟩
      · exact (lowJump (mem_Icc.mpr low)).elim
      · exact False.elim (sign (Units.ext positive))
      · exact range
    have bounds := mem_Ico.mp hy
    simp only [raisedAtE, ↓reduceIte, add_sub_cancel_right] at bounds
    have gapPos : 0 < q * (p : ℤ) - y := sub_pos.mpr bounds.2
    have gap := le_of_dvd gapPos ((dvd_mul_left (p : ℤ) q).sub divides)
    have upper := h₀.2
    apply hs i y _ divides
    exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr
      ⟨by omega, by omega⟩))

omit hn hr in
private lemma scaledCupBounds_of_deep_low_jumps (hη : 1 ≤ η) (T : PairingSide O)
    (P : SidePairing T S) (c : T.C.Carrier) (V : ∀ i, IsInJumpWindow η (-ε i) (b i) W (T.U i))
    (d : S.C.Carrier) (deep : ∀ i, S.constantAt i d ∈
      S.deepConstants i 0 (if ε i = 1 then raisedAtE (2 * a + η) else fun l u ↦
        if l = 1 then W + 1 - u + if |u| ≤ η then 2 * a else 0
        else if l = 0 then b i + W + 2 * a else -u)) : P.ScaledCupBounds 0 c d := by
  have third_window (j : Letter) (u : ℤ) (hu : u ∈ P.thirdSide.U j) :
      u ≤ ((b j + W + η : ℕ) : ℤ) ∧
        (|u| ≤ 2 * (↑η : ℤ) + W + 1 ∨ |u - b j| ≤ 2 * (↑η : ℤ) + W + 1 ∨
          |u + b j| ≤ 2 * (↑η : ℤ) + W + 1) := by
    change u ∈ insert 0 (((T.U j).image₂ (· + ·) (S.U j)).image (-· - 1)) at hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨by positivity, Or.inl (by simp only [abs_zero]; positivity)⟩
    obtain ⟨total, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_image₂.mp ht
    have left := V j v hv
    have right := hU j w hw
    have gap := hb j
    rcases units_eq_one_or (ε j) with sign | sign
    · replace left : (-(η : ℤ) ≤ v ∧ v ≤ η) ∨ ((b j : ℤ) ≤ -v ∧ -v ≤ b j + W) := by
        simpa [sign] using left
      replace right : (-(η : ℤ) ≤ w ∧ w ≤ η) ∨ ((b j : ℤ) ≤ w ∧ w ≤ b j + W) := by
        simpa [sign] using right
      push_cast
      simp only [abs_le]
      rcases left with lowV | highV <;> rcases right with lowW | highW
      all_goals first
        | exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        | exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        | exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    · replace left : (-(η : ℤ) ≤ v ∧ v ≤ η) ∨ ((b j : ℤ) ≤ v ∧ v ≤ b j + W) := by
        simpa [sign] using left
      replace right : (-(η : ℤ) ≤ w ∧ w ≤ η) ∨ ((b j : ℤ) ≤ -w ∧ -w ≤ b j + W) := by
        simpa [sign] using right
      push_cast
      simp only [abs_le]
      rcases left with lowV | highV <;> rcases right with lowW | highW
      all_goals first
        | exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        | exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        | exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  refine P.scaledCupBounds_of_points_at_cuts (e' := 0) ⊤ (ε · = 1) 1 (by simp; tauto) (fun i _ ↦
    (deep i).rec fun x ⟨⟨s, _, t⟩, e⟩ ↦ ⟨⟨_, 0, pointsOver_nonempty_of_noMultipleNear
    (pointsOver_nonempty_of_killsCokernel (killsCokernel_of_isUnramified 0 a ?_ hk hp) c) (hs i)
    (raisedAtE (2 * a + η)) ?_, ⟨⟩, ?x⟩, ⟨_, 1, ⟨_, x.property, by simpa, mem_withExponents_of_deep
    s t, t⟩, ⟨⟩, ?y⟩, pointsOver_nonempty_of_noMultipleNear (pointsOver_nonempty_of_killsCokernel
    (killsCokernel_of_isUnramified 0 a ?_ hk hp) 1) (hs i) (raisedAtE a) ?_, ?_⟩) (by simp [hk.2])
  case x | y => rintro (_ | _ | _) u _ v _ <;> obtain ⟨w, x, _, _, e | e⟩ := V _ _ ‹_›, hU _ _
                  ‹_›, hb (k.letterFrob.symm i), hb i, units_eq_one_or (ε i) <;> simp [e, raisedAtE,
    stdExponent, abs_le, ite_apply] at w x ⊢ <;> omega
  case refine_1 =>
    intro j u hu
    have bound : ((b j + W + η : ℕ) : ℤ) ≤ (((p - 3) * a : ℕ) : ℤ) := by exact_mod_cast ha j
    rw [zero_add]
    push_cast at bound
    rcases V j u hu with low | ⟨_, high⟩ | ⟨_, high⟩ <;> omega
  case refine_2 =>
    intro index u hu y lower upper
    cases index with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp only [raisedAtE, ↓reduceIte] at lower upper
      rw [stepBack_zero] at hu
      rcases V i u hu with low | ⟨_, high⟩ | ⟨_, high⟩
      · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩))
    | succ index =>
      simp only [raisedAtE, Nat.succ_ne_zero, ↓reduceIte, zero_sub] at lower upper
      exact (not_lt_of_ge lower upper).elim
  case refine_3 =>
    intro j u hu
    rw [zero_add]
    apply (third_window j u hu).1.trans
    exact_mod_cast ha j
  case refine_4 =>
    intro index u hu y lower upper
    cases index with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp only [raisedAtE, ↓reduceIte] at lower upper
      rw [stepBack_zero] at hu
      have windows := (third_window i u hu).2
      simp only [abs_le] at windows
      rcases windows with zero | positive | negative
      · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩))
    | succ index =>
      simp only [raisedAtE, Nat.succ_ne_zero, ↓reduceIte, zero_sub] at lower upper
      exact (not_lt_of_ge lower upper).elim
  case refine_5 =>
    intro index x y hxy
    simp only [improvedExponent, raisedAtE]
    split <;> omega

/-- Few low jumps (unramified chart, p ≥ 5, window and gap hypotheses; n_i, r_i bound f times
the low, all jumps at i): on a ℤ_p-submodule of C of colength ≤ 11Σ_i(n_i(a+1) + r_i(W+1)),
α(d) ∪-pairs to a coboundary with every α'(c) of paired sides with opposite windows. -/
lemma exists_scaledCupBounds_few_low_jumps (hη : 1 ≤ η) : ∃ V : Submodule ℤ_[p] _, relLength ⊤ V ≤
  ↑(11 * ∑ i, (n i * (a + 1) + r i * (W + 1))) ∧ ∀ T (P : SidePairing T S) c, (∀ i,
  IsInJumpWindow η (-ε i) (b i) W (T.U i)) → ∀ d ∈ V, P.ScaledCupBounds 0 c d := by
  let V : Submodule ℤ_[p] S.C.Carrier := ⨅ i,
    (S.deepConstants i 0 (if ε i = 1 then raisedAtE (2 * a + η) else fun l u ↦
      if l = 1 then W + 1 - u + if |u| ≤ η then 2 * a else 0
      else if l = 0 then b i + W + 2 * a else -u)).comap (S.constantAt i)
  refine ⟨V, (relLength_iInf_le ..).trans ((sum_le_sum fun i _ ↦ (relLength_comap ..).trans_le
    (map_top (S.constantAt i) ▸ exists_relLength_deepConstants_le hk hp ha hb hs hU hn hr
    i :)).trans (mod_cast by simp [← mul_sum, ← sum_mul, Equiv.sum_comp]; lia)), ?_⟩
  intro T P c windows d hd
  exact scaledCupBounds_of_deep_low_jumps hk hp ha hb hs hU hη T P c windows d ((mem_iInf _).1 hd)


end Lift.KummerChart.PairingSide

end GRH
