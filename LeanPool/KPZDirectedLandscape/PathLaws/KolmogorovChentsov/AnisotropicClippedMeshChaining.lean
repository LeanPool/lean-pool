/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMeshTelescoping

/-! # Anisotropic clipped mesh chaining -/

@[expose] public section

private theorem physical_mesh_root_dyadic (b K : ℤ) (p n : ℕ) (a : Bool)
    (hp : 0 < p) (hb : b ≤ (p : ℤ) * K) :
    ((2 : ℝ) ^ b / 2 ^ PathLaws.clippedSubdivisionExponent
      ((p : ℤ) * K - b).toNat ((if a then 1 else 2) * p) n) ^ (1 / (p : ℝ)) ≤
        (2 : ℝ) ^ K * (if a then (1 / 2 : ℝ) else 1 / 4) ^ n := by
  rw [← PathLaws.clippedPhysicalMesh_eq_subdivision b _ hb]
  apply (PathLaws.clippedPhysicalMesh_rpow_inv_le_absolute b K _ p n hp).trans
  have hq (r : ℕ) : (2 : ℝ) ^ ((K : ℝ) - (r : ℝ) * n) =
      (2 : ℝ) ^ K * (((2 : ℝ) ^ r)⁻¹) ^ n := by
    have hc : ((K - (r * n : ℕ) : ℤ) : ℝ) = (K : ℝ) - (r : ℝ) * n := by
      push_cast
      rfl
    rw [← hc, Real.rpow_intCast, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [zpow_natCast, div_eq_mul_inv, pow_mul, inv_pow]
  cases a
  · have ht := (hq 2).le
    norm_num at ht ⊢
    exact ht
  · simpa using (hq 1).le

private theorem physical_refinement_weight_sum (b : Fin 4 → ℤ) (K : ℤ)
    (p : Fin 4 → ℕ) (γ : Fin 4 → ℝ) (i : Fin 4) (n : ℕ) (H : ℝ)
    (hp : ∀ j, 0 < p j) (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hγ : ∀ j, 0 ≤ γ j ∧ γ j ≤ 1) (hH : 0 ≤ H) :
    63 * (∑ j : Fin 4, H * ((2 : ℝ) ^ b j / 2 ^ PathLaws.clippedSubdivisionExponent
      ((p j : ℤ) * K - b j).toNat ((if j = i then 1 else 2) * p j) (n + 1)) ^
        (1 / (p j : ℝ)) * ((n : ℝ) + 2) ^ γ j) ≤
      252 * H * (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ γ i) := by
  let M := fun j : Fin 4 => (if j = i then (1 / 2 : ℝ) else 1 / 4) ^ (n + 1) *
    ((n : ℝ) + 2) ^ γ j
  have hroot (j : Fin 4) : ((2 : ℝ) ^ b j / 2 ^ PathLaws.clippedSubdivisionExponent
      ((p j : ℤ) * K - b j).toNat ((if j = i then 1 else 2) * p j) (n + 1)) ^
      (1 / (p j : ℝ)) ≤ (2 : ℝ) ^ K * (if j = i then (1 / 2 : ℝ) else 1 / 4) ^ (n + 1) := by
    by_cases hj : j = i
    · simpa [hj] using physical_mesh_root_dyadic (b j) K (p j) (n + 1) true (hp j) (hb j)
    · simpa [hj] using physical_mesh_root_dyadic (b j) K (p j) (n + 1) false (hp j) (hb j)
  calc
    _ ≤ 63 * ∑ j : Fin 4, (H * (2 : ℝ) ^ K) * M j := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hroot j) hH)
        (show 0 ≤ ((n : ℝ) + 2) ^ γ j by positivity)
      simpa only [M, mul_assoc] using hm
    _ = 63 * (H * (2 : ℝ) ^ K) * ∑ j : Fin 4, M j := by rw [mul_assoc, Finset.mul_sum (a := H * (2 :
      ℝ) ^ K)]
    _ ≤ 63 * (H * (2 : ℝ) ^ K) * (4 * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ γ i)) :=
      mul_le_mul_of_nonneg_left (PathLaws.clipped_refinement_weight_sum i γ n hγ) (by positivity)
    _ = _ := by ring


namespace ClippedAssembly
open PathLaws Filter
open scoped Topology

private noncomputable def base (b : Fin 4 → ℤ) (j : Fin 4) : ℝ := (2 : ℝ) ^ b j
private def offset (b : Fin 4 → ℤ) (K : ℤ) (p : Fin 4 → ℕ) (j : Fin 4) : ℕ :=
  ((p j : ℤ) * K - b j).toNat
private def rate (p : Fin 4 → ℕ) (i j : Fin 4) : ℕ := (if j = i then 1 else 2) * p j
private def depth (b : Fin 4 → ℤ) (K : ℤ) (p : Fin 4 → ℕ) (i : Fin 4) (n : ℕ)
    (j : Fin 4) : ℕ := clippedSubdivisionExponent (offset b K p j) (rate p i j) n
private noncomputable def γ (p : Fin 4 → ℕ) (j : Fin 4) : ℝ := 1 - 1 / (p j : ℝ)
private noncomputable def vertex (o x : Fin 4 → ℝ) (b : Fin 4 → ℤ) (D : Fin 4 → ℕ)
    (j : Fin 4) : ℕ := (⌊((2 : ℝ) ^ D j / base b j) * (x j - o j)⌋ : ℤ).toNat
private noncomputable def realize (o : Fin 4 → ℝ) (b : Fin 4 → ℤ) (D z : Fin 4 → ℕ)
    (j : Fin 4) : ℝ := o j + base b j * (z j : ℝ) / 2 ^ D j
private def box (o x : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L : Fin 4 → ℕ) : Prop :=
  ∀ j, o j ≤ x j ∧ x j - o j ≤ (L j : ℝ) * base b j
private noncomputable def weight (b : Fin 4 → ℤ) (p D : Fin 4 → ℕ) (H : ℝ)
    (n : ℕ) (j : Fin 4) : ℝ :=
  H * (base b j / 2 ^ D j) ^ (1 / (p j : ℝ)) * ((n : ℝ) + 1) ^ γ p j
private def edgeBound (o : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L p : Fin 4 → ℕ) (K : ℤ)
    (i : Fin 4) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ n j (v : AnisotropicGridVertex (fun l => L l * 2 ^ depth b K p i n l)),
    (j, v) ∈ anisotropicPositiveEdgeFamily (fun l => L l * 2 ^ depth b K p i n l) →
    |F (realize o b (depth b K p i n)
      (anisotropicReplaceCoordinate (fun l => (v l : ℕ)) j ((v j : ℕ) + 1))) -
     F (realize o b (depth b K p i n) (fun l => (v l : ℕ)))| ≤
      weight b p (depth b K p i n) H n j

private theorem gamma_bounds (p : Fin 4 → ℕ) (hp : ∀ j, p j = 2 ∨ p j = 3) (j : Fin 4) :
    0 ≤ γ p j ∧ γ p j ≤ 1 := by rcases hp j with h | h <;> norm_num [γ, h]

private theorem projection_tail (o x : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L p : Fin 4 → ℕ)
    (K : ℤ) (i : Fin 4) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ)
    (hp : ∀ j, p j = 2 ∨ p j = 3) (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hx : box o x b L) (hH : 0 ≤ H)
    (hlim : Filter.Tendsto (fun n : ℕ => F (realize o b (depth b K p i n)
      (vertex o x b (depth b K p i n)))) Filter.atTop (nhds (F x)))
    (he : edgeBound o b L p K i H F) (n : ℕ) :
    let D := depth b K p i n
    |F (realize o b D (vertex o x b D)) - F x| ≤
      252 * H * (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ γ p i *
        (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
  let f := fun l => F (realize o b (depth b K p i l) (vertex o x b (depth b K p i l)))
  have hh (j : Fin 4) : 0 < base b j := by unfold base; positivity
  have hp0 (j : Fin 4) : 0 < p j := by rcases hp j with h | h <;> omega
  have hr (j : Fin 4) : 0 < rate p i j ∧ rate p i j ≤ 6 := by
    have h2 : p j ≤ 3 := by rcases hp j with h | h <;> omega
    by_cases hj : j = i
    · simpa only [rate, hj, ite_true, one_mul] using And.intro (hp0 j) (show p j ≤ 6 by omega)
    · rcases hp j with h | h <;> norm_num [rate, hj, h]
  -- Each refinement has at most 63 legal steps per direction on the finer grid.
  have hstep (l : ℕ) : |f (l + 1) - f l| ≤ 252 * H * (2 : ℝ) ^ K *
      ((1 / 2 : ℝ) ^ l * ((l : ℝ) + 1) ^ γ p i) := by
    have hpath := clipped_refinement_normalized_bound o x (base b) L (offset b K p) (rate p i)
      l (fun j => (p j : ℝ)) (γ p) H F hh (fun j => (hx j).1) (fun j => (hx j).2)
      (fun j => (hr j).2) hH (by
        intro j v hv
        simpa only [show realize o b (depth b K p i (l + 1)) = (fun z t => o t + base b t * (z t :
          ℝ) / 2 ^ depth b K p i (l + 1) t) from rfl, depth, weight, Nat.cast_add, Nat.cast_one,
          add_assoc, one_add_one_eq_two]
          using he (l + 1) j v hv)
    exact hpath.trans (physical_refinement_weight_sum b K p (γ p) i l H hp0 hb
      (gamma_bounds p hp) hH)
  -- Sum the target tail and pass to the limit.
  exact clipped_geometric_telescope f (F x) _ (γ p i) n (by positivity)
    (gamma_bounds p hp i).1 (gamma_bounds p hp i).2 hlim hstep


private theorem initial_projection_bound (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ)
    (L p : Fin 4 → ℕ) (K : ℤ) (i : Fin 4) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ)
    (n : ℕ) (hx : box o x b L) (hy : box o y b L)
    (hxy : x i ≤ y i) (hshared : ∀ j, j ≠ i → x j = y j)
    (hnear : y i - x i ≤ base b i / 2 ^ depth b K p i n i)
    (hH : 0 ≤ H) (he : edgeBound o b L p K i H F) :
    let D := depth b K p i n
    |F (realize o b D (vertex o x b D)) - F (realize o b D (vertex o y b D))| ≤
      weight b p D H n i := by
  dsimp only
  let D := depth b K p i n
  let u := vertex o x b D
  let v := vertex o y b D
  have hh (j : Fin 4) : 0 < base b j := by unfold base; positivity
  have hbounds (z : Fin 4 → ℝ) (hz : box o z b L) (j : Fin 4) :=
    signed_origin_floor_bounds (o j) (z j) (base b j) (D j) (L j) (hh j)
      (hz j).1 (hz j).2
  -- Transverse coordinates have exactly the same floor numerator.
  have hs (j : Fin 4) (hj : j ≠ i) : u j = v j := by
    simp only [u, v, vertex, hshared j hj]
  -- The target numerators differ by at most one.
  have hn := clipped_signed_origin_floor_nearby (o i) (x i) (y i) (base b i) (D i)
    (hh i) hxy hnear
  have hu := (hbounds x hx i).1
  have hv := (hbounds y hy i).1
  have hgap : u i ≤ v i ∧ v i ≤ u i + 1 := by
    dsimp only [u, v, vertex]
    omega
  change |F (realize o b D u) - F (realize o b D v)| ≤ weight b p D H n i
  by_cases heq : u i = v i
  · have huv : u = v := funext fun j => by
      by_cases hj : j = i
      · simpa only [hj] using heq
      · exact hs j hj
    rw [huv, sub_self, abs_zero]
    unfold weight
    exact mul_nonneg (mul_nonneg hH (Real.rpow_nonneg (div_nonneg (hh i).le (by positivity)) _))
      (Real.rpow_nonneg (by positivity) _)
  · have hvu : v i = u i + 1 := by omega
    have hvrep : anisotropicReplaceCoordinate u i (u i + 1) = v := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [anisotropicReplaceCoordinate, hvu]
      · simpa only [anisotropicReplaceCoordinate, hj, ite_false] using hs j hj
    let B := fun j => L j * 2 ^ D j
    have huB (j : Fin 4) : u j ≤ B j := by
      have h := (hbounds x hx j).2
      dsimp only [u, vertex, B]
      omega
    have hvB (j : Fin 4) : v j ≤ B j := by
      have h := (hbounds y hy j).2
      dsimp only [v, vertex, B]
      omega
    let w : AnisotropicGridVertex B := fun j => ⟨u j, Nat.lt_succ_of_le (huB j)⟩
    have hw : (i, w) ∈ anisotropicPositiveEdgeFamily B := by
      simpa only [anisotropicPositiveEdgeFamily, Finset.mem_filter, Finset.mem_univ, true_and,
        w] using (show u i < B i by have hb := hvB i; omega)
    have hedge := he n i w hw
    change |F (realize o b D (anisotropicReplaceCoordinate u i (u i + 1))) -
      F (realize o b D u)| ≤ _ at hedge
    rw [hvrep] at hedge
    simpa only [abs_sub_comm] using hedge


private noncomputable def series : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k

private theorem series_nonneg : 0 ≤ series := by
  exact tsum_nonneg (fun _ => by positivity)

local notation "μ[" K "," p "," d "]" =>
  (d ^ (1 / (p : ℝ)) * (Real.log (2 * ((2 : ℝ) ^ (K : ℤ)) ^ (p : ℕ) / d) / Real.log 2) ^
    (1 - 1 / (p : ℝ)))

private theorem ordered_two_point (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ)
    (L p : Fin 4 → ℕ) (K : ℤ) (i : Fin 4) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ)
    (hp : ∀ j, p j = 2 ∨ p j = 3) (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hx : box o x b L) (hy : box o y b L)
    (hshared : ∀ j, j ≠ i → x j = y j)
    (hd : 0 < y i - x i) (hbase : y i - x i ≤ base b i)
    (hH : 0 ≤ H)
    (hlimx : Filter.Tendsto (fun n : ℕ => F (realize o b (depth b K p i n)
      (vertex o x b (depth b K p i n)))) Filter.atTop (nhds (F x)))
    (hlimy : Filter.Tendsto (fun n : ℕ => F (realize o b (depth b K p i n)
      (vertex o y b (depth b K p i n)))) Filter.atTop (nhds (F y)))
    (he : edgeBound o b L p K i H F) :
    |F x - F y| ≤ 2 * (504 * series + 1) * H * μ[K, p i, y i - x i] := by
  let R : ℝ := (2 : ℝ) ^ K
  let d := y i - x i
  have hR : 0 < R := by dsimp [R]; positivity
  have hp0 : 0 < p i := by rcases hp i with h | h <;> omega
  -- Find the last target level whose mesh still spans the displacement.
  obtain ⟨n, hn, _, hlo, hhi⟩ :=
    clippedPhysicalMesh_displacement_level (b i) K (p i) hp0 (hb i) d hd hbase
  rw [clippedPhysicalMesh_eq_subdivision _ _ (hb i)] at hn
  have hnear : d ≤ base b i / 2 ^ depth b K p i n i := by
    simpa only [base, offset, depth, rate, ite_true, one_mul] using hn
  let D := depth b K p i n
  let X := F (realize o b D (vertex o x b D))
  let Y := F (realize o b D (vertex o y b D))
  let w := R * (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ^ γ p i
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hX := projection_tail o x b L p K i H F hp hb hx hH hlimx he n
  have hY := projection_tail o y b L p K i H F hp hb hy hH hlimy he n
  have hXY := initial_projection_bound o x y b L p K i H F n hx hy
    (by linarith) hshared hnear hH he
  -- The single initial edge has the target-level weight.
  have hroot : (base b i / 2 ^ D i) ^ (1 / (p i : ℝ)) ≤ R * (1 / 2 : ℝ) ^ n := by
    simpa only [D, R, base, depth, offset, rate, ite_true, one_mul] using
      physical_mesh_root_dyadic (b i) K (p i) n true hp0 (hb i)
  have hW : weight b p D H n i ≤ H * w := by
    unfold weight w
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hH) (by positivity)
  have htriangle : |F x - F y| ≤ |X - F x| + |X - Y| + |Y - F y| := by
    simpa only [Real.dist_eq, abs_sub_comm (F x) X] using dist_triangle4 (F x) X Y (F y)
  have hsum : |F x - F y| ≤ (504 * series + 1) * H * w := by
    calc
      _ ≤ |X - F x| + |X - Y| + |Y - F y| := htriangle
      _ ≤ _ := by
        have hbound := add_le_add (add_le_add hX (hXY.trans hW)) hY
        refine hbound.trans_eq ?_
        dsimp only [R, w, series]
        ring
  -- Convert the target level to the physical displacement and logarithm.
  have hc : w ≤ 2 * μ[K, p i, d] := by
    have ht := clipped_crossing_modulus R d (γ p i) (p i) n hR hd hp0
      (gamma_bounds p hp i).1 hhi hlo
    simpa only [w, R, γ, mul_assoc] using ht
  calc
    _ ≤ (504 * series + 1) * H * w := hsum
    _ ≤ (504 * series + 1) * H * (2 * μ[K, p i, d]) :=
      mul_le_mul_of_nonneg_left hc (by have := series_nonneg; positivity)
    _ = _ := by ring


private theorem coordinate_path (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ)
    (L p : Fin 4 → ℕ) (K : ℤ) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ) (S : Fin 4 → Set ℝ)
    (hp : ∀ j, p j = 2 ∨ p j = 3) (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hx : box o x b L) (hy : box o y b L)
    (hxS : ∀ j, x j ∈ S j) (hyS : ∀ j, y j ∈ S j)
    (hbase : ∀ j, |y j - x j| ≤ base b j)
    (hH : 0 ≤ H)
    (hlim : ∀ z, box o z b L → (∀ j, z j ∈ S j) → ∀ i,
      Filter.Tendsto (fun n : ℕ => F (realize o b (depth b K p i n)
        (vertex o z b (depth b K p i n)))) Filter.atTop (nhds (F z)))
    (he : ∀ i, edgeBound o b L p K i H F) :
    |F x - F y| ≤ 2 * (504 * series + 1) * H *
      ∑ i : Fin 4, if x i = y i then 0 else μ[K, p i, |y i - x i|] := by
  -- Use the shared four-coordinate path inside the physical rectangle.
  have hmem (v : Fin 4 → ℝ) :
      box o v b L ↔ ∀ j, o j ≤ v j ∧ v j ≤ o j + (L j : ℝ) * base b j := by
    constructor <;> intro hv j <;> exact ⟨(hv j).1, by linarith [(hv j).2]⟩
  obtain ⟨z, hz0, hz4, hzrect, hzi, hshared, hsame⟩ :=
    clipped_box_coordinate_path o (fun j => o j + (L j : ℝ) * base b j) x y
      ((hmem x).mp hx) ((hmem y).mp hy)
  have hzbox (t : Fin 5) : box o (z t) b L := (hmem (z t)).2 (hzrect t)
  have hzS : ∀ t : Fin 5, ∀ j, z t j ∈ S j := by
    intro t
    induction t using Fin.induction with
    | zero =>
        intro j
        rw [show z 0 = x from hz0]
        exact hxS j
    | succ t ih =>
        intro j
        by_cases hj : j = t
        · subst j
          have hs : t.succ = ⟨t.val + 1, by omega⟩ := Fin.ext rfl
          have hval : z t.succ t = y t := by rw [hs]; exact (hzi t).2
          rw [hval]
          exact hyS t
        · have hs : t.succ = ⟨t.val + 1, by omega⟩ := Fin.ext rfl
          have hc : t.castSucc = ⟨t.val, by omega⟩ := Fin.ext rfl
          have hval : z t.succ j = z t.castSucc j := by rw [hs, hc]; exact hshared t j hj
          rw [hval]
          exact ih j
  let C := 2 * (504 * series + 1) * H
  let W := fun i : Fin 4 => if x i = y i then 0 else μ[K, p i, |y i - x i|]
  have hstep (i : Fin 4) :
      |F (z i.castSucc) - F (z i.succ)| ≤ C * W i := by
    let u := z i.castSucc
    let v := z i.succ
    have hu : box o u b L := hzbox i.castSucc
    have hv : box o v b L := hzbox i.succ
    have hux : u i = x i := (hzi i).1
    have hvy : v i = y i := (hzi i).2
    have hs (j : Fin 4) (hj : j ≠ i) : v j = u j := hshared i j hj
    change |F u - F v| ≤ C * W i
    by_cases h : x i = y i
    · have huv : v = u := hsame i h
      simp [huv, W, h]
    · simp only [W, h, ite_false]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hd : 0 < v i - u i := by rw [hux, hvy]; exact sub_pos.mpr hlt
        have hm : v i - u i ≤ base b i := by
          rw [hux, hvy]
          exact (le_abs_self _).trans (hbase i)
        have ht := ordered_two_point o u v b L p K i H F hp hb hu hv
          (fun j hj => (hs j hj).symm) hd hm hH (hlim u hu (hzS i.castSucc) i) (hlim v hv (hzS
            i.succ) i) (he i)
        simpa only [C, hux, hvy, abs_of_pos (sub_pos.mpr hlt)] using ht
      · have hd : 0 < u i - v i := by rw [hux, hvy]; exact sub_pos.mpr hgt
        have hid : |y i - x i| = x i - y i := by
          rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        have hm : u i - v i ≤ base b i := by rw [hux, hvy, ← hid]; exact hbase i
        have ht := ordered_two_point o v u b L p K i H F hp hb hv hu hs hd hm hH (hlim v hv (hzS
          i.succ) i) (hlim u hu (hzS i.castSucc) i) (he i)
        rw [abs_sub_comm (F u), hid]
        simpa only [C, hux, hvy] using ht
  have hchain : |F x - F y| ≤ ∑ i : Fin 4, |F (z i.castSucc) - F (z i.succ)| := by
    rw [Fin.sum_univ_four, ← hz0, ← hz4]
    change |F (z 0) - F (z 4)| ≤ |F (z 0) - F (z 1)| + |F (z 1) - F (z 2)| +
      |F (z 2) - F (z 3)| + |F (z 3) - F (z 4)|
    have ht := dist_triangle4 (F (z 0)) (F (z 1)) (F (z 2)) (F (z 4))
    have hu := dist_triangle (F (z 2)) (F (z 3)) (F (z 4))
    have ht' := ht.trans (add_le_add_right hu (dist (F (z 0)) (F (z 1)) + dist (F (z 1)) (F (z 2))))
    simpa only [Real.dist_eq, add_assoc] using ht'
  exact hchain.trans ((Finset.sum_le_sum fun i _ => hstep i).trans_eq (Finset.mul_sum ..).symm)


/-- The deterministic clipped-grid chaining step derived for DOV `L:levy-est` and used in `P:mod-land`. A common positive-edge bound and pointwise convergence of the floor readouts on the product set give the two-point modulus. -/
theorem clipped_mesh_uniform_two_point_of_tendsto
    (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L p : Fin 4 → ℕ)
    (K : ℤ) (H : ℝ) (F : (Fin 4 → ℝ) → ℝ) (S : Fin 4 → Set ℝ)
    (hp : ∀ j, p j = 2 ∨ p j = 3)
    (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hx : (∀ j, (o) j ≤ (x) j ∧ (x) j - (o) j ≤ ((L) j : ℝ) * (2 : ℝ) ^ (b) j)) (hy : (∀ j, (o) j
      ≤ (y) j ∧ (y) j - (o) j ≤ ((L) j : ℝ) * (2 : ℝ) ^ (b) j))
    (hxS : ∀ j, x j ∈ S j) (hyS : ∀ j, y j ∈ S j)
    (hclose : ∀ j, |y j - x j| ≤ (2 : ℝ) ^ b j)
    (hH : 0 ≤ H)
    (hlim : ∀ (z : Fin 4 → ℝ), (∀ j, (o) j ≤ (z) j ∧ (z) j - (o) j ≤ ((L) j : ℝ) * (2 : ℝ) ^ (b) j)
      →
      (∀ j, z j ∈ S j) → ∀ i : Fin 4,
      Tendsto (fun n : ℕ => F ((fun coordPoint => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * (((fun
        coordFloors => (⌊((2 : ℝ) ^ (clippedSubdivisionExponent (((((p)) (coordFloors) : ℤ) * ((K))
        - ((b)) (coordFloors)).toNat)
    ((if (coordFloors) = ((i)) then 1 else 2) * ((p)) (coordFloors)) ((n))) / (2 : ℝ) ^ (b)
      coordFloors) *
    ((z) coordFloors - (o) coordFloors)⌋ : ℤ).toNat)) coordPoint : ℝ) / 2 ^
      (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) - ((b)) (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n))))))
        atTop (𝓝 (F z)))
    (he : ∀ (i : Fin 4) (n : ℕ) (j : Fin 4)
        (v : AnisotropicGridVertex (fun coordWidths => (L) coordWidths * 2 ^
          (clippedSubdivisionExponent (((((p)) (coordWidths) : ℤ) * ((K)) - ((b))
          (coordWidths)).toNat)
    ((if (coordWidths) = ((i)) then 1 else 2) * ((p)) (coordWidths)) ((n))))),
      (j, v) ∈ anisotropicPositiveEdgeFamily (fun coordWidths => (L) coordWidths * 2 ^
        (clippedSubdivisionExponent (((((p)) (coordWidths) : ℤ) * ((K)) - ((b))
        (coordWidths)).toNat)
    ((if (coordWidths) = ((i)) then 1 else 2) * ((p)) (coordWidths)) ((n)))) →
      |F ((fun coordPoint => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * ((
        anisotropicReplaceCoordinate (fun l => (v l : ℕ)) j ((v j : ℕ) + 1)) coordPoint : ℝ) / 2 ^
          (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) - ((b))
          (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n))))) -
        F ((fun coordPoint => (o) coordPoint + (2 : ℝ) ^ (b) coordPoint * ((fun l => (v l : ℕ))
          coordPoint : ℝ) / 2 ^ (clippedSubdivisionExponent (((((p)) (coordPoint) : ℤ) * ((K)) -
          ((b)) (coordPoint)).toNat)
    ((if (coordPoint) = ((i)) then 1 else 2) * ((p)) (coordPoint)) ((n)))))| ≤
        H * ((2 : ℝ) ^ b j / 2 ^ (clippedSubdivisionExponent ((((p) (j) : ℤ) * (K) - (b) (j)).toNat)
    ((if (j) = (i) then 1 else 2) * (p) (j)) (n))) ^ (1 / (p j : ℝ)) *
          ((n : ℝ) + 1) ^ (1 - 1 / (p j : ℝ))) :
    |F x - F y| ≤
      2 * (504 * (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) + 1) * H *
      ∑ j : Fin 4, if x j = y j then 0 else
        |y j - x j| ^ (1 / (p j : ℝ)) *
        (Real.log (2 * ((2 : ℝ) ^ K) ^ p j / |y j - x j|) / Real.log 2) ^
          (1 - 1 / (p j : ℝ)) := by
  exact coordinate_path o x y b L p K H F S hp hb hx hy hxS hyS hclose hH hlim he

/-- A scale-uniform deterministic rectangular chaining bound for spatial and
temporal exponents, derived in Lean for the omitted chaining step in DOV
Proposition `P:mod-land`, Lemma `L:levy-est`. -/
theorem clipped_mesh_uniform_two_point (o x y : Fin 4 → ℝ) (b : Fin 4 → ℤ) (L p : Fin 4 → ℕ) (K : ℤ)
    (H : ℝ) (F : (Fin 4 → ℝ) → ℝ)
    (hp : ∀ j, p j = 2 ∨ p j = 3)
    (hb : ∀ j, b j ≤ (p j : ℤ) * K)
    (hx : ∀ j, o j ≤ x j ∧ x j - o j ≤ (L j : ℝ) * (2 : ℝ) ^ b j)
    (hy : ∀ j, o j ≤ y j ∧ y j - o j ≤ (L j : ℝ) * (2 : ℝ) ^ b j)
    (hclose : ∀ j, |y j - x j| ≤ (2 : ℝ) ^ b j)
    (hH : 0 ≤ H) (hc : ContinuousOn F {z | ∀ j, o j ≤ z j ∧ z j - o j ≤ (L j : ℝ) * (2 : ℝ) ^ b j})
    (he : ∀ i n j (v : AnisotropicGridVertex (fun l => L l * 2 ^ (clippedSubdivisionExponent (((p l
      : ℤ) * K - b l).toNat) ((if l = i then 1 else 2) * p l) n))),
        (j, v) ∈ anisotropicPositiveEdgeFamily (fun l => L l * 2 ^ (clippedSubdivisionExponent (((p
          l : ℤ) * K - b l).toNat) ((if l = i then 1 else 2) * p l) n)) →
        |F (fun l => o l + (2 : ℝ) ^ b l *
            (anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) l : ℝ) / 2 ^
              (clippedSubdivisionExponent (((p l : ℤ) * K - b l).toNat) ((if l = i then 1 else 2) *
              p l) n)) -
         F (fun l => o l + (2 : ℝ) ^ b l * (v l : ℕ) / 2 ^ (clippedSubdivisionExponent (((p l : ℤ) *
           K - b l).toNat) ((if l = i then 1 else 2) * p l) n))| ≤
          H * ((2 : ℝ) ^ b j / 2 ^ (clippedSubdivisionExponent (((p j : ℤ) * K - b j).toNat) ((if j
            = i then 1 else 2) * p j) n)) ^ (1 / (p j : ℝ)) *
            ((n : ℝ) + 1) ^ (1 - 1 / (p j : ℝ))) :
    |F x - F y| ≤
      2 * (504 * (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) + 1) * H *
      ∑ j : Fin 4, if x j = y j then 0 else
        |y j - x j| ^ (1 / (p j : ℝ)) *
        (Real.log (2 * ((2 : ℝ) ^ K) ^ p j / |y j - x j|) / Real.log 2) ^
          (1 - 1 / (p j : ℝ)) := by
  apply clipped_mesh_uniform_two_point_of_tendsto o x y b L p K H F (fun _ => Set.univ)
    hp hb hx hy (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hclose hH ?_ he
  intro z hz _ i
  exact clipped_floor_field_tendsto o z (base b) L (offset b K p) (rate p i) F
    (fun j => by dsimp [base]; positivity)
    (fun j => by
      have hpj : 0 < p j := by rcases hp j with h | h <;> omega
      exact Nat.mul_pos (by split <;> omega) hpj)
    (fun j => (hz j).1) (fun j => (hz j).2) (hc z hz)

end ClippedAssembly
