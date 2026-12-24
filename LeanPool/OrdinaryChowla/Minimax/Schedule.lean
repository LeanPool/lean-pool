/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Products
public import LeanPool.OrdinaryChowla.Minimax.Precision
public import LeanPool.OrdinaryChowla.Minimax.Scales
public import LeanPool.OrdinaryChowla.Minimax.Main

/-! # From the finite product comparison to both scales

For fixed accuracy the reference length for the comparison theorem can
be chosen as the fifth power of the logarithm of the prime scale. At the
later levels the original base length works uniformly for all levels.
-/

@[expose] public section
noncomputable section
open Finset Real Filter

namespace Chowla.Minimax
open Wave Law
open Ladder (triple)

variable {A : Source} {G : TestFamily} {allow : Geometries}

/-- Increasing the complexity parameter preserves admissibility of tracks. -/
def Nested (allow : Geometries) : Prop :=
  ∀ s : ℕ, ∀ q r : ℝ, q ≤ r → ∀ B, allow s q B → allow s r B

namespace Catalogue

variable (C : Catalogue A)

/-- Uniform schedule relating comparison precision and product size to the prime and
interval scales. -/
def Schedule (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (d e : ℕ), 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m : ℝ) ≤ 5 * exp (2 * q) →
    let p := exp ((q + d) ^ d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀ ^ 2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀ : ℝ) ^ (1 / 5 : ℝ) → (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ log P →
      exp ((p + e) ^ e) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, allow s q (R i)) → ∀ i,
        (Track.bundle R).Comparison (C.space i) (primes P) (P * H)
          (exp q) C.lip (1 / T) (1 / T)

private theorem sparse_larger {q r : ℝ} (hq : 2 ≤ q) (hr : q ≤ r) :
    (sparseSize (exp (-q)) : ℝ) ≤ 5 * exp (2 * r) :=
  (sparseSize_exp (by linarith : 0 ≤ q)).trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hr])) (by norm_num)

theorem small_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.SmallGeometry allow := by
  intro s hs q hq κ hκ
  obtain ⟨d, e, hd, he⟩ := h s hs
  let M := Fintype.card C.ι
  let T : ℝ := tolerance q κ M
  let r := max q T
  have hr : q ≤ r := le_max_left _ _
  have hr' := hq.trans hr
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q κ M from tolerance_pos q hκ M)
  have hT' : T ≤ exp (exp ((r + d) ^ d)) := (le_max_right q T).trans <|
    (enlarge_size hd hr').trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨1, ?_⟩
  filter_upwards [small_room (exp ((exp ((r + d) ^ d) + e) ^ e))] with H hH
  intro P hp hu R hR i
  obtain ⟨H₀, h₁, h₂, h₃, h₄, h₅⟩ := hH P hp hu
  exact comparison_reduce (M:=M) hκ hr
    (he hr' (sparse_larger hq hr) P H₀ H T h₁ h₂ hT hT' h₃ h₄ h₅ R
      (fun j => hn s q r hr _ (hR j)) i)

theorem large_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.LargeGeometry allow := by
  intro s hs
  obtain ⟨d, e, hd, he⟩ := h s hs
  let M := Fintype.card C.ι
  let K := 80 * ((M : ℝ) + 1) + 1
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨a, ha, ht⟩ := tower_room hd e hK
  refine ⟨a, ha, ?_⟩
  filter_upwards [ht, base_square, eventually_ge_atTop 1] with H hH hbase h₀
  intro B hb hl hu j _ q hq hqa R hR i
  let r := K + 3 * q
  have hr : q ≤ r := by unfold r; linarith only [hq, hK]
  have hr' := hq.trans hr
  let T : ℝ := tolerance q (exp (2 * q)) M
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q (exp (2 * q)) M from tolerance_pos q (exp_pos _) M)
  have hT' : T ≤ exp (exp ((r + d) ^ d)) :=
    (tolerance_exp (by linarith only [hq] : 0 ≤ q) M).trans (exp_le_exp.mpr (enlarge_size hd hr'))
  have hh := hu.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h₀ : (1 : ℝ) ≤ H) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5))
  exact comparison_reduce (M:=M) (exp_pos _) hr
    (he hr' (sparse_larger hq hr) B H (H * B ^ j) T (hbase _ hb hl)
      (Nat.le_mul_of_pos_right _ (pow_pos hb _)) hT hT' hh hl (hH q hq hqa) R
      (fun k => hn s q r hr _ (hR k)) i)

theorem estimates {s : ℕ} (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hm : Modeled G allow) (hn : Nested allow) (h : C.Schedule allow) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  approximations hs hA hinv hmono (C.small_lift hm (C.small_geometry hn h))
    (C.large_lift hm (C.large_geometry hn h))

end Catalogue
end Chowla.Minimax
