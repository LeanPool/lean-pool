/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.HiddenCurrentRank
public import LeanPool.WeightedClockIdentifiability.PositiveResponse

/-! Physical root-injection uniqueness from actual hidden transfer rows.
The current rank proof is composed with the actual normalization inverse.
This is one physical inverse component, not full observation uniqueness. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PhysicalInjection

variable {H E ι : Type*} [Fintype H] [DecidableEq H] [Fintype ι]

/-- One labelled orientation per undirected hidden edge. -/
def IsOrientedEdgeCover (G : SimpleGraph H) (src dst : E → H) : Prop :=
  (∀ e, G.Adj (src e) (dst e)) ∧
    (∀ i j, G.Adj i j → ∃! e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))

/-- Source's actual hidden V_H rate rows, with one chosen orientation per edge. -/
noncomputable def currentRows (src dst : E → H) (k : H → H → ℝ) : Matrix E H ℝ :=
  Matrix.of fun e i => -k (src e) (dst e) * (if i = src e then 1 else 0) +
    k (dst e) (src e) * (if i = dst e then 1 else 0)

/-- Actual reduced incidence columns for the oriented hidden edges. -/
def hiddenIncidence (src dst : E → H) : Matrix H E ℝ :=
  Matrix.of fun i e => (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

lemma currentRows_mulVec (src dst : E → H) (k : H → H → ℝ) (x : H → ℝ) (e : E) :
    (currentRows src dst k *ᵥ x) e =
      -k (src e) (dst e) * x (src e) + k (dst e) (src e) * x (dst e) := by
  simp [currentRows, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul]

/-- Coverage plus a connected driven cycle makes actual hidden rate rows
composed with the killed inverse injective on all real injection vectors. -/
theorem currentRows_inverse_injective
    (G : SimpleGraph H) (k : H → H → ℝ) (src dst : E → H)
    (hcover : ∀ i j, G.Adj i j → ∃ e,
      (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))
    (hconn : ∀ i j, G.Reachable i j) (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (S : Matrix H H ℝ) (hS : IsUnit S) :
    Function.Injective (fun u => (currentRows src dst k * S⁻¹) *ᵥ u) := by
  intro u u' huu'
  apply CXS6106n.HiddenCurrentRank.hidden_current_inverse_injective
    G k hconn hk v σ hcycle hdrive S hS
  ext i j
  by_cases hij : G.Adj i j
  · obtain ⟨e, he⟩ := hcover i j hij
    have hh := congrFun huu' e
    dsimp only at hh ⊢
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      currentRows_mulVec, currentRows_mulVec] at hh
    simp only [CXS6106n.HiddenCurrentRank.currentMap, ite_eq_left hij]
    rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd] at hh
      linarith
    · rw [hs, hd] at hh
      linarith
  · simp [CXS6106n.HiddenCurrentRank.currentMap, hij]

/-- Root mass is recovered from the scaled injection vector, rather than
assumed as a normalization conclusion. -/
theorem root_mass_from_scaled_injection (S : Matrix H H ℝ) (a : H → ℝ)
    (ht : PhysicalRankOne.normalizer S a ≠ 0) :
    (PhysicalRankOne.normalizer S a)⁻¹ = 1 - ∑ i,
      PhysicalRankOne.returnTime S i * ((PhysicalRankOne.normalizer S a)⁻¹ * a i) := by
  have hs : (∑ i, PhysicalRankOne.returnTime S i *
      ((PhysicalRankOne.normalizer S a)⁻¹ * a i)) =
      (PhysicalRankOne.normalizer S a)⁻¹ * ∑ i, PhysicalRankOne.returnTime S i * a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  rw [PhysicalRankOne.normalizer_dot] at ht ⊢
  field_simp [ht]
  ring

/-- Equality of u=p0 a forces equality of a, even for all-real competitors,
provided the actual two normalization denominators are nonzero. -/
theorem injection_eq_of_scaled_eq (S : Matrix H H ℝ) (a a' : H → ℝ)
    (ht : PhysicalRankOne.normalizer S a ≠ 0)
    (ht' : PhysicalRankOne.normalizer S a' ≠ 0)
    (hu : (PhysicalRankOne.normalizer S a)⁻¹ • a =
      (PhysicalRankOne.normalizer S a')⁻¹ • a') : a = a' := by
  have hp : (PhysicalRankOne.normalizer S a)⁻¹ = (PhysicalRankOne.normalizer S a')⁻¹ := by
    rw [root_mass_from_scaled_injection S a ht, root_mass_from_scaled_injection S a' ht']
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hh := congrFun hu i
    exact congrArg (fun x => PhysicalRankOne.returnTime S i * x) hh
  ext i
  have hh := congrFun hu i
  change (PhysicalRankOne.normalizer S a)⁻¹ * a i =
    (PhysicalRankOne.normalizer S a')⁻¹ * a' i at hh
  rw [hp] at hh
  exact mul_left_cancel₀ (inv_ne_zero ht') hh

/-- Actual hidden rows of Δ=A-B on one available root-star column. -/
noncomputable def hiddenSignal (S : Matrix H H ℝ) (a s : H → ℝ)
    (src dst : E → H) (k : H → H → ℝ) (Uhidden : Matrix H E ℝ) (l : H) : E → ℝ :=
  fun e =>
    (PhysicalRankOne.transferA S a (Sum.elim (fun i => -a i) (fun _ : E => 0))
      (fromRows (diagonal s) (currentRows src dst k))
      (fromCols (1 : Matrix H H ℝ) Uhidden) -
    PhysicalRankOne.transferB S (fromRows (diagonal s) (currentRows src dst k))
      (fromCols (1 : Matrix H H ℝ) Uhidden)) (Sum.inr e) (Sum.inl l)

/-- Fixed actual hidden dynamics plus equal hidden-row transfer signals force
equal root injections. This generic statement includes all-real competitors
with nonzero actual normalizers. It assumes neither current equations nor the
scaled-injection equality used in its proof. -/
theorem injections_eq_of_hidden_signal
    (G : SimpleGraph H) (k : H → H → ℝ) (src dst : E → H)
    (hcover : ∀ i j, G.Adj i j → ∃ e,
      (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))
    (hconn : ∀ i j, G.Reachable i j) (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (S : Matrix H H ℝ) (s a a' : H → ℝ) (Uhidden : Matrix H E ℝ) (l : H)
    (hS : IsUnit S) (ht : PhysicalRankOne.normalizer S a ≠ 0)
    (ht' : PhysicalRankOne.normalizer S a' ≠ 0) (hl : PhysicalRankOne.returnTime S l ≠ 0)
    (hsignal : hiddenSignal S a s src dst k Uhidden l =
      hiddenSignal S a' s src dst k Uhidden l) : a = a' := by
  have hA := (PhysicalRankOne.injection_system_from_star_column S a s
    (currentRows src dst k) Uhidden l hS ht hl).2
  have hA' := (PhysicalRankOne.injection_system_from_star_column S a' s
    (currentRows src dst k) Uhidden l hS ht' hl).2
  change (fun e => hiddenSignal S a s src dst k Uhidden l e / PhysicalRankOne.returnTime S l) =
    -((currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a)⁻¹ • a)) at hA
  change (fun e => hiddenSignal S a' s src dst k Uhidden l e / PhysicalRankOne.returnTime S l) =
    -((currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a')⁻¹ • a')) at hA'
  have hquot := congrArg (fun f : E → ℝ => fun e => f e / PhysicalRankOne.returnTime S l) hsignal
  have hn := hA.symm.trans (hquot.trans hA')
  have hu := currentRows_inverse_injective G k src dst hcover hconn hk v σ hcycle hdrive S hS
    (neg_injective hn)
  exact injection_eq_of_scaled_eq S a a' ht ht' hu

/-- Source-faithful positive physical specialization: killed matrix, positive
returns and injections, exact hidden topology, and one orientation per edge.
Invertibility, scalar normalizers, and q_l positivity are all discharged. -/
theorem positive_injections_eq_of_hidden_signal
    (G : SimpleGraph H) (k : H → H → ℝ) (src dst : E → H)
    (hcover : IsOrientedEdgeCover G src dst)
    (hconn : ∀ i j, G.Reachable i j) (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (hzero : ∀ i j, i ≠ j → ¬G.Adj i j → k i j = 0)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (r a a' : H → ℝ) (hr : ∀ i, 0 < r i)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
    (l : H)
    (hsignal :
      hiddenSignal (PrincipalInverse.killedMatrix r (Matrix.of k)) a r src dst k
        (hiddenIncidence src dst) l =
      hiddenSignal (PrincipalInverse.killedMatrix r (Matrix.of k)) a' r src dst k
        (hiddenIncidence src dst) l) :
    a = a' := by
  have hq : ∀ i j, i ≠ j → 0 ≤ (Matrix.of k) i j := by
    intro i j hij
    by_cases hG : G.Adj i j
    · exact le_of_lt (hk i j hG)
    · rw [Matrix.of_apply, hzero i j hij hG]
  have hS := PrincipalInverse.killedMatrix_isUnit r (Matrix.of k) hr hq
  have ht : 0 < PhysicalRankOne.normalizer (PrincipalInverse.killedMatrix r (Matrix.of k)) a :=
    PhysicalStationarity.occupationDenominator_pos r (Matrix.of k) a hr hq (fun i => le_of_lt
      (ha i))
  have ht' : 0 < PhysicalRankOne.normalizer (PrincipalInverse.killedMatrix r (Matrix.of k)) a' :=
    PhysicalStationarity.occupationDenominator_pos r (Matrix.of k) a' hr hq (fun i => le_of_lt
      (ha' i))
  have hl := PositiveResponse.returnTime_pos r (Matrix.of k) hr hq l
  exact injections_eq_of_hidden_signal G k src dst
    (fun i j hij => (hcover.2 i j hij).exists) hconn hk v σ hcycle hdrive
    _ r a a' (hiddenIncidence src dst) l hS (ne_of_gt ht) (ne_of_gt ht') (ne_of_gt hl) hsignal

/-- Sparse data may use a different available root-star anchor on every
hidden-current row. No globally shared observed column is required. -/
theorem injections_eq_of_row_anchored_hidden_signals
    (G : SimpleGraph H) (k : H → H → ℝ) (src dst : E → H)
    (hcover : ∀ i j, G.Adj i j → ∃ e,
      (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))
    (hconn : ∀ i j, G.Reachable i j) (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (S : Matrix H H ℝ) (s a a' : H → ℝ) (Uhidden : Matrix H E ℝ) (anchor : E → H)
    (hS : IsUnit S) (ht : PhysicalRankOne.normalizer S a ≠ 0)
    (ht' : PhysicalRankOne.normalizer S a' ≠ 0)
    (hanchor : ∀ e, PhysicalRankOne.returnTime S (anchor e) ≠ 0)
    (hsignal : ∀ e, hiddenSignal S a s src dst k Uhidden (anchor e) e =
      hiddenSignal S a' s src dst k Uhidden (anchor e) e) : a = a' := by
  have hcurrent : (currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a)⁻¹ • a) =
      (currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a')⁻¹ • a') := by
    ext e
    have hA := congrFun (PhysicalRankOne.injection_system_from_star_column S a s
      (currentRows src dst k) Uhidden (anchor e) hS ht (hanchor e)).2 e
    have hA' := congrFun (PhysicalRankOne.injection_system_from_star_column S a' s
      (currentRows src dst k) Uhidden (anchor e) hS ht' (hanchor e)).2 e
    change hiddenSignal S a s src dst k Uhidden (anchor e) e /
      PhysicalRankOne.returnTime S (anchor e) =
        -((currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a)⁻¹ • a)) e at hA
    change hiddenSignal S a' s src dst k Uhidden (anchor e) e /
      PhysicalRankOne.returnTime S (anchor e) =
        -((currentRows src dst k * S⁻¹) *ᵥ ((PhysicalRankOne.normalizer S a')⁻¹ • a')) e at hA'
    rw [hsignal e] at hA
    exact neg_injective (hA.symm.trans hA')
  have hu := currentRows_inverse_injective G k src dst hcover hconn hk v σ hcycle hdrive S hS
    hcurrent
  exact injection_eq_of_scaled_eq S a a' ht ht' hu

/-- DRE9's source-faithful row-anchor specialization, with actual hidden
incidence and all physical S/t/q prerequisites discharged. Only each row's
selected available transfer entry must agree between the two models. -/
theorem positive_injections_eq_of_row_anchored_hidden_signals
    (G : SimpleGraph H) (k : H → H → ℝ) (src dst : E → H)
    (hcover : IsOrientedEdgeCover G src dst)
    (hconn : ∀ i j, G.Reachable i j) (hk : ∀ i j, G.Adj i j → 0 < k i j)
    (hzero : ∀ i j, i ≠ j → ¬G.Adj i j → k i j = 0)
    (v : ι → H) (σ : Equiv.Perm ι) (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i)) ≠ 1)
    (r a a' : H → ℝ) (hr : ∀ i, 0 < r i)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i) (anchor : E → H)
    (hsignal : ∀ e,
      hiddenSignal (PrincipalInverse.killedMatrix r (Matrix.of k)) a r src dst k
        (hiddenIncidence src dst) (anchor e) e =
      hiddenSignal (PrincipalInverse.killedMatrix r (Matrix.of k)) a' r src dst k
        (hiddenIncidence src dst) (anchor e) e) : a = a' := by
  have hq : ∀ i j, i ≠ j → 0 ≤ (Matrix.of k) i j := by
    intro i j hij
    by_cases hG : G.Adj i j
    · exact le_of_lt (hk i j hG)
    · rw [Matrix.of_apply, hzero i j hij hG]
  have hS := PrincipalInverse.killedMatrix_isUnit r (Matrix.of k) hr hq
  have ht : 0 < PhysicalRankOne.normalizer (PrincipalInverse.killedMatrix r (Matrix.of k)) a :=
    PhysicalStationarity.occupationDenominator_pos r (Matrix.of k) a hr hq (fun i => le_of_lt
      (ha i))
  have ht' : 0 < PhysicalRankOne.normalizer (PrincipalInverse.killedMatrix r (Matrix.of k)) a' :=
    PhysicalStationarity.occupationDenominator_pos r (Matrix.of k) a' hr hq (fun i => le_of_lt
      (ha' i))
  exact injections_eq_of_row_anchored_hidden_signals G k src dst
    (fun i j hij => (hcover.2 i j hij).exists) hconn hk v σ hcycle hdrive
    _ r a a' (hiddenIncidence src dst) anchor hS (ne_of_gt ht) (ne_of_gt ht')
    (fun e => ne_of_gt (PositiveResponse.returnTime_pos r (Matrix.of k) hr hq (anchor e))) hsignal

end CXS61.PhysicalInjection
