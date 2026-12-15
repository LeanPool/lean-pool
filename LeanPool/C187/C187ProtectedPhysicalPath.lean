/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SeamGeometry
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Group.Matrix

/-! Opening a physical finite double seam using the printed compact expansion. -/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology InnerProductSpace

namespace C187.PassB

/-- Pointwise form of the manuscript's quadratic remainder in the sup norm on each compact. -/
def HasCompactUniformTaylor {X : Type*} [TopologicalSpace X]
    (branch : ℝ → X → ℝ) (u b : X → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ g : ℝ, |g| < r → ∀ x ∈ K,
      |branch g x - u x - g * b x| ≤ C * |g| ^ 2

/-- The printed Slater-Gaussian function is continuous on the labeled space. -/
theorem continuous_zeroCouplingWavefunction (N M : ℕ) (ωx ωy : ℝ) :
    Continuous (zeroCouplingWavefunction (N := N) (M := M) ωx ωy) := by
  have hc (a : Fin (N + M)) (d : Fin 2) : Continuous
      (fun x : Configuration N M => trapAxis d x a) :=
    PiLp.continuous_apply 2 _ (a, d)
  change Continuous (fun x : Configuration N M => zeroCouplingWavefunction ωx ωy x)
  simp only [zeroCouplingWavefunction, oscillatorSlater_vandermonde,
    longitudinalFirst, longitudinalSecond, transverseOscillatorOrbital]
  fun_prop (disch := exact hc _ _)

theorem oscillatorSlater_nonneg_of_monotone {n : ℕ} {ωx ωy : ℝ}
    (hy : 0 < ωy) {x : Fin n → ℝ} (y : Fin n → ℝ) (hm : Monotone x) :
    0 ≤ oscillatorSlater ωx ωy x y := by
  rw [oscillatorSlater_vandermonde]
  have hden : 0 ≤ oscillatorSlaterConstant ωx n := Real.sqrt_nonneg _
  have hdiff : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (hm (Finset.mem_Ioi.mp hj).le)
  have htr : 0 ≤ ∏ i, transverseOscillatorOrbital ωy (y i) := by
    apply Finset.prod_nonneg
    intro i _
    unfold transverseOscillatorOrbital
    positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hden (Real.exp_pos _).le) hdiff) htr

private theorem longitudinalFirst_sorted_after_relabel {N M : ℕ} {p : SpeciesPermutations N M}
    {x : Configuration N M} (h : x ∈ longitudinalWedge p) :
    relabel p⁻¹ x ∈ longitudinalWedge (1 : SpeciesPermutations N M) := by
  constructor
  · intro i j hij
    have hr (k : Fin N) :
        (particleRelabel p⁻¹).symm (Fin.castAdd M k) = Fin.castAdd M (p.1 k) := by
      apply (particleRelabel p⁻¹).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.inv_def]
    simpa [longitudinalFirst, trapAxis, relabel, hr, Function.comp_apply, Equiv.Perm.one_def]
      using h.1 hij
  · intro i j hij
    have hr (k : Fin M) :
        (particleRelabel p⁻¹).symm (Fin.natAdd N k) = Fin.natAdd N (p.2 k) := by
      apply (particleRelabel p⁻¹).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.inv_def]
    simpa [longitudinalSecond, trapAxis, relabel, hr, Function.comp_apply, Equiv.Perm.one_def]
      using h.2 hij

private theorem zeroCouplingWavefunction_pos_reference {N M : ℕ} {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) {x : Configuration N M}
    (h : x ∈ longitudinalWedge (1 : SpeciesPermutations N M)) :
    0 < zeroCouplingWavefunction ωx ωy x := by
  have h₁ : StrictMono (longitudinalFirst x) := by simpa [Function.comp_def] using h.1
  have h₂ : StrictMono (longitudinalSecond x) := by simpa [Function.comp_def] using h.2
  have hnn : 0 ≤ zeroCouplingWavefunction ωx ωy x := by
    unfold zeroCouplingWavefunction
    exact mul_nonneg (oscillatorSlater_nonneg_of_monotone (ωx := ωx) hy _ h₁.monotone)
      (oscillatorSlater_nonneg_of_monotone (ωx := ωx) hy _ h₂.monotone)
  exact lt_of_le_of_ne hnn
    ((zeroCouplingWavefunction_nonzero_iff hx hy x).mpr ⟨h₁.injective, h₂.injective⟩).symm

theorem zeroCouplingWavefunction_pos_evenWedge {N M : ℕ} {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) {x : Configuration N M}
    {p : SpeciesPermutations N M} (hp : permutationSign p = 1)
    (h : x ∈ longitudinalWedge p) : 0 < zeroCouplingWavefunction ωx ωy x := by
  have hi : permutationSign p⁻¹ = 1 := by
    have he := permutationSign_mul p p⁻¹
    rwa [mul_inv_cancel, permutationSign_one, hp, one_mul, eq_comm] at he
  have hpos := zeroCouplingWavefunction_pos_reference hx hy
      (longitudinalFirst_sorted_after_relabel h)
  have hval := zeroCouplingWavefunction_separatelyAntisymmetric (N := N) (M := M) ωx ωy p⁻¹ x
  rw [hi, one_mul] at hval
  rwa [hval] at hpos

private theorem permutationSign_adjacent_pair {n m : ℕ} (i : Fin n) (j : Fin m) :
    permutationSign (adjacentSwap i, adjacentSwap j) = 1 := by
  have hne {a : ℕ} (k : Fin a) : k.castSucc ≠ k.succ := by
    intro he
    have h := congrArg Fin.val he
    change k.val = k.val + 1 at h
    omega
  norm_num [permutationSign, adjacentSwap, Equiv.Perm.sign_swap (hne i), Equiv.Perm.sign_swap
      (hne j)]

/-- A nonzero signed response at an actual finite seam gives a protected
diagonal for every sufficiently small coupling of that sign. The diagonal and
its two chambers are fixed before the coupling tends to zero. -/
theorem protected_seamDiagonal {n m : ℕ} {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy)
    {branch : ℝ → Configuration (n + 1) (m + 1) → ℝ}
    {b : Configuration (n + 1) (m + 1) → ℝ}
    (hb : Continuous b) (hT : HasCompactUniformTaylor branch (zeroCouplingWavefunction ωx ωy) b)
    {x : Configuration (n + 1) (m + 1)} {i : Fin n} {j : Fin m}
    (hx : IsSingleTie i (longitudinalFirst x)) (hy : IsSingleTie j (longitudinalSecond x))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hxb : 0 < σ * b x) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ),
      seamDiagonal x i j η ∈ longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1)) ∧
      seamDiagonal x i j (-η) ∈ longitudinalWedge (adjacentSwap i, adjacentSwap j) ∧
      ∀ g : ℝ, |g| < r → 0 < σ * g →
        JoinedIn {y | 0 < branch g y} (seamDiagonal x i j η) (seamDiagonal x i j (-η)) := by
  let γ := seamDiagonal x i j
  let c := (σ * b x) / 2
  have hc : 0 < c := half_pos hxb
  have hγ := continuous_seamDiagonal x i j
  have hmargin : ∀ᶠ t in 𝓝 (0 : ℝ), c < σ * b (γ t) := by
    have ht : Continuous (fun t => σ * b (γ t)) := continuous_const.mul (hb.comp hγ)
    apply (isOpen_lt continuous_const ht).mem_nhds
    change c < σ * b (γ 0)
    simp only [γ, seamDiagonal_zero]
    dsimp [c]
    linarith
  obtain ⟨R, hR, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hmargin.and (eventually_seamDiagonal_mem_wedges hx hy))
  let η := R / 2
  have hη : 0 < η := half_pos hR
  have hnear' (t : ℝ) (ht : |t| ≤ η) :
      c < σ * b (γ t) ∧ (0 < t →
        γ t ∈ longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1)) ∧
        γ (-t) ∈ longitudinalWedge (adjacentSwap i, adjacentSwap j)) := by
    apply hnear
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_lt (half_lt_self hR)
  have he := (hnear' η (by simp [abs_of_pos hη])).2 hη
  let K := γ '' Icc (-η) η
  have hK : IsCompact K := isCompact_Icc.image hγ
  obtain ⟨C, hC, Rg, hRg, herr⟩ := hT K hK
  let r := min Rg (c / (2 * (C + 1)))
  have hr : 0 < r := lt_min hRg (div_pos hc (by positivity))
  refine ⟨η, hη, r, hr, he.1, he.2, ?_⟩
  intro g hg hsg
  have hbound : |g| < Rg := hg.trans_le (min_le_left _ _)
  have hsmall : |g| < c / (2 * (C + 1)) := hg.trans_le (min_le_right _ _)
  have hgn : 0 < |g| := abs_pos.mpr (fun h => by simp [h] at hsg)
  have hsmall' : C * |g| < c / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hsmall
    nlinarith
  have hgabs : g = |g| * σ := by
    rcases hσ with rfl | rfl
    · simpa using (abs_of_pos (by simpa using hsg : 0 < g)).symm
    · have hg' : g < 0 := by linarith
      rw [abs_of_neg hg']
      ring
  have hpos (t : ℝ) (ht : t ∈ Icc (-η) η) : 0 < branch g (γ t) := by
    have hta : |t| ≤ η := abs_le.mpr ht
    have hta' : |(-t)| ≤ η := by simpa using hta
    have hbase : 0 ≤ zeroCouplingWavefunction ωx ωy (γ t) := by
      rcases lt_trichotomy 0 t with htp | htz | htn
      · exact (zeroCouplingWavefunction_pos_reference hωx hωy ((hnear' t hta).2 htp).1).le
      · subst t
        simp only [γ, seamDiagonal_zero]
        by_contra hn
        exact (adjacent_positions_ne i) (((zeroCouplingWavefunction_nonzero_iff hωx hωy x).mp
          (ne_of_lt (lt_of_not_ge hn))).1 hx.1)
      · have hw := ((hnear' (-t) hta').2 (neg_pos.mpr htn)).2
        rw [neg_neg] at hw
        exact (zeroCouplingWavefunction_pos_evenWedge hωx hωy
          (permutationSign_adjacent_pair i j) hw).le
    have he' := herr g hbound (γ t) ⟨t, ht, rfl⟩
    have hbt : c < σ * b (γ t) := (hnear' t hta).1
    have hterm : |g| * c < g * b (γ t) := by
      calc
        _ < |g| * (σ * b (γ t)) := mul_lt_mul_of_pos_left hbt hgn
        _ = _ := by rw [← mul_assoc, ← hgabs]
    have hrem : C * |g| ^ 2 < |g| * (c / 2) := by nlinarith [mul_lt_mul_of_pos_right hsmall' hgn]
    have hl := (abs_le.mp he').1
    nlinarith [mul_pos hgn hc]
  have hηL : η ∈ Icc (-η) η := ⟨by linarith, le_rfl⟩
  have hηR : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith⟩
  have hj := ((convex_Icc (-η) η).isPathConnected ⟨η, hηL⟩).joinedIn η hηL (-η) hηR
  exact (hj.map hγ.continuousOn).mono (fun _ ⟨t, ht, h⟩ => h ▸ hpos t ht)


/-- A compact connector in a positive unperturbed chamber remains positive
for all sufficiently small couplings of either sign. -/
theorem protected_compact_connector {X : Type*} [TopologicalSpace X]
    {branch : ℝ → X → ℝ} {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hT : HasCompactUniformTaylor branch a b) {W : Set X} {x y : X}
    (h : JoinedIn W x y) (hpos : ∀ z ∈ W, 0 < a z) :
    ∃ r > (0 : ℝ), ∀ g, |g| < r → JoinedIn {z | 0 < branch g z} x y := by
  let p := h.somePath
  let K : Set X := range p
  have hK : IsCompact K := isCompact_range p.continuous
  have hKne : K.Nonempty := range_nonempty p
  have hKW : K ⊆ W := by
    rintro z ⟨t, rfl⟩
    exact h.somePath_mem t
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne ha.continuousOn
  obtain ⟨z₁, _, hmax⟩ := hK.exists_isMaxOn hKne hb.abs.continuousOn
  let A := a z₀
  let B := |b z₁|
  have hA : 0 < A := hpos z₀ (hKW hz₀)
  have hB : 0 ≤ B := abs_nonneg _
  obtain ⟨C, hC, r₀, hr₀, hTaylor⟩ := hT K hK
  let r := min r₀ (min 1 (A / (2 * (C + B + 1))))
  refine ⟨r, lt_min hr₀ (lt_min zero_lt_one (div_pos hA (by positivity))), ?_⟩
  intro g hg
  have hg₀ : |g| < r₀ := hg.trans_le (min_le_left _ _)
  have hg₁ : |g| ≤ 1 := (hg.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
  have hg₂ : |g| < A / (2 * (C + B + 1)) :=
    (hg.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have htotal : C * |g| ^ 2 + B * |g| < A := by
    have h₁ : C * |g| ^ 2 ≤ C * |g| := by
      nlinarith [mul_nonneg hC (mul_nonneg (abs_nonneg g) (sub_nonneg.mpr hg₁))]
    have h₂ := (lt_div_iff₀ (by positivity : 0 < 2 * (C + B + 1))).mp hg₂
    nlinarith [abs_nonneg g]
  refine ⟨p, ?_⟩
  intro t
  have ht : p t ∈ K := mem_range_self t
  have hx₀ : A ≤ a (p t) := hmin ht
  have hx₁ : |b (p t)| ≤ B := hmax ht
  have hl := (abs_le.mp (hTaylor g hg₀ (p t) ht)).1
  have hgb : -(B * |g|) ≤ g * b (p t) := by
    calc
      _ ≤ -|g * b (p t)| := by
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left hx₁ (abs_nonneg g)]
      _ ≤ _ := neg_abs_le _
  change 0 < branch g (p t)
  linarith

/-- The matched two-slot permutation sends the reference chamber to the
second chamber selected by the diagonal. -/
theorem relabel_mem_longitudinalWedge {N M : ℕ} {x : Configuration N M}
    (h : x ∈ longitudinalWedge (1 : SpeciesPermutations N M))
    (p : SpeciesPermutations N M) : relabel p x ∈ longitudinalWedge p := by
  constructor
  · intro a b hab
    have hr (k : Fin N) :
        (particleRelabel p).symm (Fin.castAdd M (p.1 k)) = Fin.castAdd M k := by
      apply (particleRelabel p).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
    simpa [longitudinalFirst, trapAxis, relabel, hr, Function.comp_apply, Equiv.Perm.one_def]
      using h.1 hab
  · intro a b hab
    have hr (k : Fin M) :
        (particleRelabel p).symm (Fin.natAdd N (p.2 k)) = Fin.natAdd N k := by
      apply (particleRelabel p).injective
      simp [particleRelabel, Equiv.Perm.sumCongrHom_apply]
    simpa [longitudinalSecond, trapAxis, relabel, hr, Function.comp_apply, Equiv.Perm.one_def]
      using h.2 hab

/-- A nonzero first-order value at one actual double seam gives a full
joint-exchange path for both signs of sufficiently small nonzero coupling.
The connectors join the seam ends to a fixed reference configuration and
its permuted copy in the full labeled space. -/
theorem finite_seam_protects_exchange {n m : ℕ} {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy)
    {branch : ℝ → Configuration (n + 1) (m + 1) → ℝ}
    {b : Configuration (n + 1) (m + 1) → ℝ}
    (hb : Continuous b) (hbanti : SeparatelyAntisymmetric b)
    (hT : HasCompactUniformTaylor branch (zeroCouplingWavefunction ωx ωy) b)
    {x base : Configuration (n + 1) (m + 1)} {i : Fin n} {j : Fin m}
    (hx : IsSingleTie i (longitudinalFirst x)) (hy : IsSingleTie j (longitudinalSecond x))
    (hbx : b x ≠ 0) (hbase : base ∈ longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1))) :
    ∃ r > (0 : ℝ), ∀ g, g ≠ 0 → |g| < r →
      JoinedIn {z | 0 < branch g z} base (relabel (adjacentSwap i, adjacentSwap j) base) := by
  let p : SpeciesPermutations (n + 1) (m + 1) := (adjacentSwap i, adjacentSwap j)
  let W₀ := longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1))
  let W₁ := longitudinalWedge p
  have hbase₁ : relabel p base ∈ W₁ := relabel_mem_longitudinalWedge hbase p
  have oneSign (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ∃ r > (0 : ℝ), ∀ g, 0 < σ * g → |g| < r →
        JoinedIn {z | 0 < branch g z} base (relabel p base) := by
    have horient : ∃ z, IsSingleTie i (longitudinalFirst z) ∧
        IsSingleTie j (longitudinalSecond z) ∧ 0 < σ * b z := by
      by_cases hs : 0 < σ * b x
      · exact ⟨x, hx, hy, hs⟩
      · have hn : σ * b x ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hbx
        have hr := seam_orientation_reversal (b := b) hx hy hbanti
        refine ⟨_, hr.1, hr.2.1, ?_⟩
        rw [hr.2.2, mul_neg]
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hs) hn)
    obtain ⟨z, hz₁, hz₂, hzb⟩ := horient
    obtain ⟨η, _, rd, hrd, hη₀, hη₁, hdiag⟩ :=
      protected_seamDiagonal hωx hωy hb hT hz₁ hz₂ hσ hzb
    have hc₀ : JoinedIn W₀ base (seamDiagonal z i j η) :=
      ((convex_longitudinalWedge _).isPathConnected ⟨base, hbase⟩).joinedIn _ hbase _ hη₀
    have hc₁ : JoinedIn W₁ (seamDiagonal z i j (-η)) (relabel p base) :=
      ((convex_longitudinalWedge p).isPathConnected ⟨_, hbase₁⟩).joinedIn _ hη₁ _ hbase₁
    obtain ⟨r₀, hr₀, h₀⟩ := protected_compact_connector (continuous_zeroCouplingWavefunction _
        _ _ _) hb hT hc₀
      (fun _ h => zeroCouplingWavefunction_pos_reference hωx hωy h)
    obtain ⟨r₁, hr₁, h₁⟩ := protected_compact_connector (continuous_zeroCouplingWavefunction _
        _ _ _) hb hT hc₁
      (fun _ h => zeroCouplingWavefunction_pos_evenWedge hωx hωy
        (permutationSign_adjacent_pair i j) h)
    refine ⟨min rd (min r₀ r₁), lt_min hrd (lt_min hr₀ hr₁), ?_⟩
    intro g hg hg'
    have hm := hg'.trans_le (min_le_right rd _)
    exact (h₀ g (hm.trans_le (min_le_left _ _))).trans
      ((hdiag g (hg'.trans_le (min_le_left _ _)) hg).trans (h₁ g (hm.trans_le (min_le_right _ _))))
  obtain ⟨rPos, hrPos, hp⟩ := oneSign 1 (Or.inl rfl)
  obtain ⟨rNeg, hrNeg, hn⟩ := oneSign (-1) (Or.inr rfl)
  refine ⟨min rPos rNeg, lt_min hrPos hrNeg, ?_⟩
  intro g hgn hg
  rcases lt_or_gt_of_ne hgn with hneg | hpos
  · exact hn g (by linarith) (hg.trans_le (min_le_right _ _))
  · exact hp g (by simpa using hpos) (hg.trans_le (min_le_left _ _))


/-- With one finite nonvanishing physical seam per star edge, the compact branch
expansion gives one punctured interval of exact two-domain ground states.
The ground-state form data and finite response values are explicit inputs. -/
theorem eventually_two_nodalDomains_of_finite_star_seams {n m : ℕ} (i₀ : Fin n) (j₀ : Fin m)
    {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy) (w : KatoPlane → ℝ)
    {branch : ℝ → Configuration (n + 1) (m + 1) → ℝ}
    {b : Configuration (n + 1) (m + 1) → ℝ}
    (hb : Continuous b) (hbanti : SeparatelyAntisymmetric b)
    (hT : HasCompactUniformTaylor branch (zeroCouplingWavefunction ωx ωy) b)
    {base : Configuration (n + 1) (m + 1)}
    (hbase : base ∈ longitudinalWedge (1 : SpeciesPermutations (n + 1) (m + 1)))
    (hleft : ∀ i, ∃ x, IsSingleTie i (longitudinalFirst x) ∧
      IsSingleTie j₀ (longitudinalSecond x) ∧ b x ≠ 0)
    (hright : ∀ j, ∃ x, IsSingleTie i₀ (longitudinalFirst x) ∧
      IsSingleTie j (longitudinalSecond x) ∧ b x ≠ 0) :
    ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 → ∀ (E : ℝ) (_hf : Continuous (branch g))
      (hL2 : MemLp (branch g) 2 volume), hL2.toLp _ ∈ physicalFormDomain ωx ωy w →
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w (hL2.toLp _) v = E * ⟪hL2.toLp _, v⟫_ℝ) →
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 → ∃ c : ℝ, v = c • hL2.toLp _) →
      Nonempty (NodalDomains (branch g) ≃ Fin 2) := by
  have one {i : Fin n} {j : Fin m}
      (hv : ∃ x, IsSingleTie i (longitudinalFirst x) ∧
        IsSingleTie j (longitudinalSecond x) ∧ b x ≠ 0) :
      ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 →
        JoinedIn {z | 0 < branch g z} base (relabel (adjacentSwap i, adjacentSwap j) base) := by
    obtain ⟨_, hx, hy, hz⟩ := hv
    obtain ⟨r, hr, hstay⟩ := finite_seam_protects_exchange hωx hωy hb hbanti hT hx hy hz hbase
    apply Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, ?_⟩
    intro g hg hgn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hg
    exact hstay g hgn hg
  filter_upwards [eventually_all.mpr (fun i => one (hleft i)),
    eventually_all.mpr (fun j => one (hright j))] with g hg₁ hg₂ hgn E hf hL2 hform hweak hsimple
  let ha' := separatelyAntisymmetric_of_mem_formDomain hf hL2 hform
  have hpos : 0 < branch g base := (hg₁ i₀ hgn).source_mem
  let x : {x : Configuration (n + 1) (m + 1) // branch g x ≠ 0} := ⟨base, hpos.ne'⟩
  have hjoin {p : SpeciesPermutations (n + 1) (m + 1)}
      (h : JoinedIn {z | 0 < branch g z} base (relabel p base)) :
      Joined x (relabelNonzero ha' p x) := by
    have h' : JoinedIn {z | branch g z ≠ 0} base (relabel p base) :=
      h.mono (fun z hz => (show 0 < branch g z from hz).ne')
    exact h'.joined_subtype
  exact two_nodalDomains_of_groundState_star_paths i₀ j₀ hf hL2 hform hweak hsimple x
    (fun i => hjoin (hg₁ i hgn)) (fun j => hjoin (hg₂ j hgn))

end C187.PassB

end
