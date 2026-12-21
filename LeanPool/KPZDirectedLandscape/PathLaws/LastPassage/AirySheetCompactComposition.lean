/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricUpperLaw

/-! # Airy sheet compact composition -/

@[expose] public section

namespace PathLaws.DL

open scoped Topology

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- The attained window supremum in DOV Proposition 9.2. -/
noncomputable def windowValue (R : ℝ) (_hR : 0 ≤ R) (ab : Sheet × Sheet) (p : ℝ × ℝ) : ℝ :=
  sSup ((fun w : ℝ => ab.1 (p.1, w) + ab.2 (w, p.2)) '' Set.Icc (-R) R)

/-- Joint continuity of the window supremum by `IsCompact.continuous_sSup`
(DOV Proposition 9.2). -/
theorem continuous_windowValue (R : ℝ) (hR : 0 ≤ R) :
    Continuous (fun q : (Sheet × Sheet) × (ℝ × ℝ) => windowValue R hR q.1 q.2) := by
  -- Joint evaluation of both fields is continuous before maximizing over the window.
  apply isCompact_Icc.continuous_sSup
  change Continuous (fun q : ((Sheet × Sheet) × (ℝ × ℝ)) × ℝ =>
    q.1.1.1 (q.1.2.1, q.2) + q.1.1.2 (q.2, q.1.2.2))
  fun_prop

/-- The fixed-window composition in the compact passage of DOV Proposition 9.2. -/
noncomputable def airySheetCompactComposition (R : ℝ) (hR : 0 ≤ R) (A B : Sheet) : Sheet where
  toFun p := windowValue R hR (A, B) p
  continuous_toFun := (continuous_windowValue R hR).comp (continuous_const.prodMk continuous_id)

/-- The compact-window supremum is attained, including at zero radius, by
`IsCompact.exists_sSup_image_eq_and_ge` (DOV Proposition 9.2). -/
theorem airySheetCompactComposition_attains (R : ℝ) (hR : 0 ≤ R)
    (A B : Sheet) (p : ℝ × ℝ) :
    ∃ w ∈ Set.Icc (-R) R, airySheetCompactComposition R hR A B p =
      A (p.1, w) + B (w, p.2) ∧
      ∀ v ∈ Set.Icc (-R) R, A (p.1, v) + B (v, p.2) ≤
        A (p.1, w) + B (w, p.2) := by
  -- The seam interval contains zero and the child sum is continuous.
  have hc : Continuous (fun w : ℝ => A (p.1, w) + B (w, p.2)) := by fun_prop
  have hn : (Set.Icc (-R) R).Nonempty := ⟨0, by constructor <;> linarith only [hR]⟩
  exact isCompact_Icc.exists_sSup_image_eq_and_ge hn hc.continuousOn

/-- Fixed-window composition is continuous for the compact-open topology, by
`IsCompact.continuous_sSup` (DOV Proposition 9.2). -/
theorem continuous_airySheetCompactComposition (R : ℝ) (hR : 0 ≤ R) :
    Continuous (fun ab : Sheet × Sheet => airySheetCompactComposition R hR ab.1 ab.2) := by
  -- Curry the jointly continuous maximum into the compact-open function space.
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_windowValue R hR

/-- Equality to the fixed-window composition on an endpoint set is closed, by
`continuous_airySheetCompactComposition` (DOV Proposition 9.2). -/
theorem airySheetCompactComposition_eq_isClosed (R : ℝ) (hR : 0 ≤ R)
    (K : Set (ℝ × ℝ)) :
    IsClosed {q : Sheet × (Sheet × Sheet) |
      ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} := by
  -- Equality at each endpoint is closed; intersect over the endpoint set.
  have heq : {q : Sheet × (Sheet × Sheet) |
      ∀ p ∈ K, q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} =
      ⋂ p ∈ K, {q | q.1 p = airySheetCompactComposition R hR q.2.1 q.2.2 p} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro hp
  exact isClosed_eq ((continuous_eval_const p).comp continuous_fst)
    ((continuous_eval_const p).comp ((continuous_airySheetCompactComposition R hR).comp
      continuous_snd))

/-- The child evaluation sets are compact when the endpoint set is compact,
by `IsCompact.image` and `IsCompact.prod` (DOV Proposition 9.2). -/
theorem airySheetCompactComposition_evaluation_compacts (R : ℝ)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    IsCompact ((Set.image Prod.fst K) ×ˢ Set.Icc (-R) R) ∧
      IsCompact (Set.Icc (-R) R ×ˢ (Set.image Prod.snd K)) := by
  -- Project the endpoint compact and take its product with the seam interval.
  exact ⟨(hK.image continuous_fst).prod isCompact_Icc,
    isCompact_Icc.prod (hK.image continuous_snd)⟩

/-- The two child errors control the composed error on the endpoint set,
using the maximizing seams from `airySheetCompactComposition_attains`
(DOV Proposition 9.2). -/
theorem airySheetCompactComposition_error (R : ℝ) (hR : 0 ≤ R)
    (K : Set (ℝ × ℝ)) (A B A' B' : Sheet) (ε δ : ℝ)
    (hA : ∀ x ∈ (Set.image Prod.fst K) ×ˢ Set.Icc (-R) R, |A x - A' x| ≤ ε)
    (hB : ∀ x ∈ Set.Icc (-R) R ×ˢ (Set.image Prod.snd K), |B x - B' x| ≤ δ) :
    ∀ p ∈ K, |airySheetCompactComposition R hR A B p -
      airySheetCompactComposition R hR A' B' p| ≤ ε + δ := by
  intro p hp
  -- Compare each maximizing seam against the other field pair.
  obtain ⟨w, hw, heq, hmax⟩ := airySheetCompactComposition_attains R hR A B p
  obtain ⟨v, hv, heq', hmax'⟩ := airySheetCompactComposition_attains R hR A' B' p
  -- Both seam evaluations lie in their respective child compacts.
  have ha (u : ℝ) (hu : u ∈ Set.Icc (-R) R) : |A (p.1, u) - A' (p.1, u)| ≤ ε :=
    hA _ ⟨⟨p, hp, rfl⟩, hu⟩
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-R) R) : |B (u, p.2) - B' (u, p.2)| ≤ δ :=
    hB _ ⟨hu, ⟨p, hp, rfl⟩⟩
  -- The two comparisons give the two sides of the absolute-value bound.
  have haw := abs_le.mp (ha w hw)
  have hbw := abs_le.mp (hb w hw)
  have hav := abs_le.mp (ha v hv)
  have hbv := abs_le.mp (hb v hv)
  have hm := hmax v hv
  have hm' := hmax' w hw
  rw [heq, heq']
  apply abs_le.mpr
  constructor <;> linarith only [haw.1, haw.2, hbw.1, hbw.2, hav.1, hav.2, hbv.1, hbv.2, hm, hm']

end PathLaws.DL
