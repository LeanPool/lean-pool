/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/


module

public import LeanPool.ColdFrontMeasured
meta import LeanPoolLinters.Challenge

/-! # Measured cold-front bounce exercises -/

challenge_pair

public theorem problem_zOf_image_exact :
    ∀ {clo chi qlo qhi z : Rat}, 0 < clo → 0 < qlo →
      clo ≤ chi → qlo ≤ qhi → clo * qlo ≤ z →
      z ≤ chi * qhi →
      ∃ c q : Rat, LeanPool.ColdFrontMeasured.InBox clo chi qlo qhi c q
        ∧ LeanPool.ColdFrontMeasured.zOf c q = z :=
  LeanPool.ColdFrontMeasured.zOf_image_exact

public theorem problem_bounce_image_exact :
    ∀ {clo chi qlo qhi r : Rat}, 0 < clo → 0 < qlo →
      clo ≤ chi → qlo ≤ qhi →
      ((LeanPool.ColdFrontMeasured.bounceOf (clo * qlo) ≤ r
        ∧ r ≤ LeanPool.ColdFrontMeasured.bounceOf (chi * qhi))
      ↔ ∃ c q : Rat, LeanPool.ColdFrontMeasured.InBox clo chi qlo qhi c q
        ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q) = r) :=
  LeanPool.ColdFrontMeasured.bounce_image_exact

public theorem problem_sign_decisive_pos_iff :
    ∀ {clo chi qlo qhi : Rat}, 0 < clo → 0 < qlo →
      clo ≤ chi → qlo ≤ qhi →
      (LeanPool.ColdFrontMeasured.SignDecisivePos clo chi qlo qhi ↔ 1 < clo * qlo) :=
  LeanPool.ColdFrontMeasured.sign_decisive_pos_iff

public theorem problem_sign_decisive_neg_iff :
    ∀ {clo chi qlo qhi : Rat}, 0 < clo → 0 < qlo →
      clo ≤ chi → qlo ≤ qhi →
      (LeanPool.ColdFrontMeasured.SignDecisiveNeg clo chi qlo qhi ↔ chi * qhi < 1) :=
  LeanPool.ColdFrontMeasured.sign_decisive_neg_iff

public theorem problem_box_trichotomy :
    ∀ {clo chi qlo qhi : Rat}, 0 < clo → 0 < qlo →
      clo ≤ chi → qlo ≤ qhi →
      (LeanPool.ColdFrontMeasured.SignDecisivePos clo chi qlo qhi ∧ 1 < clo * qlo)
      ∨ (LeanPool.ColdFrontMeasured.SignDecisiveNeg clo chi qlo qhi
        ∧ chi * qhi < 1)
      ∨ ((∃ c q : Rat, LeanPool.ColdFrontMeasured.InBox clo chi qlo qhi c q
          ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q) = 0)
        ∧ clo * qlo ≤ 1 ∧ 1 ≤ chi * qhi) :=
  LeanPool.ColdFrontMeasured.box_trichotomy

public theorem problem_a3667_measured_tight :
    ∀ {c q : Rat},
      LeanPool.ColdFrontMeasured.InA3667Box c q →
      362 / 1000 < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q) < 566 / 1000
      ∧ 131 / 1000 < LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q))
      ∧ LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)) < 321 / 1000
      ∧ 679 / 1000 < LeanPool.ColdFrontMeasured.transmitted
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q))
      ∧ LeanPool.ColdFrontMeasured.transmitted
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)) < 869 / 1000 :=
  LeanPool.ColdFrontMeasured.a3667_measured_tight

public theorem problem_rxcj_measured_tight :
    ∀ {c q : Rat},
      LeanPool.ColdFrontMeasured.InRxcjBox c q →
      -56 / 1000 < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q) < 102 / 1000
      ∧ LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)) < 2601 / 250000
      ∧ 247399 / 250000
          < LeanPool.ColdFrontMeasured.transmitted
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf c q)) :=
  LeanPool.ColdFrontMeasured.rxcj_measured_tight

public theorem problem_rounded_box_endpoints_not_observational :
    (69 / 100 : Rat) ^ 2 < 10 / 21
      ∧ (10 / 17 : Rat) < (767 / 1000) ^ 2
      ∧ (678 / 1000 : Rat) ^ 2 < 182 / 395
      ∧ (44 / 59 : Rat) < (864 / 1000) ^ 2
      ∧ (47 / 10 : Rat) * (767 / 1000) = 36049 / 10000
      ∧ (36049 / 10000 : Rat) < 3619 / 1000 :=
  LeanPool.ColdFrontMeasured.rounded_box_endpoints_not_observational

public theorem problem_rxcj_sign_not_determined :
    LeanPool.ColdFrontMeasured.rxcjContrastLower < 137 / 100
      ∧ (137 / 100 : Rat) < LeanPool.ColdFrontMeasured.rxcjContrastUpper
      ∧ (∃ q : Rat, LeanPool.ColdFrontMeasured.IsRxcjCentreWitness q
        ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf (137 / 100) q) < 0)
      ∧ (∃ q : Rat, LeanPool.ColdFrontMeasured.IsRxcjCentreWitness q
        ∧ 0 < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf (137 / 100) q))
      ∧ (∃ q : Rat, LeanPool.ColdFrontMeasured.IsRxcjCentreWitness q
        ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf (137 / 100) q) = 0) :=
  LeanPool.ColdFrontMeasured.rxcj_sign_not_determined

public theorem problem_rel_halfwidth_threshold :
    ∀ {z0 delta : Rat}, 1 < z0 →
      (1 < z0 * (1 - delta) ↔ delta < 1 - 1 / z0) :=
  LeanPool.ColdFrontMeasured.rel_halfwidth_threshold

public theorem problem_rxcj_centre_bracket_certified :
    (763 / 1000 : Rat) ^ 2 < 201 / 345
      ∧ (201 / 345 : Rat) < (764 / 1000) ^ 2
      ∧ ∃ q : Rat, 763 / 1000 < q ∧ q < 764 / 1000 :=
  LeanPool.ColdFrontMeasured.rxcj_centre_bracket_certified

public theorem problem_rxcj_precision_threshold :
    ∀ {q : Rat}, 763 / 1000 < q → q < 764 / 1000 →
      (∀ delta : Rat, delta ≤ 43 / 1000 →
        1 < LeanPool.ColdFrontMeasured.zOf (137 / 100) q * (1 - delta))
      ∧ (∀ delta : Rat, 45 / 1000 ≤ delta →
        ¬ 1 < LeanPool.ColdFrontMeasured.zOf (137 / 100) q * (1 - delta)) :=
  LeanPool.ColdFrontMeasured.rxcj_precision_threshold

public theorem problem_allocation_iff :
    ∀ {c0 q0 u v : Rat}, 0 < c0 → 0 < q0 →
      0 ≤ u → u < 1 → 0 ≤ v → v < 1 →
      (LeanPool.ColdFrontMeasured.SignDecisivePos (c0 * (1 - u)) (c0 * (1 + u))
          (q0 * (1 - v)) (q0 * (1 + v))
      ↔ 1 < LeanPool.ColdFrontMeasured.zOf c0 q0 * (1 - u) * (1 - v)) :=
  LeanPool.ColdFrontMeasured.allocation_iff

public theorem problem_a3667_robustness :
    ∀ delta : Rat,
      1 < (2139 / 1000 : Rat) * (1 - delta)
      ↔ delta < 1139 / 2139 :=
  LeanPool.ColdFrontMeasured.a3667_robustness

public theorem problem_attenuation_degeneracy :
    ∀ {z y : Rat}, 1 < z → 0 < y →
      y ≤ LeanPool.ColdFrontMeasured.bounceOf z →
      ∃ t : Rat, 0 ≤ t ∧ LeanPool.ColdFrontMeasured.rEff z t = y
        ∧ ∀ t' : Rat, 0 ≤ t' → LeanPool.ColdFrontMeasured.rEff z t' = y → t' = t :=
  LeanPool.ColdFrontMeasured.attenuation_degeneracy

public theorem problem_coherent_diffuse_identifies :
    ∀ {z z' t t' : Rat}, 0 < z → 0 < z' → 0 ≤ t → 0 ≤ t' →
      LeanPool.ColdFrontMeasured.rEff z t ≠ 0 →
      LeanPool.ColdFrontMeasured.rEff z t = LeanPool.ColdFrontMeasured.rEff z' t' →
      LeanPool.ColdFrontMeasured.diffuse z t = LeanPool.ColdFrontMeasured.diffuse z' t' →
      z = z' ∧ t = t' :=
  LeanPool.ColdFrontMeasured.coherent_diffuse_identifies

public theorem problem_rEff_image_exact :
    ∀ {zlo zhi T y : Rat}, 1 ≤ zlo → zlo ≤ zhi →
      0 ≤ T →
      ((LeanPool.ColdFrontMeasured.bounceOf zlo / (1 + T) ≤ y
        ∧ y ≤ LeanPool.ColdFrontMeasured.bounceOf zhi)
      ↔ ∃ z t : Rat, zlo ≤ z ∧ z ≤ zhi
        ∧ 0 ≤ t ∧ t ≤ T ∧ LeanPool.ColdFrontMeasured.rEff z t = y) :=
  LeanPool.ColdFrontMeasured.rEff_image_exact

public theorem problem_measured_57_forces :
    ∀ {z alpha : Rat}, 0 < z → 0 < alpha →
      alpha ≤ 1 → 57 / 100 ≤ alpha * LeanPool.ColdFrontMeasured.bounceOf z →
      157 / 43 ≤ z ∧ 36049 / 10000 < z
      ∧ 3619 / 1000 < z
      ∧ (alpha < 1 → 157 / 43 < z) :=
  LeanPool.ColdFrontMeasured.measured_57_forces

public theorem problem_front_ordering :
    ∀ {cA qA cX qX : Rat},
      LeanPool.ColdFrontMeasured.InA3667Box cA qA →
      LeanPool.ColdFrontMeasured.InRxcjBox cX qX →
      LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
        < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
      ∧ LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX))
        < LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA))
      ∧ 260 / 1000
        < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
          - LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
          - LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
        < 622 / 1000
      ∧ 306 / 1000
        < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
          + LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
          + LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
        < 668 / 1000 :=
  LeanPool.ColdFrontMeasured.front_ordering

public theorem problem_capstone_measured_fronts :
    ∀ {cA qA cX qX : Rat},
      LeanPool.ColdFrontMeasured.InA3667Box cA qA →
      LeanPool.ColdFrontMeasured.InRxcjBox cX qX →
      LeanPool.ColdFrontMeasured.SignDecisivePos (31 / 10) (47 / 10) (69 / 100)
          (767 / 1000)
      ∧ ¬ LeanPool.ColdFrontMeasured.SignDecisivePos (132 / 100) (142 / 100)
          (678 / 1000) (864 / 1000)
      ∧ ¬ LeanPool.ColdFrontMeasured.SignDecisiveNeg (132 / 100) (142 / 100)
          (678 / 1000) (864 / 1000)
      ∧ 362 / 1000 < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA) < 566 / 1000
      ∧ -56 / 1000 < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX) < 102 / 1000
      ∧ LeanPool.ColdFrontMeasured.reflected
          (LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX))
          < 2601 / 250000
      ∧ LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cX qX)
          < LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
      ∧ ∀ alpha : Rat, 0 < alpha → alpha ≤ 1 →
          alpha * LeanPool.ColdFrontMeasured.bounceOf (LeanPool.ColdFrontMeasured.zOf cA qA)
          < 57 / 100 :=
  LeanPool.ColdFrontMeasured.capstone_measured_fronts
