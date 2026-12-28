/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravityHesitanceAtmosphere.Attainment
public import LeanPool.GravityHesitanceAtmosphere.Basic
public import LeanPool.GravityHesitanceAtmosphere.Coupled
public import LeanPool.GravityHesitanceAtmosphere.Evolution
public import LeanPool.GravityHesitanceAtmosphere.Falsification
public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-!
# Atmospheric retention with transient gravity and optical recovery

Source: url:https://github.com/malahydeal/lean-pool/tree/73b421042c0b18da9802630b919d05252685e86e/LeanPool/GravityHesitanceAtmosphere
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.GravityHesitanceAtmosphere.coupled_column_strict_order`,
  `LeanPool.GravityHesitanceAtmosphere.coupled_joint_inverse`,
  `LeanPool.GravityHesitanceAtmosphere.coupled_evolve_preserves_nonnegative`,
  `LeanPool.GravityHesitanceAtmosphere.coupled_equal_exposure_ambiguity`,
  `LeanPool.GravityHesitanceAtmosphere.coupled_equilibrium_gravity_specialization`,
  `LeanPool.GravityHesitanceAtmosphere.sigma_of_lightBounce`,
  `LeanPool.GravityHesitanceAtmosphere.sigma_eq_of_yStar`,
  `LeanPool.GravityHesitanceAtmosphere.scale_height_jeans_escape_relations`,
  `LeanPool.GravityHesitanceAtmosphere.hesitance_mass_difference`,
  `LeanPool.GravityHesitanceAtmosphere.gravity_relaxation_evolution`,
  `LeanPool.GravityHesitanceAtmosphere.atmosphere_column_evolution`,
  `LeanPool.GravityHesitanceAtmosphere.gravity_attainment_and_obstruction`,
  `LeanPool.GravityHesitanceAtmosphere.atmosphere_attainment`,
  `LeanPool.GravityHesitanceAtmosphere.retention_comparison`,
  `LeanPool.GravityHesitanceAtmosphere.layer_profile_column`,
  `LeanPool.GravityHesitanceAtmosphere.light_bounce_attenuation`,
  `LeanPool.GravityHesitanceAtmosphere.light_bounce_identifies_sigma`,
  `LeanPool.GravityHesitanceAtmosphere.two_wavenumber_identification`,
  `LeanPool.GravityHesitanceAtmosphere.cross_channel_consistency`,
  `LeanPool.GravityHesitanceAtmosphere.sigma_obstruction_from_gravity_alone`,
  `LeanPool.GravityHesitanceAtmosphere.falsification_kill_criteria`,
  `LeanPool.GravityHesitanceAtmosphere.capstone_gravity_hesitance_atmosphere`
Tags: mathematical-physics, atmosphere, interface, falsification
MSC: 85A05, 35L05
-/

/-! ## Model and observations

In the original column recurrence the per-step escape fraction is the baseline
fraction times the equilibrium gravity fraction. The coupled recurrence uses
the current gravity fraction, so the transient changes how much column escapes.
At fixed width, escape baseline and source, lower initial gravity strictly
increases the retained column after each positive step count under the stated
bounds. A calibrated optical bounce, two transient mass readings and three
column readings jointly determine the width, outside mass, escape baseline and
source when the first two gravity–column products differ.

At fixed inputs the baseline scale height, Jeans parameter and squared escape
speed are independent of the width. At known positive scale height the
equilibrium gravity fraction itself determines the width. The model uses exact
rational inputs. Whether a physical boundary realizes these laws remains open.
-/
