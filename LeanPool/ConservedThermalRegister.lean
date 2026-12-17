/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.EntropyDeficit
public import LeanPool.ConservedThermalRegister.StorageReadout

/-!
# Reading a conserved thermal register

Source: url:https://github.com/VanGogh7777/c200-lean/blob/d472ac323b94ff483b4236d04ccf4037bf55559d/entropy-deficit/paper/C200_Reading_a_conserved_thermal_register_v1.pdf
Authors: Mark Gladden, AbPh contributors
Status: verified
Main declarations: `C200.RegistrySurface.native_off_half_capacity_and_deficit`,
  `C200.P6.Public.metered_storage_and_three_tasks`
Tags: information-theory, coding-theory, integer-gaussians, markov-chains
MSC: 94A17, 94B05, 60E10, 60J27
-/
