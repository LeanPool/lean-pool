/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19QuantumSpeedLimit.Resonance
public import LeanPool.C19QuantumSpeedLimit.FubiniStudyBridge

/-!
# The four-tick Mandelstam–Tamm limit on a periodic lattice

Source: url:https://github.com/gpartin/LeanQuantumSpeedLimitDerivation/tree/df5484528fd9d74d38b1a21d51c130a32d2c9308
Authors: G. D. Partin
Status: verified
Main declarations: `C19SpeedLimit.no_native_orthogonality_before_four`,
  `C19SpeedLimit.four_tick_native_witness`, `C19SpeedLimit.native_packet_angle`,
  `C19SpeedLimit.fixed_tick_pair_zero_iff`, `C19SpeedLimit.native_phase_fubiniStudy_variance`,
  `C19SpeedLimit.native_packet_fubiniStudy_angle`, `C19SpeedLimit.four_tick_fubiniStudy_witness`
Tags: mathematical-physics, quantum-dynamics, fourier-analysis
MSC: 81Q05, 39A14
-/

/-
The original repository license follows.

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
