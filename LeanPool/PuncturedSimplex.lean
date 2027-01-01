/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.Solution

/-!
# Farthest cosets of punctured binary simplex codes

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/70fca29421f52ee555c1182f27f834a3fc81eaaf
Authors: Ranbaixin
Status: verified
Main declarations: `PuncturedSimplex.exact_counts`, `PuncturedSimplex.check_spectrum`
Tags: coding-theory, binary-linear-codes, covering-radius, walsh-transform
MSC: 94B05
-/

/-
Credits

Ranbaixin maintains the project. OpenAI Codex developed the Lean proofs and verification
material, prepared the source edition and separately reviewed the mathematics and the source
mapping. OpenAI Codex also prepared this adaptation. The wider project used DeepSeek and MiMo
for earlier exploration and checks. No model output serves as an axiom.
-/

/-
MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
